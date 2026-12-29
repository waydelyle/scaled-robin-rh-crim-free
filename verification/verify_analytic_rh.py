#!/usr/bin/env python3
"""
Standalone 384-bit Arb Verifier for the Crim-Free Global Sharp Scaled Robin Theorem under RH.

Certifies the analytic lower bound on alpha(N(e^t)) for all t = log(xi) >= 21 using ONLY
published classical results plus the bundled finite computations (no unrefereed preprints):
  1. Classical Hadamard product and integrated von Mangoldt explicit formula for psi_1(x)
     (Ingham 1932, Theorem 28; Davenport 2000, Ch. 12 and Ch. 17; Edwards 1974).
  2. Classical Mertens limit (Rosser and Schoenfeld 1962, Illinois J. Math. 6, 64-94,
     Theorem 8 eqs. (3.28)-(3.29); Hardy and Wright Theorem 429).
  3. Schoenfeld (1976), Math. Comp. 30, 337-360, Theorem 10 eq. (6.3):
     Under RH, |theta(x) - x| < sqrt(x) * log^2(x) / (8*pi) for all x >= 599.
  4. Buthe (2018), Math. Comp. 87, 1991-2009, Section 6 eq. (6.2), Table 1, and Lemma 1
     eqs. (6.4)-(6.5), combined with Rosser-Schoenfeld (1962) Theorems 10 and 12 and an
     exhaustive 664,579-prime verification on [1, 10^7]:
       - 0.05*sqrt(y) < y - theta(y)    for 1 <= y <= 10^19,
       - y - theta(y) <= 2.06*sqrt(y)   for 90 <= y <= 10^19,
       - y - theta(y) <= 1.95*sqrt(y)   for 1427 <= y <= 10^19.
     Note on prior disclosure: the counterexample x = 1426.9 to Buthe v2 eq. (1.6)
     (which printed 1423 <= x <= 10^19, whereas Buthe v1 arXiv:1511.02032v1 already
     had 1427 < x <= 10^19 with 1.94) was previously disclosed in teorth/IEANTN Issue #283
     (Nov 27, 2026). This verifier independently re-checks the counterexample and proves
     the repaired bounds needed on [90, 10^19] and [1427, 10^19].

Comparison constant 6.18 is cited from Crim (https://hexagonmath.org/2611.00182v1) solely
to measure the margin improvement achieved by our independent constant 5.44 on [21, 40].

Verification discipline:
  - 384-bit Arb ball arithmetic throughout (python-flint >= 0.9.0); zero binary float constants.
  - Zero silent min()/max() over overlapping Arb balls; every branch selection uses explicit
    decisive inequalities or outward endpoint bounds (.lower()/.upper()).
  - SHA-256 verification of bundled data/witness.json.
  - 2,048 disjoint Hardy-Z sign-change brackets plus Backlund zero count N(T) = 2,048.
  - 5 hostile negative controls verifying rejection of false inputs and overclaimed bounds.
"""

import os

os.environ.setdefault("OMP_NUM_THREADS", "4")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "4")

import hashlib
import json
import sys
from math import factorial, isqrt
from pathlib import Path
from typing import Dict, List, Optional, Tuple

import flint
from flint import acb, arb, arb_poly, ctx, fmpz

ctx.prec = 384

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_WITNESS = REPO_ROOT / "data" / "witness.json"
EXPECTED_WITNESS_SHA256 = "626f8e2f8c0ea9f77cf4c735f931b8c3c73e63b9623999a94f06f9ff023b24d7"


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(f"VERIFICATION FAILED: {msg}")


def q(num: int, den: int = 1) -> arb:
    check(den > 0, f"denominator must be positive: {den}")
    return arb(num) / arb(den)


def decisive_max(a: arb, b: arb, label: str = "") -> arb:
    """Return max(a, b) only when Arb certifies strict ordering."""
    if a > b:
        return a
    if b > a:
        return b
    raise ValueError(f"INDETERMINATE MAX ({label}): {a} vs {b}")


def F_fn(x: arb, k: int) -> arb:
    """F(x, k) = log(1 + 1 / (x + x^2 + ... + x^k)) / log(x)."""
    denom = sum(x ** j for j in range(1, k + 1))
    return (arb(1) / denom).log1p() / x.log()


def sieve_primes(limit: int) -> List[int]:
    """Fast sieve returning all primes <= limit."""
    if limit < 2:
        return []
    flags = bytearray([1]) * (limit + 1)
    flags[0] = flags[1] = 0
    for i in range(2, isqrt(limit) + 1):
        if flags[i]:
            flags[i * i : limit + 1 : i] = bytes((limit - i * i) // i + 1)
    return [i for i in range(2, limit + 1) if flags[i]]


def verify_buthe_repaired(enforce_old_1423: bool = False) -> Dict[str, object]:
    """
    Certify the repaired Chebyshev theta bounds on [1, 10^19]:
      - 0.05*sqrt(y) < y - theta(y)    on [1, 10^19]
      - y - theta(y) <= 2.06*sqrt(y)   on [90, 10^19]
      - y - theta(y) <= 1.95*sqrt(y)   on [1427, 10^19]
    Combines exhaustive verification of all 664,579 primes up to 10^7 with Mobius-inversion
    derivation on [10^7, 10^19] from Buthe (2018) Section 6 eq. (6.2) and Table 1 psi bounds.
    """
    B_lo = q(1, 20)       # 0.05
    B_195 = q(195, 100)   # 1.95
    B_206 = q(206, 100)   # 2.06

    check(arb(1) > B_lo, "initial y=1 lower check failed")

    primes = sieve_primes(10**7)
    check(len(primes) == 664579, f"expected 664579 primes <= 10^7, got {len(primes)}")

    th = arb(0)
    max_90_ub = arb(0)
    max_90_val = arb(0)
    max_90_p = 0
    max_1427_ub = arb(0)
    max_1427_val = arb(0)
    max_1427_p = 0
    min_right_lb = arb(10)
    min_right_val = arb(10)
    min_right_p = 0
    cex_1426_9 = None
    lim_1427_minus = None
    pi_1423 = 0

    for idx, p in enumerate(primes, start=1):
        ap = arb(p)
        sp = ap.sqrt()
        ratio_left = (ap - th) / sp

        if p == 1427:
            x_cex = q(14269, 10)
            cex_1426_9 = (x_cex - th) / x_cex.sqrt()
            lim_1427_minus = ratio_left
            if enforce_old_1423:
                check(
                    cex_1426_9 <= B_195,
                    f"Buthe v2 1423 claim fails at x=1426.9: {cex_1426_9.str(12)} > 1.95",
                )
            else:
                check(cex_1426_9 > B_195, "expected x=1426.9 counterexample > 1.95")
                check(lim_1427_minus > B_195, "expected 1427- limit > 1.95")

        if p >= 90:
            check(ratio_left < B_206, f"2.06 upper bound failed at prime {p}-")
            ru = ratio_left.upper()
            if ru > max_90_ub:
                max_90_ub = ru
                max_90_val = ratio_left
                max_90_p = p

        if p > 1427:
            check(ratio_left < B_195, f"1.95 upper bound failed at prime {p}-")
            ru = ratio_left.upper()
            if ru > max_1427_ub:
                max_1427_ub = ru
                max_1427_val = ratio_left
                max_1427_p = p

        th += ap.log()
        if p == 1423:
            pi_1423 = idx
            check(pi_1423 == 224, f"expected pi(1423) == 224, got {pi_1423}")

        ratio_right = (ap - th) / sp
        check(ratio_right > B_lo, f"0.05 lower bound failed at prime {p}")
        rl = ratio_right.lower()
        if rl < min_right_lb:
            min_right_lb = rl
            min_right_val = ratio_right
            min_right_p = p

    end_y = arb(10**7)
    end_ratio = (end_y - th) / end_y.sqrt()
    check(end_ratio > B_lo and end_ratio < B_195, "terminal y=10^7 check failed")
    check(end_ratio.upper() < max_1427_val.lower(), "expected terminal ratio below max on (1427, 10^7]")

    # Mobius partial sums for [10^7, 10^19]:
    #   (a) sum_{k=4}^m mu(k) <= 0 for 4 <= m <= 38
    #   (b) sum_{k=6}^m mu(k) >= 0 for 6 <= m <= 12
    for start, stop, sign in [(4, 39, -1), (6, 13, 1)]:
        acc = 0
        for k in range(start, stop):
            acc += int(fmpz(k).moebius_mu())
            check(acc * sign >= 0, f"Mobius partial sum failed at k={k}")

    y7 = arb(10**7)
    check(q(2, 39) * (y7.log() ** 2) * y7.root(39) < q(82, 100) * y7.root(3), "k>=39 tail bound at 10^7 failed")
    check(arb(2) / y7.log() < q(1, 3) - q(1, 39), "k>=39 tail monotonicity failed")

    # Three overlapping intervals covering [10^7, 10^19]:
    # d=0.81 from Buthe (2018) eq. (6.2); d=0.88, 0.94 from Table 1.
    table_rows = [
        (10**7, 5 * 10**10, q(81, 100)),
        (5 * 10**8, 32 * 10**12, q(88, 100)),
        (32 * 10**12, 10**19, q(94, 100)),
    ]
    prev_hi = 10**7
    large_rows = []
    rs_const = q(103883, 100000)  # Rosser-Schoenfeld (1962) Thm 12: psi(x) < 1.03883*x
    for lo_int, hi_int, d_val in table_rows:
        check(lo_int <= prev_hi and lo_int >= 100**2 and hi_int > lo_int, f"invalid interval [{lo_int}, {hi_int}]")
        y = arb(lo_int)
        err = d_val * (arb(1) + arb(1) / y.root(4))
        lo_mult = arb(1) - err
        hi_mult = arb(1) + err + rs_const * (
            y.root(3) + y.root(5) + arb(2) * y.log() * y.root(13)
        ) / y.sqrt()
        check(arb(1) / y.log() < q(11, 26), f"hi_mult monotonicity failed at {lo_int}")
        check(lo_mult > B_lo, f"lower multiplier <= 0.05 at {lo_int}")
        check(hi_mult < B_195, f"upper multiplier >= 1.95 at {lo_int}")
        large_rows.append((lo_int, hi_int, d_val, lo_mult, hi_mult))
        prev_hi = hi_int
    check(prev_hi == 10**19, "intervals did not reach 10^19")

    return {
        "prime_count": len(primes),
        "pi_1423": pi_1423,
        "cex_1426_9": cex_1426_9,
        "lim_1427_minus": lim_1427_minus,
        "max_90_p": max_90_p,
        "max_90_val": max_90_val,
        "max_1427_p": max_1427_p,
        "max_1427_val": max_1427_val,
        "min_right_p": min_right_p,
        "min_right_val": min_right_val,
        "large_rows": large_rows,
    }


def certify_H_monotone(k: int, t0: arb, u21: arb) -> arb:
    """Certify H_k(u) = sum_{j=k}^{floor(log2 u)} u^{1/j - 1/k} <= H_k(e^21) for all u >= e^21."""
    check(k in (5, 6), f"unexpected k={k}")
    check(arb(2) ** 30 < u21 < arb(2) ** 31, "e^21 must lie in (2^30, 2^31)")

    def H_at(t: arb, top_j: int) -> arb:
        return sum((t * (q(1, j) - q(1, k))).exp() for j in range(k, top_j + 1))

    H_21 = H_at(t0, 30)
    prev = H_21
    for j in range(31, 51):
        cur = H_at(arb(j) * arb(2).log(), j)
        check(cur < prev, f"H_{k} jump monotonicity failed at 2^{j}")
        prev = cur
    j_cut = 38 if k == 5 else 48
    lhs = (arb(1) - arb(2) ** (-q(1, k * (k + 1)))) * (arb(2) ** q(j_cut, k + 1))
    rhs = arb(2) ** q(k - 1, k)
    check(lhs > rhs, f"H_{k} analytic tail failed at j={j_cut}")
    return H_21


def build_layer_poly(m: int, t0: arb, t19: arb, lead: arb, K: arb, C: arb) -> Tuple[object, arb]:
    """
    Generic Lemma 5 polynomial construction for m in {2, 3, 4, 5}.
    Specification (r, l, d):
      m=2: (5, 6, 5), m=3: (3, 4, 5), m=4: (3, 2, 3), m=5: (1, 2, 3).
    """
    spec = {2: (5, 6, 5), 3: (3, 4, 5), 4: (3, 2, 3), 5: (1, 2, 3)}
    r_deg, l_deg, d_deg = spec[m]
    w = arb_poly([0, 1])
    c_m = arb(m).log()
    u = c_m * w
    if m <= 3:
        u = u - c_m * (w ** 2) + (c_m + (c_m ** 2) / 2) * (w ** 3)

    G = arb_poly([])
    FF = arb_poly([])
    slope_ub = arb(0)
    for j in range(max(r_deg, l_deg) + 1):
        a_j = q(1, m) + j
        b_j = q(((-m) ** j) * factorial(j), (m - 1) ** (j + 1)) + (1 if j == 0 else 0)
        if j <= l_deg:
            FF = FF + b_j * (w ** j)
        if j <= r_deg:
            if j == 0 or (j % 2 == 1):
                slope_ub = slope_ub - a_j * b_j / (t0 ** j)
            t_deg = d_deg - j
            check((j % 2 == 0 and t_deg % 2 == 1) or (j % 2 == 1 and t_deg % 2 == 0), "Taylor parity mismatch")
            terms = arb_poly([1])
            for i in range(t_deg, 0, -1):
                terms = arb_poly([1]) - u * terms * ((a_j + i - 1) / i)
            G = G + terms * b_j * (w ** j)

    check(slope_ub < 0, f"Phi_{m}' upper bound >= 0: {slope_ub}")
    diff = G * arb(m).root(m) - FF
    if m == 2:
        diff = diff - (lead - K * w)
    elif m == 3:
        diff = diff - C

    drop = max(4 - m, 0)
    for i in range(drop):
        check(diff[i].contains(0), f"symbolic cancellation check failed for m={m}, i={i}")

    P = arb_poly([diff[i] for i in range(drop, len(diff))])
    for i in range(len(P)):
        check(P[i] > 0 or P[i] < 0, f"unresolved coefficient sign for m={m}, i={i}: {P[i]}")

    if m == 2:
        der = P.derivative()
        dom = arb(0).union(arb(1) / t0)
        check(der(dom) < 0, f"p2'(w) not strictly negative over [0, 1/21]: {der(dom)}")
        return P, slope_ub

    w0 = arb(1) / t0
    lb_val = P[0]
    for i in range(1, len(P)):
        if P[i] < 0:
            lb_val = lb_val + P[i] * (w0 ** i)
        else:
            check(P[i] > 0, f"indeterminate sign at m={m}, i={i}")
    return lb_val, slope_ub


def decay_monotone(t: arb, power: int, rate: arb, label: str = "") -> arb:
    """Compute t^power * exp(-rate * t) while asserting strict decrease (t * rate > power)."""
    check(rate > 0 and t * rate > arb(power), f"decay monotonicity failed ({label}): t={t}, p={power}, r={rate}")
    return (t ** power) * (-rate * t).exp()


def certify_analytic_remainder() -> Dict[str, object]:
    """
    Certify Theorem 1: signed remainder cost Q(t) < 5.431208 < 5.44 on Regime A [21, h]
    and Q(t) < -6.47743273 < 0 on Regime B (h, inf).
    """
    gamma = arb.const_euler()
    pi = arb.pi()
    beta = arb(2) + gamma - (4 * pi).log()
    lead = arb(8).sqrt() - 2
    K = arb(2).sqrt() * (2 + arb(2).log()) - 2
    C = 3 * (arb(3).root(3) - 1) / 2
    s_sch = arb(1) / (8 * pi)

    t0 = arb(21)
    u21 = t0.exp()
    Y = arb(10) ** 19
    h = Y.log()
    u38 = arb(10) ** 38
    t38 = u38.log()

    check(t0 < arb(1400000000).log(), "21 must be < log(1.4e9)")
    check(u21 < arb(1400000000), "e^21 must be < 1.4e9")

    # 1. Threshold lower bounds (Lemma 1): strictly require x_3 > 1427 and x_5 > 90
    eps21 = F_fn(u21, 1)
    x_lbs = {2: arb(50566), 3: arb(1555), 4: arb(265), 5: arb(90)}
    for m, xlb in x_lbs.items():
        check(F_fn(xlb, m) > eps21, f"threshold lower bound failed for m={m}")
    check(x_lbs[3] > arb(1427), "x_3 lower bound must strictly exceed 1427")
    check(x_lbs[5] >= arb(90), "x_5 lower bound must be >= 90")
    check(arb(2) * arb(2).log() * arb(1).exp() > arb(1) + arb(2).log(), "Lemma 1(1) check failed")

    fac = {
        m: arb(1) / ((arb(1) - arb(1) / x_lbs[m]) * (arb(1) - arb(1) / (2 * x_lbs[m] ** m)))
        for m in (2, 3, 4, 5)
    }
    B_lo = q(1, 20)
    B_m = {2: q(195, 100), 3: q(195, 100), 4: q(206, 100), 5: q(206, 100)}

    # 2. Lemma 2 Taylor coefficient check (d = 10^-4)
    d_tay = q(1, 10000)
    tay_coeff = arb(1) / (2 * (1 - d_tay)) + arb(1) / (
        2 * t0 * ((1 - d_tay) ** 2) * (1 - d_tay / (t0 * (1 - d_tay)))
    )
    check(tay_coeff < arb(1), f"Lemma 2 Taylor coefficient >= 1: {tay_coeff}")
    eps_sch_h = s_sch * (h ** 2) / Y.sqrt()
    eps_buthe_21 = B_m[2] / u21.sqrt()
    check(eps_sch_h < eps_buthe_21 and eps_buthe_21 < d_tay, "Lemma 2 |u| < 10^-4 check failed")

    # 3. Lemma 3 domain check (x >= 2, and negative counterexample near x = 1)
    x_bad = q(1000001, 1000000)
    a_bad = q(1001, 1000)
    c_bad = (2 * pi).log() + (arb(1) - a_bad ** (-2)).log() / 2
    J1_bad_ub = c_bad * (arb(1) / (x_bad * x_bad.log()) - arb(1) / (a_bad * a_bad.log())) + (2 * pi).log() / (
        a_bad * a_bad.log()
    )
    check(J1_bad_ub < 0, "expected J1(1.000001) < 0")
    x_dom = arb(2)
    check(-(arb(1) - x_dom ** (-2)).log() / 2 < x_dom ** (-2) and x_dom ** (-2) < (2 * pi).log(), "Lemma 3 x >= 2 failed")

    # 4. Lemma 4: H_5 and H_6 monotonicity + Schoenfeld tail beyond 10^38
    H5_21 = certify_H_monotone(5, t0, u21)
    H6_21 = certify_H_monotone(6, t0, u21)
    check(H5_21 < q(3264, 1000), "H5_21 bound check failed")
    check((arb(1) + q(1, 30)) * arb(31).root(31) < arb(5).root(5), "Lemma 7 (q+1) count factor failed")

    sch38 = (pi ** 2 / 6 - 1) * s_sch * decay_monotone(t38, 3, q(1, 4), "sch38") * (q(4, 3) * t38 + q(28, 9))
    check(sch38 < q(651091, 10**9), f"sch38 exceeded 0.000651091: {sch38}")

    # 5. Lemma 5: Generic polynomial specification and interval derivative verification
    p2_poly, _ = build_layer_poly(2, t0, h, lead, K, C)
    p3_coef, _ = build_layer_poly(3, t0, h, lead, K, C)
    kappa4, _ = build_layer_poly(4, t0, h, lead, K, C)
    kappa5, _ = build_layer_poly(5, t0, h, lead, K, C)

    p2_min_A = p2_poly(arb(1) / t0)
    p2_min_B = p2_poly(arb(1) / h)
    check(p3_coef < 0 and kappa4 > 0 and kappa5 > 0, "Lemma 5 signs failed")

    # 6. Lemma 6: Prime-error integrals (Buthe K_m and Regime B Schoenfeld integral)
    Km = {m: B_m[m] * q(2 * m, 2 * m - 1) * fac[m] * arb(m).root(2 * m) for m in (2, 3, 4, 5)}
    check(Km[2] > kappa4, "K2 must exceed kappa4")

    schI_B = arb(0)
    for m in (2, 3, 4, 5):
        alpha_m = arb(m) - q(1, 2)
        t_sub1_max = m * h + 1
        I0 = (s_sch / alpha_m) * (m * h + 1 + m / alpha_m)
        b_sub1 = I0 * (t_sub1_max ** 3) * (fac[m] * (Y ** m)).sqrt() / (Y ** alpha_m)
        t_sub2_min = m * h - arb(m).log()
        check(t_sub2_min > arb(86), f"t_sub2_min <= 86 for m={m}")
        rate_m = q(m - 1, 2 * m)
        check(t_sub2_min * rate_m > arb(4), f"Schoenfeld subcase 2 monotonicity failed for m={m}")
        b_sub2 = I0 * fac[m] * arb(m).root(2 * m) * h * decay_monotone(t_sub2_min, 2, rate_m, f"schI_sub2_m{m}")
        chosen = decisive_max(b_sub1, b_sub2, f"schI_m{m}")
        schI_B = schI_B + chosen
    check(schI_B < q(523, 10**6), f"Schoenfeld integral B >= 0.000523: {schI_B}")

    # 7. Lemma 7: Auxiliary global bounds
    th_ub_fac = arb(1) + eps_sch_h
    x2_rel_lb = (arb(2) / (fac[2] * (arb(1) + arb(2).log() / t0))).sqrt()
    check(eps_sch_h < B_m[2] / x_lbs[2].sqrt(), "expected Buthe loss > Schoenfeld loss at x2")
    delta_lb = x2_rel_lb * (arb(1) - B_m[2] / x_lbs[2].sqrt())
    delta_ub = th_ub_fac * (
        arb(2).sqrt()
        + arb(3).root(3) * (-t0 / 6).exp()
        + arb(4).root(4) * (-t0 / 4).exp()
        + arb(5).root(5) * (H5_21 * (-3 * t0 / 10).exp() + (2 * t0 / arb(2).log()) * (-t0 / 2).exp())
    )
    check(q(137935, 10**5) < delta_lb and delta_lb < delta_ub and delta_ub < q(147576, 10**5), "Delta enclosure failed")
    L_err_A_exact = decisive_max(B_m[2] - delta_lb, delta_ub - B_lo, "L_err_A")
    L_err_A_cap = q(145, 100)
    check(L_err_A_exact < L_err_A_cap, f"|L - xi|/sqrt(xi) in A >= 1.45: {L_err_A_exact}")

    b2a = B_m[2] * arb(2).root(4) * decay_monotone(t0, 0, q(1, 4), "b2a")
    b2b = s_sch * (h ** 2) * arb(2).root(4) * decay_monotone(2 * h - arb(2).log(), 0, q(1, 4), "b2b")
    check(
        b2b < s_sch * ((2 * h) ** 2) * arb(2).root(4) / Y.sqrt()
        and s_sch * ((2 * h) ** 2) * arb(2).root(4) / Y.sqrt() < b2a,
        "b2b < b2a failed",
    )
    s_xi_aux = decisive_max(B_m[2] / u21, s_sch * (h ** 2) / Y, "s_xi_aux")
    check(schI_B / (h ** 2) < q(1, 1000), "schI_B / h^2 >= 0.001")
    aux_015 = fac[2] * b2a + s_xi_aux + q(1, 1000)
    check(aux_015 < q(15, 1000), f"Lemma 7 0.015 allowance failed: {aux_015}")

    R_sig_ub = (fac[2] * arb(2).sqrt() + aux_015) / (arb(1) - arb(1) / (x_lbs[2] ** 2)) + q(64, 27) * th_ub_fac * arb(2).sqrt()

    aux_001 = sch38 / (t0 ** 2) + (s_sch ** 2) * (h ** 4) / Y.sqrt()
    check(aux_001 < q(1, 100), f"Lemma 7 0.01 allowance failed: {aux_001}")

    logf_ub = beta * (arb(1) + arb(1) / t0 + arb(4) / (t0 ** 2)) + u21.sqrt() * t0 / (2 * (u21 - 1))
    logf_lb_mag = (
        arb(2)
        + beta * (arb(1) + arb(1) / t0 + arb(4) / (t0 ** 2))
        + arb(8) / (t0 ** 2)
        + sum(q(m, m - 1) * (u21 ** (q(1, m) - q(1, 2))) for m in (3, 4, 5))
        + q(6, 5) * H6_21 / u21.root(3)
        + ((2 * pi).log() + B_m[2] ** 2) / u21.sqrt()
        + q(1, 100)
    )
    U_abs_ub = decisive_max(logf_lb_mag, logf_ub + R_sig_ub, "U_abs_ub")
    check(
        R_sig_ub < q(482, 100)
        and logf_ub < q(5, 100)
        and logf_lb_mag < q(22, 10)
        and U_abs_ub < q(482872, 10**5),
        "Lemma 7 U bounds failed",
    )

    # 8. Theorem 1: Regime A [21, h] and Regime B (h, inf)
    check(arb(8) < t0 and arb(16) < h, "power-to-decay monotonicity check failed")

    regimes = {}
    for branch, label, t_eval in [(0, "A", t0), (1, "B", h)]:
        r_eval = (t_eval / 2).exp()
        D_env = s_sch * (t_eval ** 2) if branch else B_m[2]
        L_env = (D_env + delta_ub) if branch else L_err_A_cap

        terms: Dict[str, arb] = {
            "smooth2": -p2_poly(arb(1) / t_eval),
            "smooth3": -p3_coef * decay_monotone(t_eval, 1, q(1, 6), f"{label}_smooth3"),
            "H6": q(6, 5) * H6_21 * decay_monotone(t_eval, 2, q(1, 3), f"{label}_H6"),
            "zero": arb(4) * beta,
            "sch38": sch38,
            "upperE1": (arb(1) + sum(fac[m] / m for m in (2, 3, 4))) * decay_monotone(t_eval, 2, q(1, 2), f"{label}_upperE1"),
            "J1": (2 * pi).log() * decay_monotone(t_eval, 2, q(1, 2), f"{label}_J1"),
            "schI": schI_B if branch else arb(0),
        }

        bnd = D_env * (t_eval ** 2) / (r_eval ** 2)
        for m in (2, 3, 4, 5):
            rate_m = q(m - 1, 2 * m)
            if branch:
                check(t_eval * rate_m > arb(4), f"Regime B boundary t^4 decay failed for m={m}")
            sc = decay_monotone(t_eval, 2, rate_m, f"{label}_I{m}")
            terms[f"I{m}"] = (Km[m] - (kappa4 if m == 2 else arb(0))) * sc
            z_m = (arb(1) / (x_lbs[m] ** 2) + arb(1) / (2 * (r_eval ** 2))) if m < 5 else (fac[5] - arb(1))
            bnd = bnd + z_m * (B_m[m] + (D_env if branch else arb(0))) * arb(m).root(2 * m) * sc
        terms["boundary"] = bnd
        terms["L2"] = (D_env ** 2) * (t_eval ** 2) / r_eval

        es = D_env / r_eval
        el = L_env / r_eval
        m1 = L_env / (2 * (arb(1) - el).sqrt())
        m2 = D_env / ((arb(1) - es) * t_eval)
        u_star = U_abs_ub / (r_eval * t_eval)

        terms["A_loss"] = (
            delta_ub * D_env * (t_eval ** 2) / (2 * r_eval * ((arb(1) - es) ** q(3, 2)))
            if branch
            else arb(0)
        )
        terms["B_loss"] = U_abs_ub * (m1 + m2 + m1 * m2 / r_eval) * (t_eval ** 2) / r_eval
        terms["C_loss"] = (arb(1) + el).sqrt() * (delta_ub ** 2) * (t_eval ** 2) / (2 * r_eval * ((arb(1) - es) ** 2))
        terms["D_loss"] = (
            (arb(1) + el).sqrt()
            * (arb(1) + (es / t_eval if branch else arb(0)))
            * u_star.exp()
            * (U_abs_ub ** 2)
            * t_eval
            / (2 * r_eval)
        )

        total = sum(terms.values(), arb(0))
        regimes[label] = {"terms": terms, "total": total}

    C_rem_A = regimes["A"]["total"]
    C_rem_B = regimes["B"]["total"]
    check(q(543120799, 10**8) < C_rem_A and C_rem_A < q(5431208, 10**6), f"Regime A bound unexpected: {C_rem_A}")
    check(C_rem_A < q(544, 100), "Regime A >= 5.44")
    check(q(-6477433, 10**6) < C_rem_B and C_rem_B < q(-647743273, 10**8), f"Regime B bound unexpected: {C_rem_B}")
    check(C_rem_B < q(-647, 100), "Regime B surplus <= 6.47/t^2")

    C_rem_global = decisive_max(C_rem_A, C_rem_B, "C_rem_global")
    C_rem_cert = q(544, 100)
    check(C_rem_global < C_rem_cert and C_rem_cert < q(618, 100), "global remainder check failed")

    return {
        "beta": beta,
        "lead": lead,
        "K": K,
        "C": C,
        "H5_21": H5_21,
        "H6_21": H6_21,
        "tay_coeff": tay_coeff,
        "J1_bad_ub": J1_bad_ub,
        "sch38": sch38,
        "schI_B": schI_B,
        "aux_015": aux_015,
        "aux_001": aux_001,
        "L_err_A_exact": L_err_A_exact,
        "delta_lb": delta_lb,
        "delta_ub": delta_ub,
        "R_sig_ub": R_sig_ub,
        "logf_ub": logf_ub,
        "logf_lb_mag": logf_lb_mag,
        "U_abs_ub": U_abs_ub,
        "p2_min_A": p2_min_A,
        "p2_min_B": p2_min_B,
        "p3_coef": p3_coef,
        "kappa4": kappa4,
        "kappa5": kappa5,
        "regimes": regimes,
        "C_rem_A": C_rem_A,
        "C_rem_B": C_rem_B,
        "C_rem_cert": C_rem_cert,
    }


def hardy_phase(g: arb) -> arb:
    """Riemann-Siegel theta phase Im log Gamma(1/4 + i*g/2) - (g/2)*log(pi)."""
    return acb(q(1, 4), g / 2).lgamma().imag - g * arb.pi().log() / 2


def crossing_hardy_z(k: int) -> Tuple[arb, arb, arb, arb]:
    """
    Certify a critical-line zeta zero in [k, k+1]*2^{-48} by strict sign change of the
    phase-normalized Hardy Z function Z(g) = exp(i * theta(g)) * zeta(1/2 + i*g).
    """
    ends = []
    for a in (k, k + 1):
        g = q(a, 1 << 48)
        z = acb(q(1, 2), g)
        val = z.zeta() * acb(0, hardy_phase(g)).exp()
        check(val.imag.contains(0), f"Hardy Z reality check failed at k={k}")
        ends.append(val.real)
    check(ends[0] * ends[1] < 0, f"no certified sign change at k={k}")
    g_ball = q(k, 1 << 48).union(q(k + 1, 1 << 48))
    r_g = g_ball * g_ball + q(1, 4)
    weight = arb(2) / r_g
    re_c = arb(1) - arb(1) / (2 * r_g)
    im_c = g_ball / r_g
    return g_ball, weight, re_c, im_c


def verify_backlund_zero_count(heights: List[int]) -> Tuple[arb, int]:
    """
    Verify completeness of the critical-line zero brackets up to T = (heights[-1] + 1) * 2^{-48}
    via both FLINT's zeta_nzeros and the Backlund S-function formula N(T) = 1 + theta(T)/pi + S(T).
    Together with disjoint sign-change brackets this rules out missed or multiple zeros below T.
    """
    T_top = q(heights[-1] + 1, 1 << 48)
    n_backlund = arb(1) + hardy_phase(T_top) / arb.pi() + T_top.backlund_s()
    n_backlund_int = int(n_backlund.unique_fmpz())
    n_flint = T_top.zeta_nzeros()
    check(n_backlund_int == len(heights), f"Backlund zero count mismatch: {n_backlund_int} != {len(heights)}")
    check(n_flint == len(heights), f"zeta_nzeros mismatch: {n_flint} != {len(heights)}")
    return T_top, n_backlund_int


def unpack_witness(doc: dict) -> Tuple[List[int], List[List[int]]]:
    check(type(doc) is dict and set(doc) == {"floor_2pow48", "cover"}, "witness schema mismatch")
    heights = doc["floor_2pow48"]
    check(type(heights) is list and len(heights) == 2048, "expected exactly 2048 zero brackets")
    last = 0
    for a in heights:
        check(type(a) is int and last < a < (8192 << 48), "zero bracket order/disjointness failed")
        last = a + 1
    rows = doc["cover"]
    check(type(rows) is list and len(rows) > 0, "empty cover")
    tick = 21 << 24
    for row in rows:
        check(type(row) is list and len(row) == 3 and all(type(v) is int for v in row), "row schema failed")
        j, p, n = row
        check(5 <= p <= 24 and 1 <= n <= 2048, "row bounds failed")
        check((j << (24 - p)) == tick, "cover gap or overlap detected")
        tick += 1 << (24 - p)
    check(tick == (40 << 24), "cover right endpoint != 40")
    return heights, rows


def certify_global_tail(
    witness_path: Path,
    C_rem: arb,
    target: arb,
    precomputed_zeros: Optional[List[Tuple[arb, arb, arb, arb]]] = None,
) -> Dict[str, object]:
    """
    Certify alpha(N(e^t)) > target for all t >= 21 using the 2,048 disjoint Hardy-Z
    sign-change brackets, Backlund zero count 2,048, 1,262 dyadic cells on [21, 40],
    and monotone tail D(t) >= D(40) on [40, inf).
    """
    raw_bytes = witness_path.read_bytes()
    sha256 = hashlib.sha256(raw_bytes).hexdigest()
    doc = json.loads(raw_bytes.decode("utf-8"))
    heights, rows = unpack_witness(doc)
    check(len(rows) == 1262, f"expected 1262 cover cells, got {len(rows)}")

    beta = arb.const_euler() + 2 - (4 * arb.pi()).log()
    lead = arb(8).sqrt() - 2
    K = arb(2).sqrt() * (2 + arb(2).log()) - 2
    C = 3 * (arb(3).root(3) - 1) / 2

    def D_base(t: arb) -> arb:
        return (lead - beta) - (K + beta) / t + C * (-t / 6).exp() - C_rem / (t ** 2)

    t_init = arb(21)
    check(t_init > arb(12) and t_init < arb(1400000000).log(), "left endpoint sanity failed")
    check(C_rem > 0, "C_rem must be positive for monotonicity drop")
    check((C / 6) * (t_init ** 2) * (-t_init / 6).exp() < (K + beta), "D_base monotonicity failed")

    tail_40 = D_base(arb(40))
    check(tail_40 > target, f"tail D(40) = {tail_40.str(15)} <= target {target.str(10)}")

    T_top, backlund_count = verify_backlund_zero_count(heights)
    zeros = precomputed_zeros if precomputed_zeros is not None else [crossing_hardy_z(k) for k in heights]
    rem_mass = beta - sum(z[1] for z in zeros)
    check(rem_mass > 0 and rem_mass < q(1, 1000), f"remaining RH mass unexpected: {rem_mass}")

    min_lb_point = arb(10)
    min_cell_left = arb(0)
    total_pairs = 0
    for j, p, n in rows:
        left = q(j, 1 << p)
        radius = q(1, 2 << p)
        center = left + radius
        right = left + 2 * radius
        d1_sum = arb(0)
        d2_sum = arb(0)
        for g, weight, re_c, im_c in zeros[:n]:
            sn, cs = (g * center).sin_cos()
            v1 = (weight * (arb(1) - cs - g * radius)).lower()
            v2 = (weight * (arb(1) - re_c * cs - im_c * sn - g * radius)).lower()
            if v1 > 0:
                d1_sum = d1_sum + v1
            if v2 > 0:
                d2_sum = d2_sum + v2
        cell_lb = (D_base(left) + d1_sum + d2_sum / right).lower()
        check(cell_lb > target, f"cell [{j}, {p}, {n}] failed: {cell_lb.str(15)} <= {target.str(10)}")
        if cell_lb < min_lb_point:
            min_lb_point = cell_lb
            min_cell_left = left
        total_pairs += n

    check(total_pairs == 205288, f"expected 205288 pair evaluations, got {total_pairs}")
    return {
        "sha256": sha256,
        "doc": doc,
        "heights": heights,
        "rows": rows,
        "zeros": zeros,
        "T_top": T_top,
        "backlund_count": backlund_count,
        "rem_mass": rem_mass,
        "tail_40": tail_40,
        "min_lb": min_lb_point,
        "min_cell_left": min_cell_left,
        "num_zeros": len(zeros),
        "num_cells": len(rows),
        "total_pairs": total_pairs,
    }


def expect_reject(label: str, fn) -> None:
    try:
        fn()
    except ValueError as exc:
        print(f"  [NEG CTRL PASS] {label}: rejected ({exc})", flush=True)
    else:
        raise RuntimeError(f"NEGATIVE CONTROL FAILED: {label} was NOT rejected!")


def main() -> None:
    witness_path = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT_WITNESS
    print(f"=== CRIM-FREE SCALED ROBIN 384-BIT ARB VERIFIER (flint {flint.__version__}, prec={ctx.prec} bits) ===", flush=True)

    raw_sha = hashlib.sha256(witness_path.read_bytes()).hexdigest()
    print(f"Witness file   : {witness_path}", flush=True)
    print(f"Witness SHA256 : {raw_sha}", flush=True)
    if witness_path.resolve() == DEFAULT_WITNESS.resolve():
        check(raw_sha == EXPECTED_WITNESS_SHA256, "bundled witness.json SHA-256 mismatch!")

    print("\n[PART 0] Exhaustive Buthe Domain Repair ([1, 10^7] 664,579 primes + [10^7, 10^19] eq. (6.2) & Table 1):", flush=True)
    bu = verify_buthe_repaired(enforce_old_1423=False)
    print(f"  Primes verified <= 10^7             : {bu['prime_count']} (pi(1423) = {bu['pi_1423']})", flush=True)
    print(f"  Counterexample x=1426.9 (> 1.95)    : {bu['cex_1426_9'].str(18)} (prior disclosure: teorth/IEANTN #283)", flush=True)
    print(f"  Left limit at 1427- (> 1.95)        : {bu['lim_1427_minus'].str(18)}", flush=True)
    print(f"  Max on [90, 10^7] (< 2.06)          : {bu['max_90_val'].str(18)} at p={bu['max_90_p']}-", flush=True)
    print(f"  Max on [1427, 10^7] (< 1.95)        : {bu['max_1427_val'].str(18)} at p={bu['max_1427_p']}-", flush=True)
    print(f"  Min right limit on [1, 10^7] (>0.05): {bu['min_right_val'].str(18)} at p={bu['min_right_p']}", flush=True)
    for lo_int, hi_int, d_val, lo_m, hi_m in bu["large_rows"]:
        print(
            f"  Buthe [{lo_int:.2e}, {hi_int:.2e}] d={d_val.str(4)}: "
            f"lo > {lo_m.str(10)} (>0.05), hi < {hi_m.str(10)} (<1.95)",
            flush=True,
        )

    print("\n[PART 1] Independent Analytic Remainder Bound (ALL t = log(xi) >= 21, Crim-Free):", flush=True)
    an = certify_analytic_remainder()
    print(f"  Lemma 2 Taylor coeff (d=10^-4)      : {an['tay_coeff'].str(12)} < 1", flush=True)
    print(f"  Lemma 3 J1(1.000001) UB (< 0)       : {an['J1_bad_ub'].str(12)} (confirms x >= 2 domain)", flush=True)
    print(f"  Lemma 4 H5(e^21), H6(e^21)          : {an['H5_21'].str(12)}, {an['H6_21'].str(12)}", flush=True)
    print(f"  Lemma 4 sch38 tail                  : {an['sch38'].str(12)} < 0.000651091", flush=True)
    print(f"  Lemma 5 p2_min (A, B)               : {an['p2_min_A'].str(14)}, {an['p2_min_B'].str(14)}", flush=True)
    print(f"  Lemma 5 p3_coef, kappa4, kappa5     : {an['p3_coef'].str(10)}, {an['kappa4'].str(10)}, {an['kappa5'].str(10)}", flush=True)
    print(f"  Lemma 6 schI_B                      : {an['schI_B'].str(12)} < 0.000523", flush=True)
    print(f"  Lemma 7 Delta/sqrt(xi)              : [{an['delta_lb'].str(10)}, {an['delta_ub'].str(10)}]", flush=True)
    print(f"  Lemma 7 |L-xi|/sqrt(xi) in A        : {an['L_err_A_exact'].str(10)} < 1.45", flush=True)
    print(f"  Lemma 7 aux allowances              : {an['aux_015'].str(10)} < 0.015, {an['aux_001'].str(10)} < 0.01", flush=True)
    print(f"  Lemma 7 |U|*sqrt(xi)*t UB           : {an['U_abs_ub'].str(12)} < 4.82872", flush=True)
    print(f"  Regime A Q(t) UB [21, h]            : {an['C_rem_A'].str(16)} < 5.431208 < 5.44", flush=True)
    print(f"  Regime B Q(t) UB (h, inf)           : {an['C_rem_B'].str(16)} < -6.47743273 < 0 (surplus > 6.47/t^2)", flush=True)
    print(f"  CERTIFIED GLOBAL C_rem (ALL t >= 21): <= {an['C_rem_cert'].str(6)} (vs Crim 6.18)", flush=True)

    print("\n[PART 2] Global Extension Certification (2,048 Hardy-Z + Backlund, 1,262 dyadic cells, tail D(40)):", flush=True)
    target_7301 = q(7301, 10000)
    res_544 = certify_global_tail(witness_path, an["C_rem_cert"], target_7301)
    check(res_544["tail_40"] > q(733308, 10**6), "tail D(40) <= 0.733308")
    check(res_544["min_lb"] > q(73090767, 10**8), "min_lb <= 0.73090767")

    res_618 = certify_global_tail(witness_path, q(618, 100), target_7301, precomputed_zeros=res_544["zeros"])
    margin_544 = res_544["min_lb"] - target_7301
    margin_618 = res_618["min_lb"] - target_7301
    margin_ratio = margin_544 / margin_618
    check(margin_ratio > arb(790), f"expected margin ratio ~798x, got {margin_ratio}")

    print(f"  Certified disjoint Hardy-Z brackets : {res_544['num_zeros']} (remaining RH mass = {res_544['rem_mass'].str(10)})", flush=True)
    print(f"  Backlund zero count N(T) at T_top   : {res_544['backlund_count']} at T = {res_544['T_top'].str(18)}", flush=True)
    print(f"  Certified dyadic cover [21, 40]     : {res_544['num_cells']} cells, {res_544['total_pairs']} pair evaluations", flush=True)
    print(f"  Tail D(40) (monotone on [40, inf))  : {res_544['tail_40'].str(18)} > 0.733308 > 0.7301", flush=True)
    print(f"  Min alpha on [21, 40] (C_rem=5.44)  : {res_544['min_lb'].str(18)} at t={res_544['min_cell_left'].str(10)}", flush=True)
    print(f"  Min alpha on [21, 40] (C_rem=6.18)  : {res_618['min_lb'].str(18)} at t={res_618['min_cell_left'].str(10)}", flush=True)
    print(f"  Margin above 0.7301 (5.44 vs 6.18)  : {margin_544.str(10)} vs {margin_618.str(10)} (ratio = {margin_ratio.str(8)}x)", flush=True)

    print("\n[PART 3] 5 Mandatory Hostile Negative Controls:", flush=True)
    expect_reject(
        "1. Buthe v2 1423 endpoint rejected at x=1426.9 under 1.95",
        lambda: verify_buthe_repaired(enforce_old_1423=True),
    )
    expect_reject(
        "2. corrupted zero bracket (k + 1) rejected by Hardy-Z sign test",
        lambda: crossing_hardy_z(res_544["heights"][0] + 1),
    )
    expect_reject(
        "   (2b) omitted interior zero rejected by Backlund zero count",
        lambda: verify_backlund_zero_count(res_544["heights"][:303] + res_544["heights"][304:]),
    )
    expect_reject(
        "3. missing cover cell rejected by exact tick continuity",
        lambda: unpack_witness(dict(res_544["doc"], cover=res_544["rows"][1:])),
    )
    expect_reject(
        "4. overclaimed target 0.7310 rejected by 5.44 certificate",
        lambda: certify_global_tail(witness_path, an["C_rem_cert"], q(7310, 10000), precomputed_zeros=res_544["zeros"]),
    )
    expect_reject(
        "5. weakened Crim 6.18 fails target 0.7305 (whereas 5.44 certifies > 0.73090767)",
        lambda: certify_global_tail(witness_path, q(618, 100), q(7305, 10000), precomputed_zeros=res_544["zeros"]),
    )

    print("\n=== ALL ANALYTIC 384-BIT ARB CHECKS AND 5/5 NEGATIVE CONTROLS PASSED ===", flush=True)


if __name__ == "__main__":
    main()
