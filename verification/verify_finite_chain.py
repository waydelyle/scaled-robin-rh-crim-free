#!/usr/bin/env python3
"""
Standalone 384-bit Arb Verifier for the Finite Colossally Abundant Chain and Support Bridge.

Certifies unconditionally on M < n <= N_cut = N(1.4 * 10^9) that alpha(n) >= A with unique
equality at B = A004490(46):
  - M = 35468006523084668025340848000 = 2^6 * 3^3 * 5^2 * 7 * (61#)  [OEIS A004490(30)]
  - B = 8201519488959040182625924708238885435575055666675808000
      = 2^7 * 3^4 * 5^2 * 7 * 11 * 13 * (113#)                       [OEIS A004490(46)]
  - A = alpha(B) = 0.72994857482885249348093805586497993073636905010036...

Verifies:
  1. Exact SHA-256 digest of data/finite_chain/chain.json
     (cb16b03047092a6ee9d3d11f318f3b919637dbf953d2ed608edd64bdf7b51872).
  2. Complete first-gap proof on M < n < 67M:
     - Missing-factor penalty >= 0.00076009274841568... beats |H_A(L_M) - S_M| = 0.00055510236639830...,
       covering all non-multiples of M.
     - Direct exact verification of 2M, 3M, 4M, 5M, 6M.
     - Supporting-line verification on [7M, 67M] (slack 1.75832227e-6 at 7M, 3.14794701e-4 at 67M).
  3. All 5,738 higher-power transitions (p < 60,000, 2 <= k < 40), strictly ordered and strictly
     interleaved between consecutive integer first-power slopes (no ties).
  4. All 45,243 sampled CA nodes (45,242 consecutive gaps):
     - 45,238 left supports, 2 right supports (74 -> 79 and 83 -> 89),
       2 equality-adjacent edges (109 -> 113 and 113 -> 127),
       minimum ordinary slack > 3.947100328845943e-8.
  5. Exact analytic handoff overlap past xi = e^21 (log N overlap 81,192,589.7553915574...,
     66,124,777 first copies and 5,590 higher copies at e^21 vs 69,985,473 and 5,738 at 1.4e9).
  6. Hostile mutation controls (corrupted prime count and mutated alpha digits rejected).

Usage:
  python3 verification/verify_finite_chain.py /path/to/compiled_sieve_products [path/to/chain.json]
"""

import hashlib
import json
import subprocess
import sys
from math import isqrt, prod
from pathlib import Path

from flint import arb, ctx

ctx.prec = 384

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_CHAIN = REPO_ROOT / "data" / "finite_chain" / "chain.json"
EXPECTED_CHAIN_SHA256 = "cb16b03047092a6ee9d3d11f318f3b919637dbf953d2ed608edd64bdf7b51872"


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(f"FINITE CHAIN VERIFICATION FAILED: {msg}")


def sieve(limit: int):
    flags = bytearray([1]) * (limit + 1)
    flags[0] = flags[1] = 0
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p * p : limit + 1 : p] = bytes((limit - p * p) // p + 1)
    return [i for i in range(2, limit + 1) if flags[i]]


P = sieve(60000)
GAMMA = arb.const_euler()


def local_gain(p: int, k: int) -> arb:
    """Gain in S = log(sigma(n)/n) from adding the k-th copy of prime p."""
    return (arb(p - 1) / arb(p ** (k + 1) - p)).log1p()


def first_slope(x) -> arb:
    """F(x, 1) = log(1 + 1/x) / log(x)."""
    ax = x if isinstance(x, arb) else arb(x)
    return (arb(1) / ax).log1p() / ax.log()


def exact_point(n: int):
    """Exact 384-bit Arb (L, S, last_exponents) for a smooth integer n."""
    L = arb(n).log()
    S = arb(0)
    last = []
    rem = n
    for p in P:
        k = 0
        while rem % p == 0:
            rem //= p
            k += 1
            S += local_gain(p, k)
        if k:
            last.append((p, k))
        if rem == 1:
            break
    check(rem == 1, f"unfactored remainder {rem} for n={n}")
    return L, S, last


def alpha_fn(L: arb, S: arb) -> arb:
    return L.sqrt() * (L.log() - (S - GAMMA).exp())


def restore_gmp(z: int, exp2: int) -> arb:
    """
    Outward 384-bit Arb enclosure for GMP downward-truncated product z * 2^exp2.
    Each truncation keeps >= 384 bits (relative loss < 2^-383 per shift); across <= 1.4e9
    multiplications the cumulative relative loss is strictly below 2^-350.
    """
    a = arb(z) * (arb(2) ** exp2)
    return a.union(a * (arb(1) + arb(2) ** -350))


def verify_row_match(row, pcount: int, extra: int, score: arb) -> None:
    check(row[1] == pcount and row[2] == extra, f"count mismatch at xi={row[0]}: {row[1:3]} vs {[pcount, extra]}")
    check(row[3] <= score * (10**8) < row[3] + 1, f"alpha digit mismatch at xi={row[0]}")


def run(chain_path: Path, sieve_exe: str) -> None:
    raw = chain_path.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    print(f"=== FINITE CA CHAIN & SUPPORT BRIDGE VERIFIER (384-bit Arb) ===", flush=True)
    print(f"Chain file   : {chain_path}", flush=True)
    print(f"Chain SHA256 : {digest}", flush=True)
    check(digest == EXPECTED_CHAIN_SHA256, f"chain.json SHA-256 mismatch: {digest}")

    doc = json.loads(raw.decode("utf-8"))
    check(set(doc) == {"last_failure", "attainer", "nodes"}, "unexpected chain.json keys")

    M = prod(p for p in P if p <= 61) * 64 * 27 * 25 * 7
    B = prod(p for p in P if p <= 113) * 128 * 81 * 25 * 7 * 11 * 13
    check(M == 35468006523084668025340848000, "M value mismatch")
    check(B == 8201519488959040182625924708238885435575055666675808000, "B value mismatch")
    check(doc["last_failure"] == M and doc["attainer"] == B, "JSON landmarks mismatch")

    LB, SB, _ = exact_point(B)
    A = alpha_fn(LB, SB)
    check(
        arb("0.72994857482885249348093805586497") < A < arb("0.72994857482885249348093805586498"),
        f"A enclosure unexpected: {A.str(40)}",
    )
    print(f"Attainer B   : A004490(46) = {B}", flush=True)
    print(f"Constant A   : {A.str(52)}", flush=True)

    def H_A(L: arb) -> arb:
        c = L.log() - A / L.sqrt()
        check(c > 0, f"H_A domain check failed at L={L}")
        return GAMMA + c.log()

    # 1. Complete First-Gap Proof (M < n < 67M)
    print("\n[STEP 1] First-Gap Support Proof (M < n < 67M):", flush=True)
    LM, SM, last_M = exact_point(M)
    alpha_M = alpha_fn(LM, SM)
    ep67 = first_slope(67)
    missing_loss = min(local_gain(p, k) - ep67 * arb(p).log() for p, k in last_M)
    slack_M = H_A(LM) - SM
    check(alpha_M < A and slack_M < 0, "expected M to fail target A")
    check(slack_M + missing_loss > 0, "missing-factor penalty did not overcome M deficit")
    print(f"  M = A004490(30)         : {M}", flush=True)
    print(f"  alpha(M)                : {alpha_M.str(22)} (< A)", flush=True)
    print(f"  H_A(L_M) - S_M          : {slack_M.str(18)}", flush=True)
    print(f"  Min missing-factor loss : {missing_loss.str(18)} (sum > 0, closes all non-multiples of M)", flush=True)

    for mult in range(2, 7):
        Lk, Sk, _ = exact_point(mult * M)
        check(Sk < H_A(Lk) and alpha_fn(Lk, Sk) > A, f"multiple {mult}*M failed")
    print(f"  Direct multiples 2M..6M : all 5 strictly satisfy S(kM) < H_A(log(kM))", flush=True)

    for mult in (7, 67):
        Lk = arb(mult * M).log()
        sup_slack = H_A(Lk) - (SM + ep67 * (Lk - LM))
        check(sup_slack > 0, f"supporting line failed at {mult}*M")
        print(f"  Supporting slack at {mult:2d}M : {sup_slack.str(14)} > 0", flush=True)

    # 2. Higher-power transitions up to xi = 1,400,000,000
    print("\n[STEP 2] Higher-Power Transitions & Strict Interleaving:", flush=True)
    rows = doc["nodes"]
    check(len(rows) == 45243, f"expected 45243 rows, got {len(rows)}")
    check(all(len(r) == 4 and all(type(v) is int for v in r) for r in rows), "row schema error")
    xs = [r[0] for r in rows]
    check(xs[0] == 67 and xs[-1] == 1400000000 and all(a < b for a, b in zip(xs, xs[1:])), "node ordering error")
    end_xi = 1400000000
    cut = first_slope(end_xi)
    check(local_gain(60000, 2) / arb(60000).log() < cut, "prime cutoff p=60000 failed")
    check(local_gain(2, 40) / arb(2).log() < cut, "exponent cutoff k=40 failed")

    events = []
    for k in range(2, 40):
        for p in P:
            u = local_gain(p, k)
            v = arb(p).log()
            if u / v < cut:
                break
            check(u / v > cut, f"ambiguous higher-power cutoff at ({p}, {k})")
            events.append((u / v, p, k, u, v))
    events.sort(key=lambda t: t[0].mid(), reverse=True)
    check(len(events) == 5738, f"expected 5738 higher-power events, got {len(events)}")
    for e1, e2 in zip(events, events[1:]):
        check(e1[0] > e2[0], "higher-power slopes not strictly ordered")

    # Certify strict interleaving with all integer first-power slopes (rules out any tie with a prime)
    prev_floor = 1
    for f, _, _, _, _ in events:
        lo, hi = 2, end_xi
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if first_slope(mid) > f:
                lo = mid
            else:
                hi = mid
        check(first_slope(lo) > f > first_slope(hi) and prev_floor <= lo, "interleaving check failed")
        prev_floor = lo
    print(f"  Higher-power transitions: {len(events)} (strictly ordered and interleaved; last floor = {prev_floor})", flush=True)

    # 3. Replay all 45,243 sampled CA nodes + xi = 61 + xi = floor(e^21) via compiled C++/GMP sieve
    print("\n[STEP 3] Full Replay of 45,243 Sampled CA Nodes + Support Inequalities:", flush=True)
    X_e21 = arb(21).exp()
    X_e21_floor = int(X_e21.floor().unique_fmpz())
    check(X_e21_floor == 1318815734 and X_e21_floor < X_e21 < X_e21_floor + 1, "e^21 floor check failed")
    items = {r[0]: r for r in rows}
    check(X_e21_floor not in items, "unexpected collision with floor(e^21)")

    query_xs = sorted(set(xs) | {61, X_e21_floor})
    proc = subprocess.run(
        [sieve_exe],
        input=" ".join(map(str, query_xs)),
        text=True,
        capture_output=True,
        check=True,
    )
    out_lines = proc.stdout.splitlines()
    check(len(out_lines) == len(query_xs), f"sieve line count mismatch: {len(out_lines)} vs {len(query_xs)}")

    ev_idx = 0
    addL = arb(0)
    addS = arb(0)
    early_exp = {}
    prev = None
    left_cnt = 0
    right_cnt = 0
    special_cnt = 0
    right_edges = []
    min_slack = arb(1)
    logN_e21 = None
    logN_end = None
    alpha_e21 = None
    alpha_end = None

    for line in out_lines:
        xx, pcount, z_str, h_str, y_str, g_str = line.split()
        x = int(xx)
        pcount = int(pcount)
        prim = restore_gmp(int(z_str), int(h_str))
        sig_num = restore_gmp(int(y_str), int(g_str))

        slope = first_slope(X_e21 if x == X_e21_floor else x)
        while ev_idx < len(events) and events[ev_idx][0] > slope:
            _, q_p, _, u_gain, v_log = events[ev_idx]
            ev_idx += 1
            addL += v_log
            addS += u_gain
            if x <= 127:
                early_exp[q_p] = early_exp.get(q_p, 1) + 1
        check(ev_idx == len(events) or events[ev_idx][0] < slope, f"tie with higher-power slope at x={x}")

        L_val = prim.log() + addL
        S_val = (sig_num / prim).log() + addS
        score = alpha_fn(L_val, S_val)

        if x == 61:
            check(L_val.overlaps(LM) and S_val.overlaps(SM) and events[ev_idx][0] < ep67, "xi=61 check failed")
            continue

        if x == X_e21_floor:
            logN_e21 = L_val
            alpha_e21 = score
            check(pcount == 66124777 and ev_idx == 5590, f"e^21 counts mismatch: {pcount}, {ev_idx}")
            check(score > arb("0.73090767"), "e^21 alpha check failed")
            continue

        row = items[x]
        verify_row_match(row, pcount, ev_idx, score)

        # Hostile mutation control checks at xi = 67 (prime count) and xi = 113 (digit)
        if x == 67:
            try:
                verify_row_match([67, pcount + 1, ev_idx, row[3]], pcount, ev_idx, score)
            except ValueError:
                print("  [HOSTILE CTRL PASS] Corrupted prime count at xi=67 rejected", flush=True)
            else:
                raise RuntimeError("Corrupted prime count was not rejected!")

        if x == 113:
            try:
                verify_row_match([113, pcount, ev_idx, row[3] + 1], pcount, ev_idx, score)
            except ValueError:
                print("  [HOSTILE CTRL PASS] Corrupted alpha digit at xi=113 rejected", flush=True)
            else:
                raise RuntimeError("Corrupted alpha digit was not rejected!")

        if x in (67, 109, 113, 127):
            exact_n = prod(p ** early_exp.get(p, 1) for p in P if p <= x)
            expected_n = {67: 67 * M, 109: B // 113, 113: B, 127: 127 * B}[x]
            check(exact_n == expected_n, f"special landmark mismatch at x={x}")

        if x == 113:
            check(score.overlaps(A), "attainer B alpha does not overlap A")
        else:
            check(score > A and H_A(L_val) > S_val, f"node inequality failed at x={x}")

        if prev is not None:
            xp, Lp, Sp, ep, prev_pcount, prev_ev = prev
            check(L_val > Lp and slope < ep and pcount >= prev_pcount and ev_idx >= prev_ev, f"monotonicity failed at {xp}->{x}")
            if 113 in (xp, x):
                check((xp, x) in ((109, 113), (113, 127)), f"unexpected neighbor of 113: ({xp}, {x})")
                check(pcount == prev_pcount + 1 and ev_idx == prev_ev, f"special edge not a single prime jump: ({xp}, {x})")
                check((S_val - Sp).overlaps(slope * (L_val - Lp)), f"special edge slope identity failed: ({xp}, {x})")
                special_cnt += 1
            else:
                if H_A(L_val) > Sp + ep * (L_val - Lp):
                    left_cnt += 1
                    sl_a = (H_A(L_val) - Sp - ep * (L_val - Lp)).lower()
                    sl_b = (H_A(Lp) - Sp).lower()
                else:
                    check(H_A(Lp) > S_val - slope * (L_val - Lp), f"support failure on ({xp}, {x})")
                    right_cnt += 1
                    right_edges.append((xp, x))
                    sl_a = (H_A(Lp) - S_val + slope * (L_val - Lp)).lower()
                    sl_b = (H_A(L_val) - S_val).lower()
                if sl_a < min_slack:
                    min_slack = sl_a
                if sl_b < min_slack:
                    min_slack = sl_b

        prev = (x, L_val, S_val, slope, pcount, ev_idx)
        if x == end_xi:
            logN_end = L_val
            alpha_end = score
            check(pcount == 69985473 and ev_idx == 5738, f"end counts mismatch: {pcount}, {ev_idx}")

    check(left_cnt == 45238 and right_cnt == 2 and special_cnt == 2, f"support tally mismatch: {left_cnt}, {right_cnt}, {special_cnt}")
    check(right_edges == [(74, 79), (83, 89)], f"unexpected right edges: {right_edges}")
    check(min_slack > arb("3.9471e-8"), f"min slack <= 3.9471e-8: {min_slack}")

    overlap = logN_end - logN_e21
    log_param_end = arb(end_xi).log()
    check(overlap > arb("81192589.75") and log_param_end > arb(21), "analytic overlap check failed")

    print(f"  Verified CA nodes       : {len(rows)} ({left_cnt} left supports, {right_cnt} right supports {right_edges}, {special_cnt} equality-adjacent edges)", flush=True)
    print(f"  Min ordinary slack      : {min_slack.str(18)} (> 3.9471e-8)", flush=True)
    print(f"  At xi = e^21            : 66,124,777 first + 5,590 higher, log N = {logN_e21.str(22)}, alpha = {alpha_e21.str(14)}", flush=True)
    print(f"  At xi = 1,400,000,000   : 69,985,473 first + 5,738 higher, log N = {logN_end.str(22)}, alpha = {alpha_end.str(14)}", flush=True)
    print(f"  Analytic log N overlap  : {overlap.str(18)} (log(1.4e9) = {log_param_end.str(18)} > 21)", flush=True)
    print("\n=== FULL FINITE CA CHAIN & SUPPORT BRIDGE VERIFICATION PASSED ===", flush=True)


if __name__ == "__main__":
    if len(sys.argv) < 2:
        print("Usage: verify_finite_chain.py <path-to-sieve_products> [path-to-chain.json]", file=sys.stderr)
        sys.exit(2)
    sieve_bin = sys.argv[1]
    c_path = Path(sys.argv[2]) if len(sys.argv) > 2 else DEFAULT_CHAIN
    run(c_path, sieve_bin)
