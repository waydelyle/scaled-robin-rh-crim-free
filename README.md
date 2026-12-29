# Crim-Free Global Sharp Scaled Robin Theorem under the Riemann Hypothesis

Self-contained mathematical proof, Lean 4.36.0 algebraic core, and 384-bit `python-flint` Arb verification certificates establishing the sharp scaled Robin inequality under the Riemann Hypothesis (RH) for **every integer `n > M`**, using published classical results and bundled finite computations with zero dependence on unrefereed preprints.

**Companion repository (unconditional Robin/Lagarias results):** [waydelyle/robin-unconditional-53free-lean4](https://github.com/waydelyle/robin-unconditional-53free-lean4)

---

## Main Theorem (Exact Domain and Unique Equality)

For every integer `n >= 3`, write `L = log n`, `S = log(sigma(n) / n)`, and
```text
alpha(n) = sqrt(L) * (log L - exp(S - gamma))
```
where `gamma` is Euler's constant. Let `p#` denote the primorial (product of all primes `<= p`), and define the colossally abundant (CA) landmarks:

- **`M = A004490(30) = 2^6 * 3^3 * 5^2 * 7 * (61#) = 35468006523084668025340848000`**
- **`B = A004490(46) = 2^7 * 3^4 * 5^2 * 7 * 11 * 13 * (113#) = 8201519488959040182625924708238885435575055666675808000`**
- **`A = alpha(B) = 0.72994857482885249348093805586497993073636905010036...`** (strictly enclosed in `(0.72994857482885249348093805586497, 0.72994857482885249348093805586498)`)

**Theorem (Sharp Scaled Robin Inequality under RH for `n > M`).**
Assume the Riemann Hypothesis. Then for **every integer `n > M = 35468006523084668025340848000`**:
```text
sigma(n) / n <= exp(gamma) * (log(log n) - A / sqrt(log n))   (equivalently alpha(n) >= A),
```
with **unique equality at `n = B = A004490(46)`**. At the predecessor `M` itself, `alpha(M) = 0.71151003145002068155... < A`, so `n > M` is the exact threshold domain.

![Crim-Free Global Sharp Scaled Robin Diagnostic](figures/scaled_robin_rh_diagnostic.png)

---

## Key Components and Verification Receipts

### 1. Crim-Free Analytic Lower Bound (`t = log xi >= 21`, 384-Bit Arb)

Previous conditional extensions of the scaled Robin inequality for large CA numbers relied on Theorem 2 of Jacob Crim's preprint ([https://hexagonmath.org/2611.00182v1](https://hexagonmath.org/2611.00182v1), PDF dated 11 November 2026), which shares the oscillatory terms `W(t)` and `W_2(t)` and gives a two-sided remainder coefficient `6.18` for `xi >= 10^9`. Here we independently prove the required one-sided lower bound on `t = log xi >= 21` from published classical results alone (Ingham 1932 Theorem 28, Rosser-Schoenfeld 1962, Schoenfeld 1976, and Buthe 2018):

| Analytic Certificate (`verification/verify_analytic_rh.py`) | Certified 384-Bit Arb Value | Bound / Margin |
| :--- | :--- | :--- |
| Regime A signed remainder cost `Q(t)` (`21 <= t <= 19 log 10`) | `5.431207993484430...` | `< 5.431208 < 5.44` (vs Crim `6.18`) |
| Regime B signed remainder cost `Q(t)` (`t > 19 log 10`) | `-6.477432736064775...` | `< -6.47743273 < 0` (surplus `> 6.47 / t^2`) |
| Disjoint Hardy-Z zero sign-change brackets (`data/witness.json`) | `2,048` brackets (`2^-48` width) | Remaining RH mass `0.000869807...` |
| Backlund zero completeness check `N(T)` at `T = 2565.975270...` | `2,048` (`zeta_nzeros` + `backlund_s`) | Excludes missed or multiple zeros below `T` |
| Dyadic cover of `[21, 40]` (`1,262` cells, `205,288` pairs) | Weakest cell `0.73090767...` (`t = 31.59375`) | `> 0.7301` (`798.25x` margin vs `6.18`'s `0.73010101`) |
| Monotone infinite tail `D(t)` for `t >= 40` | `D(40) = 0.733308022287975367...` | `> 0.733308 > 0.7301` |
| Hostile negative controls | `5 / 5` rejected | Old `1423` endpoint, bad zero, gap, `0.7310`, `6.18 @ 0.7305` |

### 2. Unconditional Finite CA Chain & Complete Support-Inequality Bridge (`M < n <= N(1.4e9)`)

Because `data/finite_chain/chain.json` (`45,243` sampled CA records, exact SHA-256 `cb16b03047092a6ee9d3d11f318f3b919637dbf953d2ed608edd64bdf7b51872`) contains sampled CA products spanning `69,985,473` first-power prime increments and `5,738` higher-power increments through `xi = 1,400,000,000`, consecutive-CA chord interpolation alone does not cover sampled products. The proof in [paper/PROOF_SCALED_ROBIN_RH.md](paper/PROOF_SCALED_ROBIN_RH.md) (Section 8) and verifier [verification/verify_finite_chain.py](verification/verify_finite_chain.py) close the bridge via single-node supporting-line inequalities and concavity of `H_A`:

- **First gap (`M < n < 67M`):** `M` fails (`alpha(M) = 0.71151003... < A`, `H_A(L_M) - S_M = -0.0005551023...`). At slope `eps = F(67, 1)`, every non-multiple of `M` loses at least `0.0007600927...`, yielding strict positive slack at both `M` and `67M`. Multiples `2M..6M` are verified directly, and on `[7M, 67M]` the unmodified supporting line lies strictly below `H_A` (slack `1.75832227e-6` at `7M` and `3.14794701e-4` at `67M`).
- **Sampled support tally (`45,242` consecutive gaps):**
  - `45,238` left supports
  - `2` right supports (`xi = 74 -> 79` and `xi = 83 -> 89`)
  - `2` equality-adjacent edges (`xi = 109 -> 113` and `xi = 113 -> 127`, single-prime jumps with zero higher copies; strict concavity yields strict interior inequality, leaving `B` as unique equality)
  - `5,738` higher-power transitions (`p < 60,000`, `2 <= k < 40`), strictly ordered and strictly interleaved between consecutive integer first-power slopes (no ties)
  - Minimum certified ordinary slack: `3.947100328845943e-8 > 3.9471e-8`
- **Analytic handoff overlap beyond `e^21`:** `log N(1.4e9) - log N(e^21) = 81,192,589.7553915574...` (`log(1.4e9) = 21.059738073567624... > 21`).

### 3. Prior Disclosure Credit for the Buthe `1426.9` Counterexample

Buthe v2 (`arXiv:1511.02032v2`, eq. (1.6)) printed `x - theta(x) <= 1.95 * sqrt(x)` for `1423 <= x <= 10^19`, whereas Buthe v1 (`arXiv:1511.02032v1`) already gave the valid bound `<= 1.94 * sqrt(x)` on `1427 < x <= 10^19`. At `x = 1426.9`, `(x - theta(x)) / sqrt(x) = 1.961047374... > 1.95` (with left limit `1.963625868...` at `1427-`). **Prior disclosure credit:** this exact `1426.9` counterexample was previously disclosed publicly in [teorth/IEANTN Issue #283](https://github.com/teorth/IEANTN/issues/283) (27 November 2026). We do not claim discovery priority; our Proposition 0 independently verifies all `664,579` primes up to `10^7` and derives the repaired `[90, 10^19]` (`<= 2.06`) and `[1427, 10^19]` (`<= 1.95`) bounds from Buthe (2018) Section 6 eq. (6.2) and Table 1 via Mobius inversion.

### 4. Exact Lean 4.36.0 Scope vs 384-Bit Arb Scope

- **Inside Lean 4.36.0 ([ScaledRobin.lean](ScaledRobin.lean)):** Formalizes the algebraic conjugate-pair zero-deficit identities (`d1`, `d2`), nonnegativity, exact derivatives, uniform Lipschitz bounds (`2|g|/r_g`), second-derivative negativity `H_a''(L) < 0`, strict concavity of `H_a(L)`, the equivalence `a < alpha(L, S) <-> S < H_a(L)`, and the abstract supporting-line transfer theorems (strict endpoint and weak-endpoint interior strictness) on real variables. Contains **18 theorems and 12 auxiliary lemmas** using strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`/`admit`/custom axioms, `0` warnings under `lake build`, and kernel-verified by `leanchecker`.
- **Outside Lean (384-bit `python-flint` Arb in `verification/`):** Certifies the explicit-formula remainder envelopes (`Q(t) < 5.44` on Regime A, `< -6.47743273` on Regime B), the `2,048` Hardy-Z zero brackets and Backlund zero count `2,048`, the `1,262` dyadic cover cells (`205,288` pair evaluations) and monotone tail `D(40)`, the repaired Buthe Chebyshev bounds on `[1, 10^19]`, and the complete `45,243`-node finite CA chain and support-inequality bridge on `(M, N(1.4e9)]`.

---

## Repository Structure

- `ScaledRobin.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`: Root Lean 4.36.0 + Mathlib project (18 theorems + 12 auxiliary lemmas).
- `paper/PROOF_SCALED_ROBIN_RH.md`: Complete standalone mathematical proof with all lemmas, budgets, finite support-inequality proof, first-gap proof, and references.
- `verification/verify_analytic_rh.py`: Standalone 384-bit Arb verifier for Proposition 0, Theorem 1, Theorem 2, Backlund zero count, and 5/5 hostile negative controls.
- `verification/verify_finite_chain.py` + `verification/sieve_products.cpp`: 384-bit Arb + C++17/GMP verifier for the `45,243`-node finite CA chain, `5,738` higher-power transitions, support-inequality bridge, first-gap proof, and analytic overlap.
- `verification/verify_all.sh`: End-to-end finite + analytic 384-bit Arb verification runner.
- `verification/verify_lean.sh`: Lean 4.36.0 forbidden-token scan, `lake build`, `leanchecker`, and `#print axioms` check across all 30 declarations.
- `data/finite_chain/chain.json`: `45,243`-node finite CA certificate (SHA-256 `cb16b03047092a6ee9d3d11f318f3b919637dbf953d2ed608edd64bdf7b51872`).
- `data/witness.json`: `2,048` critical-line zero sign-change brackets and `1,262`-cell dyadic cover (SHA-256 `626f8e2f8c0ea9f77cf4c735f931b8c3c73e63b9623999a94f06f9ff023b24d7`).
- `data/ca_profile_midpoints.csv`: Diagnostic CA profile midpoints used by `figures/make_figure.py` for Panel B.
- `figures/scaled_robin_rh_diagnostic.png` + `figures/make_figure.py`: Publication 3-panel diagnostic figure and standalone generator.
- `.zenodo.json`, `SHA256SUMS`, `requirements.txt`, `LICENSE`: Archival metadata, file integrity manifest, Python dependency, and MIT license.

---

## Reproducing All Verifications

### 1. Check File Integrity
```bash
shasum -a 256 -c SHA256SUMS
```

### 2. Run Full 384-Bit Arb Verification (Finite Chain + Analytic RH + 5/5 Negative Controls)
Requires Python 3 with `python-flint>=0.9.0`, a C++17 compiler, and GMP (`libgmp`).
```bash
pip install -r requirements.txt
./verification/verify_all.sh
```

### 3. Verify Lean 4.36.0 Algebraic Core (`lake build` + `leanchecker` + `#print axioms`)
Requires `elan` / Lean `4.36.0`. Fetch prebuilt Mathlib olean cache first to avoid compiling Mathlib from source:
```bash
lake exe cache get
./verification/verify_lean.sh
```

### 4. Regenerate Diagnostic Figure
Requires `python-flint`, `matplotlib`, `numpy`, and `pillow`:
```bash
python3 figures/make_figure.py
```

---

## License

MIT License. See [LICENSE](LICENSE).
