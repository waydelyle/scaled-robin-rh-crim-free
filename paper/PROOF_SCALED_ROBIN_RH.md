# Crim-Free Global Sharp Scaled Robin Theorem under the Riemann Hypothesis for n > M

## Main Theorems and Scope

For every integer $n \ge 3$, write $L = \log n$, $S = \log(\sigma(n)/n)$, and
$$
\alpha(n) = \sqrt{L}\bigl(\log L - e^{S - \gamma}\bigr),
$$
where $\gamma$ is Euler's constant. Let $p\#$ denote the primorial (product of all primes at most $p$), and define the colossally abundant (CA) landmarks
$$
M = 2^6 \cdot 3^3 \cdot 5^2 \cdot 7\,(61\#) = 35468006523084668025340848000,
$$
$$
B = 2^7 \cdot 3^4 \cdot 5^2 \cdot 7 \cdot 11 \cdot 13\,(113\#) = 8201519488959040182625924708238885435575055666675808000,
$$
which correspond to OEIS `A004490(30)` and `A004490(46)` respectively, and set
$$
A := \alpha(B) = 0.72994857482885249348093805586497993073636905010036\ldots
$$
(strictly enclosed in $(0.72994857482885249348093805586497,\; 0.72994857482885249348093805586498)$; note that rounding $A$ upward to `...498` overshoots the exact value and is never used as a lower bound). At the predecessor $M$ itself, $\alpha(M) = 0.71151003145002068155\ldots < A$, so $n > M$ is the exact sharp threshold domain.

In this work we establish, conditional on the Riemann Hypothesis (RH) and using only published classical results together with self-contained 384-bit Arb (`python-flint`) certificates and a Lean 4.36.0 algebraic core (with zero dependence on any unrefereed preprint), that $\alpha(n) \ge A$ holds for **every integer $n > M$**, with unique equality at **$n = B = \mathrm{A004490}(46)$**.

**Relation to Crim (`https://hexagonmath.org/2611.00182v1`).** Earlier conditional extensions of the scaled Robin bound for large CA integers relied on Theorem 2 of Jacob Crim's preprint (`https://hexagonmath.org/2611.00182v1`, PDF `https://hexagonmath.org/pdf/2611.00182v1`, dated 11 November 2026; landing page labeled v1, served PDF stamped v2), which uses the same oscillatory terms $W(t)$ and $W_2(t)$ and proves a two-sided remainder bound with upper coefficient $6.18$ for $\xi \ge 10^9$ (yielding $0.699$ for all sufficiently large integers). We credit Crim for that shared oscillatory expansion framework. Here we independently establish the required one-sided lower bound on the smaller domain $t = \log\xi \ge 21$ from published classical results alone, achieving a strictly tighter remainder constant $C_{\mathrm{rem}} = 5.44 < 6.18$ and expanding the certified margin above $0.7301$ on $[21, 40]$ by a factor of $798\times$ on the common dyadic cover. We do not claim to replace Crim's full two-sided theorem on $\xi \ge 10^9$.

**Lean 4.36.0 vs 384-bit Arb verification scope.** The Lean 4.36.0 module `ScaledRobin.lean` (18 theorems and 12 auxiliary lemmas, using strictly `[propext, Classical.choice, Quot.sound]`, kernel-verified by `leanchecker`) formalizes the algebraic conjugate-pair zero-deficit identities, derivative bounds, strict concavity of the ceiling function $H_a(L)$, the equivalence $\alpha(L, S) > a \iff S < H_a(L)$, and the abstract supporting-line transfer theorems on real variables. The explicit formula, the 384-bit `python-flint` Arb remainder certificates ($Q(t) = 5.43120799\ldots < 5.44$ on Regime A and $-6.47743274\ldots < 0$ on Regime B), the $2,048$ disjoint Hardy-$Z$ zero brackets and Backlund zero count $2,048$, the $1,262$ dyadic cells ($205,288$ pair evaluations, weakest cell $\ge 0.73090767 > 0.7301$), the monotone tail $D(40) = 0.73330802\ldots$, and the finite CA chain support-inequality bridge on $(M, N_{\mathrm{cut}}]$ are certified in 384-bit Arb outside Lean in `verification/`.

---

**Theorem 1 (Crim-Free Analytic Lower Bound under RH).** Assume RH. Let $\xi \ge e^{21}$ ($t = \log\xi \ge 21$), and let $N(\xi)$ be the CA product associated with slope $\epsilon = F(\xi, 1)$. Define
$$
W(t) = \sum_{\rho} \frac{e^{i\gamma_\rho t}}{\rho(1-\rho)}, \qquad
W_2(t) = -\sum_{\rho} \frac{e^{i\gamma_\rho t}}{(1-\rho)^2},
$$
where $\rho = 1/2 + i\gamma_\rho$ ranges over all nontrivial zeros of $\zeta(s)$ with multiplicity, and set
$$
K = \sqrt{2}(2 + \log 2) - 2, \qquad C = \frac{3(3^{1/3} - 1)}{2}.
$$
Define the signed remainder cost
$$
Q(t) := t^2\left\{2\sqrt{2} - 2 - W(t) - \frac{K + W_2(t)}{t} + C e^{-t/6} - \alpha\bigl(N(e^t)\bigr)\right\}.
$$
With $h = 19\log 10 = \log(10^{19})$, we have the sufficient bounds
$$
Q(t) < 5.431208 < 5.44 \quad (21 \le t \le h), \qquad
Q(t) < -6.47743273 < 0 \quad (t > h).
$$
In particular, for **all** $t = \log\xi \ge 21$,
$$
\alpha\bigl(N(\xi)\bigr) \ge 2\sqrt{2} - 2 - W(t) - \frac{K + W_2(t)}{t} + C e^{-t/6} - \frac{5.44}{t^2},
$$
and on Regime B ($t > h$) the remainder is strictly positive with a surplus exceeding $6.47/t^2$.

**Theorem 2 (Global Sharp Scaled Robin Theorem under RH for $n > M$).** Assume RH. Combining Theorem 1 with the $2,048$ certified disjoint Hardy-$Z$ critical-line zero brackets (with Backlund zero count $N(T) = 2,048$ at $T = 2565.975270478283846\ldots$) and $1,262$ adjacent dyadic cells covering $[21, 40]$ ($205,288$ pair evaluations, certified in 384-bit Arb by `verification/verify_analytic_rh.py` using `data/witness.json`) together with the monotone tail $D(40) = 0.73330802\ldots > 0.7301$ yields
$$
\alpha\bigl(N(e^t)\bigr) \ge 0.73090767 > 0.7301 \qquad \text{for all } t \ge 21,
$$
and in particular for all $\xi \ge 1.4 \times 10^9$ (since $\log(1.4 \times 10^9) = 21.059738073567624\ldots > 21$). On the common domain $[21, 40]$, the same dyadic cover with Crim's constant $6.18$ yields $0.73010101\ldots$, so our constant $5.44$ expands the certified margin above $0.7301$ from $1.0118 \times 10^{-6}$ to $8.0767 \times 10^{-4}$ (a $798.25\times$ margin ratio). By strict concavity of $H_a(L)$ and supporting-line transfer (algebraic core formalized in `ScaledRobin.lean`), every integer $n \ge N_{\mathrm{cut}} := N(1.4 \times 10^9)$ satisfies $\alpha(n) > 0.7301 > A$. Combining this with the unconditional finite CA chain and support-inequality proof on $(M, N_{\mathrm{cut}}]$ (Section 8, certified in 384-bit Arb by `verification/verify_finite_chain.py` using `data/finite_chain/chain.json`), we conclude under RH that for **every integer $n > M = 35468006523084668025340848000$**:
$$
\frac{\sigma(n)}{n} \le e^\gamma \left(\log\log n - \frac{A}{\sqrt{\log n}}\right),
$$
with unique equality at $n = B = \mathrm{A004490}(46)$.

---

## 1. Published Classical Inputs and the Repaired Buthe Domain

Every external analytic input is a published classical result (zero unrefereed preprints):

1. **Hadamard product and integrated von Mangoldt explicit formula** (Ingham, *The Distribution of Prime Numbers*, Cambridge Univ. Press, 1932, Theorem 28; Davenport, *Multiplicative Number Theory*, 3rd ed., Springer GTM 74, 2000; Edwards, *Riemann's Zeta Function*, Academic Press, 1974):
   - Under RH ($\rho = 1/2 + i\gamma_\rho$, so $\rho(1-\rho) = 1/4 + \gamma_\rho^2 =: r_\rho$), subtracting the logarithmic derivatives of the completed $\xi$-function at $1$ and $0$ and applying the functional equation gives
     $$
     \beta := \sum_{\rho} \frac{1}{\rho(1-\rho)} = 2 + \gamma - \log(4\pi).
     $$
   - For all $x > 1$, with $\psi_1(x) = \int_0^x \psi(u)\, du$,
     $$
     \psi_1(x) = \frac{x^2}{2} - \sum_{\rho} \frac{x^{\rho+1}}{\rho(\rho+1)} - x \log(2\pi) + \frac{\zeta'(-1)}{\zeta(-1)} - \sum_{n=1}^{\infty} \frac{x^{1-2n}}{2n(2n-1)},
     $$
     where the sum over nontrivial zeros converges absolutely.
2. **Mertens's product theorem** (Rosser and Schoenfeld, *Approximate formulas for some functions of prime numbers*, Illinois J. Math. 6 (1962), 64-94, Theorem 8 eqs. (3.28)-(3.29); Hardy and Wright, Theorem 429): squeezing the normalized Euler product and taking logarithms yields
   $$
   \lim_{x \to \infty} \left(\gamma + \log\log x + \sum_{p \le x} \log\left(1 - \frac{1}{p}\right)\right) = 0.
   $$
3. **Schoenfeld (1976)**, *Sharper bounds for the Chebyshev functions $\theta(x)$ and $\psi(x)$. II*, Math. Comp. 30 (1976), 337-360, Theorem 10, eq. (6.3) (also independently supported by Johnston, *Improving bounds on prime counting functions by partial verification of the Riemann hypothesis*, `https://arxiv.org/pdf/2109.02249`, Theorem 3.2 eq. (3.4) upon taking the verification height arbitrarily large under RH):
   - Under RH, for all $x \ge 599$,
     $$
     |\theta(x) - x| < \frac{1}{8\pi} \sqrt{x} \log^2 x.
     $$
4. **Buthe (2018)**, *An analytic method for bounding $\psi(x)$*, Math. Comp. 87 (2018), 1991-2009, Section 6 eq. (6.2), Table 1, and Lemma 1 eqs. (6.4)-(6.5), together with **Rosser and Schoenfeld (1962)** Theorems 10 and 12 ($\psi(x) < 1.03883\, x$ for $x > 0$ and $\psi(x) > 0.82\, x$ for $x \ge 100$):
   - **Prior disclosure of the Buthe v2 eq. (1.6) counterexample:** The v2 preprint (`https://arxiv.org/pdf/1511.02032v2`, eq. (1.6)) prints $x - \theta(x) \le 1.95\sqrt{x}$ for $1423 \le x \le 10^{19}$, whereas v1 (`https://arxiv.org/pdf/1511.02032v1`) already gave the valid threshold $x - \theta(x) \le 1.94\sqrt{x}$ for $1427 < x \le 10^{19}$. The v2 typo fails in the prime gap $(1423, 1427)$: there are $\pi(1423) = 224$ primes through $1423$, and at $x = 14269/10 = 1426.9$ one has
     $$
     \frac{x - \theta(x)}{\sqrt{x}} = 1.961047374036185339\ldots > 1.95,
     $$
     with left limit $1.963625868266694645\ldots > 1.95$ at $1427^-$. **Prior disclosure credit:** This exact counterexample $x = 1426.9$ (along with a Lean disproof and proposed correction) was previously disclosed publicly in `teorth/IEANTN` Issue #283 (`https://github.com/teorth/IEANTN/issues/283`, 27 November 2026, posted by `teddytennant`). We do not claim discovery priority for this counterexample; Proposition 0 below provides an independent 384-bit Arb verification and the exact repaired bounds needed on our domains $[90, 10^{19}]$ and $[1427, 10^{19}]$.
   - **Repaired Chebyshev $\theta$-bounds (Proposition 0):** Unconditionally,
     $$
     0.05\sqrt{y} < y - \theta(y) \quad \text{for } 1 \le y \le 10^{19},
     $$
     $$
     y - \theta(y) \le 2.06\sqrt{y} \quad \text{for } 90 \le y \le 10^{19}, \qquad
     y - \theta(y) \le 1.95\sqrt{y} \quad \text{for } 1427 \le y \le 10^{19}.
     $$

*Proof of Proposition 0 (independent of Buthe eq. (1.6)).*
- **Small range $[1, 10^7]$:** Between consecutive primes $p_j < y < p_{j+1}$, $\theta(y) = \theta(p_j)$ is constant, so $(y - \theta(y))/\sqrt{y} = \sqrt{y} - \theta(p_j)/\sqrt{y}$ is strictly increasing in $y$. Therefore:
  - Its infimum on $[1, 10^7]$ is attained at $y = 1$ (where $(1 - 0)/1 = 1 > 0.05$) or at right limits $y = p$ for primes $p \le 10^7$.
  - Its supremum on $[90, 10^7]$ is attained at left limits $y = p^-$ for primes $90 \le p \le 10^7$ or at $y = 10^7$.
  - Its supremum on $[1427, 10^7]$ is attained at left limits $y = p^-$ for primes $1427 < p \le 10^7$ (excluding $1427^-$ itself) or at $y = 10^7$.
  `verification/verify_analytic_rh.py` exhaustively checks all $664,579$ primes $p \le 10^7$ in 384-bit Arb:
  - Minimum right limit on $[1, 10^7]$: $0.407864247882\ldots > 0.05$ (at $p = 3,445,943$).
  - Supremum on $[90, 10^7]$: $2.052817801525\ldots < 2.06$ (at $p = 1423^-$).
  - Supremum on $[1427, 10^7]$: $1.937220541586\ldots < 1.95$ (at $p = 19373^-$).
  - Terminal endpoint $y = 10^7$ also lies strictly inside $(0.05, 1.95)$.
- **Large range $[10^7, 10^{19}]$ via Mobius inversion of Buthe Section 6 eq. (6.2) and Table 1:** By $\psi(y) = \sum_{k=1}^{\lfloor \log_2 y \rfloor} \theta(y^{1/k})$ and Mobius inversion, $\theta(y) = \sum_{k=1}^{\lfloor \log_2 y \rfloor} \mu(k)\psi(y^{1/k})$.
  - *Upper bound on $\theta(y)$:* Rewrite $\theta(y) = \psi(y) - \psi(y^{1/2}) - \psi(y^{1/3}) + \sum_{k \ge 4} \mu(k)\psi(y^{1/k})$. Write $M_4(m) = \sum_{k=4}^m \mu(k)$. Direct verification confirms $M_4(m) \le 0$ for every $4 \le m \le 38$; since $\psi(y^{1/k})$ is nonincreasing in $k$, Abel summation gives $\sum_{k=4}^{38} \mu(k)\psi(y^{1/k}) \le 0$. For $k \ge 39$, using Buthe (2018) eq. (6.7) $\psi(v) \le v \log v$ at $v = y^{1/k} \le y^{1/39}$ (so $\psi(y^{1/k}) \le \frac{1}{39} y^{1/39}\log y$) and at most $\lfloor \log_2 y \rfloor \le 2\log y$ terms, the positive tail is bounded by $(2/39) y^{1/39}\log^2 y < 0.82\, y^{1/3} \le \psi(y^{1/3})$ at $y = 10^7$ (note $\psi(y^{1/3}) \ge 0.82\, y^{1/3}$ holds for $y^{1/3} \ge 100$ since Rosser-Schoenfeld Theorem 10 gives $\theta(u) > 0.84u$ for $u \ge 101$ and $\psi(100) = 94.0453\ldots > 0.82 \cdot 101$, and here $y^{1/3} \ge 10^{7/3} > 215$) and remains strictly smaller for all $y \ge 10^7$ because $2/\log(10^7) < 1/3 - 1/39$. Hence $\theta(y) \le \psi(y) - \psi(\sqrt{y})$ for all $y \ge 10^7$.
  - *Lower bound on $\theta(y)$:* Keep the negative terms at $k = 2, 3, 5$: $\theta(y) = \psi(y) - \psi(y^{1/2}) - \psi(y^{1/3}) - \psi(y^{1/5}) + \sum_{k \ge 6} \mu(k)\psi(y^{1/k})$. Direct verification confirms $M_6(m) = \sum_{k=6}^m \mu(k) \ge 0$ for every $6 \le m \le 12$, so by Abel summation $\sum_{k=6}^{12} \mu(k)\psi(y^{1/k}) \ge 0$. For $k \ge 13$, there are at most $\lfloor \log_2 y \rfloor \le 2\log y$ terms, each bounded by $\psi(y^{1/13}) < 1.03883\, y^{1/13}$. Using $\psi(u) < 1.03883\, u$ on $k = 3, 5$ as well gives
    $$
    \psi(y) - \psi(\sqrt{y}) - 1.03883\bigl(y^{1/3} + y^{1/5} + 2\log(y) y^{1/13}\bigr) \le \theta(y) \le \psi(y) - \psi(\sqrt{y}).
    $$
  - Now apply Buthe (2018) Section 6 eq. (6.2) ($d = 0.81$ on $[100, 5 \cdot 10^{10}]$; note Table 1's first row gives $0.85$, so eq. (6.2) is used for the first block) and Table 1 ($d = 0.88$ up to $32 \cdot 10^{12}$ and $d = 0.94$ up to $10^{19}$): $|\psi(u) - u| \le d\sqrt{u}$ for $a = 100 \le u \le Y_i$. On each target interval $[L_i, Y_i]$ with $L_i \ge 10^7 > a^2 = 10^4$, the bound applies simultaneously at $u = y$ and $u = \sqrt{y}$, giving
    $$
    1 - d(1 + y^{-1/4}) \le \frac{y - \theta(y)}{\sqrt{y}} \le 1 + d(1 + y^{-1/4}) + 1.03883\bigl(y^{-1/6} + y^{-3/10} + 2\log(y) y^{-11/26}\bigr).
    $$
    The lower multiplier strictly increases in $y$, and the upper multiplier strictly decreases in $y$ (since $1/\log(10^7) < 11/26$). Evaluating at the left endpoints in 384-bit Arb gives:

| Target interval | Source & $d$ | Lower multiplier exceeds | Upper multiplier below |
| :--- | :--- | ---: | ---: |
| $[10^7, 5 \cdot 10^{10}]$ | Buthe (6.2), $d = 0.81$ | $0.17559593 > 0.05$ | $1.94001939 < 1.95$ |
| $[5 \cdot 10^8, 32 \cdot 10^{12}]$ | Buthe Table 1, $d = 0.88$ | $0.11411508 > 0.05$ | $1.93399851 < 1.95$ |
| $[32 \cdot 10^{12}, 10^{19}]$ | Buthe Table 1, $d = 0.94$ | $0.05960477 > 0.05$ | $1.94644262 < 1.95$ |

These three overlapping intervals cover $[10^7, 10^{19}]$ completely, completing Proposition 0. $\square$

---

## 2. Notation and Exact Algebraic Setup

For $x > 1$ and integer $k \ge 1$, set
$$
D_k(x) = x + x^2 + \cdots + x^k = \frac{x^{k+1} - x}{x - 1}, \qquad
F(x, k) = \frac{\log\bigl(1 + 1/D_k(x)\bigr)}{\log x}.
$$
Fix $\xi \ge e^{21}$ and write $t = \log\xi \ge 21$, $\epsilon = F(\xi, 1)$. For each integer $k \ge 1$, $F(x, k)$ is strictly decreasing on $(1, \infty)$ with limits $+\infty$ as $x \to 1^+$ and $0$ as $x \to \infty$, so there is a unique real threshold $x_k = x_k(\xi) > 1$ satisfying $F(x_k, k) = \epsilon$ (with $x_1 = \xi$). By definition of $N = N(\xi) = \prod_{p, j : F(p, j) \ge \epsilon} p$:
- The exponent of $p \le \xi$ in $N$ is $a_p = \max\{k \ge 1 : p \le x_k\}$; thus $a_p = k$ iff $x_{k+1} < p \le x_k$.
- Writing $\theta = \theta(\xi)$ and $E(u) = \theta(u) - u$ (reserving $S$ strictly for the divisor sum), we have
  $$
  L = \log N = \theta(\xi) + \Delta, \qquad \Delta := \sum_{k \ge 2} \theta(x_k).
  $$
- Using $\sigma(p^a)/p^a = (1 - p^{-(a+1)})/(1 - p^{-1})$,
  $$
  S = \log \frac{\sigma(N)}{N} = -\sum_{p \le \xi} \log\left(1 - \frac{1}{p}\right) - R_\sigma, \qquad
  R_\sigma := \sum_{k=1}^{\infty} \sum_{x_{k+1} < p \le x_k} -\log\left(1 - p^{-(k+1)}\right).
  $$
- Define $f(\xi) = e^\gamma (\log\theta(\xi)) \prod_{p \le \xi} (1 - 1/p)$. Then
  $$
  e^{S - \gamma} = (\log\theta) \exp\bigl(-\log f(\xi) - R_\sigma\bigr) = (\log\theta) e^U, \qquad U := -\log f(\xi) - R_\sigma.
  $$

Set $V = \Delta/\theta > 0$ and define the principal quantity
$$
T_{\mathrm{main}}(\xi) := \frac{\Delta}{\sqrt{\xi}} + \sqrt{\xi}\, t\, R_\sigma + \sqrt{\xi}\, t\, \log f(\xi).
$$
Since $\log L - e^{S-\gamma} = \log(1+V) - (\log\theta)(e^U - 1)$, we obtain the exact identity
$$
\alpha(N) = T_{\mathrm{main}}(\xi) + A_{\mathrm{term}} + B_{\mathrm{term}} - C_{\mathrm{term}} - D_{\mathrm{term}},
$$
where
$$
A_{\mathrm{term}} = \left(\frac{\sqrt{L}}{\theta} - \frac{1}{\sqrt{\xi}}\right)\Delta, \qquad
B_{\mathrm{term}} = \bigl(\sqrt{L}\log\theta - \sqrt{\xi}\, t\bigr)(-U),
$$
$$
C_{\mathrm{term}} = \sqrt{L}\bigl(V - \log(1+V)\bigr), \qquad
D_{\mathrm{term}} = \sqrt{L}(\log\theta)\bigl(e^U - 1 - U\bigr).
$$

---

## 3. Threshold Inequalities (Lemma 1)

**Lemma 1.** For all $\xi \ge e^{21}$ ($t \ge 21$) and all integers $k \ge 2$, write $\lambda_k := \frac{\xi t}{x_k^k \log x_k}$. Then:
1. $x_k < (k\xi)^{1/k}$.
2. $\left(1 + \frac{1}{x_k}\right)\left(1 - \frac{1}{2\xi}\right) \le \lambda_k \le \frac{1}{\bigl(1 - 1/x_k\bigr)\bigl(1 - 1/(2 x_k^k)\bigr)}$.
3. $x_2 > 50566$, $x_3 > 1555 > 1427$, $x_4 > 265$, and $x_5 > 90$.

*Proof.*
(1) At $x = (k\xi)^{1/k}$, $D_k(x) > x^k = k\xi$ and $\log x = (t + \log k)/k$, so $F(x, k) < \frac{1}{\xi(t + \log k)} \le \frac{1}{\xi(t + \log 2)}$. On the other hand, $\log(1 + u) \ge u(1 - u/2)$ for $u > 0$ gives $F(\xi, 1) \ge (1 - 1/(2\xi))/(\xi t)$. Since $2(\log 2) e > 1 + \log 2$, $t + \log 2 < 2(\log 2) e^t$ for all $t \ge 1$, giving $F((k\xi)^{1/k}, k) < F(\xi, 1) = F(x_k, k)$. Strict monotonicity of $F(\cdot, k)$ yields $x_k < (k\xi)^{1/k}$.

(2) For $k \ge 2$ and $x > 1$, $x^k(1 + 1/x) \le D_k(x) < x^k/(1 - 1/x)$. Applying $u(1 - u/2) \le \log(1+u) \le u$ to $F(x_k, k) = F(\xi, 1)$ gives both inequalities upon rearrangement.

(3) Since $x_k(\xi)$ increases strictly with $\xi$, it suffices to verify $F(x_{k,\mathrm{lb}}, k) > F(e^{21}, 1)$ for $(k, x_{k,\mathrm{lb}}) \in \{(2, 50566), (3, 1555), (4, 265), (5, 90)\}$, certified in 384-bit Arb in `verification/verify_analytic_rh.py`. Notice that $x_3 > 1555 > 1427$ strictly avoids the bad gap $(1423, 1427)$, and $x_5 > 90$ places all layers $m = 2, 3, 4, 5$ inside the valid repaired Buthe domains. $\square$

---

## 4. Self-Contained Explicit Formula for $\log f(\xi)$ (Lemmas 2, 3, 4)

Define for $x > 1$ the weight $w(u) = \frac{1}{u^2}\left(\frac{1}{\log u} + \frac{1}{\log^2 u}\right) = \frac{d}{du}\left(-\frac{1}{u\log u}\right)$, and the integrals
$$
K(x) = \int_x^\infty E(u) w(u)\, du, \qquad
J(x) = \int_x^\infty (\psi(u) - u) w(u)\, du, \qquad
F_z(x) = \int_x^\infty u^z w(u)\, du \quad (\operatorname{Re} z < 1).
$$

**Lemma 2 (Nicolas's Formula, Proved from Mertens).** For all $x \ge e^{21}$ (where $|E(x)/x| < d := 10^{-4}$ under RH and Proposition 0):
$$
K(x) - \frac{E(x)^2}{x^2 \log x} \le \log f(x) \le K(x) + \frac{1}{2(x - 1)}.
$$

*Proof.* Set $g(x) = \gamma + \log\log x + \sum_{p \le x} \log(1 - 1/p)$, so $\log f(x) = g(x) + \log(\log\theta(x)/\log x)$. By Mertens's limit (Rosser-Schoenfeld 1962, Theorem 8 eqs. (3.28)-(3.29)), $\lim_{y \to \infty} g(y) = 0$, so
$$
-g(x) = \lim_{y \to \infty} \left(\int_x^y \frac{du}{u\log u} - \sum_{x < p \le y} \frac{1}{p}\right) - \sum_{p > x} \sum_{m=2}^{\infty} \frac{1}{m p^m}.
$$
Stieltjes integration by parts on $\int_x^y \frac{dE(u)}{u\log u}$ and $E(y)/(y\log y) \to 0$ yield
$$
\lim_{y \to \infty} \left(\sum_{x < p \le y} \frac{1}{p} - \int_x^y \frac{du}{u\log u}\right) = -\frac{E(x)}{x\log x} + K(x).
$$
Writing $u = E(x)/x$, $t = \log x \ge 21$, and $v = \log(1 + u)/t$, we obtain
$$
\log f(x) = K(x) + \sum_{p > x} \sum_{m=2}^{\infty} \frac{1}{m p^m} + \left[\log(1 + v) - \frac{u}{t}\right].
$$
- *Upper bound:* Concavity of $\log$ gives $\log(1 + u) \le u$ and $\log(1 + v) \le v \le u/t$, so the bracket is $\le 0$; meanwhile $\sum_{p > x} \sum_{m \ge 2} \frac{1}{m p^m} < \frac{1}{2} \sum_{n > x} \frac{1}{n(n-1)} = \frac{1}{2\lfloor x \rfloor} \le \frac{1}{2(x-1)}$.
- *Lower bound:* First verify $|u| < d = 10^{-4}$ for all $x \ge e^{21}$: in Regime A ($21 \le t \le h$), Proposition 0 gives $|u| \le 1.95 e^{-21/2} < 5.4 \times 10^{-5} < d$; in Regime B ($t > h$), Schoenfeld (1976) gives $|u| \le h^2 e^{-h/2}/(8\pi) < 2.5 \times 10^{-8} < d$. Because $|u| < d$, we have $|\log(1 + u)| \le |u|/(1 - d)$, whence $|v| \le |u|/(t(1 - d)) < d/(t(1 - d))$. Applying $\log(1 + z) \ge z - \frac{z^2}{2(1 - |z|)}$ to both $z = u$ and $z = v$, and dropping the positive prime-power sum, gives
  $$
  \log(1 + v) - \frac{u}{t} \ge \frac{u - \frac{u^2}{2(1-d)}}{t} - \frac{v^2}{2(1 - |v|)} - \frac{u}{t} \ge -\frac{u^2}{t}\left(\frac{1}{2(1 - d)} + \frac{1}{2 t (1 - d)^2 \bigl(1 - \frac{d}{t(1-d)}\bigr)}\right).
  $$
  At $t = 21$ and $d = 10^{-4}$, the parenthesized coefficient equals $0.5238644048\ldots < 1$ (and decreases in $t$), yielding $\log(1 + v) - u/t \ge -u^2/t = -E(x)^2/(x^2 t)$. $\square$

**Lemma 3 (Explicit Formula for $J(x)$ via $\psi_1(x)$ on $x \ge 2$).** Assume RH. For all $x \ge 2$ ($t = \log x$):
$$
J(x) = -\frac{W(t)}{\sqrt{x}\, t} - \frac{W_2(t)}{\sqrt{x}\, t^2} - J_1(x) - J_3(x),
$$
where
$$
0 < J_1(x) < \frac{\log(2\pi)}{x t}, \qquad |J_3(x)| \le \frac{4\beta}{\sqrt{x}\, t^3}.
$$

*Remark on domain necessity.* The lower bound $J_1(x) > 0$ fails near $x = 1$: setting $c(u) = \log(2\pi) + \frac{1}{2}\log(1 - u^{-2})$ and $H_0(u) = 1/(u\log u)$, since $c$ is increasing, at $x = 1.000001$ and $a = 1.001$ we have $J_1(x) \le c(a)(H_0(x) - H_0(a)) + \log(2\pi) H_0(a) < -1,267,069 < 0$ (checked in `verification/verify_analytic_rh.py`). Restricting to $x \ge 2$ ensures $J_1(x) > 0$; all applications use $x \ge e^{21}$.

*Proof.* Set $R_1(u) = \psi_1(u) - u^2/2 = \int_0^u (\psi(v) - v)\, dv$. Under RH, $R_1(u) = O(u^{3/2})$, so $R_1(u) w(u) \to 0$ as $u \to \infty$, and integration by parts gives
$$
J(x) = \int_x^\infty R_1'(u) w(u)\, du = -R_1(x) w(x) - \int_x^\infty R_1(u) w'(u)\, du
$$
(using only the almost-everywhere derivative $R_1'(u) = \psi(u) - u$). Substituting the integrated explicit formula (Ingham Theorem 28),
$$
R_1(u) = -\sum_{\rho} \frac{u^{\rho+1}}{\rho(\rho+1)} - u\log(2\pi) + \frac{\zeta'(-1)}{\zeta(-1)} - \sum_{n=1}^{\infty} \frac{u^{1-2n}}{2n(2n-1)}.
$$
Since $w'(u) = O(u^{-3}/\log u)$, we have $\int_x^\infty u^{3/2} |w'(u)|\, du < \infty$ and $\sum_\rho |\rho(\rho+1)|^{-1} < \infty$, so Fubini-Tonelli justifies interchanging the zero series with the integral against $w'$ before integrating each smooth term back by parts (eliminating the constant $\zeta'(-1)/\zeta(-1)$). Differentiating the smooth trivial-zero series $-\sum_{n \ge 1} u^{1-2n}/(2n(2n-1))$ gives $+\sum_{n \ge 1} u^{-2n}/(2n) = -\frac{1}{2}\log(1 - u^{-2})$, so the complete smooth contribution is $-\log(2\pi) - \frac{1}{2}\log(1 - u^{-2})$, yielding
$$
J(x) = -\sum_{\rho} \frac{1}{\rho} F_\rho(x) - J_1(x), \qquad
J_1(x) = \frac{\log(2\pi)}{x t} + \frac{1}{2}\int_x^\infty \log(1 - u^{-2}) w(u)\, du.
$$
For $u \ge x \ge 2$, $\log(1 - u^{-2}) < 0$ and $-\frac{1}{2}\log(1 - u^{-2}) < u^{-2} \le 1/4 < \log(2\pi)$, so $0 < J_1(x) < \frac{\log(2\pi)}{x t}$.

For each zero $\rho = 1/2 + i\gamma_\rho$, write $a = 1 - \rho$ and $I_j = \int_x^\infty \frac{u^{\rho - 2}}{\log^j u}\, du$. Integration by parts gives $I_j = \frac{x^{-a}}{a t^j} - \frac{j}{a} I_{j+1}$. Since $F_\rho(x) = I_1 + I_2$, applying this to $I_1$ and then to $I_2$ yields
$$
I_1 + I_2 = \frac{x^{-a}}{a t} + \left(1 - \frac{1}{a}\right) I_2 = \frac{x^{-a}}{a t} - \frac{\rho}{a} I_2 = \frac{x^{-a}}{a t} - \frac{\rho x^{-a}}{a^2 t^2} + \frac{2\rho}{a^2} I_3,
$$
and therefore
$$
-\frac{I_1 + I_2}{\rho} = -\frac{x^{-a}}{\rho a t} + \frac{x^{-a}}{a^2 t^2} - \frac{2 I_3}{a^2}.
$$
Summing over all nontrivial zeros $\rho$ with $x^{-a} = x^{-1/2} e^{i\gamma_\rho t}$ gives
$$
\sqrt{x}\, t\, J(x) = -W(t) - \frac{W_2(t)}{t} - \sqrt{x}\, t\,\bigl(J_1(x) + J_3(x)\bigr), \qquad
J_3(x) := \sum_{\rho} \frac{2}{(1-\rho)^2} I_3.
$$
Under RH, $|1 - \rho|^2 = \rho(1 - \rho) = r_\rho$, so
$$
|J_3(x)| \le \sum_{\rho} \frac{2}{r_\rho} \cdot \frac{1}{t^3} \int_x^\infty u^{-3/2}\, du = \frac{4\beta}{\sqrt{x}\, t^3}. \quad \square
$$

**Lemma 4 (Higher Prime-Power Tail $J(\xi) - K(\xi)$).** Assume RH. Define $H_6(u) = \sum_{k=6}^{\lfloor \log_2 u \rfloor} u^{1/k - 1/6}$. Then $H_6(u) \le H_6(e^{21}) = 4.55775174\ldots$ for all $u \ge e^{21}$, and for all $\xi \ge e^{21}$ ($t = \log\xi$):
$$
\sqrt{\xi}\, t\,\bigl(J(\xi) - K(\xi)\bigr) \le \sqrt{\xi}\, t\bigl(F_{1/2}(\xi) + F_{1/3}(\xi) + F_{1/4}(\xi) + F_{1/5}(\xi)\bigr) + \frac{6}{5} H_6(e^{21}) e^{-t/3} + \frac{E_{\mathrm{Sch}, 38}}{t^2},
$$
where $E_{\mathrm{Sch}, 38} = \frac{\pi^2/6 - 1}{8\pi} (10^{38})^{-1/4} (\log 10^{38})^3 \left(\frac{4}{3}\log 10^{38} + \frac{28}{9}\right) = 0.0006510900\ldots < 0.000651091$.

*Proof.* $H_6(u)$ is continuous and strictly decreasing on each $[2^j, 2^{j+1})$. Since $2^{30} < e^{21} < 2^{31}$, $H_6(u) \le H_6(e^{21})$ on $[e^{21}, 2^{31})$. Direct 384-bit Arb checks certify $H_6(2^{31}) < H_6(e^{21})$ and $H_6(2^j) > H_6(2^{j+1})$ for $31 \le j \le 49$. For all $j \ge 48$,
$$
H_6(2^j) - H_6(2^{j+1}) \ge 2^{-j/6}\left[(1 - 2^{-1/42}) 2^{j/7} - 2^{5/6}\right] > 0.
$$
Thus $H_6(u) \le H_6(e^{21})$ for all $u \ge e^{21}$. (The same argument for $H_5(u) = \sum_{k=5}^{\lfloor \log_2 u \rfloor} u^{1/k - 1/5}$ with cutoff $j \ge 38$ certifies $H_5(u) \le H_5(e^{21}) = 3.26331253\ldots < 3.264$ for all $u \ge e^{21}$.)

Next, write $\psi(u) - \theta(u) = \sum_{k=2}^{\lfloor \log_2 u \rfloor} \theta(u^{1/k})$.
- For $u \in [e^{21}, 10^{38}]$, every $u^{1/k} \le 10^{19}$, so Proposition 0 gives $\theta(u^{1/k}) < u^{1/k}$, hence $\psi(u) - \theta(u) \le \sum_{m=2}^5 u^{1/m} + H_6(e^{21}) u^{1/6}$.
- For $u > 10^{38}$, either $u^{1/k} \le 10^{19}$ (where $\theta(u^{1/k}) < u^{1/k}$) or $u^{1/k} > 10^{19} > 599$ (where Schoenfeld 1976 gives $\theta(u^{1/k}) - u^{1/k} \le \frac{1}{8\pi k^2} u^{1/(2k)} \log^2 u \le \frac{1}{8\pi k^2} u^{1/4} \log^2 u$). Summing over $k \ge 2$ adds at most $\frac{\pi^2/6 - 1}{8\pi} u^{1/4}\log^2 u$.

Integrating against $w(u)$ over $[\xi, \infty)$ completes the proof via:
(a) $F_z(\xi) = \frac{\xi^{z-1}}{t} + z E_1((1 - z)t)$ with $E_1(v) < e^{-v}/v$, giving $\sqrt{\xi}\, t\, F_{1/6}(\xi) < \frac{6}{5} e^{-t/3}$;
(b) with $a = \max(\xi, 10^{38})$, $\int_a^\infty u^{1/4}\log^2(u) w(u)\, du = a^{-3/4}(\frac{4}{3}\log a + \frac{28}{9})$, and multiplying by $\sqrt{\xi}\, t^3$ increases up to $\xi = 10^{38}$ and decreases thereafter (since $t > \log(10^{38}) > 87.4 > 16$), attaining its global maximum $E_{\mathrm{Sch}, 38}$ at $\xi = 10^{38}$. $\square$

---

## 5. Decomposition of $\frac{\Delta}{\sqrt{\xi}} + \sqrt{\xi}\, t\, R_\sigma$ and Exact Polynomial Specification (Lemmas 5, 6)

Dropping the strictly positive groups with $m \ge 6$ (i.e., $k \ge 5$ in the $R_\sigma$ index) and using $-\log(1 - u) > u$:
$$
\frac{\Delta}{\sqrt{\xi}} + \sqrt{\xi}\, t\, R_\sigma > \sum_{m=2}^{5} \frac{\theta(x_m)}{\sqrt{\xi}} + \sqrt{\xi}\, t \sum_{m=2}^{5} \sum_{x_m < p \le x_{m-1}} \frac{1}{p^m}.
$$
For each $m \in \{2, 3, 4, 5\}$, Stieltjes integration by parts of $\int_{x_m}^{x_{m-1}} \frac{d\theta(u)}{u^m\log u}$ with $\theta(u) = u + E(u)$ splits the right-hand side identically into $M_{\mathrm{smooth}}(\xi) + B_E(\xi) + I_E(\xi)$, where:
- **Smooth part:** $M_{\mathrm{smooth}}(\xi) = \sum_{m=2}^{5} g_m(x_m) - \sqrt{\xi}\, t \sum_{m=2}^{5} E_1((m-1)\log x_{m-1})$, with $g_m(x) := \frac{x}{\sqrt{\xi}} + \sqrt{\xi}\, t\, E_1((m-1)\log x)$.
- **Boundary $E(x_m)$ residual:**
  $$
  B_E(\xi) = \frac{E(\xi)}{\xi^{3/2}} + \sum_{m=2}^{4} \frac{E(x_m)}{\sqrt{\xi}}\bigl[1 - \lambda_m(1 - 1/x_m)\bigr] + \frac{E(x_5)}{\sqrt{\xi}}(1 - \lambda_5).
  $$
  By Lemma 1(2), for $m \in \{2, 3, 4\}$, the bracketed factor satisfies $-1/(2 x_m^m - 1) \ge -x_m^{-2}$ below and $\le x_m^{-2} + 1/(2\xi)$ above, so $|1 - \lambda_m(1 - 1/x_m)| \le x_{m,\mathrm{lb}}^{-2} + 1/(2\xi) =: z_m$. For $m = 5$, $1 < \lambda_5 \le \mathrm{fac}_5$ (since $x_5 < \xi < 2\xi - 1$), so $|1 - \lambda_5| \le \mathrm{fac}_5 - 1 =: z_5$.
- **Prime-error integral:**
  $$
  I_E(\xi) = \sqrt{\xi}\, t \sum_{m=2}^{5} \int_{x_m}^{x_{m-1}} E(u)\left(\frac{m}{u^{m+1}\log u} + \frac{1}{u^{m+1}\log^2 u}\right) du.
  $$

**Lemma 5 (Convexity Minimum and Exact Polynomial Specification for $M_{\mathrm{smooth}}$).**
For each $m \in \{2, 3, 4, 5\}$, $g_m''(x) = \frac{\sqrt{\xi}\, t}{x^{m+1}\log x}(m + 1/\log x) > 0$ on $(1, \infty)$, so $g_m(x_m) \ge g_m(x_m^*)$ at the unique stationary point $(x_m^*)^m \log x_m^* = \xi t$. (The true threshold $x_m$ is retained everywhere outside $g_m$, so no threshold-approximation error is omitted.) Write $w = 1/t$, $c_m = \log m$, $L_m = \log x_m^*$, and $s_m = m L_m / t$. Then:
1. $1 < s_m < 1 + u_m(w)$ for all $t \ge 21$, where
   $$
   u_m(w) = c_m w - c_m w^2 + (c_m + c_m^2/2) w^3 \quad (m \in \{2, 3\}), \qquad
   u_m(w) = c_m w \quad (m \in \{4, 5\}).
   $$
2. For $m \in \{2, 3, 4, 5\}$, specify the truncation triples $(r, l, d)$ by
   $$
   (r, l, d) = \begin{cases}
   (5, 6, 5) & m = 2, \\
   (3, 4, 5) & m = 3, \\
   (3, 2, 3) & m = 4, \\
   (1, 2, 3) & m = 5.
   \end{cases}
   $$
   Set $a_j = 1/m + j$ and $b_j = \mathbf{1}_{j=0} + \frac{(-m)^j j!}{(m-1)^{j+1}}$, and let $T_k(a, u) = \sum_{i=0}^k \binom{-a}{i} u^i$ be the degree-$k$ Taylor polynomial of $(1 + u)^{-a}$. Define the explicit polynomial
   $$
   Q_m(w) := m^{1/m} \sum_{j=0}^{r} b_j w^j T_{d-j}\bigl(a_j, u_m(w)\bigr) - \sum_{j=0}^{l} b_j w^j.
   $$
   Then for $P_m(t) := g_m(x_m^*) - \sqrt{\xi}\, t\, F_{1/m}(\xi)$, we have $P_m(t) e^{(1/2 - 1/m)t} \ge Q_m(w)$ for all $t \ge 21$, with the **exact symbolic cancellations**:
   - At $m = 2$: $[w^0] Q_2 = 2\sqrt{2} - 2$ and $[w^1] Q_2 = -\sqrt{2}(2 + \log 2) + 2 = -K$, authorizing exact division $p_2(w) := (Q_2(w) - (2\sqrt{2} - 2 - K w)) / w^2$.
   - At $m = 3$: $[w^0] Q_3 = \frac{3}{2}(3^{1/3} - 1) = C$, authorizing exact division $p_3(w) := (Q_3(w) - C) / w$.
3. Interval evaluation of $p_2'$ over the entire ball $[0, 1/21]$ certifies $p_2'(w) < 0$ on $[0, 1/21]$, hence $p_2(1/t) \ge p_2(1/21) = 5.704145758101\ldots$ for $t \ge 21$ and $p_2(1/t) \ge p_2(1/h) = 6.797676409160\ldots$ for $t \ge h$ (with limit $p_2(0) = 7.744338449133\ldots$). Furthermore, for all $t \ge 21$,
   $$
   p_3(1/t) \ge p_{3,\mathrm{coef}} = -1.169100223\ldots, \quad
   Q_4(1/t) \ge \kappa_4 = 0.510863565\ldots > 0, \quad
   Q_5(1/t) \ge \kappa_5 = 0.442348243\ldots > 0.
   $$

*Proof.*
(1) From $s_m = 1 + (c_m - \log s_m)/t$, $s_m > 1$ and $s_m < 1 + c_m w$. For $m \in \{2, 3\}$ and $t \ge 21$, $0 < s_m - 1 < c_m w < 1$, so bounding $\log s_m$ between $(s_m - 1) - (s_m - 1)^2/2$ and $s_m - 1$ gives $s_m - 1 > c_m w - c_m w^2 > 0$, whence $\log s_m > c_m w - (c_m + c_m^2/2) w^2$ and $s_m < 1 + u_m(w)$.

(2) Repeated integration by parts of $E_1(v)$ gives the exact alternating brackets
$$
\frac{e^{-v}}{v}\sum_{j=0}^{r} \frac{(-1)^j j!}{v^j} < E_1(v) < \frac{e^{-v}}{v}\sum_{j=0}^{l} \frac{(-1)^j j!}{v^j}
$$
for any odd $r$ and even $l$. Using $(x_m^*)^m L_m = \xi t$, we have $x_m^*/\sqrt{\xi} = (m/s_m)^{1/m} e^{-(1/2 - 1/m)t}$ and $\sqrt{\xi}\, t\, \frac{e^{-(m-1)L_m}}{(m-1)L_m} = \frac{1}{m-1}\frac{x_m^*}{\sqrt{\xi}}$. Applying the odd-$r$ lower bracket to $E_1((m-1)L_m)$ yields
$$
g_m(x_m^*) e^{(1/2 - 1/m)t} > \Phi_m(L_m) := (t/L_m)^{1/m} \sum_{j=0}^{r} b_j (m L_m)^{-j}.
$$
Differentiating $\Phi_m(L)$ with respect to $L$ gives $\frac{L^{1 + 1/m}}{t^{1/m}} \Phi_m'(L) = -\sum_{j=0}^{r} \frac{a_j b_j}{(m L)^j}$. Since $b_j > 0$ for even $j \ge 2$, dropping those strictly negative terms and evaluating the remaining $j = 0$ and odd-$j$ terms at $m L_m = t s_m > 21$ certifies $\Phi_m'(L) < 0$ for all $L \ge 21/m$ across $m \in \{2, 3, 4, 5\}$ (explicit values: $-0.8338, -0.4487, -0.3052, -0.2321$). Therefore replacing $s_m$ by its upper bound $1 + u_m(w)$ preserves the lower bound:
$$
\Phi_m(L_m) > m^{1/m} \sum_{j=0}^{r} b_j w^j (1 + u_m(w))^{-a_j}.
$$
Because $d$ is odd in all four rows, for even $j$ ($b_j > 0$) the degree $d - j$ is odd (so $T_{d-j}(a_j, u) < (1 + u)^{-a_j}$), while for odd $j$ ($b_j < 0$) the degree $d - j$ is even (so $T_{d-j}(a_j, u) > (1 + u)^{-a_j}$, and multiplying by $b_j < 0$ reverses the inequality). Subtracting the even-$l$ upper bracket for $\sqrt{\xi}\, t\, F_{1/m}(\xi) e^{(1/2 - 1/m)t} = 1 + \frac{t}{m} e^{(1-1/m)t} E_1((1-1/m)t) < \sum_{j=0}^l b_j w^j$ yields $P_m(t) e^{(1/2 - 1/m)t} > Q_m(w)$.

*Symbolic cancellation proof:*
- At $w = 0$, $u_m(0) = 0$ and $T_{d}(a_0, 0) = 1$, so $[w^0] Q_m = (m^{1/m} - 1) b_0 = (m^{1/m} - 1)\frac{m}{m - 1}$. For $m = 2$, this equals $2(\sqrt{2} - 1) = 2\sqrt{2} - 2$. For $m = 3$, this equals $\frac{3}{2}(3^{1/3} - 1) = C$.
- For $m = 2$ at $w^1$: only $j = 0$ (via $-a_0 b_0 [w^1] u_2 = -\frac{1}{2}\cdot 2 \cdot \log 2 = -\log 2$) and $j = 1$ (via $b_1 = -2$) contribute to the $G$-sum, while $[w^1](-\sum b_j w^j) = -b_1 = +2$. Thus $[w^1] Q_2 = \sqrt{2}(-\log 2 - 2) + 2 = -K$ identically.

(3) Every nonzero coefficient of $p_2, p_3, Q_4, Q_5$ has a decisively resolved sign in 384-bit Arb; evaluating $p_2'([0, 1/21])$ directly as an interval ball certifies $p_2'(w) < 0$ everywhere on $[0, 1/21]$, and summing the constant term plus all strictly negative higher terms at $w = 1/21$ gives the stated lower bounds. $\square$

**Lemma 6 (Prime-Error Integral $I_E$ and Upper-Endpoint $E_1$ Terms).**
1. $\sqrt{\xi}\, t \sum_{m=2}^{5} E_1((m-1)\log x_{m-1}) < \left(1 + \frac{\mathrm{fac}_2}{2} + \frac{\mathrm{fac}_3}{3} + \frac{\mathrm{fac}_4}{4}\right) e^{-t/2}$, where $\mathrm{fac}_m = \bigl((1 - 1/x_{m,\mathrm{lb}})(1 - 1/(2 x_{m,\mathrm{lb}}^m))\bigr)^{-1}$.
2. For each $m \in \{2, 3, 4, 5\}$, the Buthe portion of $-I_E(\xi)$ (i.e., $u \in [x_m, \min(x_{m-1}, 10^{19})]$, empty if $x_m \ge 10^{19}$) is bounded above by
   $$
   K_m e^{-\frac{m-1}{2m} t}, \qquad K_m := B_m^* \frac{2m}{2m - 1} \mathrm{fac}_m \cdot m^{1/(2m)},
   $$
   where $B_2^* = B_3^* = 1.95$ (valid by Proposition 0 since $x_2 > 50566$ and $x_3 > 1555 > 1427$) and $B_4^* = B_5^* = 2.06$ (valid since $x_4 > 265$ and $x_5 > 90$).
3. On Regime B ($t > h$), the Schoenfeld portion of $-I_E(\xi) \cdot t^2$ (i.e., $u \in [\max(x_m, 10^{19}), x_{m-1}]$) is bounded uniformly over all $t > h$ by $0.0005222831 < 0.000523$.

*Proof.*
(1) Follows from $E_1(v) < e^{-v}/v$ and Lemma 1(2).
(2) Differentiating $-u^{1/2 - m}/\log u$ leaves $\frac{1}{2 u^{m+1/2}\log u}$ of the kernel, giving $\int_a^b u^{-(m+1/2)}(\frac{m}{\log u} + \frac{1}{\log^2 u})\, du < \frac{2m}{2m - 1}\frac{a^{1/2 - m}}{\log a}$. Multiplying by $\sqrt{\xi}\, t\, B_m^*$ at $a = x_m$ and applying Lemma 1(1)-(2) gives $K_m e^{-\frac{m-1}{2m} t}$.
(3) Set $Y = 10^{19}$, $s = 1/(8\pi)$, $a_m = \max(x_m, Y)$, and $\alpha_m = m - 1/2$. Schoenfeld (1976) gives
$$
s \int_{a_m}^{\infty} u^{-(m+1/2)}(m\log u + 1)\, du = \frac{s}{\alpha_m} a_m^{-\alpha_m}\left(m\log a_m + 1 + \frac{m}{\alpha_m}\right).
$$
- *Subcase 1 ($x_m \le Y$, so $a_m = Y$):* Lemma 1(2) and $t > h$ imply $\xi \le \mathrm{fac}_m Y^m$ and $t < m h + 1$, giving an explicit constant upper bound.
- *Subcase 2 ($x_m > Y$, so $a_m = x_m$):* Lemma 1(1) implies $t > m h - \log m > 86$. Factoring $\sqrt{\xi}\, t^3 x_m^{1/2 - m} = \lambda_m t^2 (\log x_m)\sqrt{x_m/\xi}$ and using $\log x_m < (t + \log m)/m$ gives a degree-4 polynomial in $t$ with positive coefficients times $e^{-\frac{m-1}{2m} t}$, strictly decreasing for $t > 8m/(m-1) \le 16$, hence maximized at $t = m h - \log m$.
The two subcases are exhaustive. For $m = 2$, they yield $0.00052228308\ldots$ and $0.00035130237\ldots$; summing the decisive maxima over $m \in \{2, 3, 4, 5\}$ in 384-bit Arb yields $0.000522283080652\ldots < 0.000523$. $\square$

---

## 6. Auxiliary Global Bounds (Lemma 7) and Proof of Theorem 1

**Lemma 7 (Auxiliary Bounds for Prefactor and Taylor Terms).** Let $d(\xi) = \Delta/\sqrt{\xi}$, $q = t/\log 2$, $s = 1/(8\pi)$, and $\eta = s h^2 / \sqrt{Y}$. For all $t \ge 21$:
1. $1.37935 < d_- \le d(\xi) \le d_+ < 1.47576$, and in Regime A ($21 \le t \le h$), $|L - \xi|/\sqrt{\xi} \le \max(1.95 - d_-, d_+ - 0.05) = 1.4257569\ldots < 1.45$.
2. $\sqrt{\xi}\, t\, R_\sigma < 4.77962054 < 4.82$, $-2.1366814 < \sqrt{\xi}\, t\, \log f(\xi) < 0.04909912$, and $|U|\sqrt{\xi}\, t \le U_* < 4.828720 < 5.0$.

*Proof.*
(1) *Lower bound:* $\Delta \ge \theta(x_2)$. Lemma 1(2) and $\log x_2 < (t + \log 2)/2$ yield $x_2 \ge \sqrt{2\xi/(\mathrm{fac}_2(1 + \log 2/21))}$. Since $1 - 1.95/\sqrt{50566} < 1 - \eta$, Proposition 0 and Schoenfeld give $d(\xi) \ge d_- := \sqrt{2/(\mathrm{fac}_2(1 + \log 2/21))}(1 - 1.95/\sqrt{50566}) = 1.37935662\ldots$.
*Upper bound:* $\theta(y) \le (1 + \eta) y$ for all $y \ge 1$ (Proposition 0 and Schoenfeld). Split $\sum_{k \ge 2, x_k \ge 2} (k\xi)^{1/k}/\sqrt{\xi}$ into three blocks:
- $k \in \{2, 3, 4\}$: evaluated at $t = 21$.
- $5 \le k \le \lfloor q \rfloor$: bounded by $5^{1/5} H_5(e^{21}) e^{-3t/10}$ (since $k^{1/k} \le 5^{1/5}$ for $k \ge 5$).
- $\lfloor q \rfloor < k$ with $x_k \ge 2$: since $2 \le x_k < (k\xi)^{1/k}$ gives $2^k < k\xi$, we have $q < k < 2q$ (using $2^k/k \ge 2^{k/2}$ for $k \ge 30$). There are at most $q + 1$ integers in $(q, 2q)$, and each has $\xi^{1/k} < 2$ and $k^{1/k} \le 31^{1/31}$ (since $q \ge 21/\log 2 > 30$). Because $(1 + 1/30)\cdot 31^{1/31} < 5^{1/5}$ (certified in Arb), the entire final block is bounded by $(q + 1)\cdot 31^{1/31}\cdot 2/\sqrt{\xi} \le 2\cdot 5^{1/5} q/\sqrt{\xi}$.
Multiplying the sum by $1 + \eta$ gives $d(\xi) \le d_+ = 1.47575692\ldots$. In Regime A, Proposition 0 gives $-1.95\sqrt{\xi} \le \theta(\xi) - \xi < -0.05\sqrt{\xi}$, so $|L - \xi|/\sqrt{\xi} = |(\theta(\xi) - \xi)/\sqrt{\xi} + d(\xi)| \le \max(1.95 - d_-, d_+ - 0.05) = 1.4257569\ldots < 1.45$.

(2) *Upper bound on $R_\sigma$:*
- For $p \le x_2$, $a_p + 1 \ge 3$, so $D_{a_p+1}(p) \ge 2 + 4 + 8 = 14$ and $D_{a_p+1}(p) < 2 p^{a_p+1}$. Thus $\log(1 + 1/D_{a_p+1}(p)) \ge \frac{1}{D}(1 - \frac{1}{2D}) \ge \frac{27}{28}\frac{1}{2 p^{a_p+1}} = \frac{27}{56} p^{-(a_p+1)}$. Since $F(p, a_p + 1)\log p < \epsilon \log p \le \frac{\log p}{\xi t}$ and $-\log(1 - p^{-(a_p+1)}) \le \frac{8}{7} p^{-(a_p+1)}$, summing over $p \le x_2$ yields at most $\frac{64}{27}\frac{\theta(x_2)}{\xi t} \le \frac{64}{27}(1 + \eta)\sqrt{2}/(\sqrt{\xi}\, t)$.
- For $x_2 < p \le \xi$, $-\log(1 - p^{-2}) \le (1 - x_{2,\mathrm{lb}}^{-2})^{-1} p^{-2}$. Integrating $d\theta(u)/(u^2\log u)$ by parts on $(x_2, \xi]$ gives $\sqrt{\xi}\, t \sum_{x_2 < p \le \xi} p^{-2} \le \mathrm{fac}_2\sqrt{2} + \mathrm{aux}$, where the boundary and positive-error Schoenfeld integral terms satisfy:
  - at $x_2$: $\mathrm{fac}_2 \cdot \max(b_{2,a}, b_{2,b})$ with $b_{2,a} = 1.95\cdot 2^{1/4} e^{-21/4}$ (for $x_2 \le Y$) and $b_{2,b} = s h^2 2^{1/4} e^{-(2h - \log 2)/4}$ (for $x_2 > Y$), and Arb certifies $b_{2,b} < b_{2,a}$;
  - at $\xi$: $|E(\xi)|/\xi^{3/2} \le \max(1.95 e^{-21}, s h^2/Y)$;
  - positive integral (only on $u > Y$): at most $\mathrm{schI}_B / h^2 < 0.000523 / h^2 < 0.001$.
  In 384-bit Arb, $\mathrm{aux} = \mathrm{fac}_2 b_{2,a} + \max(1.95 e^{-21}, s h^2/Y) + 0.001 = 0.0131689\ldots < 0.015$.
  Combining both prime ranges gives $\sqrt{\xi}\, t\, R_\sigma \le 4.77962053305\ldots < 4.82$.
- *Bounds on $\log f(\xi)$:* Lemmas 2, 3, and 4 yield $\sqrt{\xi}\, t\, \log f(\xi) \le \beta(1 + 1/21 + 4/21^2) + e^{21/2}\cdot 21/(2(e^{21} - 1)) = 0.04909911175\ldots < 0.05$, and similarly for the lower bound, where the extra Schoenfeld tail plus Lemma 2 Regime B term satisfies $E_{\mathrm{Sch}, 38}/21^2 + s^2 h^4/\sqrt{Y} = 3.310 \times 10^{-6} < 0.01$, yielding $\sqrt{\xi}\, t\, \log f(\xi) \ge -2.1366813898\ldots > -2.2$. Since $R_\sigma > 0$, combining the unrounded 384-bit Arb enclosures gives $|U|\sqrt{\xi}\, t \le \max(2.1366813898\ldots,\; 0.0490991118\ldots + 4.7796205331\ldots) = 4.8287196448\ldots < 4.828720$. $\square$

### Proof of Theorem 1 (Regime A and Regime B Assembly)

Put $r = e^{t/2}$, $s = 1/(8\pi)$, and set $(D, L_*) = (1.95, 1.45)$ in Regime A ($21 \le t \le h$) and $(D, L_*) = (s t^2, s t^2 + d_+)$ in Regime B ($t > h$), so $|E(\xi)| \le D r$ and $|L - \xi| \le L_* r$. Freeze $e_S = D/r$, $e_L = L_*/r$, and $u_* = U_*/(r t)$ at the left endpoint ($t = 21$ in A, $t = h$ in B), and write $m_1 = L_*/(2\sqrt{1 - e_L})$, $m_2 = D/((1 - e_S)t)$.

**One-sided prefactor and Taylor loss bounds** (before multiplying by $t^2$):
- **Loss from $-A_{\mathrm{term}}$ (one-sided):** Since $L = \theta + \Delta > \theta$, we have $\frac{\sqrt{L}}{\theta} > \frac{1}{\sqrt{\theta}}$.
  - In Regime A, $\theta < \xi$, so $\frac{\sqrt{L}}{\theta} - \frac{1}{\sqrt{\xi}} > \frac{1}{\sqrt{\theta}} - \frac{1}{\sqrt{\xi}} > 0$, hence $A_{\mathrm{term}} > 0$ and the loss is $-A_{\mathrm{term}} \le 0$.
  - In Regime B, $\frac{1}{\sqrt{\theta}} - \frac{1}{\sqrt{\xi}} = \frac{\xi - \theta}{\sqrt{\xi\theta}(\sqrt{\xi} + \sqrt{\theta})} \ge -\frac{D r}{2 \xi^{3/2} (1 - e_S)^{3/2}}$, so $-A_{\mathrm{term}} \le \frac{d_+ D}{2 r (1 - e_S)^{3/2}}$.
- **Loss from $|B_{\mathrm{term}}|$:** Multiplying the relative errors $|\sqrt{L/\xi} - 1| \le m_1/r$ and $|\log(\theta)/\log(\xi) - 1| \le m_2/r$ gives $|B_{\mathrm{term}}| \le U_*(m_1 + m_2 + m_1 m_2 / r)/r$.
- **Loss from $C_{\mathrm{term}}$ and $D_{\mathrm{term}}$:** Using $V - \log(1 + V) \le V^2/2$ and $e^U - 1 - U \le e^{|U|} U^2/2$,
  $$
  C_{\mathrm{term}} \le \frac{\sqrt{1 + e_L}\, d_+^2}{2 r (1 - e_S)^2}, \qquad
  D_{\mathrm{term}} \le \frac{\sqrt{1 + e_L}\,(1 + \mathbf{1}_B e_S/t)\, e^{u_*} U_*^2}{2 r t}.
  $$

**Boundary residual bound:** Using $\log x_m < t$ in Regime B,
$$
|B_E(\xi)| t^2 \le t^2\left[\frac{D}{r^2} + \sum_{m=2}^{5} z_m\bigl(B_m^* + \mathbf{1}_B s t^2\bigr) m^{1/(2m)} e^{-\frac{m-1}{2m} t}\right].
$$
**Monotonicity verification:** Retaining the variable $t^2$ inside the Regime B Schoenfeld envelope $D = s t^2$ before combining with exponential decay produces monomials of the form $t^a e^{-b t}$:
- In Regime A, the maximum power-to-decay ratio is $a/b = 8 < 21$ (from $(K_2 - \kappa_4) t^2 e^{-t/4}$).
- In Regime B, the $m = 2$ boundary term carries $t^4 e^{-t/4}$, whose power-to-decay ratio is $a/b = 16 < h = 43.7491\ldots$.
Every variable term therefore strictly decreases on its regime and is maximized at the left endpoint ($t = 21$ for A, $t = h$ for B). Evaluating all terms in 384-bit Arb (unrounded balls, combining $K_2 - \kappa_4 > 0$ before endpoint evaluation) produces the complete budget:

| Contribution to $Q(t)$ upper envelope (display rounded) | Regime A ($21 \le t \le h$) | Regime B ($t > h$) |
| :--- | ---: | ---: |
| $-p_2(1/t)$ | $-5.704145758$ | $-6.797676409$ |
| Third-layer smooth correction $-p_{3,\mathrm{coef}} t e^{-t/6}$ | $0.741379122$ | $0.034846115$ |
| $I_2$ less fourth-layer gain $(K_2 - \kappa_4) t^2 e^{-t/4}$ | $5.973150553$ | $0.087851561$ |
| $I_3$ | $1.130817867$ | $0.002498163$ |
| $H_6$ tail in $J - K$ | $2.199424854$ | $0.004858891$ |
| $I_4$ and $I_5$ | $0.740728291$ | $0.000534075$ |
| Zero truncation $4\beta$ | $0.184765672$ | $0.184765672$ |
| Schoenfeld tail beyond $10^{38}$ ($E_{\mathrm{Sch}, 38}$) | $0.000651090$ | $0.000651090$ |
| Upper-endpoint $E_1$ | $0.025313337$ | $0.000001262$ |
| Schoenfeld integral $\mathrm{schI}_B$ | $0$ | $0.000522283$ |
| Boundary residual $|B_E| t^2$ | $0.002703014$ | $0.000049855$ |
| $J_1$ trivial-zero term | $0.022318396$ | $0.000001112$ |
| Lemma 2 squared error | $0.046175941$ | $0.003510234$ |
| Prefactor and Taylor losses ($-A_{\mathrm{term}}, |B_{\mathrm{term}}|, C_{\mathrm{term}}, D_{\mathrm{term}}$) | $0.067925615$ | $0.000153361$ |
| **Total (unrounded 384-bit Arb)** | **$5.431207993484430\ldots$** | **$-6.477432736064775\ldots$** |

Hence $Q(t) < 5.431208 < 5.44$ on Regime A and $Q(t) < -6.47743273 < 0$ (surplus $> 6.47/t^2$) on Regime B. This completes the proof of Theorem 1. $\square$

---

## 7. Zero-Bracket Cover and Infinite Tail $t \ge 21$

Let
$$
D(t) = (2\sqrt{2} - 2 - \beta) - \frac{K + \beta}{t} + C e^{-t/6} - \frac{5.44}{t^2}.
$$
For each positive zero ordinate $g > 0$ (paired with $-g$) with $r_g = g^2 + 1/4$ and $h_g = gt/2$, the exact conjugate-pair identities (formalized in `ScaledRobin.lean`) give
$$
d_1(g, t) := \frac{2}{r_g} - \frac{2\cos(2h_g)}{r_g} = \frac{4\sin^2 h_g}{r_g} \ge 0,
$$
$$
d_2(g, t) := \frac{2}{r_g} - \frac{2\bigl((g^2 - 1/4)\cos(2h_g) + g\sin(2h_g)\bigr)}{r_g^2} = \frac{(2g\sin h_g - \cos h_g)^2}{r_g^2} \ge 0,
$$
with $\beta - W(t) = \sum_{g > 0} d_1(g, t)$, $\beta - W_2(t) = \sum_{g > 0} d_2(g, t)$, and uniform Lipschitz bounds $|\partial_t d_j(g, t)| \le 2g/r_g$ ($j = 1, 2$). Dropping omitted zeros (all nonnegative) yields, for any finite set $\mathcal{G}$ of distinct positive zero ordinates,
$$
\alpha\bigl(N(e^t)\bigr) \ge D(t) + \sum_{g \in \mathcal{G}} \left(d_1(g, t) + \frac{d_2(g, t)}{t}\right).
$$
1. **Strict monotonicity of $D(t)$ on $[21, \infty)$:** $t^2 D'(t) = (K + \beta) + 10.88/t - (C/6) t^2 e^{-t/6} > (K + \beta) - (C/6)\cdot 21^2 e^{-21/6} > 0$.
2. **Infinite tail $t \ge 40$:** Certified in 384-bit Arb:
   $$
   D(t) \ge D(40) = 0.733308022287975367\ldots > 0.733308 > 0.7301 \qquad \text{for all } t \ge 40.
   $$
3. **Hardy-$Z$ zero brackets, Backlund zero count, and dyadic cover of $[21, 40]$:** `verification/verify_analytic_rh.py` certifies all $2,048$ disjoint $2^{-48}$-wide sign-change brackets of the phase-normalized Hardy $Z$-function on $s = 1/2 + ig$ from `data/witness.json` (SHA-256 `626f8e2f8c0ea9f77cf4c735f931b8c3c73e63b9623999a94f06f9ff023b24d7`, remaining RH mass $0.000869807\ldots$), verifies exact zero completeness up to the final upper endpoint $T = 2565.975270478283846\ldots$ via both FLINT's `zeta_nzeros` and the Backlund formula $N(T) = 1 + \theta(T)/\pi + S(T) = 2,048$ (ruling out missed or multiple zeros below $T$), and evaluates all $1,262$ adjacent dyadic cells partitioning $[21, 40]$ ($205,288$ pair evaluations). The minimum certified cell lower endpoint is
   $$
   \min_{t \in [21, 40]} \alpha\bigl(N(e^t)\bigr) \ge 0.730907670730894347\ldots \ge 0.73090767 > 0.7301
   $$
   (attained at the cell starting at $t = 31.59375$). With Crim's constant $6.18$ on the same cover, the minimum lower endpoint is $0.7301010118\ldots$ (at $t = 25.382080078125$), giving a margin ratio of $798.25\times$ above $0.7301$.
4. **Concavity transfer to all integers $n \ge N(e^{21})$:** For any $a \ge 0$, the ceiling function $H_a(L) := \gamma + \log(\log L - a/\sqrt{L})$ is strictly concave on $L > 0$ whenever $\log L - a/\sqrt{L} > 0$ (formalized in `ScaledRobin.lean` via $H_a''(L) < 0$). On any bounded parameter interval in $[21, \infty)$, only finitely many prime-power increments $(p, k)$ can enter because $F(p, k) \to 0$ in each argument. At any parameter jump (even if multiple increments enter simultaneously), the CA products immediately before and immediately after the jump both maximize the same supporting linear functional $S - \epsilon L$ and are both attained by the inclusive parametrization (one on the preceding plateau, one at the jump), and these products are unbounded as $t \to \infty$ by infinitude of primes. Because every CA product for $t \ge 21$ satisfies $\alpha(N(e^t)) \ge 0.73090767 > 0.7301$, the common supporting line and strict concavity of $H_{0.7301}$ (`supporting_line_transfer_strict` in `ScaledRobin.lean`) yield $\alpha(n) > 0.7301 > A$ for every integer $n \ge N(e^{21})$, with no simplicity assumption on future CA jumps required.

---

## 8. Complete Finite-Certificate Support Inequalities and First-Gap Bridge on $(M, N_{\mathrm{cut}}]$

To close the proof unconditionally on $(M, N_{\mathrm{cut}}]$ (where $N_{\mathrm{cut}} := N(1.4 \times 10^9)$ overlaps $N(e^{21})$), we spell out the complete supporting-line argument for the bundled finite CA chain `data/finite_chain/chain.json` (exact SHA-256 `cb16b03047092a6ee9d3d11f318f3b919637dbf953d2ed608edd64bdf7b51872`), certified in 384-bit Arb by `verification/verify_finite_chain.py`.

### 8.1 Why Sampled CA Products Require Supporting-Line Inequalities

The file `data/finite_chain/chain.json` records **$45,243$ sampled CA nodes** spanning parameters $\xi$ from $67$ through $1,400,000,000$. Across this range, there are **$69,985,473$ first-power prime increments** and **$5,738$ higher-power increments** ($p < 60,000$, $2 \le k < 40$). Because consecutive records in `chain.json` are *sampled* CA products rather than adjacent CA integers, a secant chord joining two sampled nodes $(L_i, S_i)$ and $(L_{i+1}, S_{i+1})$ is generally **not** an upper support for intermediate integers $n \in (N_i, N_{i+1})$. Consecutive-CA chord interpolation alone therefore cannot validate a sampled certificate.

The bridge is closed completely by **single-node supporting-line inequalities**:

- For the $k$-th copy of prime $p$, the gain in $S = \log(\sigma(n)/n)$ is
  $$
  \Delta S(p, k) = \log\left(1 + \frac{p - 1}{p^{k+1} - p}\right) = F(p, k)\log p,
  $$
  while the gain in $L = \log n$ is $\log p$.
- Fix any slope $\epsilon > 0$. Subtracting $\epsilon \log p$ gives net objective gain $(F(p, k) - \epsilon)\log p$. Because $F(p, k)$ is strictly decreasing in $k$, selecting all $(p, k)$ with $F(p, k) \ge \epsilon$ (or any subset including all strict positives $F(p, k) > \epsilon$ and any combination of ties $F(p, k) = \epsilon$) forms primewise initial segments and **globally maximizes $S(n) - \epsilon L(n)$ over all positive integers $n$** (valid even when ties occur).
- Put $H(v) := H_A(v) = \gamma + \log(\log v - A/\sqrt{v})$. For any CA node $i$ with parameter $\xi_i$, log-size $L_i$, divisor log $S_i$, and slope $\epsilon_i = F(\xi_i, 1)$, the supporting line
  $$
  b_i(v) := S_i + \epsilon_i (v - L_i)
  $$
  satisfies $S(n) \le b_i(\log n)$ for **every** integer $n \ge 1$.
- On any sampled interval $[L_i, L_{i+1}]$, if **either** the left supporting line satisfies $H(L_i) > S_i$ and $H(L_{i+1}) > b_i(L_{i+1})$, **or** the right supporting line $b_{i+1}(v) = S_{i+1} + \epsilon_{i+1}(v - L_{i+1})$ satisfies $H(L_{i+1}) > S_{i+1}$ and $H(L_i) > b_{i+1}(L_i)$, then strict concavity of $H$ (`strictConcaveOn_H` in `ScaledRobin.lean`) implies $H(v) > b(v) \ge S(n)$ (equivalently $\alpha(n) > A$) for **every integer $n$ with $\log n \in [L_i, L_{i+1}]$**. Only one supporting node is needed per sampled gap!

### 8.2 Complete Proof of the Exceptional First Gap ($M < n < 67M$)

The predecessor $M = \mathrm{A004490}(30)$ fails the target ($\alpha(M) = 0.71151003145002068155\ldots < A$, with deficit $H_A(L_M) - S_M = -0.000555102366398299\ldots < 0$), and the first node listed in `chain.json` is $67M$ ($\alpha(67M) = 0.74089990296253823565\ldots > A$). Because $M$ fails, the supporting line $b_M(v) = S_M + \epsilon_{67}(v - L_M)$ at slope $\epsilon_{67} = F(67, 1)$ lies slightly above $H_A$ near $M$, so the open interval $M < n < 67M$ requires a dedicated two-case closure:

1. **Integers $n \in (M, 67M)$ not divisible by $M$:** At $\epsilon_{67} = F(67, 1)$, both $M$ and $67M$ maximize $S - \epsilon_{67} L$ (all prime powers dividing $M$ have strictly positive net gain, $(67, 1)$ has net gain $0$, and all other prime powers have strictly negative net gain). Any integer $n$ not divisible by $M$ is missing at least one prime power $(p, k)$ dividing $M$, and hence loses at least the smallest last-copy net gain among primes dividing $M$:
   $$
   \delta_{\mathrm{miss}} := \min_{(p, k) \text{ last in } M} \bigl(\Delta S(p, k) - \epsilon_{67}\log p\bigr) = 0.000760092748415683\ldots
   $$
   Other prime-power changes can only decrease $S - \epsilon_{67} L$ further. Therefore every non-multiple $n$ of $M$ satisfies $S(n) \le b_M(\log n) - \delta_{\mathrm{miss}}$. Evaluating $H_A - (b_M - \delta_{\mathrm{miss}})$ at both endpoints of $[L_M, L_{67M}]$ gives
   - at $M$: $-0.000555102366398299\ldots + 0.000760092748415683\ldots = +0.000204990382017384\ldots > 0$,
   - at $67M$: $+0.00031479470168731\ldots + 0.000760092748415683\ldots = +0.00107488745010299\ldots > 0$.
   By concavity of $H_A$, every non-multiple of $M$ in $(M, 67M)$ satisfies $\alpha(n) > A$.
2. **Multiples $kM \in (M, 67M)$ ($2 \le k \le 66$):**
   - For $k \in \{2, 3, 4, 5, 6\}$, exact 384-bit Arb evaluation verifies $S(kM) < H_A(\log(kM))$ directly (in particular $\alpha(2M) = 0.73525000373051029\ldots > A$).
   - For $7 \le k \le 66$, $\log(kM) \in [\log(7M), \log(67M)]$, and on this subinterval the unmodified supporting line $b_M$ itself lies strictly below $H_A$ at both endpoints:
     $$
     H_A(\log(7M)) - b_M(\log(7M)) = +1.758322270180\ldots \times 10^{-6} > 0,
     $$
     $$
     H_A(\log(67M)) - b_M(\log(67M)) = +3.147947016873\ldots \times 10^{-4} > 0.
     $$
     By concavity of $H_A$, every multiple $kM$ with $7 \le k \le 66$ satisfies $\alpha(kM) > A$.

This closes the entire open interval $M < n < 67M$ unconditionally without presuming the failed endpoint $M$.

### 8.3 Full Certificate Replay, Higher-Power Interleaving, and Analytic Handoff

`verification/verify_finite_chain.py` (driven by the C++17/GMP odd segmented sieve `verification/sieve_products.cpp` with 384-bit mantissas and outward Arb enclosures) independently verifies the entire chain from $\xi = 67$ to $\xi = 1,400,000,000$:

- **Higher-power transitions ($5,738$ total):** Strict comparisons confirm $F(60000, 2) < F(1.4 \times 10^9, 1)$ and $F(2, 40) < F(1.4 \times 10^9, 1)$, excluding all $p \ge 60,000$ for $k \ge 2$ and all $k \ge 40$. Enumerating all active $(p, k)$ yields exactly $5,738$ higher-power transitions. Their slopes are strictly ordered, and binary search against consecutive integer first-power slopes confirms $F(m, 1) > F(p, k) > F(m + 1, 1)$ for every transition (last integer floor $1,399,231,056$), proving that no higher-power slope ties any first-power prime slope.
- **Node and support-inequality tally across all $45,243$ records ($45,242$ consecutive gaps):**
  - Every node matches its certified prime count, higher-power count, and $\lfloor 10^8 \alpha \rfloor$ digits.
  - **$45,238$ left supports** satisfy $H_A(L_{i+1}) > S_i + \epsilon_i (L_{i+1} - L_i)$ strictly.
  - **$2$ right supports** ($\xi = 74 \to 79$ and $\xi = 83 \to 89$) satisfy $H_A(L_i) > S_{i+1} - \epsilon_{i+1} (L_{i+1} - L_i)$ strictly.
  - **$2$ equality-adjacent edges** ($\xi = 109 \to 113$ and $\xi = 113 \to 127$) each add exactly one prime ($113$ and $127$, respectively) and zero higher-power increments, so both endpoints maximize $S - \epsilon L$ at that prime's slope $\epsilon = F(p, 1)$. Strict concavity (`supporting_line_transfer_interior` in `ScaledRobin.lean`) gives strict interior inequality $\alpha(n) > A$ on $(B/113, B)$ and $(B, 127B)$, leaving $n = B = \mathrm{A004490}(46)$ as the **unique equality**.
  - **Minimum certified ordinary slack:** across all $45,240$ ordinary support gaps, the smallest endpoint slack exceeds $3.947100328845943 \times 10^{-8} > 0$.
- **Analytic handoff and overlap beyond $\xi = e^{21}$:** The CA parameter $\xi$ ($t = \log\xi$) is distinct from $L = \log N(\xi)$. Evaluating the higher-power threshold at $\xi = e^{21}$ itself (using $\lfloor e^{21} \rfloor = 1,318,815,734$ for the prime sieve) gives:

| Parameter $\xi$ | First copies | Higher copies | $\log N(\xi)$ | $\alpha(N(\xi))$ |
| :--- | ---: | ---: | ---: | ---: |
| $e^{21}$ | $66,124,777$ | $5,590$ | $1,318,822,130.20698334236\ldots$ | $0.780107022654\ldots$ |
| $1,400,000,000$ | $69,985,473$ | $5,738$ | $1,400,014,719.96237489979\ldots$ | $0.782374549050\ldots$ |

Thus the finite chain extends beyond $N(e^{21})$ by an overlap of **$81,192,589.7553915574\ldots$ in $\log N$**, with terminal log-parameter $\log(1.4 \times 10^9) = 21.059738073567624\ldots > 21$. Combining Section 7 ($n \ge N(e^{21})$) with Section 8 ($M < n \le N_{\mathrm{cut}}$) completes the proof of Theorem 2 for all integers $n > M$, with unique equality at $n = B$.

### 8.4 Hostile Negative Controls

Both verification scripts enforce strict hostile negative controls:
- `verification/verify_analytic_rh.py` rejects all $5 / 5$ hostile controls: (1) old Buthe v2 $1423$ endpoint at $x = 1426.9$ under $1.95$, (2) corrupted zero bracket ($k + 1$) and omitted interior zero under Backlund count, (3) missing dyadic cover cell via exact tick continuity, (4) overclaimed target $0.7310$ under $C_{\mathrm{rem}} = 5.44$, and (5) weakened Crim constant $6.18$ against target $0.7305$ (whereas $5.44$ certifies $> 0.73090767$).
- `verification/verify_finite_chain.py` independently rejects a corrupted prime count at $\xi = 67$ and a mutated $\lfloor 10^8\alpha \rfloor$ digit at $\xi = 113$. $\square$

---

## References

1. J. Buthe, *An analytic method for bounding $\psi(x)$*, Math. Comp. 87 (2018), 1991-2009 (`arXiv:1511.02032v1` and `arXiv:1511.02032v2`).
2. J. Crim, *Effective bounds on the sum-of-divisors function under the Riemann Hypothesis*, Hexagon, `https://hexagonmath.org/2611.00182v1` (PDF `https://hexagonmath.org/pdf/2611.00182v1`, 11 November 2026).
3. H. Davenport, *Multiplicative Number Theory*, 3rd ed., Springer GTM 74, 2000.
4. H. M. Edwards, *Riemann's Zeta Function*, Academic Press, 1974.
5. G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, Oxford Univ. Press.
6. A. E. Ingham, *The Distribution of Prime Numbers*, Cambridge Univ. Press, 1932, Theorem 28.
7. D. R. Johnston, *Improving bounds on prime counting functions by partial verification of the Riemann hypothesis*, `https://arxiv.org/pdf/2109.02249`.
8. J.-L. Nicolas, *Petites valeurs de la fonction d'Euler*, J. Number Theory 17 (1983), 375-388; and *On Robin's inequality*, Ramanujan J. 57 (2022), 1159-1180.
9. G. Robin, *Grandes valeurs de la fonction somme des diviseurs et hypothese de Riemann*, J. Math. Pures Appl. 63 (1984), 187-213.
10. J. B. Rosser and L. Schoenfeld, *Approximate formulas for some functions of prime numbers*, Illinois J. Math. 6 (1962), 64-94.
11. L. Schoenfeld, *Sharper bounds for the Chebyshev functions $\theta(x)$ and $\psi(x)$. II*, Math. Comp. 30 (1976), 337-360.
12. `teddytennant`, *Counterexample $x = 1426.9$ to Buthe eq. (1.6) on $[1423, 10^{19}]$*, `teorth/IEANTN` Issue #283, `https://github.com/teorth/IEANTN/issues/283` (27 November 2026).
