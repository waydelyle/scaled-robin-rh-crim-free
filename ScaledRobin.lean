module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Scaled Robin Algebraic Reduction (Lean 4.36.0 + Mathlib)

Machine-checked proofs (standard Lean foundations only: `propext`, `Classical.choice`, `Quot.sound`) of:
1. Exact conjugate-pair zero-deficit algebraic identities, nonnegativity, derivative formulas,
   and Lipschitz bounds for `d1(g, t)` and `d2(g, t)` used in the dyadic cover of `[21, 40]`.
2. Exact second-derivative negativity `H_a''(L) < 0`, strict concavity of `H_a(L)` on `[L1, L2]`,
   the strict equivalence `a < alpha(L, S) <-> S < H_a(L)`, and abstract supporting-line transfer
   theorems (strict endpoint case and weak-endpoint interior strictness case) for
   `H_a(L) = gamma + log (log L - a / sqrt L)` and `alpha(L, S) = sqrt L * (log L - exp (S - gamma))`.

Scope: This module formalizes the algebraic deficit identities, derivative bounds, strict
concavity, and abstract supporting-line transfer on real variables (18 theorems and 12 auxiliary
lemmas). The explicit formula, 384-bit Arb remainder certificates, Hardy-Z zero sign brackets,
Backlund zero count, dyadic cover, monotone tail, and finite colossally abundant chain support
bridge are certified outside Lean in `verification/`.
-/

@[expose] public section

namespace ScaledRobin

open Real Set

/-! ## Part 1: Conjugate-Pair Zero-Deficit Identities and Lipschitz Bounds -/

noncomputable def r_g (g : ℝ) : ℝ := g ^ 2 + 1 / 4

noncomputable def d1 (g t : ℝ) : ℝ :=
  4 * (Real.sin (g * t / 2)) ^ 2 / r_g g

noncomputable def d2 (g t : ℝ) : ℝ :=
  (2 * g * Real.sin (g * t / 2) - Real.cos (g * t / 2)) ^ 2 / (r_g g) ^ 2

lemma r_g_pos (g : ℝ) : 0 < r_g g := by
  unfold r_g
  positivity

lemma r_g_ne_zero (g : ℝ) : r_g g ≠ 0 :=
  ne_of_gt (r_g_pos g)

/-- Nonnegativity of the first conjugate-pair zero deficit `d1`. -/
theorem d1_nonneg (g h : ℝ) : 0 ≤ 4 * (Real.sin h) ^ 2 / r_g g := by
  have hr : 0 < r_g g := r_g_pos g
  positivity

/-- Nonnegativity of the second conjugate-pair zero deficit `d2`. -/
theorem d2_nonneg (g h : ℝ) : 0 ≤ (2 * g * Real.sin h - Real.cos h) ^ 2 / (r_g g) ^ 2 := by
  have hr : 0 < r_g g := r_g_pos g
  positivity

/-- Exact trigonometric identity for the first conjugate-pair zero deficit `d1`. -/
theorem d1_identity (g h : ℝ) :
    2 / r_g g - 2 * Real.cos (2 * h) / r_g g = 4 * (Real.sin h) ^ 2 / r_g g := by
  have hr : r_g g ≠ 0 := r_g_ne_zero g
  rw [Real.cos_two_mul']
  have hsc : (Real.sin h) ^ 2 + (Real.cos h) ^ 2 = 1 := Real.sin_sq_add_cos_sq h
  field_simp [hr]
  nlinarith [hsc]

/-- Exact trigonometric identity for the second conjugate-pair zero deficit `d2`. -/
theorem d2_identity (g h : ℝ) :
    2 / r_g g - 2 * ((g ^ 2 - 1 / 4) * Real.cos (2 * h) + g * Real.sin (2 * h)) / (r_g g) ^ 2 =
      (2 * g * Real.sin h - Real.cos h) ^ 2 / (r_g g) ^ 2 := by
  have hr : r_g g ≠ 0 := r_g_ne_zero g
  rw [Real.cos_two_mul, Real.sin_two_mul]
  have hsc : (Real.sin h) ^ 2 + (Real.cos h) ^ 2 = 1 := Real.sin_sq_add_cos_sq h
  unfold r_g at hr ⊢
  field_simp [hr]
  nlinarith [hsc]

/-- Closed cosine form of `d1(g, t)`. -/
lemma d1_eq_cos (g t : ℝ) :
    d1 g t = 2 / r_g g - 2 * Real.cos (g * t) / r_g g := by
  unfold d1
  have h2 : 2 * (g * t / 2) = g * t := by ring
  have hid := d1_identity g (g * t / 2)
  rw [h2] at hid
  exact hid.symm

/-- Closed trigonometric form of `d2(g, t)`. -/
lemma d2_eq_trig (g t : ℝ) :
    d2 g t = 2 / r_g g - 2 * ((g ^ 2 - 1 / 4) * Real.cos (g * t) + g * Real.sin (g * t)) / (r_g g) ^ 2 := by
  unfold d2
  have h2 : 2 * (g * t / 2) = g * t := by ring
  have hid := d2_identity g (g * t / 2)
  rw [h2] at hid
  exact hid.symm

/-- Exact derivative of `d1(g, t)` with respect to `t`. -/
theorem hasDerivAt_d1 (g t : ℝ) :
    HasDerivAt (d1 g) (2 * g * Real.sin (g * t) / r_g g) t := by
  have hfn : d1 g = fun x => 2 / r_g g - 2 * Real.cos (g * x) / r_g g := by
    funext x
    exact d1_eq_cos g x
  rw [hfn]
  have hlin : HasDerivAt (fun x => g * x) g t := by
    simpa using (hasDerivAt_id t).const_mul g
  have hcos : HasDerivAt (fun x => Real.cos (g * x)) (-Real.sin (g * t) * g) t :=
    (Real.hasDerivAt_cos (g * t)).comp t hlin
  have hsub := ((hasDerivAt_const t (2 / r_g g)).sub ((hcos.const_mul 2).div_const (r_g g)))
  convert hsub using 1
  ring

/-- Exact derivative of `d2(g, t)` with respect to `t`. -/
theorem hasDerivAt_d2 (g t : ℝ) :
    HasDerivAt (d2 g)
      (2 * g * ((g ^ 2 - 1 / 4) * Real.sin (g * t) - g * Real.cos (g * t)) / (r_g g) ^ 2) t := by
  have hfn :
      d2 g = fun x =>
        2 / r_g g - 2 * ((g ^ 2 - 1 / 4) * Real.cos (g * x) + g * Real.sin (g * x)) / (r_g g) ^ 2 := by
    funext x
    exact d2_eq_trig g x
  rw [hfn]
  have hlin : HasDerivAt (fun x => g * x) g t := by
    simpa using (hasDerivAt_id t).const_mul g
  have hcos : HasDerivAt (fun x => Real.cos (g * x)) (-Real.sin (g * t) * g) t :=
    (Real.hasDerivAt_cos (g * t)).comp t hlin
  have hsin : HasDerivAt (fun x => Real.sin (g * x)) (Real.cos (g * t) * g) t :=
    (Real.hasDerivAt_sin (g * t)).comp t hlin
  have hcomb := (hcos.const_mul (g ^ 2 - 1 / 4)).add (hsin.const_mul g)
  have hsub := (hasDerivAt_const t (2 / r_g g)).sub ((hcomb.const_mul 2).div_const ((r_g g) ^ 2))
  convert hsub using 1
  ring

/-- Uniform derivative bound `|d1'(g, t)| <= 2*|g| / r_g`. -/
theorem abs_deriv_d1_le (g t : ℝ) :
    |2 * g * Real.sin (g * t) / r_g g| ≤ 2 * |g| / r_g g := by
  have hr : 0 < r_g g := r_g_pos g
  rw [abs_div, abs_of_pos hr, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    2 * |g| * |Real.sin (g * t)| / r_g g ≤ 2 * |g| * 1 / r_g g := by
      gcongr
      exact Real.abs_sin_le_one (g * t)
    _ = 2 * |g| / r_g g := by ring

/-- Uniform derivative bound `|d2'(g, t)| <= 2*|g| / r_g`. -/
theorem abs_deriv_d2_le (g t : ℝ) :
    |2 * g * ((g ^ 2 - 1 / 4) * Real.sin (g * t) - g * Real.cos (g * t)) / (r_g g) ^ 2| ≤
      2 * |g| / r_g g := by
  have hr : 0 < r_g g := r_g_pos g
  have hr2 : 0 < (r_g g) ^ 2 := sq_pos_of_pos hr
  have hcs :
      |((g ^ 2 - 1 / 4) * Real.sin (g * t) - g * Real.cos (g * t))| ≤ r_g g := by
    have hsq :
        ((g ^ 2 - 1 / 4) * Real.sin (g * t) - g * Real.cos (g * t)) ^ 2 ≤ (r_g g) ^ 2 := by
      have hsc : (Real.sin (g * t)) ^ 2 + (Real.cos (g * t)) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq (g * t)
      have hid :
          ((g ^ 2 - 1 / 4) * Real.sin (g * t) - g * Real.cos (g * t)) ^ 2 +
            ((g ^ 2 - 1 / 4) * Real.cos (g * t) + g * Real.sin (g * t)) ^ 2 =
            (r_g g) ^ 2 * ((Real.sin (g * t)) ^ 2 + (Real.cos (g * t)) ^ 2) := by
        unfold r_g
        ring
      have hnonneg :
          0 ≤ ((g ^ 2 - 1 / 4) * Real.cos (g * t) + g * Real.sin (g * t)) ^ 2 := sq_nonneg _
      nlinarith [hid, hsc, hnonneg]
    exact abs_le_of_sq_le_sq hsq (le_of_lt hr)
  rw [abs_div, abs_of_pos hr2, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    2 * |g| * |(g ^ 2 - 1 / 4) * Real.sin (g * t) - g * Real.cos (g * t)| / (r_g g) ^ 2
        ≤ 2 * |g| * r_g g / (r_g g) ^ 2 := by gcongr
    _ = 2 * |g| / r_g g := by
        field_simp [ne_of_gt hr]

/-- Cell Lipschitz lower bound for `d1(g, t)` from midpoint evaluation `d1(g, c)`. -/
theorem d1_cell_lower (g c t : ℝ) :
    d1 g c - (2 * |g| / r_g g) * |t - c| ≤ d1 g t := by
  have hlip : |d1 g t - d1 g c| ≤ (2 * |g| / r_g g) * |t - c| := by
    have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := d1 g) (s := Set.univ)
      (f' := fun x => 2 * g * Real.sin (g * x) / r_g g)
      (C := 2 * |g| / r_g g)
      (fun x _ => (hasDerivAt_d1 g x).hasDerivWithinAt)
      (fun x _ => by rw [Real.norm_eq_abs]; exact abs_deriv_d1_le g x)
      convex_univ (mem_univ c) (mem_univ t)
    simpa [Real.norm_eq_abs] using hnorm
  linarith [(abs_le.mp hlip).1]

/-- Cell Lipschitz lower bound for `d2(g, t)` from midpoint evaluation `d2(g, c)`. -/
theorem d2_cell_lower (g c t : ℝ) :
    d2 g c - (2 * |g| / r_g g) * |t - c| ≤ d2 g t := by
  have hlip : |d2 g t - d2 g c| ≤ (2 * |g| / r_g g) * |t - c| := by
    have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := d2 g) (s := Set.univ)
      (f' := fun x => 2 * g * ((g ^ 2 - 1 / 4) * Real.sin (g * x) - g * Real.cos (g * x)) / (r_g g) ^ 2)
      (C := 2 * |g| / r_g g)
      (fun x _ => (hasDerivAt_d2 g x).hasDerivWithinAt)
      (fun x _ => by rw [Real.norm_eq_abs]; exact abs_deriv_d2_le g x)
      convex_univ (mem_univ c) (mem_univ t)
    simpa [Real.norm_eq_abs] using hnorm
  linarith [(abs_le.mp hlip).1]

/-! ## Part 2: Strict Concavity and Supporting-Line Transfer for `H_a(L)` -/

noncomputable def u (a L : ℝ) : ℝ :=
  Real.log L - a / Real.sqrt L

noncomputable def u' (a L : ℝ) : ℝ :=
  1 / L + a / (2 * L * Real.sqrt L)

noncomputable def u'' (a L : ℝ) : ℝ :=
  -(1 / L ^ 2 + 3 * a / (4 * L ^ 2 * Real.sqrt L))

/-- Scaled Robin ceiling `H_a(L) = gamma + log(log L - a / sqrt L)`. -/
noncomputable def H (a L : ℝ) : ℝ :=
  Real.eulerMascheroniConstant + Real.log (u a L)

noncomputable def H' (a L : ℝ) : ℝ :=
  u' a L / u a L

noncomputable def H'' (a L : ℝ) : ℝ :=
  (u'' a L * u a L - (u' a L) ^ 2) / (u a L) ^ 2

/-- Scaled Robin score `alpha(L, S) = sqrt L * (log L - exp(S - gamma))`. -/
noncomputable def alpha (L S : ℝ) : ℝ :=
  Real.sqrt L * (Real.log L - Real.exp (S - Real.eulerMascheroniConstant))

lemma rpow_neg_half_eq_inv_sqrt {L : ℝ} (hL : 0 < L) :
    L ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt L := by
  rw [Real.rpow_neg (le_of_lt hL), Real.sqrt_eq_rpow, ← one_div]

lemma rpow_neg_three_halves_eq {L : ℝ} (hL : 0 < L) :
    L ^ (-(3 / 2 : ℝ)) = 1 / (L * Real.sqrt L) := by
  have h1 : (-(3 / 2 : ℝ)) = (-1 : ℝ) + (-(1 / 2 : ℝ)) := by norm_num
  rw [h1, Real.rpow_add hL, Real.rpow_neg_one, rpow_neg_half_eq_inv_sqrt hL]
  ring

lemma rpow_neg_five_halves_eq {L : ℝ} (hL : 0 < L) :
    L ^ (-(5 / 2 : ℝ)) = 1 / (L ^ 2 * Real.sqrt L) := by
  have h1 : (-(5 / 2 : ℝ)) = (-2 : ℝ) + (-(1 / 2 : ℝ)) := by norm_num
  rw [h1, Real.rpow_add hL, Real.rpow_neg (le_of_lt hL), Real.rpow_two,
    rpow_neg_half_eq_inv_sqrt hL]
  ring

lemma hasDerivAt_inv_sqrt {L : ℝ} (hL : 0 < L) :
    HasDerivAt (fun x => 1 / Real.sqrt x) (-(1 / (2 * L * Real.sqrt L))) L := by
  have hpow :
      HasDerivAt (fun x : ℝ => x ^ (-(1 / 2 : ℝ)))
        ((-(1 / 2 : ℝ)) * L ^ (-(1 / 2 : ℝ) - 1)) L :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hL))
  have heq : (fun x : ℝ => 1 / Real.sqrt x) =ᶠ[nhds L] (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) := by
    filter_upwards [lt_mem_nhds hL] with x hx
    exact (rpow_neg_half_eq_inv_sqrt hx).symm
  have h' : HasDerivAt (fun x : ℝ => 1 / Real.sqrt x)
      ((-(1 / 2 : ℝ)) * L ^ (-(1 / 2 : ℝ) - 1)) L :=
    hpow.congr_of_eventuallyEq heq
  convert h' using 1
  have h3 : (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) := by norm_num
  rw [h3, rpow_neg_three_halves_eq hL]
  ring

lemma hasDerivAt_inv_mul_sqrt {L : ℝ} (hL : 0 < L) :
    HasDerivAt (fun x => 1 / (x * Real.sqrt x)) (-(3 / (2 * L ^ 2 * Real.sqrt L))) L := by
  have hpow :
      HasDerivAt (fun x : ℝ => x ^ (-(3 / 2 : ℝ)))
        ((-(3 / 2 : ℝ)) * L ^ (-(3 / 2 : ℝ) - 1)) L :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hL))
  have heq :
      (fun x : ℝ => 1 / (x * Real.sqrt x)) =ᶠ[nhds L] (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) := by
    filter_upwards [lt_mem_nhds hL] with x hx
    exact (rpow_neg_three_halves_eq hx).symm
  have h' : HasDerivAt (fun x : ℝ => 1 / (x * Real.sqrt x))
      ((-(3 / 2 : ℝ)) * L ^ (-(3 / 2 : ℝ) - 1)) L :=
    hpow.congr_of_eventuallyEq heq
  convert h' using 1
  have h5 : (-(3 / 2 : ℝ) - 1) = -(5 / 2 : ℝ) := by norm_num
  rw [h5, rpow_neg_five_halves_eq hL]
  ring

lemma hasDerivAt_u (a : ℝ) {L : ℝ} (hL : 0 < L) :
    HasDerivAt (u a) (u' a L) L := by
  have hfn : u a = fun x => Real.log x - a * (1 / Real.sqrt x) := by
    funext x
    unfold u
    ring
  rw [hfn]
  have hlog : HasDerivAt Real.log L⁻¹ L := Real.hasDerivAt_log (ne_of_gt hL)
  have hsq : HasDerivAt (fun x => a * (1 / Real.sqrt x)) (a * (-(1 / (2 * L * Real.sqrt L)))) L :=
    (hasDerivAt_inv_sqrt hL).const_mul a
  convert hlog.sub hsq using 1
  unfold u'
  field_simp [ne_of_gt hL, ne_of_gt (Real.sqrt_pos.mpr hL)]
  ring

lemma hasDerivAt_u' (a : ℝ) {L : ℝ} (hL : 0 < L) :
    HasDerivAt (u' a) (u'' a L) L := by
  have hfn : u' a = fun x => x⁻¹ + (a / 2) * (1 / (x * Real.sqrt x)) := by
    funext x
    unfold u'
    ring
  rw [hfn]
  have hinv : HasDerivAt (fun x : ℝ => x⁻¹) (-(L ^ 2)⁻¹) L :=
    hasDerivAt_inv (ne_of_gt hL)
  have hsq :
      HasDerivAt (fun x => (a / 2) * (1 / (x * Real.sqrt x)))
        ((a / 2) * (-(3 / (2 * L ^ 2 * Real.sqrt L)))) L :=
    (hasDerivAt_inv_mul_sqrt hL).const_mul (a / 2)
  convert hinv.add hsq using 1
  unfold u''
  field_simp [ne_of_gt hL, ne_of_gt (Real.sqrt_pos.mpr hL)]
  ring

lemma u_pos_of_le {a L1 L : ℝ} (ha : 0 ≤ a) (hL1 : 0 < L1) (h1 : L1 ≤ L) (hu1 : 0 < u a L1) :
    0 < u a L := by
  have hL : 0 < L := lt_of_lt_of_le hL1 h1
  have hlog : Real.log L1 ≤ Real.log L := Real.log_le_log hL1 h1
  have hsq : Real.sqrt L1 ≤ Real.sqrt L := Real.sqrt_le_sqrt h1
  have hdiv : a / Real.sqrt L ≤ a / Real.sqrt L1 :=
    div_le_div_of_nonneg_left ha (Real.sqrt_pos.mpr hL1) hsq
  unfold u at hu1 ⊢
  linarith

/-- First derivative of `H_a(L)`. -/
theorem hasDerivAt_H (a : ℝ) {L : ℝ} (hL : 0 < L) (hu : 0 < u a L) :
    HasDerivAt (H a) (H' a L) L := by
  have hlog : HasDerivAt (fun x => Real.log (u a x)) (u' a L / u a L) L :=
    (hasDerivAt_u a hL).log (ne_of_gt hu)
  have hadd : HasDerivAt (fun x => Real.eulerMascheroniConstant + Real.log (u a x))
      (0 + u' a L / u a L) L :=
    (hasDerivAt_const L Real.eulerMascheroniConstant).add hlog
  rw [zero_add] at hadd
  exact hadd

/-- Second derivative of `H_a(L)`. -/
theorem hasDerivAt_H' (a : ℝ) {L : ℝ} (hL : 0 < L) (hu : 0 < u a L) :
    HasDerivAt (H' a) (H'' a L) L := by
  have hdiv : HasDerivAt (fun x => u' a x / u a x)
      ((u'' a L * u a L - u' a L * u' a L) / (u a L) ^ 2) L :=
    (hasDerivAt_u' a hL).div (hasDerivAt_u a hL) (ne_of_gt hu)
  have hfn : H' a = fun x => u' a x / u a x := rfl
  have hval : (u'' a L * u a L - u' a L * u' a L) / (u a L) ^ 2 = H'' a L := by
    unfold H''
    ring
  rw [hfn, ← hval]
  exact hdiv

/-- Strict negativity of the second derivative `H_a''(L) < 0` on `L > 0, a >= 0, u(a, L) > 0`. -/
theorem H_second_deriv_neg {a L : ℝ} (ha : 0 ≤ a) (hL : 0 < L) (hu : 0 < u a L) :
    H'' a L < 0 := by
  unfold H''
  have hu2 : 0 < (u a L) ^ 2 := sq_pos_of_pos hu
  have hsqrt : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hu''_neg : u'' a L < 0 := by
    unfold u''
    have h1 : 0 < 1 / L ^ 2 := by positivity
    have h2 : 0 ≤ 3 * a / (4 * L ^ 2 * Real.sqrt L) := by positivity
    linarith
  have hnum : u'' a L * u a L - (u' a L) ^ 2 < 0 := by
    have hprod : u'' a L * u a L < 0 := mul_neg_of_neg_of_pos hu''_neg hu
    have hsq : 0 ≤ (u' a L) ^ 2 := sq_nonneg _
    linarith
  exact div_neg_of_neg_of_pos hnum hu2

/-- `H_a'` is strictly decreasing on `[L1, L2]`. -/
theorem strictAntiOn_H' {a L1 L2 : ℝ} (ha : 0 ≤ a) (hL1 : 0 < L1) (hu1 : 0 < u a L1) :
    StrictAntiOn (H' a) (Icc L1 L2) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc L1 L2)
  · intro x hx
    have hLx : 0 < x := lt_of_lt_of_le hL1 hx.1
    have hux : 0 < u a x := u_pos_of_le ha hL1 hx.1 hu1
    exact (hasDerivAt_H' a hLx hux).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hLx : 0 < x := lt_trans hL1 hx.1
    have hux : 0 < u a x := u_pos_of_le ha hL1 (le_of_lt hx.1) hu1
    rw [(hasDerivAt_H' a hLx hux).deriv]
    exact H_second_deriv_neg ha hLx hux

/-- Strict concavity of `H_a(L) = gamma + log(log L - a / sqrt L)` on `[L1, L2]`. -/
theorem strictConcaveOn_H {a L1 L2 : ℝ} (ha : 0 ≤ a) (hL1 : 0 < L1) (hu1 : 0 < u a L1) :
    StrictConcaveOn ℝ (Icc L1 L2) (H a) := by
  refine ⟨convex_Icc L1 L2, ?_⟩
  intro x hx y hy hxy p q hp hq hpq
  have hanti := strictAntiOn_H' (a := a) (L1 := L1) (L2 := L2) ha hL1 hu1
  have hcont : ContinuousOn (H a) (Icc L1 L2) := fun z hz =>
    (hasDerivAt_H a (lt_of_lt_of_le hL1 hz.1) (u_pos_of_le ha hL1 hz.1 hu1)).continuousAt.continuousWithinAt
  have hmain : ∀ {u0 v0 : ℝ}, u0 ∈ Icc L1 L2 → v0 ∈ Icc L1 L2 → u0 < v0 →
      ∀ {t1 t2 : ℝ}, 0 < t1 → 0 < t2 → t1 + t2 = 1 →
      t1 * H a u0 + t2 * H a v0 < H a (t1 * u0 + t2 * v0) := by
    intro u0 v0 hu0 hv0 huv t1 t2 ht1 ht2 ht12
    set z := t1 * u0 + t2 * v0
    have huz : u0 < z := by
      have : z - u0 = t2 * (v0 - u0) := by
        dsimp [z]
        have ht1' : t1 = 1 - t2 := by linarith
        rw [ht1']; ring
      have : 0 < t2 * (v0 - u0) := mul_pos ht2 (sub_pos.mpr huv)
      linarith
    have hzv : z < v0 := by
      have : v0 - z = t1 * (v0 - u0) := by
        dsimp [z]
        have ht2' : t2 = 1 - t1 := by linarith
        rw [ht2']; ring
      have : 0 < t1 * (v0 - u0) := mul_pos ht1 (sub_pos.mpr huv)
      linarith
    have hz_mem : z ∈ Icc L1 L2 := ⟨by linarith [hu0.1], by linarith [hv0.2]⟩
    have h1 : ∃ c1 ∈ Ioo u0 z, H' a c1 = (H a z - H a u0) / (z - u0) :=
      exists_hasDerivAt_eq_slope (H a) (H' a) huz
        (hcont.mono (Icc_subset_Icc hu0.1 hz_mem.2))
        (fun w hw => hasDerivAt_H a (lt_of_lt_of_le hL1 (le_trans hu0.1 (le_of_lt hw.1)))
          (u_pos_of_le ha hL1 (le_trans hu0.1 (le_of_lt hw.1)) hu1))
    have h2 : ∃ c2 ∈ Ioo z v0, H' a c2 = (H a v0 - H a z) / (v0 - z) :=
      exists_hasDerivAt_eq_slope (H a) (H' a) hzv
        (hcont.mono (Icc_subset_Icc hz_mem.1 hv0.2))
        (fun w hw => hasDerivAt_H a (lt_of_lt_of_le hL1 (le_trans hz_mem.1 (le_of_lt hw.1)))
          (u_pos_of_le ha hL1 (le_trans hz_mem.1 (le_of_lt hw.1)) hu1))
    rcases h1 with ⟨c1, hc1, hc1eq⟩
    rcases h2 with ⟨c2, hc2, hc2eq⟩
    have hc1_mem : c1 ∈ Icc L1 L2 :=
      ⟨le_trans hu0.1 (le_of_lt hc1.1), le_trans (le_of_lt hc1.2) hz_mem.2⟩
    have hc2_mem : c2 ∈ Icc L1 L2 :=
      ⟨le_trans hz_mem.1 (le_of_lt hc2.1), le_trans (le_of_lt hc2.2) hv0.2⟩
    have hslope : (H a v0 - H a z) / (v0 - z) < (H a z - H a u0) / (z - u0) := by
      rw [← hc1eq, ← hc2eq]
      exact hanti hc1_mem hc2_mem (lt_trans hc1.2 hc2.1)
    have hzu_pos : 0 < z - u0 := sub_pos.mpr huz
    have hvz_pos : 0 < v0 - z := sub_pos.mpr hzv
    have hmul : (H a v0 - H a z) * (z - u0) < (H a z - H a u0) * (v0 - z) :=
      (div_lt_div_iff₀ hvz_pos hzu_pos).mp hslope
    have hzu_eq : z - u0 = t2 * (v0 - u0) := by
      dsimp [z]
      have ht1' : t1 = 1 - t2 := by linarith
      rw [ht1']; ring
    have hvz_eq : v0 - z = t1 * (v0 - u0) := by
      dsimp [z]
      have ht2' : t2 = 1 - t1 := by linarith
      rw [ht2']; ring
    rw [hzu_eq, hvz_eq] at hmul
    have hvupos : 0 < v0 - u0 := sub_pos.mpr huv
    have hmul' : (H a v0 - H a z) * t2 < (H a z - H a u0) * t1 := by
      have hfac : ((H a v0 - H a z) * t2) * (v0 - u0) < ((H a z - H a u0) * t1) * (v0 - u0) := by
        linarith
      exact lt_of_mul_lt_mul_right hfac (le_of_lt hvupos)
    have hsum : t1 * H a u0 + t2 * H a v0 < (t1 + t2) * H a z := by linarith
    rw [ht12, one_mul] at hsum
    exact hsum
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · simpa [smul_eq_mul] using hmain hx hy hlt hp hq hpq
  · have := hmain hy hx hgt hq hp (by linarith)
    simpa [smul_eq_mul, add_comm] using this

/-- Equivalence between `S < H_a(L)` and `alpha(L, S) > a`. -/
theorem alpha_gt_iff_lt_H {a L S : ℝ} (hL : 0 < L) (hu : 0 < u a L) :
    a < alpha L S ↔ S < H a L := by
  unfold u at hu
  unfold alpha H u
  have hsqrt : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  constructor
  · intro h
    have h1 : Real.exp (S - Real.eulerMascheroniConstant) < Real.log L - a / Real.sqrt L := by
      have hdiv : a / Real.sqrt L < Real.log L - Real.exp (S - Real.eulerMascheroniConstant) := by
        rw [div_lt_iff₀ hsqrt]
        linarith
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos _) h1
    rw [Real.log_exp] at hlog
    linarith
  · intro h
    have hsub : S - Real.eulerMascheroniConstant < Real.log (Real.log L - a / Real.sqrt L) := by
      linarith
    have hexp := Real.exp_lt_exp.mpr hsub
    rw [Real.exp_log hu] at hexp
    have hdiv : a / Real.sqrt L < Real.log L - Real.exp (S - Real.eulerMascheroniConstant) := by
      linarith
    rw [div_lt_iff₀ hsqrt] at hdiv
    linarith

/--
Supporting-line transfer theorem (strict endpoint case):
If two endpoints `(L1, S1)` and `(L2, S2)` both lie strictly below the ceiling `H_a`,
then every point `(L, Sn)` with `L in [L1, L2]` dominated by a common supporting line
of slope `eps` through `(L1, S1)` and `(L2, S2)` satisfies `Sn < H_a(L)` and `alpha(L, Sn) > a`.
-/
theorem supporting_line_transfer_strict
    {a L1 L2 S1 S2 L Sn eps : ℝ}
    (ha : 0 ≤ a) (hL1 : 0 < L1) (h12 : L1 < L2) (hu1 : 0 < u a L1)
    (hS1 : S1 < H a L1) (hS2 : S2 < H a L2)
    (hL : L ∈ Icc L1 L2)
    (hsup1 : Sn - eps * L ≤ S1 - eps * L1)
    (hsup2 : Sn - eps * L ≤ S2 - eps * L2) :
    Sn < H a L ∧ a < alpha L Sn := by
  have hconc : ConcaveOn ℝ (Icc L1 L2) (H a) :=
    (strictConcaveOn_H ha hL1 hu1).concaveOn
  set lam : ℝ := (L - L1) / (L2 - L1)
  have hden : 0 < L2 - L1 := sub_pos.mpr h12
  have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hL.1) (le_of_lt hden)
  have hlam1 : lam ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hL.2 L1)
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
  have hLcomb : (1 - lam) * L1 + lam * L2 = L := by
    dsimp [lam]
    field_simp [ne_of_gt hden]
    ring
  have hSn_le : Sn ≤ (1 - lam) * S1 + lam * S2 := by
    have h1 := mul_le_mul_of_nonneg_left hsup1 h1lam
    have h2 := mul_le_mul_of_nonneg_left hsup2 hlam0
    have hadd : (1 - lam) * (Sn - eps * L) + lam * (Sn - eps * L) ≤
        (1 - lam) * (S1 - eps * L1) + lam * (S2 - eps * L2) := add_le_add h1 h2
    have hlhs : (1 - lam) * (Sn - eps * L) + lam * (Sn - eps * L) = Sn - eps * L := by ring
    have hrhs : (1 - lam) * (S1 - eps * L1) + lam * (S2 - eps * L2) =
        (1 - lam) * S1 + lam * S2 - eps * ((1 - lam) * L1 + lam * L2) := by ring
    rw [hlhs, hrhs, hLcomb] at hadd
    linarith
  have hS_lt : (1 - lam) * S1 + lam * S2 < (1 - lam) * H a L1 + lam * H a L2 := by
    rcases eq_or_lt_of_le hlam0 with h0 | hpos
    · rw [← h0]
      linarith
    · rcases eq_or_lt_of_le h1lam with h0' | hpos'
      · have hlam_eq : lam = 1 := by linarith
        rw [hlam_eq]
        linarith
      · nlinarith
  have hH_le : (1 - lam) * H a L1 + lam * H a L2 ≤ H a L := by
    have hcv := hconc.2 ⟨le_refl L1, le_of_lt h12⟩ ⟨le_of_lt h12, le_refl L2⟩ h1lam hlam0 (by ring)
    simpa [smul_eq_mul, hLcomb] using hcv
  have hSn_lt : Sn < H a L := lt_of_le_of_lt hSn_le (lt_of_lt_of_le hS_lt hH_le)
  have hLx : 0 < L := lt_of_lt_of_le hL1 hL.1
  have hux : 0 < u a L := u_pos_of_le ha hL1 hL.1 hu1
  exact ⟨hSn_lt, (alpha_gt_iff_lt_H hLx hux).mpr hSn_lt⟩

/--
Supporting-line transfer theorem (interior strictness even under endpoint equality):
If `S1 <= H_a(L1)` and `S2 <= H_a(L2)` (e.g., at the unique equality case `n = B`),
then every strictly interior point `L in (L1, L2)` dominated by the supporting line
satisfies the strict inequality `Sn < H_a(L)` and `alpha(L, Sn) > a`.
-/
theorem supporting_line_transfer_interior
    {a L1 L2 S1 S2 L Sn eps : ℝ}
    (ha : 0 ≤ a) (hL1 : 0 < L1) (h12 : L1 < L2) (hu1 : 0 < u a L1)
    (hS1 : S1 ≤ H a L1) (hS2 : S2 ≤ H a L2)
    (hL : L ∈ Ioo L1 L2)
    (hsup1 : Sn - eps * L ≤ S1 - eps * L1)
    (hsup2 : Sn - eps * L ≤ S2 - eps * L2) :
    Sn < H a L ∧ a < alpha L Sn := by
  have hconc := strictConcaveOn_H (a := a) (L1 := L1) (L2 := L2) ha hL1 hu1
  set lam : ℝ := (L - L1) / (L2 - L1)
  have hden : 0 < L2 - L1 := sub_pos.mpr h12
  have hlam0 : 0 < lam := div_pos (sub_pos.mpr hL.1) hden
  have h1lam : 0 < 1 - lam := by
    have hlt : lam < 1 := (div_lt_one hden).mpr (sub_lt_sub_right hL.2 L1)
    linarith
  have hLcomb : (1 - lam) * L1 + lam * L2 = L := by
    dsimp [lam]
    field_simp [ne_of_gt hden]
    ring
  have hSn_le : Sn ≤ (1 - lam) * S1 + lam * S2 := by
    have h1 := mul_le_mul_of_nonneg_left hsup1 (le_of_lt h1lam)
    have h2 := mul_le_mul_of_nonneg_left hsup2 (le_of_lt hlam0)
    have hadd : (1 - lam) * (Sn - eps * L) + lam * (Sn - eps * L) ≤
        (1 - lam) * (S1 - eps * L1) + lam * (S2 - eps * L2) := add_le_add h1 h2
    have hlhs : (1 - lam) * (Sn - eps * L) + lam * (Sn - eps * L) = Sn - eps * L := by ring
    have hrhs : (1 - lam) * (S1 - eps * L1) + lam * (S2 - eps * L2) =
        (1 - lam) * S1 + lam * S2 - eps * ((1 - lam) * L1 + lam * L2) := by ring
    rw [hlhs, hrhs, hLcomb] at hadd
    linarith
  have hS_le : (1 - lam) * S1 + lam * S2 ≤ (1 - lam) * H a L1 + lam * H a L2 := by
    nlinarith
  have hH_lt : (1 - lam) * H a L1 + lam * H a L2 < H a L := by
    have hcv := hconc.2 ⟨le_refl L1, le_of_lt h12⟩ ⟨le_of_lt h12, le_refl L2⟩ (ne_of_lt h12)
      h1lam hlam0 (by ring)
    simpa [smul_eq_mul, hLcomb] using hcv
  have hSn_lt : Sn < H a L := lt_of_le_of_lt (le_trans hSn_le hS_le) hH_lt
  have hLx : 0 < L := lt_trans hL1 hL.1
  have hux : 0 < u a L := u_pos_of_le ha hL1 (le_of_lt hL.1) hu1
  exact ⟨hSn_lt, (alpha_gt_iff_lt_H hLx hux).mpr hSn_lt⟩

end ScaledRobin

end

