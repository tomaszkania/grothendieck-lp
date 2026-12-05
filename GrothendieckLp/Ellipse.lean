import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! # Dual pairs for a two-coordinate flip

We use the complex-bilinear pairing. An arbitrary positive ratio `t` can
be chosen in the two norming coordinates. The inverse of the real-linear
map `u ↦ a u + b conj u` gives the inscribed-disc estimate directly.
-/

noncomputable section

open scoped BigOperators ComplexConjugate

namespace GrothendieckLp

/-- Boundary values of the ellipse parameterised by a complex unit. -/
def ellipseTrace (a b : ℝ) : Set ℂ :=
  {z | ∃ u : ℂ, ‖u‖ = 1 ∧ z = (a : ℂ) * u + (b : ℂ) * star u}

private theorem unitBall_mem_convexHull {z : ℂ} (hz : ‖z‖ ≤ 1) :
    z ∈ convexHull ℝ (Metric.sphere (0 : ℂ) 1) := by
  let u : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    by_cases h : z = 0
    · simp [u, h]
    · simp [u, h, norm_ne_zero_iff.mpr h]
  have hzu : (‖z‖ : ℂ) * u = z := by
    by_cases h : z = 0
    · simp [u, h]
    · have h' : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
      simp [u, h, h', mul_div_cancel₀]
  have hplus : u ∈ convexHull ℝ (Metric.sphere (0 : ℂ) 1) :=
    subset_convexHull ℝ _ (by simpa using hu)
  have hminus : -u ∈ convexHull ℝ (Metric.sphere (0 : ℂ) 1) :=
    subset_convexHull ℝ _ (by simpa using hu)
  have hm := (convex_convexHull ℝ (Metric.sphere (0 : ℂ) 1)) hplus hminus
    (a := (1 + ‖z‖) / 2) (b := (1 - ‖z‖) / 2) (by positivity)
    (by linarith) (by ring)
  have he : ((1 + ‖z‖) / 2) • u + ((1 - ‖z‖) / 2) • (-u) = z := by
    simp only [Complex.real_smul]
    push_cast
    calc
      _ = (‖z‖ : ℂ) * u := by ring
      _ = z := hzu
  rwa [he] at hm

/-- The minor semiaxis is the radius of a disc in the closed ellipse.
The convex hull here is the ordinary (algebraic) real convex hull. -/
theorem closedBall_subset_convexHull_ellipseTrace {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ b) :
    Metric.closedBall (0 : ℂ) |a-b| ⊆ convexHull ℝ (ellipseTrace a b) := by
  let L : ℂ →ₗ[ℝ] ℂ := a • LinearMap.id + b • Complex.conjAe.toLinearEquiv.toLinearMap
  have hL (u : ℂ) : L u = (a : ℂ) * u + (b : ℂ) * star u := by
    rfl
  have him : L '' Metric.sphere (0 : ℂ) 1 = ellipseTrace a b := by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, by simpa using hu, hL u⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, by simpa using hu, hL u⟩
  intro z hz
  have hz' : ‖z‖ ≤ |a-b| := by simpa using hz
  let d : ℝ := (a+b)*(a-b)
  have hp : 0 < a+b := by rcases lt_or_gt_of_ne hab with h|h <;> linarith
  have hd : d ≠ 0 := mul_ne_zero hp.ne' (sub_ne_zero.mpr hab)
  let w : ℂ := ((a : ℂ) * z - (b : ℂ) * star z) / (d : ℂ)
  have hw : ‖w‖ ≤ 1 := by
    dsimp only [w]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_one (abs_pos.mpr hd)]
    calc
      _ ≤ ‖(a : ℂ) * z‖ + ‖(b : ℂ) * star z‖ := norm_sub_le _ _
      _ = (a + b) * ‖z‖ := by
        rw [norm_mul, norm_mul, Complex.norm_of_nonneg ha,
          Complex.norm_of_nonneg hb, norm_star, add_mul]
      _ ≤ (a + b) * |a-b| := mul_le_mul_of_nonneg_left hz' hp.le
      _ = |d| := by rw [show |d| = _ from abs_mul _ _, abs_of_pos hp]
  have hLw : L w = z := by
    rw [hL]
    dsimp only [w]
    simp only [Complex.star_def, map_div₀, map_sub, map_mul, Complex.conj_ofReal,
      Complex.conj_conj]
    have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd
    field_simp [hdc]
    dsimp [d]
    push_cast
    ring
  rw [← him, ← LinearMap.image_convexHull]
  exact ⟨w, unitBall_mem_convexHull hw, hLw⟩

/-- Coefficient of the positive-frequency term in the flip ellipse. -/
def ellipseAlpha (p t : ℝ) : ℝ := t / (1 + t ^ p)

/-- Coefficient of the negative-frequency term in the flip ellipse. -/
def ellipseBeta (p t : ℝ) : ℝ := t ^ (p-1) / (1 + t ^ p)

/-- For a fixed coordinate ratio away from one, the minor semiaxis is
positive precisely away from the Hilbert exponent. -/
theorem ellipseAlpha_ne_ellipseBeta {p t : ℝ} (ht : 0 < t) (ht' : t ≠ 1)
    (hp : p ≠ 2) : ellipseAlpha p t ≠ ellipseBeta p t := by
  have hd : 0 < 1 + t ^ p := by positivity
  intro h
  have he : t = t ^ (p-1) := (div_left_inj' hd.ne').mp h
  have hpow : t ^ (1 : ℝ) = t ^ (p-1) := by simpa using he
  have := (Real.rpow_right_inj ht ht').mp hpow
  apply hp
  linarith

/-- Every boundary point is the value of the flip on a dual unit pair.
The pairings and norms are finite sums on `Bool`; the two exponents
satisfy `(p-1)*q = p`. -/
theorem ellipseTrace_unitPairs {p q t : ℝ} (hp : 1 < p) (ht : 0 < t)
    (hpq : (p-1)*q = p) {z : ℂ}
    (hz : z ∈ ellipseTrace (ellipseAlpha p t) (ellipseBeta p t)) :
    ∃ x y : Bool → ℂ, (∑ i, ‖x i‖ ^ p) = 1 ∧ (∑ i, ‖y i‖ ^ q) = 1 ∧
      (∑ i, y i * x i) = 1 ∧ (∑ i, y i * x (!i)) = z := by
  rcases hz with ⟨u, hu, rfl⟩
  let a := (1 + t ^ p) ^ (-1 / p)
  let b := t*a
  let c := a ^ (p-1)
  let d := b ^ (p-1)
  have hden : 0 < 1 + t ^ p := by positivity
  have ha : 0 < a := Real.rpow_pos_of_pos hden _
  have hb : 0 < b := mul_pos ht ha
  have hc : 0 < c := Real.rpow_pos_of_pos ha _
  have hd : 0 < d := Real.rpow_pos_of_pos hb _
  have hp0 : p ≠ 0 := by linarith
  have hA : a ^ p = (1 + t ^ p)⁻¹ := by
    dsimp only [a]
    rw [← Real.rpow_mul hden.le, show (-1 / p)*p = -1 by field_simp]
    exact Real.rpow_neg_one _
  have hN : a ^ p + b ^ p = 1 := by
    dsimp only [b]
    rw [Real.mul_rpow ht.le ha.le, hA]
    field_simp [hden.ne']
  have hca : c*a = a ^ p := by
    dsimp only [c]
    rw [Real.rpow_sub_one ha.ne']
    field_simp
  have hdb : d*b = b ^ p := by
    dsimp only [d]
    rw [Real.rpow_sub_one hb.ne']
    field_simp
  have hdual : c ^ q + d ^ q = 1 := by
    simpa only [c,d,← Real.rpow_mul ha.le,← Real.rpow_mul hb.le,hpq] using hN
  have hpair : c*a+d*b = 1 := by rwa [hca,hdb]
  have hα : c*b = ellipseAlpha p t := by
    calc
      c*b = t*(c*a) := by dsimp only [b]; ring
      _ = _ := by rw [hca,hA]; rfl
  have hβ : d*a = ellipseBeta p t := by
    calc
      d*a = t^(p-1)*(c*a) := by
        dsimp only [d,b,c]
        rw [Real.mul_rpow ht.le ha.le]
        ring
      _ = _ := by rw [hca,hA]; rfl
  let x (i : Bool) : ℂ := if i then (b : ℂ)*u else (a : ℂ)
  let y (i : Bool) : ℂ := if i then (d : ℂ)*star u else (c : ℂ)
  have hsu : star u * u = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hu]
    norm_num
  refine ⟨x,y,?_,?_,?_,?_⟩
  · simpa only [Fintype.sum_bool, x, if_true, if_false, Bool.false_eq_true,
      norm_mul, hu, mul_one, Complex.norm_of_nonneg ha.le, Complex.norm_of_nonneg hb.le,
      add_comm] using hN
  · simpa only [Fintype.sum_bool, y, if_true, if_false, Bool.false_eq_true,
      norm_mul, norm_star, hu, mul_one, Complex.norm_of_nonneg hc.le,
      Complex.norm_of_nonneg hd.le, add_comm] using hdual
  · simp [x, y]
    change (starRingEnd ℂ) u * u = 1 at hsu
    calc
      _ = (((c*a+d*b : ℝ) : ℂ)) := by push_cast; linear_combination (d:ℂ)*b*hsu
      _ = _ := by rw [hpair]; norm_num
  · simp [x, y]
    rw [← hα, ← hβ]
    push_cast
    ring

/-- The minor semiaxis corresponding to a single choice of coordinate ratio. -/
def minorSemiaxis (p t : ℝ) : ℝ := |ellipseAlpha p t - ellipseBeta p t|

theorem minorSemiaxis_eq {p t : ℝ} (ht : 0 ≤ t) :
    minorSemiaxis p t = |t - t ^ (p-1)| / (1 + t ^ p) := by
  have hd : 0 < 1 + t ^ p := by positivity
  simp only [minorSemiaxis, ellipseAlpha, ellipseBeta, ← sub_div, abs_div, abs_of_pos hd]

/-- The optimal minor semiaxis on the closed interval. -/
def ellipseConstant (p : ℝ) : ℝ := sSup (minorSemiaxis p '' Set.Icc 0 1)

/-- The supremum is attained at a strictly interior ratio whenever the exponent
lies in the non-Hilbert reflexive range. -/
theorem exists_ratio_ellipseConstant {p : ℝ} (hp : 1 < p) (hp₂ : p ≠ 2) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, minorSemiaxis p t = ellipseConstant p ∧
      0 < ellipseConstant p := by
  have hpn : 0 ≤ p := by linarith
  have hp1 : 0 < p-1 := by linarith
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 + t ^ p ≠ 0 := by
    intro t ht
    have := Real.rpow_nonneg ht.1 p
    linarith
  have hc : ContinuousOn (minorSemiaxis p) (Set.Icc (0 : ℝ) 1) := by
    have hg : ContinuousOn (fun t : ℝ => 1 + t ^ p) (Set.Icc 0 1) :=
      (continuous_const.add (Real.continuous_rpow_const hpn)).continuousOn
    exact ((continuous_id.continuousOn.div hg hd).sub
      ((Real.continuous_rpow_const hp1.le).continuousOn.div hg hd)).abs
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hc
  have hmt : IsGreatest (minorSemiaxis p '' Set.Icc 0 1) (minorSemiaxis p t) := by
    refine ⟨⟨t, ht, rfl⟩, ?_⟩
    rintro y ⟨s, hs, rfl⟩
    exact isMaxOn_iff.mp hm s hs
  have hhalf : 0 < minorSemiaxis p (1/2) := abs_pos.mpr
    (sub_ne_zero.mpr (ellipseAlpha_ne_ellipseBeta (by norm_num) (by norm_num) hp₂))
  have hpos : 0 < minorSemiaxis p t :=
    hhalf.trans_le (isMaxOn_iff.mp hm (1/2) (by constructor <;> norm_num))
  have h0 : minorSemiaxis p 0 = 0 := by
    simp [minorSemiaxis, ellipseAlpha, ellipseBeta, Real.zero_rpow hp1.ne']
  have h1 : minorSemiaxis p 1 = 0 := by simp [minorSemiaxis, ellipseAlpha, ellipseBeta]
  have htu : t ≠ 0 := by rintro rfl; linarith
  have htv : t ≠ 1 := by rintro rfl; linarith
  have he : ellipseConstant p = minorSemiaxis p t := hmt.csSup_eq
  exact ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm htu), lt_of_le_of_ne ht.2 htv⟩,
    he.symm, he ▸ hpos⟩

/-- Conjugate exponents interchange the two coordinates in the minor-semiaxis formula. -/
theorem minorSemiaxis_conjugate {p q t : ℝ} (ht : 0 ≤ t) (hpq : (p-1)*q = p) :
    minorSemiaxis q (t ^ (p-1)) = minorSemiaxis p t := by
  rw [minorSemiaxis_eq (Real.rpow_nonneg ht _), minorSemiaxis_eq ht,
    ← Real.rpow_mul ht, ← Real.rpow_mul ht, hpq]
  have hid : (p-1)*(q-1) = 1 := by linarith [(show (p-1)*(q-1) = (p-1)*q-(p-1) by ring)]
  rw [hid, Real.rpow_one, abs_sub_comm]

/-- The optimised radius has the same value at conjugate exponents. -/
theorem ellipseConstant_conjugate {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hpq : (p-1)*q = p) : ellipseConstant p = ellipseConstant q := by
  have hqp : (q-1)*p = q := by nlinarith
  have hsub {r s : ℝ} (hr : 1 < r) (hrs : (r-1)*s = r) :
      minorSemiaxis r '' Set.Icc 0 1 ⊆ minorSemiaxis s '' Set.Icc 0 1 := by
    rintro z ⟨t, ht, rfl⟩
    exact ⟨t ^ (r-1), ⟨Real.rpow_nonneg ht.1 _, Real.rpow_le_one ht.1 ht.2 (by linarith)⟩,
      minorSemiaxis_conjugate ht.1 hrs⟩
  exact congrArg sSup (Set.Subset.antisymm (hsub hp hpq) (hsub hq hqp))

end GrothendieckLp
