import GrothendieckLp.Ellipse
import GrothendieckLp.Coefficients
import GrothendieckLp.Tensor

/-! # The finite Boolean-cube estimate

The optimal minor semiaxis depends only on the exponent, so the estimate below
is uniform over all finite coordinate sets.
-/

open scoped ENNReal BigOperators
noncomputable section

namespace GrothendieckLp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem minorSemiaxis_mul_sum_singleton_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p.toReal) (hp₂ : p.toReal ≠ 2) {t : ℝ} (ht : 0 < t) (ht' : t ≠ 1)
    (c : Finset ι → ℂ) :
    minorSemiaxis p.toReal t * ∑ j : ι, ‖c {j}‖ ≤ ‖cubeConvolution p c‖ := by
  let a := ellipseAlpha p.toReal t
  let b := ellipseBeta p.toReal t
  have ha : 0 ≤ a := by dsimp [a, ellipseAlpha]; positivity
  have hb : 0 ≤ b := by dsimp [b, ellipseBeta]; positivity
  have hab : a ≠ b := ellipseAlpha_ne_ellipseBeta ht ht' hp₂
  have hpq := Real.HolderConjugate.conjExponent hp
  apply singleton_bound_of_ellipse c (ellipseTrace a b) (abs_pos.mpr (sub_ne_zero.mpr hab))
    (closedBall_subset_convexHull_ellipseTrace ha hb hab)
  intro z hz
  exact cubeTensor_polynomial_bound hpq c z fun i =>
    ellipseTrace_unitPairs hp ht hpq.sub_one_mul_conj (hz i)

/-- The dimension-free singleton estimate with the optimised minor semiaxis. -/
theorem ellipseConstant_mul_sum_singleton_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p.toReal) (hp₂ : p.toReal ≠ 2) (c : Finset ι → ℂ) :
    ellipseConstant p.toReal * ∑ j : ι, ‖c {j}‖ ≤ ‖cubeConvolution p c‖ := by
  obtain ⟨t, ht, hmax, _⟩ := exists_ratio_ellipseConstant hp hp₂
  rw [← hmax]
  exact minorSemiaxis_mul_sum_singleton_le hp hp₂ ht.1 ht.2.ne c

end GrothendieckLp
