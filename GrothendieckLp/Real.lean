import GrothendieckLp.Operators
import GrothendieckLp.Limit
import GrothendieckLp.ExactReal

/-! # The real scalar case -/

noncomputable section

open scoped ENNReal BigOperators

namespace GrothendieckLp

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem dyadic_complexify (hp : 0 < p.toReal) (T : Ops ℝ p) (n j : ℕ) :
    dyadic p n j (complexifyRealOp hp T) = ((dyadic (𝕜 := ℝ) p n j T : ℝ) : ℂ) := by
  by_cases hj : j < n
  · simp [dyadic, hj, LinearMap.sum_apply, smul_eq_mul]
  · simp [dyadic, hj]

/-- A complex dyadic row estimate yields a real dyadic row estimate. -/
theorem real_dyadic_rowBound_exact (hp : 0 < p.toReal) {C : ℝ}
    (h : RowBound (dyadic (𝕜 := ℂ) p) C) :
    RowBound (dyadic (𝕜 := ℝ) p) C := by
  intro n T s
  calc
    ∑ j ∈ s, ‖dyadic p n j T‖ = ∑ j ∈ s, ‖dyadic p n j (complexifyRealOp hp T)‖ := by
      simp [dyadic_complexify]
    _ ≤ C * ‖complexifyRealOp hp T‖ := h n _ s
    _ = C * ‖T‖ := by rw [norm_complexifyRealOp]

end GrothendieckLp
