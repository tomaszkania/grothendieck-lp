import GrothendieckLp.Complexification
import GrothendieckLp.PhaseMoment
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The norm of the complex extension

Integrating the p-th power of the rotated real part gives a fixed positive
multiple of the p-th power of the complex ℓᵖ norm. The real operator inequality
can therefore be integrated without any loss in its constant.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace GrothendieckLp

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Angular averaging recovers the complex ℓᵖ norm up to a scalar depending
only on the exponent. -/
theorem lpRealComponent_integral (hp : 0 < p.toReal) (x : lp (fun _ : ℕ => ℂ) p) :
    (∫ θ in 0..2 * Real.pi, ‖lpRealComponent hp θ x‖ ^ p.toReal) =
      ‖x‖ ^ p.toReal * phaseMoment p.toReal := by
  let F (i : ℕ) (θ : ℝ) :=
    |Real.cos θ * (x i).re - Real.sin θ * (x i).im| ^ p.toReal
  have hc (i : ℕ) : Continuous (F i) :=
    ((Real.continuous_cos.mul continuous_const).sub (Real.continuous_sin.mul continuous_const)).abs.rpow_const
      (fun _ => Or.inr hp.le)
  have hsum : HasSum (fun i => ∫ θ in 0..2 * Real.pi, F i θ)
      (∫ θ in 0..2 * Real.pi, ‖lpRealComponent hp θ x‖ ^ p.toReal) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun i _ => ‖x i‖ ^ p.toReal) (fun i => (hc i).aestronglyMeasurable) ?_ ?_ ?_ ?_
    · intro i
      refine Filter.Eventually.of_forall fun θ _ => ?_
      dsimp [F]
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (abs_phase_le _ _) hp.le
    · exact Filter.Eventually.of_forall fun _ _ => ((lp.memℓp x).summable hp)
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall fun θ _ => lp.hasSum_norm hp (lpRealComponent hp θ x)
  have hscalar (i : ℕ) : (∫ θ in 0..2 * Real.pi, F i θ) = ‖x i‖ ^ p.toReal * phaseMoment p.toReal :=
    phasePower_integral _ _
  rw [← hsum.tsum_eq]
  simp_rw [hscalar]
  exact ((lp.hasSum_norm hp x).mul_right _).tsum_eq

private theorem componentPower_integrable (hp : 0 < p.toReal) (x : lp (fun _ : ℕ => ℂ) p) :
    IntervalIntegrable (fun θ => ‖lpRealComponent hp θ x‖ ^ p.toReal) volume 0 (2 * Real.pi) :=
  ((continuous_lpRealComponent hp x).norm.rpow_const (fun _ => Or.inr hp.le)).intervalIntegrable _ _

/-- The extension of a real ℓᵖ operator satisfies the same upper norm bound. -/
theorem complexifyRealOp_norm_le_exact (hp : 0 < p.toReal)
    (T : lp (fun _ : ℕ => ℝ) p →L[ℝ] lp (fun _ : ℕ => ℝ) p) :
    ‖complexifyRealOp hp T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x => ?_
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hp).mp
  apply (mul_le_mul_iff_left₀ (phaseMoment_pos hp)).mp
  rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _), mul_assoc,
    ← lpRealComponent_integral hp x, ← lpRealComponent_integral hp,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by positivity)
    (componentPower_integrable hp _) ((componentPower_integrable hp _).const_mul _) ?_
  intro θ _
  rw [lpRealComponent_complexify, ← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  exact Real.rpow_le_rpow (norm_nonneg _) (T.le_opNorm _) hp.le

/-- Complexification preserves the operator norm on real ℓᵖ. -/
theorem norm_complexifyRealOp (hp : 0 < p.toReal)
    (T : lp (fun _ : ℕ => ℝ) p →L[ℝ] lp (fun _ : ℕ => ℝ) p) :
    ‖complexifyRealOp hp T‖ = ‖T‖ := by
  exact le_antisymm (complexifyRealOp_norm_le_exact hp T) (norm_le_complexifyRealOp hp T)

end GrothendieckLp
