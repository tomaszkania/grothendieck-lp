import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

/-! # The angular mean of the real part of a complex scalar -/

noncomputable section

open MeasureTheory

namespace GrothendieckLp

def phaseMoment (r : ℝ) : ℝ := ∫ θ in 0..2 * Real.pi, |Real.cos θ| ^ r

theorem phaseMoment_pos {r : ℝ} (hr : 0 < r) : 0 < phaseMoment r := by
  have hc : Continuous (fun t => |Real.cos t| ^ r) :=
    Real.continuous_cos.abs.rpow_const (fun _ => Or.inr hr.le)
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (a := 0) (b := 2 * Real.pi) (f := fun _ => 0) (g := fun t => |Real.cos t| ^ r)
    (by positivity) continuousOn_const hc.continuousOn
    (fun t _ => Real.rpow_nonneg (abs_nonneg _) _) ⟨0, by constructor <;> positivity, by simp⟩
  simpa [phaseMoment] using h

private theorem phase_eq (z : ℂ) (θ : ℝ) :
    Real.cos θ * z.re - Real.sin θ * z.im = ‖z‖ * Real.cos (θ + z.arg) := by
  rw [Real.cos_add, ← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z]
  ring

theorem abs_phase_le (z : ℂ) (θ : ℝ) : |Real.cos θ * z.re - Real.sin θ * z.im| ≤ ‖z‖ := by
  rw [phase_eq, abs_mul, abs_of_nonneg (norm_nonneg _)]
  simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (θ + z.arg)) (norm_nonneg z)

theorem phasePower_integral (r : ℝ) (z : ℂ) :
    (∫ θ in 0..2 * Real.pi, |Real.cos θ * z.re - Real.sin θ * z.im| ^ r) =
      ‖z‖ ^ r * phaseMoment r := by
  have hper : Function.Periodic (fun t => |Real.cos t| ^ r) (2 * Real.pi) :=
    fun t => by simp
  simp_rw [phase_eq, abs_mul, abs_of_nonneg (norm_nonneg _),
    Real.mul_rpow (norm_nonneg _) (abs_nonneg _)]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  change (∫ θ in 0..2 * Real.pi, (fun t => |Real.cos t| ^ r) (θ + z.arg)) = _
  rw [intervalIntegral.integral_comp_add_right (fun t => |Real.cos t| ^ r) z.arg]
  simpa [phaseMoment, add_comm] using hper.intervalIntegral_add_eq z.arg 0

end GrothendieckLp
