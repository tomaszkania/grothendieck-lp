import GrothendieckLp.Finite

/-! # Averaging finite matrices

Conjugation by a translation has operator norm one on the Boolean cube.
Averaging all such conjugations retains exactly the means of the diagonals
indexed by translations.
-/

open scoped ENNReal BigOperators
noncomputable section

namespace GrothendieckLp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private def shift (a v : ι → Bool) : ι → Bool := fun i => xor (a i) (v i)

omit [Fintype ι] [DecidableEq ι] in
private theorem shift_comm (a v : ι → Bool) : shift a v = shift v a := by
  funext i; exact Bool.xor_comm _ _

omit [Fintype ι] [DecidableEq ι] in
private theorem shift_twice (a v : ι → Bool) : shift a (shift a v) = v := by
  funext i
  simp only [shift]
  cases a i <;> cases v i <;> rfl

private def shiftEquiv (a : ι → Bool) : (ι → Bool) ≃ (ι → Bool) where
  toFun := shift a
  invFun := shift a
  left_inv := shift_twice a
  right_inv := shift_twice a

private def shiftIsometry (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : ι → Bool) :
    CubeLp p ι ≃ₗᵢ[ℂ] CubeLp p ι :=
  LinearIsometryEquiv.piLpCongrLeft p ℂ ℂ (shiftEquiv a)

private theorem shiftIsometry_apply (a : ι → Bool) (x : CubeLp p ι) (v : ι → Bool) :
    shiftIsometry p a x v = x (shift a v) := rfl

private theorem shiftIsometry_basis (a w : ι → Bool) :
    shiftIsometry p a (PiLp.basisFun p ℂ (ι → Bool) w) =
      PiLp.basisFun p ℂ (ι → Bool) (shift a w) := by
  simp only [PiLp.basisFun_apply, shiftIsometry, LinearIsometryEquiv.piLpCongrLeft_single]
  rfl

private def difference (v w : ι → Bool) : Finset ι :=
  Finset.univ.filter fun i => v i ≠ w i

private theorem flipBits_eq_iff (S : Finset ι) (v w : ι → Bool) :
    flipBits S v = w ↔ S = difference v w := by
  constructor
  · intro h
    ext i
    have hh := congrFun h i
    simp only [difference, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hS : i ∈ S <;> simp [flipBits, hS] at hh ⊢
    · cases hv : v i <;> cases hw : w i <;> simp_all
    · exact hh
  · rintro rfl
    funext i
    cases hv : v i <;> cases hw : w i <;> simp [flipBits, difference, hv, hw]

private theorem flip_difference_shift (v w a : ι → Bool) :
    flipBits (difference v w) (shift a w) = shift a v := by
  funext i
  cases h₁ : v i <;> cases h₂ : w i <;> cases h₃ : a i <;>
    simp [flipBits, difference, shift, h₁, h₂, h₃]

/-- The arithmetic mean of the matrix diagonal indexed by a set of flips. -/
def averagedCoefficient (A : CubeLp p ι →L[ℂ] CubeLp p ι) (S : Finset ι) : ℂ :=
  (Fintype.card (ι → Bool) : ℂ)⁻¹ *
    ∑ v : ι → Bool, A (PiLp.basisFun p ℂ (ι → Bool) v) (flipBits S v)

private theorem convolution_basis_apply (c : Finset ι → ℂ) (w v : ι → Bool) :
    cubeConvolution p c (PiLp.basisFun p ℂ (ι → Bool) w) v = c (difference v w) := by
  classical
  rw [cubeConvolution_apply, PiLp.basisFun_apply]
  simp only [PiLp.toLp_apply, Pi.single_apply, flipBits_eq_iff, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

private def conjugateShift (A : CubeLp p ι →L[ℂ] CubeLp p ι) (a : ι → Bool) :
    CubeLp p ι →L[ℂ] CubeLp p ι :=
  let U := (shiftIsometry p a).toContinuousLinearMap
  U.comp (A.comp U)

private theorem norm_conjugateShift_le (A : CubeLp p ι →L[ℂ] CubeLp p ι) (a : ι → Bool) :
    ‖conjugateShift A a‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖shiftIsometry p a (A (shiftIsometry p a x))‖ ≤ ‖A‖ * ‖x‖
  rw [LinearIsometryEquiv.norm_map]
  simpa only [LinearIsometryEquiv.norm_map] using A.le_opNorm (shiftIsometry p a x)

private theorem convolution_eq_average (A : CubeLp p ι →L[ℂ] CubeLp p ι) :
    cubeConvolution p (averagedCoefficient A) =
      (Fintype.card (ι → Bool) : ℂ)⁻¹ • ∑ a : ι → Bool, conjugateShift A a := by
  classical
  apply ContinuousLinearMap.coe_injective
  apply (PiLp.basisFun p ℂ (ι → Bool)).ext
  intro w
  apply PiLp.ext
  intro v
  change cubeConvolution p (averagedCoefficient A) _ v = _
  rw [convolution_basis_apply]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, PiLp.smul_apply, smul_eq_mul]
  unfold averagedCoefficient
  congr 1
  change _ = (PiLp.projₗ (𝕜 := ℂ) p (fun _ : ι → Bool => ℂ) v)
    (∑ a : ι → Bool, conjugateShift A a ((PiLp.basisFun p ℂ (ι → Bool)) w))
  rw [map_sum]
  apply Fintype.sum_equiv (shiftEquiv w).symm
  intro u
  change A _ _ = shiftIsometry p (shift w u) (A (shiftIsometry p (shift w u) _)) v
  rw [shiftIsometry_apply, shiftIsometry_basis]
  have hw : shift (shift w u) w = u := by rw [shift_comm (shift w u) w, shift_twice]
  rw [hw]
  rw [← flip_difference_shift v w (shift w u), hw]

/-- Averaging the translated matrix cannot increase its operator norm. -/
theorem norm_averagedCubeConvolution_le (A : CubeLp p ι →L[ℂ] CubeLp p ι) :
    ‖cubeConvolution p (averagedCoefficient A)‖ ≤ ‖A‖ := by
  rw [convolution_eq_average, norm_smul, norm_inv, Complex.norm_natCast]
  have hcard : (0 : ℝ) < Fintype.card (ι → Bool) := Nat.cast_pos.mpr Fintype.card_pos
  calc
    _ ≤ (Fintype.card (ι → Bool) : ℝ)⁻¹ * ∑ a : ι → Bool, ‖conjugateShift A a‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (Fintype.card (ι → Bool) : ℝ)⁻¹ * ∑ _ : ι → Bool, ‖A‖ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => norm_conjugateShift_le A a)
        (by positivity)
    _ = ‖A‖ := by simp

theorem ellipseConstant_mul_sum_averaged_le (hp : 1 < p.toReal) (hp₂ : p.toReal ≠ 2)
    (A : CubeLp p ι →L[ℂ] CubeLp p ι) :
    ellipseConstant p.toReal * ∑ j : ι, ‖averagedCoefficient A {j}‖ ≤ ‖A‖ :=
  (ellipseConstant_mul_sum_singleton_le hp hp₂ _).trans (norm_averagedCubeConvolution_le A)

end GrothendieckLp
