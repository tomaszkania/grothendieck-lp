import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.MeanInequalities
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Powerset

/-! # Tensor tests for convolution on the finite Boolean cube

The cube consists of bit-valued functions. A coefficient indexed by a finite set
of coordinates multiplies the translation that flips exactly those bits. The norm
used in the concluding estimate is the continuous-linear-map norm on finite
`PiLp`, rather than the supremum norm on ordinary function types.
-/

open scoped BigOperators ENNReal
noncomputable section

namespace GrothendieckLp
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The vertex obtained by flipping the coordinates in `A`. -/
def flipBits (A : Finset ι) (v : ι → Bool) : ι → Bool :=
  fun i => if i ∈ A then !(v i) else v i

/-- The pure tensor determined by two entries in each coordinate. -/
def cubeTensor (x : ι → Bool → ℂ) (v : ι → Bool) : ℂ := ∏ i, x i (v i)

/-- The finite-dimensional ℓp-space on the cube, with counting measure. -/
abbrev CubeLp (p : ℝ≥0∞) (ι : Type*) := PiLp p (fun _ : ι → Bool => ℂ)

/-- The convolution operator with kernel `c` on the finite Boolean cube. -/
def cubeConvolution (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : Finset ι → ℂ) :
    CubeLp p ι →L[ℂ] CubeLp p ι := by
  let L : CubeLp p ι →ₗ[ℂ] CubeLp p ι :=
    { toFun := fun x => WithLp.toLp p (fun v => ∑ A : Finset ι, c A * x (flipBits A v))
      map_add' := by
        intro x y
        apply PiLp.ext
        intro v
        change (∑ A : Finset ι, c A * (x (flipBits A v) + y (flipBits A v))) = _
        simp [mul_add, Finset.sum_add_distrib, PiLp.add_apply]
      map_smul' := by
        intro r x
        apply PiLp.ext
        intro v
        change (∑ A : Finset ι, c A * (r * x (flipBits A v))) =
          r * ∑ A : Finset ι, c A * x (flipBits A v)
        simp only [Finset.mul_sum, mul_left_comm (c _) r] }
  letI : Module.Finite ℂ (CubeLp p ι) := Module.Finite.of_basis (PiLp.basisFun p ℂ (ι → Bool))
  exact L.toContinuousLinearMap

@[simp] theorem cubeConvolution_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : Finset ι → ℂ)
    (x : CubeLp p ι) (v : ι → Bool) :
    cubeConvolution p c x v = ∑ A : Finset ι, c A * x (flipBits A v) := rfl

/-- Counting on the product factors the p-th power sum of a pure tensor. -/
theorem cubeTensor_powerSum (x : ι → Bool → ℂ) (r : ℝ) :
    (∑ v : ι → Bool, ‖cubeTensor x v‖ ^ r) =
    ∏ i, ∑ b : Bool, ‖x i b‖ ^ r := by
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [cubeTensor, Complex.norm_prod]
  exact (Real.finset_prod_rpow Finset.univ _ (fun i _ => norm_nonneg (x i (v i))) r).symm

/-- If the two-dimensional factors have bilinear pairing one, the translated
tensor pairing is the product over just the coordinates which are flipped. -/
theorem cubeTensor_translate_pair (x y : ι → Bool → ℂ) (z : ι → ℂ)
    (hn : ∀ i, ∑ b : Bool, y i b * x i b = 1)
    (hf : ∀ i, ∑ b : Bool, y i b * x i (!b) = z i) (A : Finset ι) :
    (∑ v : ι → Bool, cubeTensor y v * cubeTensor x (flipBits A v)) = ∏ i ∈ A, z i := by
  calc
    _ = ∑ v : ι → Bool, ∏ i, y i (v i) * x i (if i ∈ A then !(v i) else v i) := by
      apply Finset.sum_congr rfl
      intro v _
      simp only [cubeTensor, flipBits, Finset.prod_mul_distrib]
    _ = ∏ i, ∑ b : Bool, y i b * x i (if i ∈ A then !b else b) :=
      (Fintype.prod_sum (fun (i : ι) (b : Bool) => y i b * x i (if i ∈ A then !b else b))).symm
    _ = ∏ i, if i ∈ A then z i else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ A
      · simpa only [if_pos hi] using hf i
      · simpa only [if_neg hi] using hn i
    _ = _ := Fintype.prod_ite_mem A z

/-- The tensor pairing evaluates the multiaffine coefficient polynomial. -/
theorem cubeTensor_convolution_pair (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : Finset ι → ℂ)
    (x y : ι → Bool → ℂ) (z : ι → ℂ)
    (hn : ∀ i, ∑ b : Bool, y i b * x i b = 1)
    (hf : ∀ i, ∑ b : Bool, y i b * x i (!b) = z i) :
    (∑ v : ι → Bool, cubeTensor y v *
      (cubeConvolution p c (WithLp.toLp p (cubeTensor x)) v)) =
    ∑ A : Finset ι, c A * ∏ i ∈ A, z i := by
  simp only [cubeConvolution_apply, PiLp.toLp_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A _
  rw [← cubeTensor_translate_pair x y z hn hf A, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  exact mul_left_comm _ _ _

/-- Testing a finite ℓp vector against a vector whose q-power sum is one. -/
theorem finite_pairing_le_norm {κ : Type*} [Fintype κ] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {q : ℝ} (hpq : p.toReal.HolderConjugate q)
    (x : PiLp p (fun _ : κ => ℂ)) (y : κ → ℂ)
    (hy : ∑ j : κ, ‖y j‖ ^ q = 1) :
    ‖∑ j : κ, y j * x j‖ ≤ ‖x‖ := by
  calc
    _ ≤ ∑ j : κ, ‖y j * x j‖ := norm_sum_le _ _
    _ = ∑ j : κ, ‖y j‖ * ‖x j‖ := by simp only [norm_mul]
    _ ≤ (∑ j : κ, ‖y j‖ ^ q) ^ (1 / q) *
        (∑ j : κ, ‖x j‖ ^ p.toReal) ^ (1 / p.toReal) :=
      Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq.symm
        (fun j _ => norm_nonneg (y j)) (fun j _ => norm_nonneg (x j))
    _ = ‖x‖ := by rw [hy, Real.one_rpow, one_mul, PiLp.norm_eq_sum hpq.pos x]

/-- The tensor estimate on products of attainable numerical-range values. -/
theorem cubeTensor_polynomial_bound {p : ℝ≥0∞} [Fact (1 ≤ p)] {q : ℝ}
    (hpq : p.toReal.HolderConjugate q) (c : Finset ι → ℂ) (z : ι → ℂ)
    (h : ∀ i, ∃ x y : Bool → ℂ,
        (∑ b : Bool, ‖x b‖ ^ p.toReal) = 1 ∧ (∑ b : Bool, ‖y b‖ ^ q) = 1 ∧
        (∑ b : Bool, y b * x b) = 1 ∧ (∑ b : Bool, y b * x (!b)) = z i) :
    ‖∑ A : Finset ι, c A * ∏ i ∈ A, z i‖ ≤ ‖cubeConvolution p c‖ := by
  classical
  choose x y hx hy hn hf using h
  have hx' : ‖(WithLp.toLp p (cubeTensor x) : CubeLp p ι)‖ = 1 := by
    rw [PiLp.norm_eq_sum hpq.pos]
    simp only [PiLp.toLp_apply, cubeTensor_powerSum, hx, Finset.prod_const_one, Real.one_rpow]
  have hy' : (∑ v : ι → Bool, ‖cubeTensor y v‖ ^ q) = 1 := by
    simp only [cubeTensor_powerSum, hy, Finset.prod_const_one]
  rw [← cubeTensor_convolution_pair p c x y z hn hf]
  exact (finite_pairing_le_norm hpq _ _ hy').trans
    (by simpa only [hx', mul_one] using (cubeConvolution p c).le_opNorm (WithLp.toLp p (cubeTensor x)))

end GrothendieckLp
