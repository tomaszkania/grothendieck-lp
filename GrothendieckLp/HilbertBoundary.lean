import GrothendieckLp.Averaging
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! # Failure of the singleton estimate on complex Hilbert space

The two-by-two matrix with diagonal entries 1 and off-diagonal entries it
is a scalar multiple of a unitary. Its tensor power on m² coordinates at
t = 1/m has norm bounded independently of m, while its singleton diagonals
have total absolute value m.
-/

open scoped BigOperators ENNReal Matrix
open Matrix
noncomputable section

namespace GrothendieckLp

private def twoByTwo (t : ℝ) (b c : Bool) : ℂ := if b = c then 1 else Complex.I * (t : ℂ)

private theorem twoByTwo_gram (t : ℝ) (b c : Bool) :
    (∑ e : Bool, star (twoByTwo t e b) * twoByTwo t e c) =
      if b = c then ((1 + t^2 : ℝ) : ℂ) else 0 := by
  cases b <;> cases c <;> simp [twoByTwo, pow_two] <;> ring_nf <;> simp

private def hilbertMatrix (n : ℕ) (t : ℝ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun v w => ∏ i : Fin n, twoByTwo t (v i) (w i)

private theorem hilbertMatrix_gram (n : ℕ) (t : ℝ) :
    (hilbertMatrix n t)ᴴ * hilbertMatrix n t =
      (((1 + t^2)^n : ℝ) : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  classical
  ext v w
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply, hilbertMatrix, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin n) (e : Bool) => star (twoByTwo t e (v i)) * twoByTwo t e (w i))]
  simp only [twoByTwo_gram]
  by_cases h : v = w
  · subst w
    simp
  · obtain ⟨i, hi⟩ : ∃ i, v i ≠ w i := Function.ne_iff.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)]
    simp [h]

private def hilbertOperator (n : ℕ) (t : ℝ) : CubeLp 2 (Fin n) →L[ℂ] CubeLp 2 (Fin n) :=
  (hilbertMatrix n t).toEuclideanLin.toContinuousLinearMap

private theorem dot_self_norm {κ : Type*} [Fintype κ] (x : EuclideanSpace ℂ κ) :
    (star (WithLp.ofLp x)) ⬝ᵥ WithLp.ofLp x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.sq_norm,
    Complex.normSq_eq_conj_mul_self, Complex.star_def, PiLp.ofLp_apply]

private theorem hilbertOperator_norm_sq (n : ℕ) (t : ℝ) (x : CubeLp 2 (Fin n)) :
    ‖hilbertOperator n t x‖ ^ 2 = (1 + t ^ 2) ^ n * ‖x‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, ← dot_self_norm, ← dot_self_norm]
  change star ((hilbertMatrix n t) *ᵥ WithLp.ofLp x) ⬝ᵥ ((hilbertMatrix n t) *ᵥ WithLp.ofLp x) = _
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hilbertMatrix_gram,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]

private theorem hilbertOperator_singleton (n : ℕ) (t : ℝ) (j : Fin n) :
    averagedCoefficient (hilbertOperator n t) {j} = Complex.I * (t : ℂ) := by
  classical
  have he (v : Fin n → Bool) :
      hilbertOperator n t (PiLp.basisFun 2 ℂ (Fin n → Bool) v) (flipBits {j} v) =
        Complex.I * (t : ℂ) := by
    rw [PiLp.basisFun_apply]
    change ((hilbertMatrix n t) *ᵥ Pi.single v 1) (flipBits {j} v) = _
    rw [Matrix.mulVec_single_one]
    change (∏ i : Fin n, twoByTwo t (flipBits {j} v i) (v i)) = _
    rw [Finset.prod_eq_single j]
    · cases hv : v j <;> simp [twoByTwo, flipBits, hv]
    · intro i _ hi
      simp [twoByTwo, flipBits, hi]
    · simp
  simp only [averagedCoefficient, he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp

/-- At the Hilbert exponent the singleton sum is unbounded on uniformly bounded
finite convolution operators. Thus no positive dimension-free constant is possible. -/
theorem hilbert_singleton_unbounded (B : ℝ) :
    ∃ (n : ℕ) (c : Finset (Fin n) → ℂ),
      ‖cubeConvolution 2 c‖ ≤ Real.exp 1 ∧ B < ∑ j : Fin n, ‖c {j}‖ := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max B 0)
  have hm₀ : (0 : ℝ) < m := (le_max_right B 0).trans_lt hm
  let t : ℝ := (m : ℝ)⁻¹
  let n := m ^ 2
  let A := hilbertOperator n t
  have hnt : (n : ℝ) * t ^ 2 = 1 := by
    dsimp [n,t]
    push_cast
    field_simp
  have hpow : (1 + t ^ 2) ^ n ≤ Real.exp 1 := by
    calc
      _ ≤ Real.exp (t ^ 2) ^ n := by
        apply pow_le_pow_left₀ (by positivity)
        simpa [add_comm] using Real.add_one_le_exp (t ^ 2)
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul, hnt]
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hA : ‖A‖ ≤ Real.exp 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg 1)
    intro x
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [hilbertOperator_norm_sq, mul_pow]
    exact mul_le_mul_of_nonneg_right (hpow.trans (by nlinarith)) (sq_nonneg _)
  refine ⟨n, averagedCoefficient A, (norm_averagedCubeConvolution_le A).trans hA, ?_⟩
  have hsum : (∑ j : Fin n, ‖averagedCoefficient A {j}‖) = m := by
    simp only [A, hilbertOperator_singleton, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ t by dsimp [t]; positivity), one_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [n,t]
    push_cast
    field_simp
  rw [hsum]
  exact (le_max_left B 0).trans_lt hm

end GrothendieckLp
