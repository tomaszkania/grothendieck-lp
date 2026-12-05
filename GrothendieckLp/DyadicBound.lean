import GrothendieckLp.Averaging
import GrothendieckLp.Coding
import GrothendieckLp.Compression
import GrothendieckLp.Operators
import GrothendieckLp.Limit

/-! # The uniform bound for dyadic matrix entries

Compression to the first `2^n` basis vectors and binary coding identify the row of
matrix-entry means with the singleton coefficients of the averaged finite matrix.
-/

namespace GrothendieckLp

open scoped ENNReal BigOperators
noncomputable section

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The embedding of the vertices of the finite cube into the sequence indices. -/
def cubeEmbedding (n : ℕ) : (Fin n → Bool) ↪ ℕ :=
  (cubeCodeEquiv n).toEmbedding.trans Fin.valEmbedding

@[simp] theorem cubeEmbedding_apply {n : ℕ} (v : Fin n → Bool) :
    cubeEmbedding n v = cubeCode v := rfl

private theorem dyadic_eq_averaged (hp : 0 < p.toReal) {n : ℕ} (j : Fin n) (T : Ops ℂ p) :
    dyadic p n j.val T = averagedCoefficient (compress (cubeEmbedding n) hp T) {j} := by
  classical
  simp only [dyadic, j.isLt, if_true, LinearMap.smul_apply, LinearMap.sum_apply,
    ContinuousLinearMap.coe_coe, smul_eq_mul, matrixEntry_apply, averagedCoefficient,
    Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    PiLp.basisFun_apply, compress_single_apply, cubeEmbedding_apply]
  congr 1
  let f (k : ℕ) : ℂ := T (lp.single p k 1) (k ^^^ 2 ^ j.val)
  calc
    ∑ k ∈ Finset.range (2^n), f k = ∑ k : Fin (2^n), f k := (Fin.sum_univ_eq_sum_range f _).symm
    _ = ∑ v : Fin n → Bool, f (cubeCode v) := ((cubeCodeEquiv n).sum_comp (fun k => f k.val)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      have he : cubeCode (flipBits {j} v) = cubeCode v ^^^ 2 ^ j.val := by
        have hf : flipBits {j} v = fun i => if i = j then !(v i) else v i := by
          funext i
          simp [flipBits]
        rw [hf, cubeCode_flip]
      rw [he]

private theorem dyadic_sum_le_cube {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) (T : Ops 𝕜 p)
    (s : Finset ℕ) : ∑ j ∈ s, ‖dyadic p n j T‖ ≤ ∑ j : Fin n, ‖dyadic p n j.val T‖ := by
  classical
  rw [Fin.sum_univ_eq_sum_range (fun j => ‖dyadic p n j T‖)]
  calc
    _ = ∑ j ∈ s.filter (· < n), ‖dyadic p n j T‖ := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j hj hnot
      have hn : ¬ j < n := fun h => hnot (Finset.mem_filter.mpr ⟨hj,h⟩)
      simp [dyadic, hn]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2) (fun _ _ _ => norm_nonneg _)

/-- Every dyadic row of singleton matrix-entry means satisfies the same ℓ¹ bound. -/
theorem dyadic_rowBound_complex (hp : 1 < p.toReal) (hp₂ : p.toReal ≠ 2) :
    RowBound (dyadic (𝕜 := ℂ) p) (ellipseConstant p.toReal)⁻¹ := by
  intro n T s
  have hp0 : 0 < p.toReal := zero_lt_one.trans hp
  obtain ⟨_, _, _, hpos⟩ := exists_ratio_ellipseConstant hp hp₂
  apply (dyadic_sum_le_cube n T s).trans
  have h := (ellipseConstant_mul_sum_averaged_le hp hp₂ (compress (cubeEmbedding n) hp0 T)).trans
    (norm_compress_le (cubeEmbedding n) hp0 T)
  simp only [← dyadic_eq_averaged] at h
  calc
    _ = (ellipseConstant p.toReal)⁻¹ *
        (ellipseConstant p.toReal * ∑ j : Fin n, ‖dyadic p n j.val T‖) := by
      rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hpos.le)

end
end GrothendieckLp
