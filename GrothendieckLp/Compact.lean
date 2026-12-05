import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Nat.Bitwise

/-! Compact operators have vanishing averaged matrix entries along Boolean translations.
We first prove uniform decay of the coordinates on compact subsets of sequence space.
This avoids any identification of the dual of the ambient ℓᵖ space. -/

namespace GrothendieckLp

open Filter Set
open scoped ENNReal Topology BigOperators

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- On a compact subset of finite-exponent ℓᵖ, coordinate norms vanish uniformly. -/
theorem compact_lp_uniform_coordinates {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]
    (hp : 0 < p.toReal) {K : Set (lp E p)} (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in (atTop : Filter ℕ), ∀ x ∈ K, ‖x n‖ < ε := by
  obtain ⟨s, _, hs, hcov⟩ := hK.finite_cover_balls (half_pos hε)
  have he : ∀ᶠ n in (atTop : Filter ℕ), ∀ y ∈ s, ‖y n‖ < ε / 2 := by
    refine hs.eventually_all.mpr fun y _ => ?_
    have ht := ((lp.memℓp y).summable hp).tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop] at ht
    filter_upwards [ht.eventually_lt_const (Real.rpow_pos_of_pos (half_pos hε) p.toReal)] with n hn
    exact (Real.rpow_lt_rpow_iff (norm_nonneg _) (half_pos hε).le hp).mp hn
  filter_upwards [he] with n hn x hx
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hcov hx)
  obtain ⟨hys, hxy⟩ := Set.mem_iUnion.mp hy
  have hdiff : ‖x n - y n‖ ≤ ‖x - y‖ :=
    lp.norm_apply_le_norm (ENNReal.toReal_pos_iff.mp hp).1.ne' (x - y) n
  have hdist : ‖x - y‖ < ε / 2 := by simpa [dist_eq_norm] using hxy
  calc
    ‖x n‖ ≤ ‖y n‖ + ‖x n - y n‖ := norm_le_norm_add_norm_sub' _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hn y hys) (hdiff.trans_lt hdist)
    _ = ε := add_halves ε

/-- For compact operators on ℓᵖ, every matrix diagonal selected by an injective
row permutation tends to zero as the column tends to infinity. -/
theorem compact_permuted_entries_tendsto_zero (hp : 0 < p.toReal)
    (T : lp (fun _ : ℕ => 𝕜) p →L[𝕜] lp (fun _ : ℕ => 𝕜) p)
    (hT : IsCompactOperator T) {σ : ℕ → ℕ} (hσ : Function.Injective σ) :
    Tendsto (fun k : ℕ => (T (lp.single p k (1 : 𝕜))) (σ k)) atTop (𝓝 0) := by
  obtain ⟨K, hK, hTK⟩ := hT.image_closedBall_subset_compact (f := T.toLinearMap) 1
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h := hσ.nat_tendsto_atTop.eventually (compact_lp_uniform_coordinates hp hK ε hε)
  filter_upwards [h] with k hk
  have hmem : lp.single (E := fun _ : ℕ => 𝕜) p k 1 ∈ Metric.closedBall 0 1 := by
    simp [Metric.mem_closedBall, dist_zero_right, lp.norm_single (ENNReal.toReal_pos_iff.mp hp).1]
  simpa only [dist_zero_right] using hk (T (lp.single p k 1)) (hTK ⟨_, hmem, rfl⟩)

/-- The finite averages used in the coefficient retraction annihilate compacts in the limit. -/
theorem compact_cube_average_tendsto_zero (hp : 0 < p.toReal)
    (T : lp (fun _ : ℕ => 𝕜) p →L[𝕜] lp (fun _ : ℕ => 𝕜) p)
    (hT : IsCompactOperator T) (j : ℕ) :
    Tendsto (fun n : ℕ => (((2 : 𝕜) ^ n)⁻¹) *
      ∑ k ∈ Finset.range (2 ^ n), (T (lp.single p k (1 : 𝕜))) (k ^^^ 2 ^ j))
      atTop (𝓝 0) := by
  have he := compact_permuted_entries_tendsto_zero hp T hT (Nat.xor_left_injective (n := 2 ^ j))
  have hav := he.cesaro_smul.comp (Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2))
  simpa [Function.comp_def, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_inv, RCLike.ofReal_natCast] using hav

end GrothendieckLp
