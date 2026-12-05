import GrothendieckLp.Operators
import GrothendieckLp.Limit

/-! # The norm of the embedding and positivity of the splitting

On either scalar field we use the entrywise order on operator matrices. In
the complex case a nonnegative scalar is a real number greater than or equal
to zero. This cone is closed under the ultralimits in the construction.
-/

noncomputable section

open Filter Topology
open scoped ENNReal BigOperators ComplexOrder

namespace GrothendieckLp

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The basis vector with index `j` is sent to the flip of bit `j`. -/
theorem digitEmbedding_single (hp : 0 < p.toReal) (j : ℕ) :
    digitEmbedding hp (lp.single 1 j (1 : 𝕜)) = digitTranslation hp j := by
  change (∑' l, (lp.single 1 j (1 : 𝕜) : Seq 𝕜 1) l • digitTranslation hp l) = _
  rw [tsum_eq_single j]
  · simp
  · intro l hl
    simp [Pi.single_eq_of_ne hl]

/-- On a Dirac vector the same bit flip permutes its index and preserves its value. -/
theorem digitTranslation_single (hp : 0 < p.toReal) (j k : ℕ) (c : 𝕜) :
    digitTranslation hp j (lp.single p k c) = lp.single p (k ^^^ 2 ^ j) c := by
  apply lp.ext
  funext i
  change Pi.single (M := fun _ : ℕ => 𝕜) k c (i ^^^ 2 ^ j) =
    Pi.single (M := fun _ : ℕ => 𝕜) (k ^^^ 2 ^ j) c i
  by_cases h : i = k ^^^ 2 ^ j
  · subst i
    rw [Nat.xor_cancel_right, Pi.single_eq_same, Pi.single_eq_same]
  · have hn : i ^^^ 2 ^ j ≠ k := fun he => h (by
      rw [← he, Nat.xor_cancel_right])
    simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hn]

/-- The embedding has norm one, witnessed by its first basis vector. -/
theorem norm_digitEmbedding (hp : 0 < p.toReal) :
    ‖digitEmbedding (𝕜 := 𝕜) hp‖ = 1 := by
  refine le_antisymm (synthesis_norm_le (𝕜 := 𝕜) (digitTranslation hp) (norm_digitTranslation_le hp)) ?_
  change 1 ≤ ‖digitEmbedding (𝕜 := 𝕜) hp‖
  let e : Seq 𝕜 1 := lp.single 1 0 (1 : 𝕜)
  let d : Seq 𝕜 p := lp.single p 0 (1 : 𝕜)
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  have he : ‖e‖ = 1 := by simp [e, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1)]
  have hd : ‖d‖ = 1 := by simp [d, lp.norm_single hp0]
  have hentry : ‖digitEmbedding hp e d (0 ^^^ 2 ^ 0)‖ = 1 := by
    change ‖matrixEntry p (0 ^^^ 2 ^ 0) 0 (digitEmbedding hp e)‖ = 1
    rw [entry_digitEmbedding]
    simp [e]
  calc
    1 = ‖digitEmbedding hp e d (0 ^^^ 2 ^ 0)‖ := hentry.symm
    _ ≤ ‖digitEmbedding hp e d‖ := lp.norm_apply_le_norm hp0.ne' _ _
    _ ≤ ‖digitEmbedding hp e‖ * ‖d‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖digitEmbedding hp e‖ := by rw [hd, mul_one]
    _ ≤ ‖digitEmbedding (𝕜 := 𝕜) hp‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
    _ = _ := by rw [he, mul_one]

/-- Every matrix entry of the operator is a nonnegative scalar. -/
def EntrywiseNonnegative (T : Ops 𝕜 p) : Prop := ∀ i k, 0 ≤ matrixEntry p i k T

private theorem nonnegative_limit {α : Type*} {l : Filter α} [l.NeBot]
    {f : α → 𝕜} {z : 𝕜} (hz : Tendsto f l (𝓝 z)) (hf : ∀ i, 0 ≤ f i) : 0 ≤ z := by
  apply RCLike.nonneg_iff.mpr
  constructor
  · exact ge_of_tendsto (RCLike.continuous_re.continuousAt.tendsto.comp hz)
      (.of_forall fun i => (RCLike.nonneg_iff.mp (hf i)).1)
  · exact tendsto_nhds_unique (RCLike.continuous_im.continuousAt.tendsto.comp hz)
      (tendsto_const_nhds.congr' (.of_forall fun i => (RCLike.nonneg_iff.mp (hf i)).2.symm))

set_option maxHeartbeats 1000000 in
theorem digitEmbedding_nonnegative (hp : 0 < p.toReal) (a : Seq 𝕜 1)
    (ha : ∀ j, 0 ≤ a j) : EntrywiseNonnegative (digitEmbedding hp a) := by
  intro i k
  have hn : Summable (fun j => ‖a j‖) := by
    simpa using (lp.hasSum_norm (p := (1 : ℝ≥0∞)) (by simp) a).summable
  have hs : Summable (fun j => a j • digitTranslation (𝕜 := 𝕜) hp j) :=
    hn.of_norm_bounded fun j => (norm_smul_le _ _).trans <| by
      simpa using mul_le_mul_of_nonneg_left (norm_digitTranslation_le (𝕜 := 𝕜) hp j)
        (norm_nonneg (a j))
  change 0 ≤ matrixEntry p i k (∑' j, a j • digitTranslation hp j)
  apply nonnegative_limit (𝕜 := 𝕜) (α := Finset ℕ) (l := atTop) ((matrixEntry p i k).hasSum hs.hasSum)
  intro s
  apply Finset.sum_nonneg
  intro j _
  rw [map_smul, smul_eq_mul]
  apply mul_nonneg (ha j)
  change 0 ≤ Pi.single (M := fun _ : ℕ => 𝕜) k (1 : 𝕜) (i ^^^ 2 ^ j)
  by_cases h : i ^^^ 2 ^ j = k
  · rw [h, Pi.single_eq_same]
    exact zero_le_one
  · simp [Pi.single_eq_of_ne h]

theorem dyadic_nonnegative {T : Ops 𝕜 p} (hT : EntrywiseNonnegative T) (n j : ℕ) :
    0 ≤ dyadic p n j T := by
  by_cases h : j < n
  · simp only [dyadic, if_pos h, LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply]
    apply mul_nonneg _ (Finset.sum_nonneg fun k _ => hT _ k)
    apply RCLike.nonneg_iff_exists_ofReal.mpr
    refine ⟨((2 ^ n : ℕ) : ℝ)⁻¹, by positivity, ?_⟩
    push_cast
    simp
  · simp [dyadic, h]

/-- The coordinate ultralimit of the dyadic extraction maps is positive. -/
theorem boundedDyadicLimit_nonnegative (U : Ultrafilter ℕ) (C : ℝ)
    (hC : 0 ≤ C) (hF : RowBound (dyadic (𝕜 := 𝕜) p) C)
    {T : Ops 𝕜 p} (hT : EntrywiseNonnegative T) (j : ℕ) :
    (0 : 𝕜) ≤ boundedCoordinateLimit (𝕜 := 𝕜) U (dyadic (𝕜 := 𝕜) p) C hC hF T j :=
  nonnegative_limit (𝕜 := 𝕜) (tendsto_boundedCoordinateLimit (𝕜 := 𝕜) U (dyadic (𝕜 := 𝕜) p) C hC hF T j)
    (fun n => dyadic_nonnegative hT n j)

end GrothendieckLp
