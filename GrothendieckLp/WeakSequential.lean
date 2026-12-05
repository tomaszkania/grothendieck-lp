import GrothendieckLp.TheoremA
import Mathlib.Tactic

/-! # Weak sequential incompleteness of the dual

The partial sums of the coordinate evaluations of a split ℓ¹ are weakly Cauchy.
Their weak-star limit takes value one on every lifted unit vector, whereas each
partial sum is eventually zero on those vectors. A bidual cluster point of the
unit vectors separates these two behaviours.
-/

noncomputable section

open Filter Topology
open scoped ENNReal BigOperators

namespace GrothendieckLp

/-- Weak sequential completeness, tested on scalar continuous linear functionals. -/
def IsWeaklySequentiallyComplete (𝕜 X : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∀ u : ℕ → X, (∀ f : StrongDual 𝕜 X, CauchySeq (fun n => f (u n))) →
    ∃ x : X, ∀ f : StrongDual 𝕜 X, Tendsto (fun n => f (u n)) atTop (𝓝 (f x))

/-- Weak sequential completeness of the continuous dual with its operator norm. -/
abbrev IsDualWeaklySequentiallyComplete (𝕜 X : Type*) [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  IsWeaklySequentiallyComplete 𝕜 (StrongDual 𝕜 X)

variable {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

private abbrev OneSeq (𝕜 : Type*) [RCLike 𝕜] := lp (fun _ : ℕ => 𝕜) 1

private def coordDual (R : X →L[𝕜] OneSeq 𝕜) (k : ℕ) : StrongDual 𝕜 X :=
  LinearMap.mkContinuous
    { toFun := fun x => R x k
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun c x => by rw [map_smul]; rfl }
    ‖R‖ (fun x => (lp.norm_apply_le_norm (by simp) (R x) k).trans (R.le_opNorm x))

private theorem sum_weight_coord_le (R : X →L[𝕜] OneSeq 𝕜)
    (s : Finset ℕ) (c : ℕ → 𝕜) (hc : ∀ k, ‖c k‖ ≤ 1) :
    ‖∑ k ∈ s, c k • coordDual R k‖ ≤ ‖R‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  calc
    ‖∑ k ∈ s, c k * coordDual R k x‖ ≤ ∑ k ∈ s, ‖c k * coordDual R k x‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ s, ‖R x k‖ := Finset.sum_le_sum fun k _ => by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hc k) (norm_nonneg _)).trans_eq (one_mul _)
    _ ≤ ‖R x‖ := by simpa using lp.sum_rpow_le_norm_rpow (by simp) (R x) s
    _ ≤ _ := R.le_opNorm x

private theorem summable_bidually_coord (R : X →L[𝕜] OneSeq 𝕜)
    (Φ : StrongDual 𝕜 (StrongDual 𝕜 X)) : Summable (fun k => Φ (coordDual R k)) := by
  let z k := Φ (coordDual R k)
  let c k := (‖z k‖ : 𝕜) / z k
  have hc k : ‖c k‖ ≤ 1 := by
    by_cases hz : z k = 0
    · simp [c, hz]
    · simp [c, norm_div, hz]
  have hcz k : c k * z k = (‖z k‖ : 𝕜) := by
    by_cases hz : z k = 0
    · simp [c, hz]
    · exact div_mul_cancel₀ _ hz
  apply Summable.of_norm
  refine summable_of_sum_le (c := ‖Φ‖ * ‖R‖) (fun k => norm_nonneg _) fun s => ?_
  have he : Φ (∑ k ∈ s, c k • coordDual R k) = ((∑ k ∈ s, ‖z k‖ : ℝ) : 𝕜) := by
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ => hcz k
  have hb := (Φ.le_opNorm (∑ k ∈ s, c k • coordDual R k)).trans
    (mul_le_mul_of_nonneg_left (sum_weight_coord_le R s c hc) (norm_nonneg _))
  rw [he, RCLike.norm_ofReal, abs_of_nonneg (Finset.sum_nonneg fun k _ => norm_nonneg (z k))] at hb
  exact hb

/-- A split copy of ℓ¹ in X gives a weakly Cauchy sequence in X* with no weak limit. -/
theorem dual_not_weaklySequentiallyComplete_of_split (J : lp (fun _ : ℕ => 𝕜) 1 →L[𝕜] X)
    (R : X →L[𝕜] lp (fun _ : ℕ => 𝕜) 1) (hs : ∀ a, R (J a) = a) :
    ¬ IsWeaklySequentiallyComplete 𝕜 (StrongDual 𝕜 X) := by
  let e (k : ℕ) : OneSeq 𝕜 := lp.single 1 k 1
  let u (m : ℕ) : StrongDual 𝕜 X := ∑ k ∈ Finset.range m, coordDual R k
  have hu (Φ : StrongDual 𝕜 (StrongDual 𝕜 X)) : CauchySeq (fun m => Φ (u m)) := by
    simpa [u] using (summable_bidually_coord R Φ).hasSum.tendsto_sum_nat.cauchySeq
  intro hc
  obtain ⟨v, hv⟩ := hc u hu
  have hu_apply (m k : ℕ) : u m (J (e k)) = if k < m then 1 else 0 := by
    simp only [u, ContinuousLinearMap.sum_apply]
    change (∑ i ∈ Finset.range m, R (J (e k)) i) = _
    rw [hs]
    simp [e, Pi.single_apply, Finset.sum_ite_eq']
  have hv_one (k : ℕ) : v (J (e k)) = 1 := by
    apply tendsto_nhds_unique (hv (NormedSpace.inclusionInDoubleDual 𝕜 X (J (e k))))
    exact tendsto_const_nhds.congr' ((eventually_gt_atTop k).mono (fun m hm => by
      change 1 = u m (J (e k)); rw [hu_apply, if_pos hm]))
  obtain ⟨Φ, hΦ⟩ := exists_bidually_limiting (𝕜 := 𝕜) (fun k => J (e k)) ‖J‖ (fun k => by
    simpa [e, lp.norm_single] using J.le_opNorm (e k))
  have hΦv : Φ v = 1 := tendsto_nhds_unique (hΦ v) (tendsto_const_nhds.congr fun k => (hv_one k).symm)
  have hΦu (m : ℕ) : Φ (u m) = 0 := by
    apply tendsto_nhds_unique (hΦ (u m))
    apply tendsto_const_nhds.congr'
    exact Nat.hyperfilter_le_atTop ((eventually_ge_atTop m).mono fun k hk => by
      change 0 = u m (J (e k))
      rw [hu_apply, if_neg (not_lt.mpr hk)])
  have hzero : Tendsto (fun m => Φ (u m)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun m => (hΦu m).symm
  exact zero_ne_one ((tendsto_nhds_unique hzero (hv Φ)).trans hΦv)

/-- The duals of the operator algebra and the Calkin space both fail weak sequential completeness. -/
theorem Splitting.duals_not_weaklySequentiallyComplete {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {U : Ultrafilter ℕ} {hp : 0 < p.toReal} {C : ℝ} {R : Ops 𝕜 p →L[𝕜] Seq 𝕜 1}
    (h : Splitting U hp C R) :
    (¬ IsDualWeaklySequentiallyComplete 𝕜 (Ops 𝕜 p)) ∧
    (¬ IsDualWeaklySequentiallyComplete 𝕜 (Calkin 𝕜 p)) := by
  obtain ⟨j, r, hr⟩ := h.calkin_split
  exact ⟨dual_not_weaklySequentiallyComplete_of_split (digitEmbedding hp) R
    (DFunLike.congr_fun h.left_inverse), dual_not_weaklySequentiallyComplete_of_split (𝕜 := 𝕜) (X := Calkin 𝕜 p) j r hr⟩

end GrothendieckLp
