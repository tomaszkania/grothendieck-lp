import Mathlib.Analysis.Normed.Lp.LpEquiv
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic

/-! Digit flips, their absolutely convergent synthesis operator, and dyadic matrix entries. -/

noncomputable section

open scoped ENNReal BigOperators
open Filter Topology

namespace GrothendieckLp

abbrev Seq (𝕜 : Type*) [NormedAddCommGroup 𝕜] (p : ℝ≥0∞) := lp (fun _ : ℕ => 𝕜) p
abbrev Ops (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] := Seq 𝕜 p →L[𝕜] Seq 𝕜 p

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

def digitEquiv (j : ℕ) : ℕ ≃ ℕ where
  toFun k := k ^^^ 2 ^ j
  invFun k := k ^^^ 2 ^ j
  left_inv := Nat.xor_cancel_right _
  right_inv := Nat.xor_cancel_right _

def digitTranslation (hp : 0 < p.toReal) (j : ℕ) : Ops 𝕜 p := by
  let e := digitEquiv j
  let L : Seq 𝕜 p →ₗ[𝕜] Seq 𝕜 p :=
    { toFun := fun x => ⟨fun k => x (e k), (memℓp_gen_iff hp).2
          (((lp.memℓp x).summable hp).comp_injective e.injective)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.mkContinuous 1 (fun x => by
    rw [one_mul, lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
    exact le_of_eq (congrArg (fun t : ℝ => t ^ (1 / p.toReal))
      (e.tsum_eq (fun k => ‖x k‖ ^ p.toReal))))

@[simp] theorem digitTranslation_apply (hp : 0 < p.toReal) (j k : ℕ) (x : Seq 𝕜 p) :
    digitTranslation hp j x k = x (k ^^^ 2 ^ j) := rfl

theorem norm_digitTranslation_le (hp : 0 < p.toReal) (j : ℕ) :
    ‖digitTranslation (𝕜 := 𝕜) hp j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
  exact le_of_eq (congrArg (fun t : ℝ => t ^ (1 / p.toReal))
    ((digitEquiv j).tsum_eq (fun k => ‖x k‖ ^ p.toReal)))

private theorem l1_hasSum_norm (a : Seq 𝕜 1) : HasSum (fun j => ‖a j‖) ‖a‖ := by
  simpa using lp.hasSum_norm (p := (1 : ℝ≥0∞)) (by simp) a

private theorem series_le {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (a : Seq 𝕜 1) (v : ℕ → F) (hv : ∀ j, ‖v j‖ ≤ 1) (j : ℕ) :
    ‖a j • v j‖ ≤ ‖a j‖ := by
  simpa using (norm_smul_le (a j) (v j)).trans (mul_le_mul_of_nonneg_left (hv j) (norm_nonneg _))

private theorem series_summable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [CompleteSpace F] (a : Seq 𝕜 1) (v : ℕ → F) (hv : ∀ j, ‖v j‖ ≤ 1) :
    Summable fun j => a j • v j :=
  (l1_hasSum_norm a).summable.of_norm_bounded (series_le a v hv)

def synthesis {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (v : ℕ → F) (hv : ∀ j, ‖v j‖ ≤ 1) : Seq 𝕜 1 →L[𝕜] F := by
  let L : Seq 𝕜 1 →ₗ[𝕜] F :=
    { toFun := fun a => ∑' j, a j • v j
      map_add' := fun a b => by
        simpa only [lp.coeFn_add, Pi.add_apply, add_smul] using
          (series_summable a v hv).tsum_add (series_summable b v hv)
      map_smul' := fun c a => by
        simpa only [lp.coeFn_smul, Pi.smul_apply, smul_assoc, RingHom.id_apply] using
          (series_summable a v hv).tsum_const_smul c }
  exact L.mkContinuous 1 fun a => by
    rw [one_mul]
    exact tsum_of_norm_bounded (l1_hasSum_norm a) (series_le a v hv)

theorem synthesis_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (v : ℕ → F) (hv : ∀ j, ‖v j‖ ≤ 1) : ‖synthesis (𝕜 := 𝕜) v hv‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by
    rw [one_mul]; exact tsum_of_norm_bounded (l1_hasSum_norm a) (series_le a v hv)

def digitEmbedding (hp : 0 < p.toReal) : Seq 𝕜 1 →L[𝕜] Ops 𝕜 p :=
  synthesis (digitTranslation hp) (norm_digitTranslation_le hp)

def matrixEntry (p : ℝ≥0∞) [Fact (1 ≤ p)] (i k : ℕ) : Ops 𝕜 p →L[𝕜] 𝕜 := by
  let L : Ops 𝕜 p →ₗ[𝕜] 𝕜 :=
    { toFun := fun T => T (lp.single p k (1 : 𝕜)) i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hp0 : 0 < p := zero_lt_one.trans_le Fact.out
  exact L.mkContinuous 1 fun T => by
    change ‖T (lp.single p k (1 : 𝕜)) i‖ ≤ 1 * ‖T‖
    simpa [lp.norm_single hp0] using
      (lp.norm_apply_le_norm hp0.ne' (T (lp.single p k (1 : 𝕜))) i).trans
        (T.le_opNorm (lp.single p k (1 : 𝕜)))

@[simp] theorem matrixEntry_apply (i k : ℕ) (T : Ops 𝕜 p) :
    matrixEntry p i k T = T (lp.single p k (1 : 𝕜)) i := rfl

theorem entry_flip (hp : 0 < p.toReal) (j k l : ℕ) :
    matrixEntry p (k ^^^ 2 ^ j) k (digitTranslation (𝕜 := 𝕜) hp l) =
      if l = j then 1 else 0 := by
  have h : ((k ^^^ 2 ^ j) ^^^ 2 ^ l = k) ↔ l = j := by
    calc
      _ ↔ k ^^^ (2^j ^^^ 2^l) = k ^^^ 0 := by rw [Nat.xor_assoc, Nat.xor_zero]
      _ ↔ 2^j = (2^l : ℕ) := by rw [Nat.xor_right_inj, Nat.xor_eq_zero]
      _ ↔ l = j := by rw [(Nat.pow_right_injective (by decide : 2 ≤ 2)).eq_iff, eq_comm]
  change (Pi.single (M := fun _ : ℕ => 𝕜) k (1 : 𝕜)) ((k ^^^ 2 ^ j) ^^^ 2 ^ l) = _
  by_cases he : l = j
  · rw [h.mpr he, Pi.single_eq_same, if_pos he]
  · rw [Pi.single_eq_of_ne (mt h.mp he), if_neg he]

theorem entry_digitEmbedding (hp : 0 < p.toReal) (a : Seq 𝕜 1) (j k : ℕ) :
    matrixEntry p (k ^^^ 2 ^ j) k (digitEmbedding hp a) = a j := by
  change matrixEntry p (k ^^^ 2 ^ j) k (∑' l, a l • digitTranslation hp l) = _
  rw [ContinuousLinearMap.map_tsum _ (series_summable a _ (norm_digitTranslation_le hp))]
  simp only [map_smul, entry_flip]
  rw [tsum_eq_single j]
  · simp
  · intro l hl; simp [hl]

/-- The first coordinate corresponds to bit zero. Coordinates outside the cube are zeroed. -/
def dyadic (p : ℝ≥0∞) [Fact (1 ≤ p)] (n j : ℕ) : Ops 𝕜 p →ₗ[𝕜] 𝕜 :=
  if j < n then ((2 ^ n : ℕ) : 𝕜)⁻¹ • ∑ k ∈ Finset.range (2 ^ n),
    (matrixEntry (𝕜 := 𝕜) p (k ^^^ 2 ^ j) k).toLinearMap else 0

theorem dyadic_embedding (hp : 0 < p.toReal) (a : Seq 𝕜 1) {n j : ℕ} (hj : j < n) :
    dyadic p n j (digitEmbedding hp a) = a j := by
  simp [dyadic, hj, LinearMap.sum_apply, -matrixEntry_apply, entry_digitEmbedding,
    nsmul_eq_mul, smul_eq_mul]

end GrothendieckLp
