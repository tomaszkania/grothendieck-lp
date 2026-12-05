import GrothendieckLp.Compression
import GrothendieckLp.Compact
import GrothendieckLp.Limit
import GrothendieckLp.Operators
import GrothendieckLp.Grothendieck
import GrothendieckLp.DyadicBound
import GrothendieckLp.Real
import GrothendieckLp.Complemented

/-! # The mixed-norm sum of dyadic blocks

Compressing the same operator to successive dyadic blocks gives a diagonal operator.
Conversely, we extract each diagonal block of an arbitrary operator, extend it by
zero, and apply the dyadic row estimates. On compact operators the extracted norms
tend to zero, since an ℓʳ-compact set has uniformly small block coordinates.
-/

namespace GrothendieckLp

noncomputable section

open Filter
open scoped ENNReal BigOperators Topology

abbrev DyadicBlock (𝕜 : Type*) (p : ℝ≥0∞) (n : ℕ) :=
  PiLp p (fun _ : Fin (2 ^ n) => 𝕜)

abbrev BlockSum (𝕜 : Type*) [RCLike 𝕜] (p r : ℝ≥0∞) [Fact (1 ≤ p)] :=
  lp (DyadicBlock 𝕜 p) r

variable {𝕜 : Type*} [RCLike 𝕜] {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]

private abbrev BOp (𝕜 : Type*) [RCLike 𝕜] (p r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ r)] :=
  BlockSum 𝕜 p r →L[𝕜] BlockSum 𝕜 p r

omit [Fact (1 ≤ r)] in
private theorem component_le (hp : 0 < p.toReal) (T : Ops 𝕜 p)
    (x : BlockSum 𝕜 p r) (n : ℕ) :
    ‖compress Fin.valEmbedding hp T (x n)‖ ≤ ‖T‖ * ‖x n‖ :=
  ((compress Fin.valEmbedding hp T).le_opNorm _).trans <|
    mul_le_mul_of_nonneg_right (norm_compress_le _ hp T) (norm_nonneg _)

private def diagonalLinear (hp : 0 < p.toReal) (hr : 0 < r.toReal) (T : Ops 𝕜 p) :
    BlockSum 𝕜 p r →ₗ[𝕜] BlockSum 𝕜 p r where
  toFun x := ⟨fun n => compress Fin.valEmbedding hp T (x n), memℓp_gen <| by
    refine (((lp.memℓp x).summable hr).mul_left (‖T‖ ^ r.toReal)).of_nonneg_of_le
      (fun _ => Real.rpow_nonneg (norm_nonneg _) _) (fun n => ?_)
    rw [← Real.mul_rpow (norm_nonneg T) (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (component_le hp T x n) hr.le⟩
  map_add' x y := lp.ext <| funext fun n => (compress Fin.valEmbedding hp T).map_add (x n) (y n)
  map_smul' c x := lp.ext <| funext fun n => (compress Fin.valEmbedding hp T).map_smul c (x n)

private theorem diagonal_bound (hp : 0 < p.toReal) (hr : 0 < r.toReal) (T : Ops 𝕜 p)
    (x : BlockSum 𝕜 p r) : ‖diagonalLinear hp hr T x‖ ≤ ‖T‖ * ‖x‖ := by
  apply lp.norm_le_of_forall_sum_le hr (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro s
  rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  calc
    _ ≤ ∑ n ∈ s, ‖T‖ ^ r.toReal * ‖x n‖ ^ r.toReal := by
      apply Finset.sum_le_sum
      intro n _
      rw [← Real.mul_rpow (norm_nonneg T) (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (component_le hp T x n) hr.le
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (lp.sum_rpow_le_norm_rpow hr x s)
        (Real.rpow_nonneg (norm_nonneg _) _)

private def diagonalOperator (hp : 0 < p.toReal) (hr : 0 < r.toReal) (T : Ops 𝕜 p) :
    BOp 𝕜 p r := (diagonalLinear hp hr T).mkContinuous ‖T‖ (diagonal_bound hp hr T)

private def diagonalLift (hp : 0 < p.toReal) (hr : 0 < r.toReal) : Ops 𝕜 p →L[𝕜] BOp 𝕜 p r :=
  LinearMap.mkContinuous
    { toFun := diagonalOperator hp hr
      map_add' := fun T S => ContinuousLinearMap.ext fun x => lp.ext <| funext fun n =>
        (restrictCoordinates Fin.valEmbedding hp).map_add (T _) (S _)
      map_smul' := fun c T => ContinuousLinearMap.ext fun x => lp.ext <| funext fun n =>
        (restrictCoordinates Fin.valEmbedding hp).map_smul c (T _) }
    1 fun T => by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (diagonal_bound hp hr T)

private def toBlock (hp : 0 < p.toReal) (n : ℕ) :
    Seq 𝕜 p →L[𝕜] BlockSum 𝕜 p r :=
  (lp.singleContinuousLinearMap 𝕜 (DyadicBlock 𝕜 p) r n).comp
    (restrictCoordinates Fin.valEmbedding hp)

private theorem norm_toBlock_le (hp : 0 < p.toReal) (n : ℕ) (x : Seq 𝕜 p) :
    ‖toBlock (r := r) hp n x‖ ≤ ‖x‖ := by
  change ‖lp.single (E := DyadicBlock 𝕜 p) r n (restrictCoordinates Fin.valEmbedding hp x)‖ ≤ ‖x‖
  rw [lp.norm_single (zero_lt_one.trans_le (Fact.out : 1 ≤ r))]
  exact norm_restrictCoordinates_le _ hp x

private def fromBlock (hp : 0 < p.toReal) (n : ℕ) :
    BlockSum 𝕜 p r →L[𝕜] Seq 𝕜 p :=
  let L : BlockSum 𝕜 p r →ₗ[𝕜] DyadicBlock 𝕜 p n :=
    { toFun := fun x => x n
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  (extendCoordinates Fin.valEmbedding hp).comp (L.mkContinuous 1 (fun x => by
    simpa using lp.norm_apply_le_norm (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' x n))

private def extracted (hp : 0 < p.toReal) (n : ℕ) : BOp 𝕜 p r →ₗ[𝕜] Ops 𝕜 p where
  toFun T := (fromBlock hp n).comp (T.comp (toBlock hp n))
  map_add' T S := ContinuousLinearMap.ext fun x => (fromBlock hp n).map_add (T (toBlock hp n x)) (S (toBlock hp n x))
  map_smul' c T := ContinuousLinearMap.ext fun x => (fromBlock hp n).map_smul c (T (toBlock hp n x))

private theorem norm_extracted_le (hp : 0 < p.toReal) (n : ℕ) (T : BOp 𝕜 p r) :
    ‖extracted hp n T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  change ‖extendCoordinates Fin.valEmbedding hp (T (toBlock hp n x) n)‖ ≤ _
  rw [norm_extendCoordinates]
  exact (lp.norm_apply_le_norm (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' _ _).trans
    ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_toBlock_le hp n x) (norm_nonneg T)))

private theorem extracted_compact (hp : 0 < p.toReal) (hr : 0 < r.toReal)
    (T : BOp 𝕜 p r) (hT : IsCompactOperator T) :
    Tendsto (fun n => ‖extracted hp n T‖) atTop (𝓝 0) := by
  obtain ⟨K, hK, hTK⟩ := hT.image_closedBall_subset_compact (f := T.toLinearMap) 1
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [compact_lp_uniform_coordinates hr hK (ε/2) (half_pos hε)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hε).le ?_) (half_lt_self hε)
  intro x hx
  have hm : toBlock (r := r) hp n x ∈ Metric.closedBall 0 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right, hx] using (norm_toBlock_le (r := r) hp n x)
  change ‖extendCoordinates Fin.valEmbedding hp (T (toBlock hp n x) n)‖ ≤ _
  rw [norm_extendCoordinates]
  exact (hn _ (hTK ⟨_, hm, rfl⟩)).le

private def blockRows (hp : 0 < p.toReal) (n j : ℕ) : BOp 𝕜 p r →ₗ[𝕜] 𝕜 :=
  (dyadic p n j).comp (extracted hp n)

private theorem block_rowBound (hp : 0 < p.toReal) {C : ℝ} (hC : 0 ≤ C)
    (h : RowBound (dyadic (𝕜 := 𝕜) p) C) : RowBound (blockRows (𝕜 := 𝕜) (r := r) hp) C :=
  fun n T s => (h n (extracted hp n T) s).trans (mul_le_mul_of_nonneg_left (norm_extracted_le hp n T) hC)

private theorem restricted_single (hp : 0 < p.toReal) {n : ℕ} (k : Fin (2^n)) :
    restrictCoordinates Fin.valEmbedding hp (lp.single (E := fun _ : ℕ => 𝕜) p k.val 1) =
      WithLp.toLp p (Pi.single k 1 : Fin (2^n) → 𝕜) := by
  ext i
  change Pi.single (M := fun _ : ℕ => 𝕜) k.val 1 i.val = Pi.single (M := fun _ : Fin (2^n) => 𝕜) k 1 i
  by_cases h : i = k
  · subst i; simp
  · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (show i.val ≠ k.val from fun he => h (Fin.ext he))]

private theorem extracted_diagonal_entry (hp : 0 < p.toReal) (hr : 0 < r.toReal) {n : ℕ}
    (T : Ops 𝕜 p) (i k : Fin (2^n)) :
    matrixEntry p i.val k.val (extracted hp n (diagonalLift hp hr T)) = matrixEntry p i.val k.val T := by
  change extendCoordinates Fin.valEmbedding hp
    (compress Fin.valEmbedding hp T ((lp.single (E := DyadicBlock 𝕜 p) r n
      (restrictCoordinates Fin.valEmbedding hp (lp.single p k.val 1))) n)) i.val = _
  rw [show i.val = Fin.valEmbedding i from rfl, extendCoordinates_apply]
  rw [lp.single_apply_self, restricted_single hp k]
  exact compress_single_apply Fin.valEmbedding hp T i k

private theorem extracted_diagonal_dyadic (hp : 0 < p.toReal) (hr : 0 < r.toReal)
    (n j : ℕ) (T : Ops 𝕜 p) :
    blockRows hp n j (diagonalLift hp hr T) = dyadic p n j T := by
  change dyadic p n j (extracted hp n (diagonalLift hp hr T)) = _
  by_cases hj : j < n
  · simp only [dyadic, hj, if_true, LinearMap.smul_apply, LinearMap.sum_apply, ContinuousLinearMap.coe_coe]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hi := Nat.xor_lt_two_pow hk' (Nat.pow_lt_pow_right (by decide : 1 < 2) hj)
    exact extracted_diagonal_entry hp hr T ⟨_,hi⟩ ⟨_,hk'⟩
  · simp [dyadic,hj]

private theorem block_row_compact (hp : 0 < p.toReal) (hr : 0 < r.toReal) {C : ℝ}
    (h : RowBound (dyadic (𝕜 := 𝕜) p) C) (T : BOp 𝕜 p r) (hT : IsCompactOperator T) (j : ℕ) :
    Tendsto (fun n => blockRows hp n j T) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hb (n : ℕ) : ‖blockRows hp n j T‖ ≤ C * ‖extracted hp n T‖ := by
    simpa only [blockRows, LinearMap.comp_apply, Finset.sum_singleton] using h n (extracted hp n T) {j}
  exact squeeze_zero (fun n => norm_nonneg (blockRows hp n j T)) hb
    (by simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul (extracted_compact hp hr T hT))

/-- Every uniform dyadic row estimate yields a complemented ℓ¹ in the block
operator algebra, with retraction zero on compact operators. -/
theorem block_split_of_rowBound (hp : 0 < p.toReal) (hr : 0 < r.toReal)
    {C : ℝ} (hC : 0 ≤ C) (h : RowBound (dyadic (𝕜 := 𝕜) p) C) :
    ∃ (J : Seq 𝕜 1 →L[𝕜] (BlockSum 𝕜 p r →L[𝕜] BlockSum 𝕜 p r))
      (R : (BlockSum 𝕜 p r →L[𝕜] BlockSum 𝕜 p r) →L[𝕜] Seq 𝕜 1),
      (∀ a, R (J a) = a) ∧ (∀ T : BlockSum 𝕜 p r →L[𝕜] BlockSum 𝕜 p r, IsCompactOperator T → R T = 0) := by
  let J := (diagonalLift hp hr).comp (digitEmbedding (𝕜 := 𝕜) hp)
  let F := blockRows (𝕜 := 𝕜) (r := r) hp
  have hb : RowBound F C := block_rowBound hp hC h
  let R := boundedCoordinateLimit freeNat F C hC hb
  refine ⟨J, R, ?_, ?_⟩
  · have hs : R.comp J = ContinuousLinearMap.id 𝕜 _ := by
      apply boundedCoordinateLimit_splits freeNat F C hC hb freeNat_le_atTop
      intro a j
      filter_upwards [eventually_gt_atTop j] with n hn
      exact (extracted_diagonal_dyadic hp hr n j (digitEmbedding hp a)).trans
        (dyadic_embedding hp a hn)
    exact fun a => DFunLike.congr_fun hs a
  · intro T hT
    apply boundedCoordinateLimit_vanishes freeNat F C hC hb freeNat_le_atTop
    exact block_row_compact hp hr h T hT

abbrev BlockOperators (𝕜 : Type*) [RCLike 𝕜] (p r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ r)] :=
  BlockSum 𝕜 p r →L[𝕜] BlockSum 𝕜 p r

abbrev BlockCalkin (𝕜 : Type*) [RCLike 𝕜] (p r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ r)] :=
  BlockOperators 𝕜 p r ⧸ compactOperator (RingHom.id 𝕜) (BlockSum 𝕜 p r) (BlockSum 𝕜 p r)

/-- The two closed complemented copies of ℓ¹ and the failure of the Grothendieck property. -/
structure BlockConclusion (𝕜 : Type*) [RCLike 𝕜] (p r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ r)] : Prop where
  operator_copy : ∃ W : Submodule 𝕜 (BlockOperators 𝕜 p r),
    W.ClosedComplemented ∧ Nonempty (Seq 𝕜 1 ≃L[𝕜] W)
  calkin_copy : ∃ W : Submodule 𝕜 (BlockCalkin 𝕜 p r),
    W.ClosedComplemented ∧ Nonempty (Seq 𝕜 1 ≃L[𝕜] W)
  not_grothendieck : ¬ IsGrothendieck 𝕜 (BlockOperators 𝕜 p r) ∧ ¬ IsGrothendieck 𝕜 (BlockCalkin 𝕜 p r)

theorem blockConclusion_of_rowBound (hp : 0 < p.toReal) (hr : 0 < r.toReal)
    {C : ℝ} (hC : 0 ≤ C) (h : RowBound (dyadic (𝕜 := 𝕜) p) C) : BlockConclusion 𝕜 p r := by
  obtain ⟨J,R,hs,hv⟩ := block_split_of_rowBound hp hr hC h
  obtain ⟨j,q,hq⟩ := quotient_split_of_vanishing
    (compactOperator (RingHom.id 𝕜) (BlockSum 𝕜 p r) (BlockSum 𝕜 p r)) J R hs hv
  exact ⟨⟨_, splitRange_closedComplemented J R hs, ⟨splitRangeEquiv J R hs⟩⟩,
    ⟨_, splitRange_closedComplemented j q hq, ⟨splitRangeEquiv j q hq⟩⟩,
    operators_and_calkin_not_isGrothendieck J R hs hv⟩

/-- The block-sum corollary over both scalar fields. -/
theorem mixed_norm_block_corollary (hp : 1 < p.toReal) (hp₂ : p.toReal ≠ 2) (hr : 1 < r.toReal) :
    BlockConclusion ℝ p r ∧ BlockConclusion ℂ p r := by
  obtain ⟨_,_,_,hpos⟩ := exists_ratio_ellipseConstant hp hp₂
  have hc := dyadic_rowBound_complex hp hp₂
  have hf := inv_nonneg.mpr hpos.le
  exact ⟨blockConclusion_of_rowBound (zero_lt_one.trans hp) (zero_lt_one.trans hr) hf
      (real_dyadic_rowBound_exact (zero_lt_one.trans hp) hc),
    blockConclusion_of_rowBound (zero_lt_one.trans hp) (zero_lt_one.trans hr) hf hc⟩

end
end GrothendieckLp
