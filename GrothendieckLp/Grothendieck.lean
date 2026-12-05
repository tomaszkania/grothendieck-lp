import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Operator.Compact

/-! # The sequential obstruction and its passage to the Calkin space

The weak-star and weak limits below use evaluations on the space and its
strong bidual respectively. Banach–Alaoglu provides the functional that sees
every member of the sequence of tails with value one.
-/

noncomputable section

open Filter Topology
open scoped ENNReal BigOperators

namespace GrothendieckLp

/-- The null-sequence formulation of the Grothendieck property. -/
def IsGrothendieck (𝕜 X : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop :=
  ∀ u : ℕ → StrongDual 𝕜 X,
    (∀ x : X, Tendsto (fun n => u n x) atTop (𝓝 0)) →
    ∀ Φ : StrongDual 𝕜 (StrongDual 𝕜 X),
      Tendsto (fun n => Φ (u n)) atTop (𝓝 0)

variable {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Every bounded sequence admits a weak-star bidual limit along the free
ultrafilter on the natural numbers. -/
theorem exists_bidually_limiting (x : ℕ → X) (C : ℝ) (hx : ∀ n, ‖x n‖ ≤ C) :
    ∃ Φ : StrongDual 𝕜 (StrongDual 𝕜 X), ∀ f : StrongDual 𝕜 X,
      Tendsto (fun n => f (x n)) (Filter.hyperfilter ℕ : Filter ℕ) (𝓝 (Φ f)) := by
  let e (n : ℕ) : WeakDual 𝕜 (StrongDual 𝕜 X) :=
    StrongDual.toWeakDual (NormedSpace.inclusionInDoubleDual 𝕜 X (x n))
  let U := Filter.hyperfilter ℕ
  have he (n : ℕ) : e n ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) C := by
    change dist (NormedSpace.inclusionInDoubleDual 𝕜 X (x n)) 0 ≤ C
    calc
      _ = ‖NormedSpace.inclusionInDoubleDual 𝕜 X (x n)‖ :=
        dist_zero_right (NormedSpace.inclusionInDoubleDual 𝕜 X (x n))
      _ ≤ C := (NormedSpace.double_dual_bound 𝕜 X _).trans (hx n)
  obtain ⟨z, _, hz⟩ :=
    (WeakDual.isCompact_closedBall 𝕜 (0 : StrongDual 𝕜 (StrongDual 𝕜 X)) C).ultrafilter_le_nhds'
      (U.map e) (Ultrafilter.mem_map.mpr (Eventually.of_forall he))
  refine ⟨WeakDual.toStrongDual z, fun f => ?_⟩
  have ht : Tendsto e (U : Filter ℕ) (𝓝 z) := hz
  exact ((WeakDual.eval_continuous (𝕜 := 𝕜) f).tendsto z).comp ht

/-- A bounded triangular array distinguishes weak-star nullity from weak nullity. -/
theorem not_isGrothendieck_of_triangular (x : ℕ → X) (h : ℕ → StrongDual 𝕜 X)
    (C : ℝ) (hx : ∀ k, ‖x k‖ ≤ C)
    (htri : ∀ n k, n ≤ k → h n (x k) = 1)
    (htail : ∀ v, Tendsto (fun n => h n v) atTop (𝓝 0)) :
    ¬ IsGrothendieck 𝕜 X := by
  obtain ⟨Φ, hΦ⟩ := exists_bidually_limiting (𝕜 := 𝕜) x C hx
  have hΦ_one (n : ℕ) : Φ (h n) = 1 := by
    apply tendsto_nhds_unique (hΦ (h n))
    apply tendsto_const_nhds.congr'
    exact Nat.hyperfilter_le_atTop ((eventually_ge_atTop n).mono fun k hk => (htri n k hk).symm)
  intro hg
  have hzero := hg h htail Φ
  have hone : Tendsto (fun n => Φ (h n)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun n => (hΦ_one n).symm
  exact zero_ne_one (tendsto_nhds_unique hzero hone)

private theorem summable_norm_one (a : lp (fun _ : ℕ => 𝕜) 1) :
    Summable (fun k : ℕ => ‖a k‖) := by
  simpa using (lp.memℓp a).summable (by simp)

private theorem tsum_norm_one (a : lp (fun _ : ℕ => 𝕜) 1) :
    ∑' k : ℕ, ‖a k‖ = ‖a‖ := by
  simpa using (lp.norm_rpow_eq_tsum (by simp) a).symm

/-- Sum of the coordinates with index at least `m`. -/
def tailFunctional (m : ℕ) : StrongDual 𝕜 (lp (fun _ : ℕ => 𝕜) 1) :=
  let L : lp (fun _ : ℕ => 𝕜) 1 →ₗ[𝕜] 𝕜 :=
    { toFun := fun a => ∑' k, a (k + m)
      map_add' := fun a b => by
        change (∑' k, (a (k + m) + b (k + m))) = _
        exact ((summable_nat_add_iff (f := fun i => a i) m).2 (summable_norm_one a).of_norm).tsum_add
          ((summable_nat_add_iff (f := fun i => b i) m).2 (summable_norm_one b).of_norm)
      map_smul' := fun c a => by
        change (∑' k, c • a (k + m)) = c • _
        exact ((summable_nat_add_iff (f := fun i => a i) m).2 (summable_norm_one a).of_norm).tsum_const_smul c }
  L.mkContinuous 1 fun a => by
    change ‖∑' k, a (k + m)‖ ≤ 1 * ‖a‖
    calc
      _ ≤ ∑' i : ℕ, ‖a (i + m)‖ :=
        norm_tsum_le_tsum_norm ((summable_nat_add_iff (f := fun i => ‖a i‖) m).2
          (summable_norm_one a))
      _ ≤ (∑ i ∈ Finset.range m, ‖a i‖) + (∑' i, ‖a (i + m)‖) :=
        le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      _ = ∑' i : ℕ, ‖a i‖ := (summable_norm_one a).sum_add_tsum_nat_add m
      _ = 1 * ‖a‖ := by rw [one_mul, tsum_norm_one]

theorem tailFunctional_weakStar_null (a : lp (fun _ : ℕ => 𝕜) 1) :
    Tendsto (fun m => tailFunctional m a) atTop (𝓝 0) :=
  tendsto_sum_nat_add a

theorem tailFunctional_unit {m k : ℕ} (hmk : m ≤ k) :
    tailFunctional m (lp.single (E := fun _ : ℕ => 𝕜) 1 k 1) = 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmk
  change (∑' i : ℕ, lp.single (E := fun _ : ℕ => 𝕜) 1 (m+j) 1 (i+m)) = 1
  rw [tsum_eq_single j]
  · simp [Nat.add_comm]
  · intro i hij
    exact lp.single_apply_ne _ _ _ (by omega)

/-- A split copy of ℓ¹ forces failure of the Grothendieck property over either
the real or the complex scalars. -/
theorem not_isGrothendieck_of_split
    (J : lp (fun _ : ℕ => 𝕜) 1 →L[𝕜] X) (R : X →L[𝕜] lp (fun _ : ℕ => 𝕜) 1)
    (hs : ∀ a, R (J a) = a) : ¬ IsGrothendieck 𝕜 X := by
  let e (k : ℕ) := lp.single (E := fun _ : ℕ => 𝕜) 1 k 1
  apply not_isGrothendieck_of_triangular (fun k => J (e k))
    (fun m => (tailFunctional m).comp R) ‖J‖
  · intro k
    simpa [e, lp.norm_single] using J.le_opNorm (e k)
  · intro m k hmk
    change tailFunctional m (R (J (e k))) = 1
    rw [hs]
    exact tailFunctional_unit hmk
  · intro v
    exact tailFunctional_weakStar_null (R v)

/-- If the left inverse kills a submodule, the same ℓ¹ splitting descends to
the quotient equipped with its quotient seminorm. -/
theorem quotient_split_of_vanishing (S : Submodule 𝕜 X)
    (J : lp (fun _ : ℕ => 𝕜) 1 →L[𝕜] X) (R : X →L[𝕜] lp (fun _ : ℕ => 𝕜) 1)
    (hs : ∀ a, R (J a) = a) (hv : ∀ x ∈ S, R x = 0) :
    ∃ (j : lp (fun _ : ℕ => 𝕜) 1 →L[𝕜] (X ⧸ S))
      (r : (X ⧸ S) →L[𝕜] lp (fun _ : ℕ => 𝕜) 1), ∀ a, r (j a) = a := by
  let q : X →L[𝕜] X ⧸ S := ⟨S.mkQ, S.isOpenQuotientMap_mkQ.continuous⟩
  let r : (X ⧸ S) →L[𝕜] lp (fun _ : ℕ => 𝕜) 1 :=
    { S.liftQ R.toLinearMap (fun x hx => hv x hx) with
      cont := by
        apply S.isOpenQuotientMap_mkQ.continuous_comp_iff.mp
        exact R.continuous }
  exact ⟨q.comp J, r, hs⟩

/-- Both the operator space and the quotient by the compact operators fail
the Grothendieck property whenever its ℓ¹ coefficient map splits and kills
compact operators. -/
theorem operators_and_calkin_not_isGrothendieck
    (J : lp (fun _ : ℕ => 𝕜) 1 →L[𝕜] (X →L[𝕜] X))
    (R : (X →L[𝕜] X) →L[𝕜] lp (fun _ : ℕ => 𝕜) 1)
    (hs : ∀ a, R (J a) = a) (hv : ∀ (T : X →L[𝕜] X), IsCompactOperator T → R T = 0) :
    ¬ IsGrothendieck 𝕜 (X →L[𝕜] X) ∧
    ¬ IsGrothendieck 𝕜 ((X →L[𝕜] X) ⧸ compactOperator (RingHom.id 𝕜) X X) := by
  obtain ⟨j, r, hjr⟩ :=
    quotient_split_of_vanishing (compactOperator (RingHom.id 𝕜) X X) J R hs hv
  exact ⟨not_isGrothendieck_of_split J R hs, not_isGrothendieck_of_split j r hjr⟩

end GrothendieckLp
