import GrothendieckLp.Grothendieck
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic

/-! # The real cone associated with the tail functionals

For a splitting through real ℓ¹, the cone in the dual consists of pullbacks of
functionals with nonnegative, nondecreasing basis values. The ultralimit of the
embedded basis determines its bounded base.
-/

namespace GrothendieckLp

noncomputable section
open Filter Topology
open scoped ENNReal BigOperators

private abbrev L1 := lp (fun _ : ℕ => ℝ) 1
private abbrev basisVector (k : ℕ) : L1 := lp.single 1 k 1

private theorem norm_basisVector (k : ℕ) : ‖basisVector k‖ = 1 := by simp [basisVector, lp.norm_single]

private theorem basis_series (g : StrongDual ℝ L1) (a : L1) :
    HasSum (fun k => g (basisVector k) * a k) (g a) := by
  have h := g.hasSum (lp.hasSum_single (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) a)
  convert h using 1
  funext k
  have he : lp.single 1 k (a k) = (a k) • basisVector k := by
    rw [← lp.single_smul]
    simp
  rw [he, map_smul, smul_eq_mul, mul_comm]

private theorem monotone_basis_tends_to_norm (g : StrongDual ℝ L1)
    (hn : ∀ k, 0 ≤ g (basisVector k)) (hm : Monotone fun k => g (basisVector k)) :
    Tendsto (fun k => g (basisVector k)) atTop (𝓝 ‖g‖) := by
  let C := ⨆ k, g (basisVector k)
  have hb (k : ℕ) : g (basisVector k) ≤ ‖g‖ := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (hn k), norm_basisVector] using g.le_opNorm (basisVector k)
  have hbb : BddAbove (Set.range fun k => g (basisVector k)) := ⟨‖g‖, Set.forall_mem_range.mpr hb⟩
  have hC (k : ℕ) : g (basisVector k) ≤ C := le_ciSup hbb k
  have hC0 := (hn 0).trans (hC 0)
  have he : C = ‖g‖ := by
    refine le_antisymm (ciSup_le hb) (ContinuousLinearMap.opNorm_le_bound _ hC0 ?_)
    intro a
    have hs : HasSum (fun i => ‖a i‖) ‖a‖ := by simpa using lp.hasSum_norm (by simp) a
    apply (basis_series g a).norm_le_of_bounded (hs.mul_left C)
    intro k
    rw [norm_mul, Real.norm_eq_abs (g _), abs_of_nonneg (hn k)]
    exact mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _)
  exact he ▸ tendsto_atTop_ciSup hm hbb

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The pullbacks of the functionals on ℓ¹ with nonnegative, nondecreasing basis values. -/
def tailDualCone (J : L1 →L[ℝ] X) (R : X →L[ℝ] L1) : Set (StrongDual ℝ X) :=
  {f | (∀ x, f x = f (J (R x))) ∧ (∀ k, 0 ≤ f (J (basisVector k))) ∧
    Monotone fun k => f (J (basisVector k))}

/-- The dual cone is closed in the norm topology. -/
theorem isClosed_tailDualCone (J : L1 →L[ℝ] X) (R : X →L[ℝ] L1) : IsClosed (tailDualCone J R) := by
  let ev (x : X) : Continuous fun f : StrongDual ℝ X => f x :=
    (ContinuousLinearMap.apply ℝ ℝ x).continuous
  simp only [tailDualCone, Monotone, Set.setOf_and, Set.setOf_forall]
  refine (isClosed_iInter fun x => isClosed_eq (ev x) (ev (J (R x)))).inter ?_
  refine (isClosed_iInter fun k => isClosed_le continuous_const (ev (J (basisVector k)))).inter ?_
  exact isClosed_iInter fun a => isClosed_iInter fun b =>
    isClosed_iInter fun _ : a ≤ b => isClosed_le (ev (J (basisVector a))) (ev (J (basisVector b)))

/-- A bidual functional normalises the rays of the cone and bounds its unit slice. -/
theorem tailDualCone_bounded_base (J : L1 →L[ℝ] X) (R : X →L[ℝ] L1) :
    ∃ Φ : StrongDual ℝ (StrongDual ℝ X),
      (∀ f ∈ tailDualCone J R, Φ f = ‖f.comp J‖) ∧
      (∀ f ∈ tailDualCone J R, f ≠ 0 → 0 < Φ f) ∧
      (∀ f ∈ tailDualCone J R, Φ f = 1 → ‖f‖ ≤ ‖R‖) := by
  obtain ⟨Φ, hΦ⟩ := exists_bidually_limiting (𝕜 := ℝ) (fun k => J (basisVector k)) ‖J‖
    (fun k => by simpa [norm_basisVector] using J.le_opNorm (basisVector k))
  have hnorm (f) (hf : f ∈ tailDualCone J R) : Φ f = ‖f.comp J‖ :=
    tendsto_nhds_unique (hΦ f) ((monotone_basis_tends_to_norm (f.comp J) hf.2.1 hf.2.2).mono_left
      Nat.hyperfilter_le_atTop)
  refine ⟨Φ, hnorm, ?_, ?_⟩
  · intro f hf hne
    rw [hnorm f hf, norm_pos_iff]
    intro hz
    apply hne
    ext x
    rw [hf.1 x]
    exact DFunLike.congr_fun hz (R x)
  · intro f hf hunit
    have he : f = (f.comp J).comp R := ContinuousLinearMap.ext hf.1
    calc
      ‖f‖ = ‖(f.comp J).comp R‖ := congrArg norm he
      _ ≤ ‖f.comp J‖ * ‖R‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖R‖ := by rw [← hnorm f hf, hunit, one_mul]

/-- The prepolar of the dual cone in the original space. -/
def tailPrepolar (J : L1 →L[ℝ] X) (R : X →L[ℝ] L1) : Set X :=
  {x | ∀ f ∈ tailDualCone J R, 0 ≤ f x}

private theorem tail_rec (a : L1) (n : ℕ) :
    tailFunctional n a = a n + tailFunctional (n+1) a := by
  have ha : Summable (fun k : ℕ => a k) := by
    apply Summable.of_norm
    simpa using (lp.memℓp a).summable (by simp)
  have h := ((summable_nat_add_iff (f := fun k => a k) n).mpr ha).tsum_eq_zero_add
  simpa [tailFunctional, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

private theorem nonneg_of_tails (a : L1) (g : StrongDual ℝ L1)
    (hn : ∀ k, 0 ≤ g (basisVector k)) (hm : Monotone fun k => g (basisVector k))
    (ht : ∀ k, 0 ≤ tailFunctional k a) : 0 ≤ g a := by
  let b := fun k => g (basisVector k)
  have h (n : ℕ) : 0 ≤ (∑ k ∈ Finset.range n, b k * a k) + b n * tailFunctional n a := by
    induction n with
    | zero => simpa using mul_nonneg (hn 0) (ht 0)
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hinc := mul_nonneg (sub_nonneg.mpr (hm (Nat.le_succ n))) (ht (n+1))
      rw [tail_rec a n] at ih
      change 0 ≤ (b (n+1) - b n) * tailFunctional (n+1) a at hinc
      linarith
  have hlim := (basis_series g a).tendsto_sum_nat.add
    ((monotone_basis_tends_to_norm g hn hm).mul (tailFunctional_weakStar_null a))
  simpa using ge_of_tendsto' hlim h

private theorem tail_basis (m k : ℕ) : tailFunctional m (basisVector k) = if m ≤ k then 1 else 0 := by
  split_ifs with h
  · exact tailFunctional_unit h
  · change (∑' i : ℕ, basisVector k (i+m)) = 0
    have hz (i : ℕ) : basisVector k (i+m) = 0 := lp.single_apply_ne 1 k 1 (by omega)
    exact (tsum_congr hz).trans (tsum_zero)

/-- The prepolar consists exactly of the points whose extracted coefficients have
nonnegative tails. -/
theorem mem_tailPrepolar_iff (J : L1 →L[ℝ] X) (R : X →L[ℝ] L1) (hs : ∀ a, R (J a) = a)
    (x : X) : x ∈ tailPrepolar J R ↔ ∀ m, 0 ≤ tailFunctional m (R x) := by
  constructor
  · intro hx m
    apply hx ((tailFunctional m).comp R)
    refine ⟨fun v => by simp [hs], fun k => by simp [hs, tail_basis]; positivity, ?_⟩
    intro a b hab
    simp only [ContinuousLinearMap.comp_apply, hs, tail_basis]
    split_ifs <;> try norm_num <;> omega
  · intro ht f hf
    rw [hf.1 x]
    exact nonneg_of_tails (R x) (f.comp J) hf.2.1 hf.2.2 ht

/-- The prepolar has empty norm interior. -/
theorem interior_tailPrepolar (J : L1 →L[ℝ] X) (R : X →L[ℝ] L1) (hs : ∀ a, R (J a) = a) :
    interior (tailPrepolar J R) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let δ := ε / (‖J‖ + 1)
  have hden : 0 < ‖J‖ + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hden
  have hrad : δ * ‖J‖ < ε := by
    have he : δ * (‖J‖ + 1) = ε := div_mul_cancel₀ _ hden.ne'
    linarith
  obtain ⟨m, hm⟩ := ((tailFunctional_weakStar_null (R x)).eventually_lt_const hδ).exists
  have he : ‖J (basisVector m)‖ ≤ ‖J‖ := by simpa [norm_basisVector] using J.le_opNorm (basisVector m)
  have hball : x - δ • J (basisVector m) ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have heq : x - δ • J (basisVector m) - x = -(δ • J (basisVector m)) := by abel
    rw [heq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    exact (mul_le_mul_of_nonneg_left he hδ.le).trans_lt hrad
  have h := (mem_tailPrepolar_iff J R hs _).mp (hb hball) m
  simp [map_sub, hs, tail_basis] at h
  linarith

private def geometricVector : L1 := ⟨fun k => (1 / 2 : ℝ) ^ k,
  (memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)).mpr (by
    simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (1/2 : ℝ))] using summable_geometric_two)⟩

private theorem tail_geometric_pos (m : ℕ) : 0 < tailFunctional m geometricVector := by
  rw [tail_rec]
  have hs : 0 ≤ tailFunctional (m+1) geometricVector := tsum_nonneg fun _ => pow_nonneg (by norm_num) _
  exact add_pos_of_pos_of_nonneg (pow_pos (by norm_num : 0 < (1/2 : ℝ)) m) hs

/-- The intervals generated by the embedded geometric sequence have norm-dense union. -/
theorem tailPrepolar_dense_intervals (J : L1 →L[ℝ] X) (R : X →L[ℝ] L1) (hs : ∀ a, R (J a) = a) :
    ∃ x₀ ∈ tailPrepolar J R, Dense {x : X | ∃ k : ℕ,
      (k : ℝ) • x₀ + x ∈ tailPrepolar J R ∧ (k : ℝ) • x₀ - x ∈ tailPrepolar J R} := by
  refine ⟨J geometricVector, (mem_tailPrepolar_iff J R hs _).mpr (fun m => ?_), ?_⟩
  · rw [hs]; exact (tail_geometric_pos m).le
  intro x
  let a := R x
  let aN (n : ℕ) : L1 := ∑ k ∈ Finset.range n, lp.single 1 k (a k)
  let y (n : ℕ) := x - J a + J (aN n)
  have hy : Tendsto y atTop (𝓝 x) := by
    have ha : Tendsto aN atTop (𝓝 a) := (lp.hasSum_single (by norm_num) a).tendsto_sum_nat
    simpa only [sub_add_cancel] using (tendsto_const_nhds (x := x - J a)).add ((J.continuous.tendsto a).comp ha)
  apply mem_closure_of_tendsto hy (Eventually.of_forall fun n => ?_)
  have hry : R (y n) = aN n := by simp [y, a, hs]
  let t (m : ℕ) := tailFunctional m (aN n)
  let c (m : ℕ) := tailFunctional m geometricVector
  have hc (m : ℕ) : 0 < c m := tail_geometric_pos m
  have hvan (m : ℕ) (hm : n ≤ m) : t m = 0 := by
    simp only [t, aN, map_sum]
    apply Finset.sum_eq_zero
    intro j hj
    have hlt : j < m := (Finset.mem_range.mp hj).trans_le hm
    have he : lp.single 1 j (a j) = (a j) • basisVector j := by rw [← lp.single_smul]; simp
    simp [he, tail_basis, not_le.mpr hlt]
  obtain ⟨k, hk⟩ := exists_nat_ge (∑ m ∈ Finset.range n, |t m| / c m)
  have hdom (m : ℕ) : |t m| ≤ (k : ℝ) * c m := by
    by_cases hm : m < n
    · apply (div_le_iff₀ (hc m)).mp
      exact (Finset.single_le_sum (f := fun i => |t i| / c i)
        (fun i _ => div_nonneg (abs_nonneg _) (hc i).le) (Finset.mem_range.mpr hm)).trans hk
    · simp [hvan m (Nat.le_of_not_gt hm), (mul_nonneg (Nat.cast_nonneg k) (hc m).le)]
  refine ⟨k, (mem_tailPrepolar_iff J R hs _).mpr (fun m => ?_), (mem_tailPrepolar_iff J R hs _).mpr (fun m => ?_)⟩
  · simp only [map_add, map_smul, hs, hry, smul_eq_mul]
    change 0 ≤ (k : ℝ) * c m + t m
    linarith [(neg_le_abs (t m)).trans (hdom m)]
  · simp only [map_sub, map_smul, hs, hry, smul_eq_mul]
    exact sub_nonneg.mpr ((le_abs_self (t m)).trans (hdom m))

end
end GrothendieckLp
