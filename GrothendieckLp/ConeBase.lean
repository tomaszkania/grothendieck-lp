import GrothendieckLp.Cone
import Mathlib.Geometry.Convex.Cone.Basic
import Mathlib.Analysis.Normed.Group.Bounded

/-! # The bounded base and the prepolar seminorm

The closed dual cone supplied by the tail functionals has a convex bounded
base. Each nonzero ray has exactly one positive multiple in that base. The
norm-density of the order intervals also gives density for the prepolar
seminorm in the cone criterion.
-/

noncomputable section

namespace GrothendieckLp

private abbrev RealL1 := lp (fun _ : ℕ => ℝ) 1
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The nonnegative, nondecreasing basis values define a convex cone. -/
def tailConvexCone (J : RealL1 →L[ℝ] X) (R : X →L[ℝ] RealL1) :
    ConvexCone ℝ (StrongDual ℝ X) where
  carrier := tailDualCone J R
  smul_mem' := by
    intro c hc f hf
    refine ⟨fun x => congrArg (c * ·) (hf.1 x), fun k => mul_nonneg hc.le (hf.2.1 k), ?_⟩
    exact fun _ _ hab => mul_le_mul_of_nonneg_left (hf.2.2 hab) hc.le
  add_mem' := by
    intro f hf g hg
    exact ⟨fun x => congrArg₂ (· + ·) (hf.1 x) (hg.1 x),
      fun k => add_nonneg (hf.2.1 k) (hg.2.1 k), fun _ _ hab => add_le_add (hf.2.2 hab) (hg.2.2 hab)⟩

private theorem zero_mem_tailDualCone (J : RealL1 →L[ℝ] X) (R : X →L[ℝ] RealL1) :
    (0 : StrongDual ℝ X) ∈ tailDualCone J R := ⟨fun _ => rfl, fun _ => le_rfl, fun _ _ _ => le_rfl⟩

/-- The unit slice is bounded and convex, and each nonzero ray meets it
at exactly one positive scalar multiple. -/
theorem exists_tailDualCone_base (J : RealL1 →L[ℝ] X) (R : X →L[ℝ] RealL1) :
    ∃ (Φ : StrongDual ℝ (StrongDual ℝ X)) (B : Set (StrongDual ℝ X)),
      B = {f ∈ tailDualCone J R | Φ f = 1} ∧ Convex ℝ B ∧ Bornology.IsBounded B ∧
      ∀ f ∈ tailDualCone J R, f ≠ 0 → ∃! c : ℝ, 0 < c ∧ c • f ∈ B := by
  obtain ⟨Φ, _, hpos, hbound⟩ := tailDualCone_bounded_base J R
  refine ⟨Φ, _, rfl, ?_, ?_, ?_⟩
  · intro f hf g hg a b ha hb hab
    refine ⟨(tailConvexCone J R).convex hf.1 hg.1 ha hb hab, ?_⟩
    simpa [map_add, map_smul, hf.2, hg.2] using hab
  · exact isBounded_iff_forall_norm_le.mpr ⟨‖R‖, fun f hf => hbound f hf.1 hf.2⟩
  · intro f hf hne
    have hc := hpos f hf hne
    refine ⟨(Φ f)⁻¹, ⟨inv_pos.mpr hc, (tailConvexCone J R).smul_mem (inv_pos.mpr hc) hf, ?_⟩, ?_⟩
    · simp [map_smul, hc.ne']
    · intro a ha
      have h : a * Φ f = 1 := by simpa using ha.2.2
      exact (eq_div_iff hc.ne').mpr h |>.trans (one_div _)

/-- The supremum over all cone functionals of norm at most one. -/
def prepolarSeminorm (P : Set (StrongDual ℝ X)) (x : X) : ℝ :=
  sSup ((fun f : StrongDual ℝ X => |f x|) '' {f ∈ P | ‖f‖ ≤ 1})

theorem prepolarSeminorm_le_norm {P : Set (StrongDual ℝ X)} (hP : 0 ∈ P) (x : X) :
    prepolarSeminorm P x ≤ ‖x‖ := by
  apply csSup_le
  · exact ⟨_, 0, ⟨hP, by simp⟩, rfl⟩
  · rintro _ ⟨f, hf, rfl⟩
    simpa using (f.le_opNorm x).trans (mul_le_mul_of_nonneg_right hf.2 (norm_nonneg x))

/-- The order intervals are dense for the seminorm appearing in the criterion
of Polyrakis and Xanthos. -/
theorem tailPrepolar_dense_for_seminorm (J : RealL1 →L[ℝ] X) (R : X →L[ℝ] RealL1)
    (hs : ∀ a, R (J a) = a) :
    ∃ u ∈ tailPrepolar J R, ∀ (x : X) (ε : ℝ), 0 < ε →
      ∃ (y : X) (k : ℕ), ((k : ℝ) • u + y) ∈ tailPrepolar J R ∧
        ((k : ℝ) • u - y) ∈ tailPrepolar J R ∧ prepolarSeminorm (tailDualCone J R) (x - y) < ε := by
  obtain ⟨u, hu, hd⟩ := tailPrepolar_dense_intervals J R hs
  refine ⟨u, hu, fun x ε hε => ?_⟩
  obtain ⟨y, ⟨k, hy₁, hy₂⟩, hdist⟩ := Metric.mem_closure_iff.mp (hd x) ε hε
  refine ⟨y, k, hy₁, hy₂, (prepolarSeminorm_le_norm (zero_mem_tailDualCone J R) _).trans_lt ?_⟩
  rwa [← dist_eq_norm]

end GrothendieckLp
