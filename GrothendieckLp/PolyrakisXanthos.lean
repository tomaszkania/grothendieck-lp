import GrothendieckLp.TheoremA
import GrothendieckLp.ConeBase

/-! # The Polyrakis–Xanthos example for real operators on ℓₚ

The cone of `Cone` is defined intrinsically. When `R ∘ J = id` it is exactly the
image `R* D` used in the paper, where `D` consists of the functionals on ℓ¹ with
nonnegative, nondecreasing values on the unit vector basis. We then instantiate
the cone criterion for the bit-flip splitting of the real operator algebra.
-/

namespace GrothendieckLp

noncomputable section
open Filter
open scoped ENNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Under a splitting, the dual cone is the pullback `R* D` of the paper. -/
theorem mem_tailDualCone_iff (J : lp (fun _ : ℕ => ℝ) 1 →L[ℝ] X)
    (R : X →L[ℝ] lp (fun _ : ℕ => ℝ) 1) (hs : ∀ a, R (J a) = a) (f : StrongDual ℝ X) :
    f ∈ tailDualCone J R ↔ ∃ g : StrongDual ℝ (lp (fun _ : ℕ => ℝ) 1),
      (∀ k, 0 ≤ g (lp.single 1 k 1)) ∧ Monotone (fun k => g (lp.single 1 k 1)) ∧
      f = g.comp R := by
  constructor
  · rintro ⟨hf, hpos, hmono⟩
    exact ⟨f.comp J, hpos, hmono, ContinuousLinearMap.ext fun x => hf x⟩
  · rintro ⟨g, hpos, hmono, rfl⟩
    refine ⟨fun x => ?_, fun k => ?_, fun a b hab => ?_⟩
    · simp [hs]
    · simpa [hs] using hpos k
    · simpa [hs] using hmono hab

/-- The cone criterion of Polyrakis and Xanthos, realised for `B(ℓₚ)` over ℝ: the dual
cone `R* D` is closed and has a bounded base cut out by a bidual functional, its
positive prepolar has empty interior, and it contains a quasi-interior point for the
seminorm `d_P`. -/
theorem polyrakisXanthos_operators {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p.toReal)
    (hp₂ : p.toReal ≠ 2) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ R : Ops ℝ p →L[ℝ] Seq ℝ 1,
      Splitting U (zero_lt_one.trans hp) (ellipseConstant p.toReal)⁻¹ R ∧
      let J := digitEmbedding (𝕜 := ℝ) (zero_lt_one.trans hp)
      IsClosed (tailDualCone J R) ∧
      (∃ (Φ : StrongDual ℝ (StrongDual ℝ (Ops ℝ p))) (B : Set (StrongDual ℝ (Ops ℝ p))),
        B = {f ∈ tailDualCone J R | Φ f = 1} ∧ Convex ℝ B ∧ Bornology.IsBounded B ∧
        ∀ f ∈ tailDualCone J R, f ≠ 0 → ∃! c : ℝ, 0 < c ∧ c • f ∈ B) ∧
      interior (tailPrepolar J R) = ∅ ∧
      ∃ u ∈ tailPrepolar J R, ∀ (x : Ops ℝ p) (ε : ℝ), 0 < ε →
        ∃ (y : Ops ℝ p) (k : ℕ), ((k : ℝ) • u + y) ∈ tailPrepolar J R ∧
          ((k : ℝ) • u - y) ∈ tailPrepolar J R ∧
          prepolarSeminorm (tailDualCone J R) (x - y) < ε := by
  obtain ⟨R, h⟩ := theoremA_real hp hp₂ U hU
  have hs : ∀ a, R (digitEmbedding (zero_lt_one.trans hp) a) = a :=
    DFunLike.congr_fun h.left_inverse
  exact ⟨R, h, isClosed_tailDualCone _ R, exists_tailDualCone_base _ R,
    interior_tailPrepolar _ R hs, tailPrepolar_dense_for_seminorm _ R hs⟩

end
end GrothendieckLp
