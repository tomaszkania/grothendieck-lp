import GrothendieckLp.Grothendieck
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! # Passing to a larger operator algebra

A complemented embedding of normed spaces induces a complemented embedding of their
operator algebras. Compression preserves compactness, so a splitting through ℓ¹
which vanishes on compact operators passes to the larger algebra as well.
-/

namespace GrothendieckLp

noncomputable section

variable {𝕜 V E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The continuous linear map sending `A` to `i ∘ A ∘ π`. -/
def operatorCorner (i : V →L[𝕜] E) (π : E →L[𝕜] V) :
    (V →L[𝕜] V) →L[𝕜] (E →L[𝕜] E) :=
  (ContinuousLinearMap.compL 𝕜 E V E i).comp ((ContinuousLinearMap.compL 𝕜 E V V).flip π)

@[simp] theorem operatorCorner_apply (i : V →L[𝕜] E) (π : E →L[𝕜] V)
    (A : V →L[𝕜] V) (x : E) : operatorCorner i π A x = i (A (π x)) := rfl

/-- Compression is a left inverse, and takes compact operators to compact operators. -/
theorem operatorCorner_retract (i : V →L[𝕜] E) (π : E →L[𝕜] V) (hi : ∀ v, π (i v) = v) :
    ∀ A : V →L[𝕜] V, operatorCorner π i (operatorCorner i π A) = A := by
  intro A
  ext v
  simp [hi]

theorem operatorCorner_compact (i : V →L[𝕜] E) (π : E →L[𝕜] V) {A : V →L[𝕜] V}
    (hA : IsCompactOperator A) : IsCompactOperator (operatorCorner i π A) :=
  (hA.comp_clm π).clm_comp i

/-- The corner factorisation transports a complemented ℓ¹ which survives modulo compacts. -/
theorem split_of_complemented_corner (i : V →L[𝕜] E) (π : E →L[𝕜] V) (hi : ∀ v, π (i v) = v)
    (J : lp (fun _ : ℕ => 𝕜) 1 →L[𝕜] (V →L[𝕜] V))
    (R : (V →L[𝕜] V) →L[𝕜] lp (fun _ : ℕ => 𝕜) 1)
    (hs : ∀ a, R (J a) = a) (hv : ∀ T : V →L[𝕜] V, IsCompactOperator T → R T = 0) :
    ∃ (j : lp (fun _ : ℕ => 𝕜) 1 →L[𝕜] (E →L[𝕜] E))
      (r : (E →L[𝕜] E) →L[𝕜] lp (fun _ : ℕ => 𝕜) 1),
      (∀ a, r (j a) = a) ∧ (∀ T : E →L[𝕜] E, IsCompactOperator T → r T = 0) := by
  refine ⟨(operatorCorner i π).comp J, R.comp (operatorCorner π i), ?_, ?_⟩
  · intro a
    simp only [ContinuousLinearMap.comp_apply, operatorCorner_retract i π hi, hs]
  · intro T hT
    exact hv _ (operatorCorner_compact π i hT)

/-- The operator and Calkin algebras of the ambient space both fail the Grothendieck property. -/
theorem corner_and_calkin_not_isGrothendieck
    (i : V →L[𝕜] E) (π : E →L[𝕜] V) (hi : ∀ v, π (i v) = v)
    (J : lp (fun _ : ℕ => 𝕜) 1 →L[𝕜] (V →L[𝕜] V))
    (R : (V →L[𝕜] V) →L[𝕜] lp (fun _ : ℕ => 𝕜) 1)
    (hs : ∀ a, R (J a) = a) (hv : ∀ T : V →L[𝕜] V, IsCompactOperator T → R T = 0) :
    ¬ IsGrothendieck 𝕜 (E →L[𝕜] E) ∧
    ¬ IsGrothendieck 𝕜 ((E →L[𝕜] E) ⧸ compactOperator (RingHom.id 𝕜) E E) := by
  obtain ⟨j, r, h, hcomp⟩ := split_of_complemented_corner i π hi J R hs hv
  exact operators_and_calkin_not_isGrothendieck j r h hcomp

end
end GrothendieckLp
