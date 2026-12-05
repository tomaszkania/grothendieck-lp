import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Algebra.Module.Equiv

/-! # The complemented range of a splitting

These statements apply equally to an operator space and to its Calkin quotient.
They express the geometric conclusion of the splitting using mathlib's
continuous linear equivalences and complemented submodules.
-/

namespace GrothendieckLp

variable {𝕜 V X : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The embedding identifies its domain topologically and linearly with its range. -/
def splitRangeEquiv (J : V →L[𝕜] X) (R : X →L[𝕜] V) (hs : ∀ a, R (J a) = a) :
    V ≃L[𝕜] LinearMap.range J :=
  ContinuousLinearEquiv.equivOfInverse J.rangeRestrict (R.comp (LinearMap.range J).subtypeL)
    hs (by
      rintro ⟨x, ⟨a, rfl⟩⟩
      exact Subtype.ext (congrArg J (hs a)))

/-- The corresponding projection onto the range is the restriction of `J ∘ R`. -/
theorem splitRange_closedComplemented (J : V →L[𝕜] X) (R : X →L[𝕜] V)
    (hs : ∀ a, R (J a) = a) : (LinearMap.range J).ClosedComplemented := by
  refine ⟨J.rangeRestrict.comp R, ?_⟩
  rintro ⟨x, ⟨a, rfl⟩⟩
  exact Subtype.ext (congrArg J (hs a))

end GrothendieckLp
