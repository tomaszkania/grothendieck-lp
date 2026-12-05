import GrothendieckLp.Grothendieck

/-! # Weak-star and weak convergence on the dual

The scalar null-sequence definition agrees with the formulation in terms of
sequences with arbitrary limits in mathlib's two weak topologies.
-/

open Filter Topology

namespace GrothendieckLp

variable {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

private theorem weakStar_convergence (u : ℕ → StrongDual 𝕜 X) (f : StrongDual 𝕜 X) :
    Tendsto (fun n => StrongDual.toWeakDual (u n)) atTop (𝓝 (StrongDual.toWeakDual f)) ↔
      ∀ x : X, Tendsto (fun n => u n x) atTop (𝓝 (f x)) :=
  tendsto_iff_forall_eval_tendsto_topDualPairing

private theorem weak_convergence (u : ℕ → StrongDual 𝕜 X) (f : StrongDual 𝕜 X) :
    Tendsto (fun n => toWeakSpace 𝕜 (StrongDual 𝕜 X) (u n)) atTop
      (𝓝 (toWeakSpace 𝕜 (StrongDual 𝕜 X) f)) ↔
      ∀ Φ : StrongDual 𝕜 (StrongDual 𝕜 X), Tendsto (fun n => Φ (u n)) atTop (𝓝 (Φ f)) := by
  apply WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing 𝕜 (StrongDual 𝕜 X)).flip
  intro g h he
  ext x
  exact LinearMap.congr_fun he (NormedSpace.inclusionInDoubleDual 𝕜 X x)

/-- A space is Grothendieck precisely when every sequence in its continuous
dual converging in the weak-star topology converges to the same point in the
weak topology of the norm dual. -/
theorem isGrothendieck_iff_weakStar_tendsto_weak :
    IsGrothendieck 𝕜 X ↔
      ∀ (u : ℕ → StrongDual 𝕜 X) (f : StrongDual 𝕜 X),
        Tendsto (fun n => StrongDual.toWeakDual (u n)) atTop (𝓝 (StrongDual.toWeakDual f)) →
        Tendsto (fun n => toWeakSpace 𝕜 (StrongDual 𝕜 X) (u n)) atTop
          (𝓝 (toWeakSpace 𝕜 (StrongDual 𝕜 X) f)) := by
  constructor
  · intro h u f hstar
    have hu := (weakStar_convergence u f).mp hstar
    apply (weak_convergence u f).mpr
    intro Φ
    have hnull (x : X) : Tendsto (fun n => (u n - f) x) atTop (𝓝 0) := by
      simpa only [ContinuousLinearMap.sub_apply, sub_self] using
        (hu x).sub (tendsto_const_nhds (x := f x))
    have hb := h (fun n => u n - f) hnull Φ
    simpa only [map_sub, sub_add_cancel, zero_add] using
      hb.add (tendsto_const_nhds (x := Φ f))
  · intro h u hu Φ
    have hstar := (weakStar_convergence u 0).mpr hu
    simpa only [map_zero] using (weak_convergence u 0).mp (h u 0 hstar) Φ

end GrothendieckLp
