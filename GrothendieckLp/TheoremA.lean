import GrothendieckLp.Retraction
import GrothendieckLp.Positivity
import GrothendieckLp.Real
import GrothendieckLp.Complemented
import GrothendieckLp.Corner
import GrothendieckLp.DyadicBound

/-! # The splitting, the operator algebra and the Calkin algebra

This statement collects the formulae and norm estimates for the maps in
Theorem A. The scalar-specific entry points discharge the finite row estimate.
-/

noncomputable section

open Filter Topology
open scoped ENNReal BigOperators ComplexOrder

namespace GrothendieckLp

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The quotient by the compact operators is a Hausdorff complete normed space. -/
theorem calkin_hausdorff_complete : T2Space (Calkin 𝕜 p) ∧ CompleteSpace (Calkin 𝕜 p) := by
  letI : IsClosed ((compactOperator (RingHom.id 𝕜) (Seq 𝕜 p) (Seq 𝕜 p)) : Set (Ops 𝕜 p)) :=
    isClosed_setOf_isCompactOperator
  exact ⟨inferInstance, inferInstance⟩

/-- All conclusions of the splitting theorem, with upper bound C for the retraction. -/
structure Splitting (U : Ultrafilter ℕ) (hp : 0 < p.toReal) (C : ℝ)
    (R : Ops 𝕜 p →L[𝕜] Seq 𝕜 1) : Prop where
  digit_formula : ∀ j k : ℕ, digitEmbedding hp (lp.single 1 j (1 : 𝕜)) (lp.single p k 1) =
    lp.single p (k ^^^ 2 ^ j) 1
  coefficient_formula : ∀ (T : Ops 𝕜 p) (j : ℕ),
    Tendsto (fun n => digitAverage n j T) (U : Filter ℕ) (𝓝 (R T j))
  left_inverse : R.comp (digitEmbedding hp) = ContinuousLinearMap.id 𝕜 (Seq 𝕜 1)
  embedding_norm : ‖digitEmbedding (𝕜 := 𝕜) hp‖ = 1
  retraction_bound : ‖R‖ ≤ C
  embedding_positive : ∀ a : Seq 𝕜 1, (∀ j, 0 ≤ a j) → EntrywiseNonnegative (digitEmbedding hp a)
  retraction_positive : ∀ T : Ops 𝕜 p, EntrywiseNonnegative T → ∀ j, 0 ≤ R T j
  kills_compact : ∀ T : Ops 𝕜 p, IsCompactOperator T → R T = 0
  calkin_split : ∃ (j : Seq 𝕜 1 →L[𝕜] Calkin 𝕜 p) (r : Calkin 𝕜 p →L[𝕜] Seq 𝕜 1),
    ∀ a, r (j a) = a
  non_grothendieck : ¬ IsGrothendieck 𝕜 (Ops 𝕜 p) ∧ ¬ IsGrothendieck 𝕜 (Calkin 𝕜 p)

theorem splitting_of_rowBound (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (hp : 0 < p.toReal) {C : ℝ} (hC : 0 ≤ C) (hF : RowBound (dyadic (𝕜 := 𝕜) p) C) :
    Splitting U hp C (coefficientRetraction (𝕜 := 𝕜) U hC hF) := by
  let R := coefficientRetraction (𝕜 := 𝕜) U hC hF
  have hs := coefficientRetraction_splits (𝕜 := 𝕜) U hC hF hU hp
  have hv := coefficientRetraction_compact (𝕜 := 𝕜) U hC hF hU hp
  refine ⟨?_, coefficientRetraction_formula (𝕜 := 𝕜) U hC hF hU, hs, norm_digitEmbedding hp,
    norm_coefficientRetraction (𝕜 := 𝕜) U hC hF, digitEmbedding_nonnegative hp, ?_, hv, ?_, ?_⟩
  · intro j k
    rw [digitEmbedding_single, digitTranslation_single]
  · intro T hT j
    exact boundedDyadicLimit_nonnegative (𝕜 := 𝕜) U C hC hF hT j
  · exact quotient_split_of_vanishing (compactOperator (RingHom.id 𝕜) (Seq 𝕜 p) (Seq 𝕜 p))
      (digitEmbedding hp) R (DFunLike.congr_fun hs) hv
  · exact operators_and_calkin_not_isGrothendieck (digitEmbedding hp) R (DFunLike.congr_fun hs) hv

theorem ellipseConstant_pos {s : ℝ} (hs : 1 < s) (hs₂ : s ≠ 2) : 0 < ellipseConstant s := by
  obtain ⟨_, _, _, h⟩ := exists_ratio_ellipseConstant hs hs₂
  exact h

/-- Theorem A over the complex numbers, for any free ultrafilter. -/
theorem theoremA_complex (hp : 1 < p.toReal) (hp₂ : p.toReal ≠ 2)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ R : Ops ℂ p →L[ℂ] Seq ℂ 1, Splitting U (zero_lt_one.trans hp) (ellipseConstant p.toReal)⁻¹ R :=
  ⟨_, splitting_of_rowBound U hU _ (inv_nonneg.mpr (ellipseConstant_pos hp hp₂).le)
    (dyadic_rowBound_complex hp hp₂)⟩

/-- A direct statement of the failure of the Grothendieck property over ℂ. -/
theorem complex_operators_and_calkin_not_grothendieck
    (hp : 1 < p.toReal) (hp₂ : p.toReal ≠ 2) :
    ¬ IsGrothendieck ℂ (Ops ℂ p) ∧ ¬ IsGrothendieck ℂ (Calkin ℂ p) := by
  obtain ⟨_, h⟩ := theoremA_complex hp hp₂ freeNat freeNat_le_atTop
  exact h.non_grothendieck

/-- Theorem A over the real numbers with the same bound as over ℂ. -/
theorem theoremA_real (hp : 1 < p.toReal) (hp₂ : p.toReal ≠ 2)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ R : Ops ℝ p →L[ℝ] Seq ℝ 1, Splitting U (zero_lt_one.trans hp) (ellipseConstant p.toReal)⁻¹ R :=
  ⟨_, splitting_of_rowBound U hU _ (inv_nonneg.mpr (ellipseConstant_pos hp hp₂).le)
    (real_dyadic_rowBound_exact (zero_lt_one.trans hp) (dyadic_rowBound_complex hp hp₂))⟩

theorem real_operators_and_calkin_not_grothendieck (hp : 1 < p.toReal) (hp₂ : p.toReal ≠ 2) :
    ¬ IsGrothendieck ℝ (Ops ℝ p) ∧ ¬ IsGrothendieck ℝ (Calkin ℝ p) := by
  obtain ⟨_, h⟩ := theoremA_real hp hp₂ freeNat freeNat_le_atTop
  exact h.non_grothendieck

/-- The non-Hilbert reflexive range, expressed directly using an ordinary real exponent. -/
theorem nonHilbert_range (s : ℝ) (hs : 1 < s) (hs₂ : s ≠ 2) :
    let q := ENNReal.ofReal s
    letI : Fact (1 ≤ q) := ⟨by simpa [q] using ENNReal.ofReal_le_ofReal hs.le⟩
    (¬ IsGrothendieck ℝ (Ops ℝ q) ∧ ¬ IsGrothendieck ℝ (Calkin ℝ q)) ∧
    (¬ IsGrothendieck ℂ (Ops ℂ q) ∧ ¬ IsGrothendieck ℂ (Calkin ℂ q)) := by
  letI : Fact (1 ≤ ENNReal.ofReal s) := ⟨by simpa using ENNReal.ofReal_le_ofReal hs.le⟩
  have he : (ENNReal.ofReal s).toReal = s := ENNReal.toReal_ofReal (zero_lt_one.trans hs).le
  have h₁ : 1 < (ENNReal.ofReal s).toReal := by rwa [he]
  have h₂ : (ENNReal.ofReal s).toReal ≠ 2 := by rwa [he]
  exact ⟨real_operators_and_calkin_not_grothendieck h₁ h₂,
    complex_operators_and_calkin_not_grothendieck h₁ h₂⟩

private theorem complemented_copy_of_split {K V Y : Type*} [NontriviallyNormedField K]
    [SeminormedAddCommGroup V] [NormedSpace K V] [SeminormedAddCommGroup Y] [NormedSpace K Y]
    (j : V →L[K] Y) (r : Y →L[K] V) (hs : ∀ a, r (j a) = a) :
    ∃ W : Submodule K Y, W.ClosedComplemented ∧ Nonempty (V ≃L[K] W) :=
  ⟨LinearMap.range j, splitRange_closedComplemented j r hs, ⟨splitRangeEquiv j r hs⟩⟩

/-- Closed complemented submodules in the ambient space and its Calkin quotient. -/
theorem Splitting.complemented_copies {U : Ultrafilter ℕ} {hp : 0 < p.toReal} {C : ℝ}
    {R : Ops 𝕜 p →L[𝕜] Seq 𝕜 1} (h : Splitting U hp C R) :
    (∃ W : Submodule 𝕜 (Ops 𝕜 p), W.ClosedComplemented ∧ Nonempty (Seq 𝕜 1 ≃L[𝕜] W)) ∧
    (∃ W : Submodule 𝕜 (Calkin 𝕜 p), W.ClosedComplemented ∧ Nonempty (Seq 𝕜 1 ≃L[𝕜] W)) := by
  obtain ⟨j, r, hr⟩ := h.calkin_split
  have hs : ∀ a, R (digitEmbedding hp a) = a := DFunLike.congr_fun h.left_inverse
  exact ⟨complemented_copy_of_split (K := 𝕜) (V := Seq 𝕜 1) (Y := Ops 𝕜 p)
    (digitEmbedding (𝕜 := 𝕜) hp) R hs,
    complemented_copy_of_split (K := 𝕜) (V := Seq 𝕜 1) (Y := Calkin 𝕜 p) j r hr⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The complemented-subspace corollary, for either scalar field. -/
theorem Splitting.complemented_corner {U : Ultrafilter ℕ} {hp : 0 < p.toReal} {C : ℝ}
    {R : Ops 𝕜 p →L[𝕜] Seq 𝕜 1} (h : Splitting U hp C R)
    (i : Seq 𝕜 p →L[𝕜] E) (π : E →L[𝕜] Seq 𝕜 p) (hi : ∀ x, π (i x) = x) :
    ¬ IsGrothendieck 𝕜 (E →L[𝕜] E) ∧
    ¬ IsGrothendieck 𝕜 ((E →L[𝕜] E) ⧸ compactOperator (RingHom.id 𝕜) E E) :=
  corner_and_calkin_not_isGrothendieck i π hi (digitEmbedding hp) R
    (DFunLike.congr_fun h.left_inverse) h.kills_compact

/-- Corollary: if `ℓₚ` is complemented in `E`, then `B(E)` and its Calkin algebra each
contain a closed complemented copy of ℓ¹. -/
theorem Splitting.complemented_corner_copies {U : Ultrafilter ℕ} {hp : 0 < p.toReal} {C : ℝ}
    {R : Ops 𝕜 p →L[𝕜] Seq 𝕜 1} (h : Splitting U hp C R)
    (i : Seq 𝕜 p →L[𝕜] E) (π : E →L[𝕜] Seq 𝕜 p) (hi : ∀ x, π (i x) = x) :
    (∃ W : Submodule 𝕜 (E →L[𝕜] E), W.ClosedComplemented ∧ Nonempty (Seq 𝕜 1 ≃L[𝕜] W)) ∧
    (∃ W : Submodule 𝕜 ((E →L[𝕜] E) ⧸ compactOperator (RingHom.id 𝕜) E E),
      W.ClosedComplemented ∧ Nonempty (Seq 𝕜 1 ≃L[𝕜] W)) := by
  obtain ⟨j, r, hs, hv⟩ := split_of_complemented_corner i π hi (digitEmbedding hp) R
    (DFunLike.congr_fun h.left_inverse) h.kills_compact
  obtain ⟨j', r', hs'⟩ := quotient_split_of_vanishing (compactOperator (RingHom.id 𝕜) E E)
    j r hs (fun T hT => hv T hT)
  exact ⟨complemented_copy_of_split (K := 𝕜) j r hs,
    complemented_copy_of_split (K := 𝕜) j' r' hs'⟩

end GrothendieckLp
