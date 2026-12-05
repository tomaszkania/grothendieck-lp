import GrothendieckLp.Operators
import GrothendieckLp.Limit
import GrothendieckLp.Compact
import GrothendieckLp.Grothendieck

/-! # The retraction and the Calkin quotient

The construction works for any free ultrafilter. Only the finite row estimate
depends on the scalar field. The partition into the first n coordinates drops
out of the formula for each fixed coordinate.
-/

noncomputable section

open Filter Topology
open scoped ENNReal BigOperators

namespace GrothendieckLp

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The untruncated dyadic average along the j-th binary digit. -/
def digitAverage (n j : ℕ) (T : Ops 𝕜 p) : 𝕜 :=
  ((2 : 𝕜) ^ n)⁻¹ * ∑ k ∈ Finset.range (2 ^ n),
    (T (lp.single p k (1 : 𝕜))) (k ^^^ 2 ^ j)

theorem eventually_dyadic_eq_average (T : Ops 𝕜 p) (j : ℕ) :
    (fun n => dyadic p n j T) =ᶠ[atTop] (fun n => digitAverage n j T) := by
  filter_upwards [eventually_gt_atTop j] with n hn
  simp [dyadic, digitAverage, hn, LinearMap.sum_apply, smul_eq_mul]

variable (U : Ultrafilter ℕ) {C : ℝ} (hC : 0 ≤ C)
  (hF : RowBound (dyadic (𝕜 := 𝕜) p) C)

/-- The coefficient map into ℓ¹ obtained by taking the coordinate ultralimits. -/
def coefficientRetraction : Ops 𝕜 p →L[𝕜] Seq 𝕜 1 :=
  boundedCoordinateLimit (𝕜 := 𝕜) U (dyadic (𝕜 := 𝕜) p) C hC hF

theorem norm_coefficientRetraction : ‖coefficientRetraction (𝕜 := 𝕜) U hC hF‖ ≤ C :=
  boundedCoordinateLimit_norm_le (𝕜 := 𝕜) U (dyadic (𝕜 := 𝕜) p) C hC hF

variable (hU : (U : Filter ℕ) ≤ atTop)

include hU in
theorem coefficientRetraction_formula (T : Ops 𝕜 p) (j : ℕ) :
    Tendsto (fun n => digitAverage n j T) (U : Filter ℕ)
      (𝓝 (coefficientRetraction (𝕜 := 𝕜) U hC hF T j)) :=
  (tendsto_boundedCoordinateLimit (𝕜 := 𝕜) U (dyadic (𝕜 := 𝕜) p) C hC hF T j).congr'
    ((eventually_dyadic_eq_average T j).filter_mono hU)

include hU in
theorem coefficientRetraction_splits (hp : 0 < p.toReal) :
    (coefficientRetraction (𝕜 := 𝕜) U hC hF).comp (digitEmbedding hp) =
      ContinuousLinearMap.id 𝕜 (Seq 𝕜 1) := by
  apply boundedCoordinateLimit_splits (𝕜 := 𝕜) U (dyadic (𝕜 := 𝕜) p) C hC hF hU
  intro a j
  filter_upwards [eventually_gt_atTop j] with n hn
  exact dyadic_embedding hp a hn

include hU in
theorem coefficientRetraction_compact (hp : 0 < p.toReal) (T : Ops 𝕜 p)
    (hT : IsCompactOperator T) : coefficientRetraction (𝕜 := 𝕜) U hC hF T = 0 := by
  apply boundedCoordinateLimit_vanishes (𝕜 := 𝕜) U (dyadic (𝕜 := 𝕜) p) C hC hF hU
  intro j
  exact (compact_cube_average_tendsto_zero hp T hT j).congr' (eventually_dyadic_eq_average T j).symm

/-- The Calkin space carries the canonical quotient norm. -/
abbrev Calkin (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  Ops 𝕜 p ⧸ compactOperator (RingHom.id 𝕜) (Seq 𝕜 p) (Seq 𝕜 p)

include hU hC hF in
theorem nonGrothendieck_of_dyadic_bound (hp : 0 < p.toReal) :
    ¬ IsGrothendieck 𝕜 (Ops 𝕜 p) ∧ ¬ IsGrothendieck 𝕜 (Calkin 𝕜 p) := by
  apply operators_and_calkin_not_isGrothendieck (digitEmbedding hp) (coefficientRetraction (𝕜 := 𝕜) U hC hF)
  · exact DFunLike.congr_fun (coefficientRetraction_splits (𝕜 := 𝕜) U hC hF hU hp)
  · exact coefficientRetraction_compact (𝕜 := 𝕜) U hC hF hU hp

end GrothendieckLp
