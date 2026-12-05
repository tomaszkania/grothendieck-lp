import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! # Coordinatewise ultralimits in ℓ¹

A common ultrafilter turns uniform bounds on every finite sum of absolute
coordinate values into a bounded linear map into the ordinary mathlib ℓ¹.
The scalar ultralimit is also used to detect failure of weak convergence.
-/

open Filter
open scoped ENNReal Topology BigOperators

namespace GrothendieckLp

noncomputable section

/-- A fixed free ultrafilter on the natural numbers. -/
abbrev freeNat : Ultrafilter ℕ := Filter.hyperfilter ℕ

theorem freeNat_le_atTop : (freeNat : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]

private theorem exists_scalarLimit (U : Ultrafilter ℕ) (u : lp (fun _ : ℕ => 𝕜) ∞) :
    ∃ a : 𝕜, Tendsto (fun n => u n) (U : Filter ℕ) (𝓝 a) := by
  have hb : Metric.closedBall (0 : 𝕜) ‖u‖ ∈ U.map (fun n => u n) := by
    change ∀ᶠ n in (U : Filter ℕ), u n ∈ Metric.closedBall (0 : 𝕜) ‖u‖
    apply Filter.Eventually.of_forall
    intro n
    simpa [Metric.mem_closedBall, dist_zero_right] using
      (lp.norm_apply_le_norm ENNReal.top_ne_zero u n)
  obtain ⟨a, _, ha⟩ := (isCompact_closedBall (0 : 𝕜) ‖u‖).ultrafilter_le_nhds' _ hb
  exact ⟨a, ha⟩

private def scalarValue (U : Ultrafilter ℕ) (u : lp (fun _ : ℕ => 𝕜) ∞) : 𝕜 :=
  (exists_scalarLimit U u).choose

private theorem tendsto_scalarValue (U : Ultrafilter ℕ) (u : lp (fun _ : ℕ => 𝕜) ∞) :
    Tendsto (fun n => u n) (U : Filter ℕ) (𝓝 (scalarValue U u)) :=
  (exists_scalarLimit U u).choose_spec

/-- The linear functional taking a bounded scalar sequence to its ultralimit. -/
def scalarLimit (U : Ultrafilter ℕ) : lp (fun _ : ℕ => 𝕜) ∞ →L[𝕜] 𝕜 :=
  LinearMap.mkContinuous
    { toFun := scalarValue U
      map_add' := fun x y => tendsto_nhds_unique (tendsto_scalarValue U (x + y))
        ((tendsto_scalarValue U x).add (tendsto_scalarValue U y))
      map_smul' := fun a x => tendsto_nhds_unique (tendsto_scalarValue U (a • x))
        (tendsto_const_nhds.smul (tendsto_scalarValue U x)) }
    1 (fun x => by
      rw [one_mul]
      exact le_of_tendsto (tendsto_scalarValue U x).norm <|
        .of_forall fun n => lp.norm_apply_le_norm ENNReal.top_ne_zero x n)

theorem tendsto_scalarLimit (U : Ultrafilter ℕ) (u : lp (fun _ : ℕ => 𝕜) ∞) :
    Tendsto (fun n => u n) (U : Filter ℕ) (𝓝 (scalarLimit U u)) :=
  tendsto_scalarValue U u

theorem scalarLimit_eq_of_tendsto (U : Ultrafilter ℕ) (u : lp (fun _ : ℕ => 𝕜) ∞)
    {a : 𝕜} (ha : Tendsto (fun n => u n) (U : Filter ℕ) (𝓝 a)) : scalarLimit U u = a :=
  tendsto_nhds_unique (tendsto_scalarLimit U u) ha

theorem scalarLimit_norm_le (U : Ultrafilter ℕ) : ‖scalarLimit (𝕜 := 𝕜) U‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [one_mul]
  exact le_of_tendsto (tendsto_scalarLimit U u).norm <|
    .of_forall fun n => lp.norm_apply_le_norm ENNReal.top_ne_zero u n

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Every finite partial ℓ¹ norm of row n has the same operator bound. -/
def RowBound (F : ℕ → ℕ → X →ₗ[𝕜] 𝕜) (C : ℝ) : Prop :=
  ∀ (n : ℕ) (x : X) (s : Finset ℕ), ∑ j ∈ s, ‖F n j x‖ ≤ C * ‖x‖

variable (U : Ultrafilter ℕ) (F : ℕ → ℕ → X →ₗ[𝕜] 𝕜) (C : ℝ)
  (hC : 0 ≤ C) (hF : RowBound F C)

private def boundedCoordinate (x : X) (j : ℕ) : lp (fun _ : ℕ => 𝕜) ∞ :=
  ⟨fun n => F n j x, memℓp_infty <| by
    refine ⟨C * ‖x‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    simpa using hF n x {j}⟩

private def coefficientLimit (x : X) (j : ℕ) : 𝕜 :=
  scalarLimit U (boundedCoordinate F C hF x j)

private theorem tends_coefficient (x : X) (j : ℕ) :
    Tendsto (fun n => F n j x) (U : Filter ℕ) (𝓝 (coefficientLimit U F C hF x j)) :=
  tendsto_scalarLimit U (boundedCoordinate F C hF x j)

private theorem coefficientSum_le (x : X) (s : Finset ℕ) :
    ∑ j ∈ s, ‖coefficientLimit U F C hF x j‖ ≤ C * ‖x‖ :=
  le_of_tendsto (tendsto_finset_sum s fun j _ => (tends_coefficient U F C hF x j).norm)
    (.of_forall fun n => hF n x s)

private def coefficientSequence (x : X) : lp (fun _ : ℕ => 𝕜) 1 :=
  ⟨coefficientLimit U F C hF x, memℓp_gen' (C := C * ‖x‖) <| by
    intro s
    simpa using coefficientSum_le U F C hF x s⟩

include hC in
private theorem coefficientSequence_norm (x : X) :
    ‖coefficientSequence U F C hF x‖ ≤ C * ‖x‖ := by
  apply lp.norm_le_of_forall_sum_le (by simp) (mul_nonneg hC (norm_nonneg x))
  intro s
  simpa [coefficientSequence] using coefficientSum_le U F C hF x s

/-- A uniform finite-dimensional estimate gives a single continuous linear map into ℓ¹. -/
def boundedCoordinateLimit : X →L[𝕜] lp (fun _ : ℕ => 𝕜) 1 :=
  LinearMap.mkContinuous
    { toFun := coefficientSequence U F C hF
      map_add' := fun x y => lp.ext <| funext fun j => by
        apply tendsto_nhds_unique (tends_coefficient U F C hF (x + y) j)
        simpa only [map_add] using
          (tends_coefficient U F C hF x j).add (tends_coefficient U F C hF y j)
      map_smul' := fun a x => lp.ext <| funext fun j => by
        apply tendsto_nhds_unique (tends_coefficient U F C hF (a • x) j)
        simpa only [map_smul] using
          (tendsto_const_nhds (x := a)).smul (tends_coefficient U F C hF x j) }
    C (coefficientSequence_norm U F C hC hF)

theorem boundedCoordinateLimit_norm_le : ‖boundedCoordinateLimit U F C hC hF‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC (coefficientSequence_norm U F C hC hF)

theorem tendsto_boundedCoordinateLimit (x : X) (j : ℕ) :
    Tendsto (fun n => F n j x) (U : Filter ℕ)
      (𝓝 (boundedCoordinateLimit U F C hC hF x j)) :=
  tends_coefficient U F C hF x j

theorem boundedCoordinateLimit_apply_of_tendsto (x : X) (j : ℕ) {a : 𝕜}
    (h : Tendsto (fun n => F n j x) (U : Filter ℕ) (𝓝 a)) :
    boundedCoordinateLimit U F C hC hF x j = a :=
  tendsto_nhds_unique (tendsto_boundedCoordinateLimit U F C hC hF x j) h

/-- Eventually correct values on each coordinate of a proposed section give a splitting. -/
theorem boundedCoordinateLimit_splits (hU : (U : Filter ℕ) ≤ atTop)
    (J : lp (fun _ : ℕ => 𝕜) 1 →L[𝕜] X)
    (hJ : ∀ a j, ∀ᶠ n in atTop, F n j (J a) = a j) :
    (boundedCoordinateLimit U F C hC hF).comp J = ContinuousLinearMap.id 𝕜 _ := by
  apply ContinuousLinearMap.ext
  intro a
  apply lp.ext
  funext j
  refine boundedCoordinateLimit_apply_of_tendsto U F C hC hF (J a) j ?_
  exact (tendsto_const_nhds.congr' ((hJ a j).mono (fun _ hn => hn.symm))).mono_left hU

/-- Coordinatewise ordinary convergence to zero, in particular on compact operators, suffices. -/
theorem boundedCoordinateLimit_vanishes (hU : (U : Filter ℕ) ≤ atTop) (x : X)
    (hx : ∀ j, Tendsto (fun n => F n j x) atTop (𝓝 0)) :
    boundedCoordinateLimit U F C hC hF x = 0 := by
  apply lp.ext
  funext j
  exact boundedCoordinateLimit_apply_of_tendsto U F C hC hF x j ((hx j).mono_left hU)

end
end GrothendieckLp
