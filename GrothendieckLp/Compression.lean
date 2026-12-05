import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.RCLike.Basic

/-! Finite coordinate compressions on sequence spaces, including the operator norm bound
and the inherited matrix entries. -/

namespace GrothendieckLp

noncomputable section

open scoped ENNReal BigOperators

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {ι : Type*} [Fintype ι]

private abbrev FiniteCoords (ι 𝕜 : Type*) (p : ℝ≥0∞) := PiLp p (fun _ : ι => 𝕜)
private abbrev FullCoords (𝕜 : Type*) [NormedAddCommGroup 𝕜] (p : ℝ≥0∞) :=
  lp (fun _ : ℕ => 𝕜) p

private def extendLinear (e : ι ↪ ℕ) :
    FiniteCoords ι 𝕜 p →ₗ[𝕜] FullCoords 𝕜 p where
  toFun x := ∑ i, lp.single p (e i) (x i)
  map_add' x y := by simp [PiLp.add_apply, Finset.sum_add_distrib]
  map_smul' c x := by simp only [PiLp.smul_apply, lp.single_smul, RingHom.id_apply, Finset.smul_sum]

private theorem extendLinear_apply (e : ι ↪ ℕ) (x : FiniteCoords ι 𝕜 p) (j : ι) :
    extendLinear e x (e j) = x j := by
  classical
  change (⇑(∑ i, lp.single p (e i) (x i) : FullCoords 𝕜 p)) (e j) = _
  simp [Finset.sum_apply, lp.coeFn_single,
    Pi.single_apply, e.injective.eq_iff]

private theorem extendLinear_zero (e : ι ↪ ℕ) (x : FiniteCoords ι 𝕜 p) {k : ℕ}
    (hk : k ∉ Set.range e) : extendLinear e x k = 0 := by
  classical
  change (⇑(∑ i, lp.single p (e i) (x i) : FullCoords 𝕜 p)) k = _
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single, Pi.single_apply]
  exact Finset.sum_eq_zero fun i _ => if_neg fun h => hk ⟨i,h.symm⟩

private theorem norm_extendLinear (e : ι ↪ ℕ) (hp : 0 < p.toReal) (x : FiniteCoords ι 𝕜 p) :
    ‖extendLinear e x‖ = ‖x‖ := by
  rw [lp.norm_eq_tsum_rpow hp, PiLp.norm_eq_sum hp]
  congr 1
  let f : ℕ → ℝ := fun k => ‖extendLinear e x k‖ ^ p.toReal
  have hs : Function.support f ⊆ Set.range e := by
    intro k hk
    by_contra h
    exact hk (by simp [f, extendLinear_zero e x h, Real.zero_rpow hp.ne'])
  exact (e.injective.tsum_eq hs).symm.trans (by simp [f, extendLinear_apply, tsum_fintype])

/-- Extension by zero along an injection of a finite index set. -/
def extendCoordinates (e : ι ↪ ℕ) (hp : 0 < p.toReal) :
    PiLp p (fun _ : ι => 𝕜) →L[𝕜] lp (fun _ : ℕ => 𝕜) p :=
  (extendLinear e).mkContinuous 1 fun x => by simp [norm_extendLinear e hp]

@[simp] theorem norm_extendCoordinates (e : ι ↪ ℕ) (hp : 0 < p.toReal)
    (x : PiLp p (fun _ : ι => 𝕜)) : ‖extendCoordinates e hp x‖ = ‖x‖ :=
  norm_extendLinear e hp x

@[simp] theorem extendCoordinates_apply (e : ι ↪ ℕ) (hp : 0 < p.toReal)
    (x : PiLp p (fun _ : ι => 𝕜)) (i : ι) : extendCoordinates e hp x (e i) = x i :=
  extendLinear_apply e x i

private def restrictLinear (e : ι ↪ ℕ) :
    FullCoords 𝕜 p →ₗ[𝕜] FiniteCoords ι 𝕜 p where
  toFun x := WithLp.toLp p fun i => x (e i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem norm_restrictLinear_le (e : ι ↪ ℕ) (hp : 0 < p.toReal) (x : FullCoords 𝕜 p) :
    ‖restrictLinear e x‖ ≤ ‖x‖ := by
  rw [PiLp.norm_eq_sum hp, lp.norm_eq_tsum_rpow hp]
  apply Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _
    (by positivity)
  have h := (lp.memℓp x).summable hp
  have ha := h.sum_le_tsum (Finset.univ.map e) (fun k _ => Real.rpow_nonneg (norm_nonneg _) _)
  simpa only [Finset.sum_map] using ha

/-- Coordinate restriction back to the finite space. -/
def restrictCoordinates (e : ι ↪ ℕ) (hp : 0 < p.toReal) :
    lp (fun _ : ℕ => 𝕜) p →L[𝕜] PiLp p (fun _ : ι => 𝕜) :=
  (restrictLinear e).mkContinuous 1 fun x => by simpa using norm_restrictLinear_le e hp x

@[simp] theorem restrictCoordinates_apply (e : ι ↪ ℕ) (hp : 0 < p.toReal)
    (x : lp (fun _ : ℕ => 𝕜) p) (i : ι) : restrictCoordinates e hp x i = x (e i) := rfl

theorem norm_restrictCoordinates_le (e : ι ↪ ℕ) (hp : 0 < p.toReal)
    (x : lp (fun _ : ℕ => 𝕜) p) : ‖restrictCoordinates e hp x‖ ≤ ‖x‖ :=
  norm_restrictLinear_le e hp x

/-- The diagonal block obtained by restricting rows and columns to the same finite set. -/
def compress (e : ι ↪ ℕ) (hp : 0 < p.toReal)
    (T : lp (fun _ : ℕ => 𝕜) p →L[𝕜] lp (fun _ : ℕ => 𝕜) p) :
    PiLp p (fun _ : ι => 𝕜) →L[𝕜] PiLp p (fun _ : ι => 𝕜) :=
  (restrictCoordinates e hp).comp (T.comp (extendCoordinates e hp))

theorem norm_compress_le (e : ι ↪ ℕ) (hp : 0 < p.toReal)
    (T : lp (fun _ : ℕ => 𝕜) p →L[𝕜] lp (fun _ : ℕ => 𝕜) p) :
    ‖compress e hp T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x => ?_
  calc
    ‖compress e hp T x‖ ≤ ‖T (extendCoordinates e hp x)‖ :=
      norm_restrictLinear_le e hp _
    _ ≤ ‖T‖ * ‖extendCoordinates e hp x‖ := T.le_opNorm _
    _ = ‖T‖ * ‖x‖ := by rw [norm_extendCoordinates]

@[simp] theorem compress_single_apply [DecidableEq ι] (e : ι ↪ ℕ) (hp : 0 < p.toReal)
    (T : lp (fun _ : ℕ => 𝕜) p →L[𝕜] lp (fun _ : ℕ => 𝕜) p) (i k : ι) :
    compress e hp T (WithLp.toLp p (Pi.single k (1 : 𝕜))) i =
      T (lp.single p (e k) 1) (e i) := by
  change T (∑ j, lp.single p (e j) (Pi.single (M := fun _ : ι => 𝕜) k (1 : 𝕜) j)) (e i) = _
  have hx : ∑ j : ι, lp.single (E := fun _ : ℕ => 𝕜) p (e j) (Pi.single (M := fun _ : ι => 𝕜) k (1 : 𝕜) j)
      = lp.single p (e k) 1 := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  rw [hx]

end
end GrothendieckLp
