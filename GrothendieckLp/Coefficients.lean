import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

/-! # The singleton estimate for multiaffine polynomials

We convexify one coordinate at a time and apply the one-variable Cauchy estimate
to the polynomial on a suitable complex line. The estimate is independent of the
cardinality of the set of coordinates. -/

namespace GrothendieckLp

open Finset
open scoped BigOperators Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Multiaffine generating polynomial on the finite subsets of the coordinate set. -/
noncomputable def cubePolynomial (c : Finset ι → ℂ) (z : ι → ℂ) : ℂ :=
  ∑ A : Finset ι, c A * ∏ j ∈ A, z j

private theorem update_affine (c : Finset ι → ℂ) (z : ι → ℂ) (i : ι) (x y : ℂ)
    (a b : ℝ) (hab : a + b = 1) :
    cubePolynomial c (Function.update z i (a • x + b • y)) =
    a • cubePolynomial c (Function.update z i x) + b • cubePolynomial c (Function.update z i y) := by
  classical
  simp only [cubePolynomial, Complex.real_smul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro A _
  by_cases hi : i ∈ A
  · simp only [Finset.prod_update_of_mem hi]
    ring
  · simp only [Finset.prod_update_of_notMem hi]
    rw [← add_mul, ← Complex.ofReal_add, hab, Complex.ofReal_one, one_mul]

/-- Bounding the polynomial on a product of copies of a set bounds it on the
product of the real convex hulls as well. -/
theorem norm_cubePolynomial_le_on_convexHull (c : Finset ι → ℂ) (E : Set ℂ) (K : ℝ)
    (h : ∀ z : ι → ℂ, (∀ i, z i ∈ E) → ‖cubePolynomial c z‖ ≤ K) :
    ∀ z : ι → ℂ, (∀ i, z i ∈ convexHull ℝ E) → ‖cubePolynomial c z‖ ≤ K := by
  classical
  have step (s : Finset ι) : ∀ z : ι → ℂ,
      (∀ j ∈ s, z j ∈ convexHull ℝ E) → (∀ j ∉ s, z j ∈ E) →
      ‖cubePolynomial c z‖ ≤ K := by
    induction s using Finset.induction_on with
    | empty => intro z _ hout; exact h z (fun j => hout j (by simp))
    | @insert i s hi ih =>
      intro z hin hout
      let S : Set ℂ := {x | cubePolynomial c (Function.update z i x) ∈ Metric.closedBall (0 : ℂ) K}
      have hES : E ⊆ S := by
        intro x hx
        dsimp only [S, Set.mem_setOf_eq]
        rw [Metric.mem_closedBall, dist_zero_right]
        apply ih
        · intro j hj
          have hji : j ≠ i := fun e => hi (e ▸ hj)
          simpa [Function.update_of_ne hji] using hin j (Finset.mem_insert_of_mem hj)
        · intro j hj
          by_cases hji : j = i
          · subst j; simpa using hx
          · simpa [Function.update_of_ne hji] using hout j (by simp [hji, hj])
      have hS : Convex ℝ S := by
        intro x hx y hy a b ha hb hab
        dsimp only [S, Set.mem_setOf_eq] at hx hy ⊢
        rw [update_affine c z i x y a b hab]
        exact (convex_closedBall (0 : ℂ) K) hx hy ha hb hab
      have hz : z i ∈ S := (convexHull_min hES hS) (hin i (Finset.mem_insert_self i s))
      dsimp only [S, Set.mem_setOf_eq] at hz
      simpa [Function.update_eq_self, Metric.mem_closedBall] using hz
  intro z hz
  exact step Finset.univ z (fun j _ => hz j) (by simp)

/-- Restriction of the generating polynomial to the line with direction `u`. -/
private noncomputable def linePolynomial (c : Finset ι → ℂ) (u : ι → ℂ) : ℂ[X] :=
  ∑ A : Finset ι, Polynomial.monomial A.card (c A * ∏ j ∈ A, u j)

omit [DecidableEq ι] in
private theorem linePolynomial_eval (c : Finset ι → ℂ) (u : ι → ℂ) (w : ℂ) :
    (linePolynomial c u).eval w = cubePolynomial c (fun j => w * u j) := by
  classical
  simp only [cubePolynomial, linePolynomial, Polynomial.eval_finset_sum, Polynomial.eval_monomial,
    Finset.prod_mul_distrib, Finset.prod_const]
  apply Finset.sum_congr rfl
  intro A _
  ring

private theorem linePolynomial_coeff_one (c : Finset ι → ℂ) (u : ι → ℂ) :
    (linePolynomial c u).coeff 1 = ∑ j : ι, c {j} * u j := by
  classical
  rw [linePolynomial, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial]
  calc
    _ = ∑ A : Finset ι, ∑ j : ι, if A = {j} then c {j} * u j else 0 := by
      apply Finset.sum_congr rfl
      intro A _
      by_cases hA : A.card = 1
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hA
        simp [Finset.singleton_inj]
      · have hn (j : ι) : A ≠ {j} := by
          rintro rfl
          exact hA (by simp)
        simp [hA, hn]
    _ = _ := by rw [Finset.sum_comm]; simp

/-- On a closed polydisc of radius `r`, the supremum of a multiaffine
polynomial dominates `r` times the sum of the moduli of its singleton coefficients. -/
theorem singleton_bound_of_polydisc (c : Finset ι → ℂ) {r K : ℝ} (hr : 0 < r)
    (h : ∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ r) → ‖cubePolynomial c z‖ ≤ K) :
    r * ∑ j : ι, ‖c {j}‖ ≤ K := by
  classical
  let u : ι → ℂ := fun j => (‖c {j}‖ : ℂ) / c {j}
  have hu (j : ι) : ‖u j‖ ≤ 1 := by
    by_cases hj : c {j} = 0
    · simp [u, hj]
    · simp [u, norm_ne_zero_iff.mpr hj]
  have hcancel (j : ι) : c {j} * u j = (‖c {j}‖ : ℂ) := by
    by_cases hj : c {j} = 0
    · simp [hj]
    · exact mul_div_cancel₀ _ hj
  let p := linePolynomial c u
  have hbound : ∀ w ∈ Metric.sphere (0 : ℂ) r, ‖p.eval w‖ ≤ K := by
    intro w hw
    have hw' : ‖w‖ = r := by simpa [Metric.mem_sphere] using hw
    rw [linePolynomial_eval]
    exact h _ (fun j => by
      rw [norm_mul, hw']
      exact (mul_le_mul_of_nonneg_left (hu j) hr.le).trans_eq (mul_one r))
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    p.differentiable.diffContOnCl hbound
  have hcoeff : p.coeff 1 = ((∑ j : ι, ‖c {j}‖ : ℝ) : ℂ) := by
    rw [linePolynomial_coeff_one]
    simp [hcancel]
  rw [Polynomial.deriv, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative] at hc
  simp only [Nat.cast_zero, zero_add, mul_one, hcoeff, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg (c {j}))] at hc
  simpa [mul_comm] using (le_div_iff₀ hr).mp hc

/-- The complete coefficient-extraction step needed for the finite-cube proof. -/
theorem singleton_bound_of_ellipse (c : Finset ι → ℂ) (E : Set ℂ) {r K : ℝ} (hr : 0 < r)
    (hdisc : Metric.closedBall (0 : ℂ) r ⊆ convexHull ℝ E)
    (h : ∀ z : ι → ℂ, (∀ i, z i ∈ E) → ‖cubePolynomial c z‖ ≤ K) :
    r * ∑ j : ι, ‖c {j}‖ ≤ K :=
  singleton_bound_of_polydisc c hr fun z hz =>
    norm_cubePolynomial_le_on_convexHull c E K h z fun j =>
      hdisc (by simpa [Metric.mem_closedBall] using hz j)

end GrothendieckLp
