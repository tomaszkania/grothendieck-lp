import GrothendieckLp.Retraction

/-! # Invariance of the coefficient map under matrix transposition

The hypothesis on the two operator matrices is the coordinate identity for the
Banach adjoint with the bilinear pairing. No complex conjugation is used.
-/

noncomputable section

open scoped ENNReal BigOperators
open Filter Topology

namespace GrothendieckLp

variable {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

private def flipCubeIndex (n j : ℕ) (hj : j < n) : Fin (2 ^ n) ≃ Fin (2 ^ n) :=
  let hm : 2 ^ j < 2 ^ n := Nat.pow_lt_pow_right (by decide : 1 < 2) hj
  let f (k : Fin (2 ^ n)) : Fin (2 ^ n) := ⟨k.val ^^^ 2 ^ j, Nat.xor_lt_two_pow k.isLt hm⟩
  { toFun := f, invFun := f, left_inv := fun k => Fin.ext (Nat.xor_cancel_right _ _),
    right_inv := fun k => Fin.ext (Nat.xor_cancel_right _ _) }

/-- A dyadic average does not distinguish an operator matrix from its transpose. -/
theorem digitAverage_transpose (T : Ops 𝕜 p) (S : Ops 𝕜 q)
    (h : ∀ i k, matrixEntry q i k S = matrixEntry p k i T) {n j : ℕ} (hj : j < n) :
    digitAverage n j S = digitAverage n j T := by
  let f (k : ℕ) : 𝕜 := matrixEntry p (k ^^^ 2 ^ j) k T
  have he (k : ℕ) : matrixEntry q (k ^^^ 2 ^ j) k S = f (k ^^^ 2 ^ j) := by
    simp [h, f, Nat.xor_cancel_right]
  unfold digitAverage
  congr 1
  change (∑ k ∈ Finset.range (2 ^ n), matrixEntry q (k ^^^ 2 ^ j) k S) =
    ∑ k ∈ Finset.range (2 ^ n), f k
  simp_rw [he]
  rw [← Fin.sum_univ_eq_sum_range (fun k => f (k ^^^ 2 ^ j)),
    ← Fin.sum_univ_eq_sum_range f]
  exact (flipCubeIndex n j hj).sum_comp (fun k => f k.val)

/-- In particular, retractions with the same ultrafilter agree on transpose matrices. -/
theorem coefficientRetraction_transpose (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hp : RowBound (dyadic (𝕜 := 𝕜) p) C) (hq : RowBound (dyadic (𝕜 := 𝕜) q) D)
    (T : Ops 𝕜 p) (S : Ops 𝕜 q) (h : ∀ i k, matrixEntry q i k S = matrixEntry p k i T) :
    coefficientRetraction U hD hq S = coefficientRetraction U hC hp T := by
  apply lp.ext
  funext j
  apply tendsto_nhds_unique (coefficientRetraction_formula U hD hq hU S j)
  apply (coefficientRetraction_formula U hC hp hU T j).congr'
  filter_upwards [(eventually_gt_atTop j).filter_mono hU] with n hn
  exact (digitAverage_transpose T S h hn).symm

/-- Operators adjoint with respect to the usual bilinear sequence pairing have transpose matrices. -/
theorem transpose_of_adjoint_pairing (T : Ops 𝕜 p) (S : Ops 𝕜 q)
    (h : ∀ (x : Seq 𝕜 p) (y : Seq 𝕜 q),
      (∑' i, (T x i) * y i) = ∑' i, x i * S y i) (i k : ℕ) :
    matrixEntry q i k S = matrixEntry p k i T := by
  let e (r : ℝ≥0∞) (j : ℕ) := (lp.single r j (1 : 𝕜) : Seq 𝕜 r)
  have he (r : ℝ≥0∞) (j : ℕ) : e r j j = 1 := by simp [e]
  have he' (r : ℝ≥0∞) (j l : ℕ) (hl : l ≠ j) : e r j l = 0 := by
    exact lp.single_apply_ne r j _ hl
  have hL : (∑' l, T (e p i) l * e q k l) = T (e p i) k := by
    rw [tsum_eq_single k (fun l hl => by rw [he' _ _ _ hl, mul_zero]), he, mul_one]
  have hR : (∑' l, e p i l * S (e q k) l) = S (e q k) i := by
    rw [tsum_eq_single i (fun l hl => by rw [he' _ _ _ hl, zero_mul]), he, one_mul]
  exact ((hL.symm.trans (h (e p i) (e q k))).trans hR).symm

/-- Invariance for the bilinear Banach adjoint on a conjugate sequence space. -/
theorem coefficientRetraction_of_adjoint (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hp : RowBound (dyadic (𝕜 := 𝕜) p) C) (hq : RowBound (dyadic (𝕜 := 𝕜) q) D)
    (T : Ops 𝕜 p) (S : Ops 𝕜 q)
    (h : ∀ (x : Seq 𝕜 p) (y : Seq 𝕜 q),
      (∑' i, (T x i) * y i) = ∑' i, x i * S y i) :
    coefficientRetraction U hD hq S = coefficientRetraction U hC hp T :=
  coefficientRetraction_transpose U hU hC hD hp hq T S (transpose_of_adjoint_pairing T S h)

end GrothendieckLp
