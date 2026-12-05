import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Complexification of a real operator on ℓᵖ -/

noncomputable section

open scoped ENNReal

namespace GrothendieckLp

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private abbrev ScalarSeq (E : Type*) [NormedAddCommGroup E] (p : ℝ≥0∞) := lp (fun _ : ℕ => E) p

private def coordMap {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (hp : 0 < p.toReal) (f : E →L[ℝ] F)
    (hf : ∀ t, ‖f t‖ ≤ ‖t‖) : ScalarSeq E p →L[ℝ] ScalarSeq F p := by
  let L : ScalarSeq E p →ₗ[ℝ] ScalarSeq F p :=
    { toFun := fun x => ⟨fun i => f (x i), memℓp_gen <|
        ((lp.memℓp x).summable hp).of_nonneg_of_le
          (fun i => Real.rpow_nonneg (norm_nonneg _) _)
          (fun i => Real.rpow_le_rpow (norm_nonneg _) (hf (x i)) hp.le)⟩
      map_add' := fun x y => lp.ext <| funext fun i => f.map_add (x i) (y i)
      map_smul' := fun c x => lp.ext <| funext fun i => f.map_smul c (x i) }
  exact L.mkContinuous 1 fun x => by
    rw [one_mul]
    apply lp.norm_le_of_forall_sum_le hp (norm_nonneg x)
    intro s
    exact (Finset.sum_le_sum (fun i _ =>
      Real.rpow_le_rpow (norm_nonneg _) (hf (x i)) hp.le)).trans
        (lp.sum_rpow_le_norm_rpow hp x s)

private theorem coordMap_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (hp : 0 < p.toReal) (f : E →L[ℝ] F)
    (hf : ∀ t, ‖f t‖ ≤ ‖t‖) (x : ScalarSeq E p) : ‖coordMap hp f hf x‖ ≤ ‖x‖ := by
  apply lp.norm_le_of_forall_sum_le hp (norm_nonneg x)
  intro s
  exact (Finset.sum_le_sum (fun i _ =>
    Real.rpow_le_rpow (norm_nonneg _) (hf (x i)) hp.le)).trans (lp.sum_rpow_le_norm_rpow hp x s)

private abbrev seqRe (hp : 0 < p.toReal) := coordMap hp Complex.reCLM Complex.abs_re_le_norm
private abbrev seqIm (hp : 0 < p.toReal) := coordMap hp Complex.imCLM Complex.abs_im_le_norm
private abbrev seqOfReal (hp : 0 < p.toReal) := coordMap hp Complex.ofRealCLM (fun x => by simp)

private theorem seqRe_smul (hp : 0 < p.toReal) (c : ℂ) (x : ScalarSeq ℂ p) :
    seqRe hp (c • x) = c.re • seqRe hp x - c.im • seqIm hp x := by
  apply lp.ext; funext i; exact Complex.mul_re c (x i)

private theorem seqIm_smul (hp : 0 < p.toReal) (c : ℂ) (x : ScalarSeq ℂ p) :
    seqIm hp (c • x) = c.re • seqIm hp x + c.im • seqRe hp x := by
  apply lp.ext; funext i; exact Complex.mul_im c (x i)

private def extendRealOpAux (hp : 0 < p.toReal) (T : ScalarSeq ℝ p →L[ℝ] ScalarSeq ℝ p) :
    ScalarSeq ℂ p →ₗ[ℂ] ScalarSeq ℂ p where
  toFun x := seqOfReal hp (T (seqRe hp x)) + Complex.I • seqOfReal hp (T (seqIm hp x))
  map_add' x y := by simp [smul_add]; abel
  map_smul' c x := by
    rw [seqRe_smul, seqIm_smul, map_sub, map_add]
    simp only [map_smul]
    apply lp.ext
    funext i
    change ((c.re * T (seqRe hp x) i - c.im * T (seqIm hp x) i : ℝ) : ℂ) +
        Complex.I * ((c.re * T (seqIm hp x) i + c.im * T (seqRe hp x) i : ℝ) : ℂ) =
      c * ((T (seqRe hp x) i : ℂ) + Complex.I * (T (seqIm hp x) i : ℂ))
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

private theorem extendRealOpAux_bound (hp : 0 < p.toReal) (T : ScalarSeq ℝ p →L[ℝ] ScalarSeq ℝ p)
    (x : ScalarSeq ℂ p) : ‖extendRealOpAux hp T x‖ ≤ (2 * ‖T‖) * ‖x‖ := by
  have hre := (coordMap_le hp Complex.ofRealCLM (fun x => by simp) (T (seqRe hp x))).trans
    ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (coordMap_le hp Complex.reCLM Complex.abs_re_le_norm x) (norm_nonneg T)))
  have him := (coordMap_le hp Complex.ofRealCLM (fun x => by simp) (T (seqIm hp x))).trans
    ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (coordMap_le hp Complex.imCLM Complex.abs_im_le_norm x) (norm_nonneg T)))
  calc
    ‖extendRealOpAux hp T x‖ ≤ ‖seqOfReal hp (T (seqRe hp x))‖ +
      ‖Complex.I • seqOfReal hp (T (seqIm hp x))‖ := norm_add_le _ _
    _ ≤ ‖T‖ * ‖x‖ + ‖T‖ * ‖x‖ := by simpa [norm_smul] using add_le_add hre him
    _ = _ := by ring

/-- The complex extension sends a real matrix to the same matrix on complex ℓᵖ. -/
def complexifyRealOp (hp : 0 < p.toReal) (T : lp (fun _ : ℕ => ℝ) p →L[ℝ] lp (fun _ : ℕ => ℝ) p) :
    lp (fun _ : ℕ => ℂ) p →L[ℂ] lp (fun _ : ℕ => ℂ) p :=
  (extendRealOpAux hp T).mkContinuous (2 * ‖T‖) (extendRealOpAux_bound hp T)

theorem complexifyRealOp_norm_le (hp : 0 < p.toReal)
    (T : lp (fun _ : ℕ => ℝ) p →L[ℝ] lp (fun _ : ℕ => ℝ) p) : ‖complexifyRealOp hp T‖ ≤ 2 * ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (extendRealOpAux_bound hp T)

@[simp] theorem complexifyRealOp_single (hp : 0 < p.toReal)
    (T : lp (fun _ : ℕ => ℝ) p →L[ℝ] lp (fun _ : ℕ => ℝ) p) (j i : ℕ) :
    complexifyRealOp hp T (lp.single p j 1) i = (T (lp.single p j 1) i : ℂ) := by
  have hre : seqRe hp (lp.single p j 1) = lp.single p j 1 := by
    apply lp.ext; funext k
    change ((lp.single (E := fun _ : ℕ => ℂ) p j 1) k).re = _
    by_cases h : k = j <;> simp [h]
  have him : seqIm hp (lp.single p j 1) = 0 := by
    apply lp.ext; funext k
    change ((lp.single (E := fun _ : ℕ => ℂ) p j 1) k).im = 0
    by_cases h : k = j <;> simp [h]
  change ((T (seqRe hp _) i : ℝ) : ℂ) + Complex.I * ((T (seqIm hp _) i : ℝ) : ℂ) = _
  rw [hre, him, map_zero]
  simp

/-- Real part after a rotation by the angle θ, applied coordinatewise. -/
def lpRealComponent (hp : 0 < p.toReal) (θ : ℝ) (x : lp (fun _ : ℕ => ℂ) p) :
    lp (fun _ : ℕ => ℝ) p := Real.cos θ • seqRe hp x - Real.sin θ • seqIm hp x

@[simp] theorem lpRealComponent_apply (hp : 0 < p.toReal) (θ : ℝ)
    (x : lp (fun _ : ℕ => ℂ) p) (j : ℕ) :
    lpRealComponent hp θ x j = Real.cos θ * (x j).re - Real.sin θ * (x j).im := rfl

theorem continuous_lpRealComponent (hp : 0 < p.toReal) (x : lp (fun _ : ℕ => ℂ) p) :
    Continuous (fun θ => lpRealComponent hp θ x) :=
  (Real.continuous_cos.smul continuous_const).sub (Real.continuous_sin.smul continuous_const)

theorem lpRealComponent_complexify (hp : 0 < p.toReal)
    (T : lp (fun _ : ℕ => ℝ) p →L[ℝ] lp (fun _ : ℕ => ℝ) p)
    (θ : ℝ) (x : lp (fun _ : ℕ => ℂ) p) :
    lpRealComponent hp θ (complexifyRealOp hp T x) = T (lpRealComponent hp θ x) := by
  unfold lpRealComponent
  rw [map_sub, map_smul, map_smul]
  apply lp.ext; funext j
  change Real.cos θ * ((T (seqRe hp x) j : ℂ) + Complex.I * (T (seqIm hp x) j : ℂ)).re -
      Real.sin θ * ((T (seqRe hp x) j : ℂ) + Complex.I * (T (seqIm hp x) j : ℂ)).im =
    Real.cos θ * T (seqRe hp x) j - Real.sin θ * T (seqIm hp x) j
  simp

/-- The canonical inclusion of real ℓᵖ into complex ℓᵖ. -/
def lpOfReal (hp : 0 < p.toReal) :
    lp (fun _ : ℕ => ℝ) p →L[ℝ] lp (fun _ : ℕ => ℂ) p := seqOfReal hp

@[simp] theorem lpOfReal_apply (hp : 0 < p.toReal) (x : lp (fun _ : ℕ => ℝ) p) (j : ℕ) :
    lpOfReal hp x j = (x j : ℂ) := rfl

@[simp] theorem norm_lpOfReal (hp : 0 < p.toReal) (x : lp (fun _ : ℕ => ℝ) p) :
    ‖lpOfReal hp x‖ = ‖x‖ := by
  simp [lp.norm_eq_tsum_rpow hp, lpOfReal_apply]

@[simp] theorem complexifyRealOp_ofReal (hp : 0 < p.toReal)
    (T : lp (fun _ : ℕ => ℝ) p →L[ℝ] lp (fun _ : ℕ => ℝ) p) (x : lp (fun _ : ℕ => ℝ) p) :
    complexifyRealOp hp T (lpOfReal hp x) = lpOfReal hp (T x) := by
  have hre : seqRe hp (lpOfReal hp x) = x := lp.ext <| funext fun _ => rfl
  have him : seqIm hp (lpOfReal hp x) = 0 := lp.ext <| funext fun _ => rfl
  change seqOfReal hp (T (seqRe hp (lpOfReal hp x))) +
    Complex.I • seqOfReal hp (T (seqIm hp (lpOfReal hp x))) = _
  rw [hre, him, map_zero, map_zero, smul_zero, add_zero]
  rfl

theorem norm_le_complexifyRealOp (hp : 0 < p.toReal)
    (T : lp (fun _ : ℕ => ℝ) p →L[ℝ] lp (fun _ : ℕ => ℝ) p) :
    ‖T‖ ≤ ‖complexifyRealOp hp T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  simpa only [complexifyRealOp_ofReal, norm_lpOfReal] using
    (complexifyRealOp hp T).le_opNorm (lpOfReal hp x)

end GrothendieckLp
