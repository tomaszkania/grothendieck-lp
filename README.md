# A complemented copy of ℓ₁ in B(ℓₚ)

Lean formalisation of Tomasz Kania’s manuscript *A complemented copy of ℓ₁ in B(ℓₚ)*
([LaTeX](paper/grothendieck_lp.tex), [PDF](paper/grothendieck_lp.pdf)). For each real exponent
$1<p<\infty$ with $p\ne 2$, the bit flips span a complemented copy of ℓ₁ in the
bounded operators on ℓₚ. The coefficient retraction annihilates the compact
operators, so a complemented copy of ℓ₁ survives in the Calkin algebra. Both
spaces fail the Grothendieck property over ℝ and over ℂ.

For a free ultrafilter $\mathcal U$ and a matrix $T=(t_{ik})$, the two maps are given by

$$
(Je_j)\delta_k=\delta_{k\mathbin{\oplus}2^j},
\qquad
(RT)_j=\lim_{n\to\mathcal U}2^{-n}\sum_{k=0}^{2^n-1}t_{k\mathbin{\oplus}2^j,k}.
$$

## Build and inspect

The project pins Lean and mathlib to **v4.24.0**. With Elan installed, run the
following commands from the directory containing `lakefile.toml`. The
[GitHub workflow](.github/workflows/check.yml) runs the same steps and compiles the paper.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

Open `GrothendieckLp/TheoremA.lean` for the main statements. All project
declarations live in the namespace `GrothendieckLp`. The library entry point is
`import GrothendieckLp`.

| Declaration | What it proves |
| --- | --- |
| `theoremA_real`, `theoremA_complex` | For every free ultrafilter there is a positive retraction with norm at most 1/Mₚ, left inverse to the norm-one bit-flip embedding. The `Splitting` record contains the coordinate formula, compact vanishing, quotient splitting and both failures of the Grothendieck property. |
| `nonHilbert_range` | The four non-Grothendieck conclusions together, taking an ordinary real number as the exponent. |
| `Splitting.complemented_copies` | The two ranges are closed complemented submodules, each continuously linearly equivalent to ℓ₁. |
| `isGrothendieck_iff_weakStar_tendsto_weak` | The scalar null-sequence definition agrees with the weak-star and weak topologies on the norm dual in mathlib, for sequences with arbitrary limits. |
| `Splitting.complemented_corner` | The non-Grothendieck conclusions pass to the operator and Calkin algebras of a space containing a complemented copy of ℓₚ. |
| `Splitting.complemented_corner_copies` | Both of these algebras also contain closed complemented copies of ℓ₁. |
| `polyrakisXanthos_operators` | The cone criterion of Polyrakis and Xanthos, realised in B(ℓₚ) over ℝ. |

The exponent in mathlib’s `lp` is an extended nonnegative real. In the field-specific
theorems `1 < p.toReal` excludes both endpoints, since `∞.toReal = 0`.
`nonHilbert_range` performs this conversion internally. Bit indices start at zero,
so `j` in Lean corresponds to digit `j + 1` in the paper. The matrix entry
`matrixEntry p i k T` has row `i` and column `k`.

## Paper and Lean

| Paper | Lean |
| --- | --- |
| Lemma 2.1 (ellipse) | `exists_ratio_ellipseConstant`, `Ellipse` |
| Proposition 2.2, complex scalars | `ellipseConstant_mul_sum_singleton_le` |
| Proposition 2.2, real scalars | `norm_complexifyRealOp`, `real_dyadic_rowBound_exact` |
| Theorem A | `theoremA_real`, `theoremA_complex`, `Splitting.complemented_copies` |
| Compact vanishing in the proof of Theorem A | `compact_cube_average_tendsto_zero` |
| Remark 3.1: adjoints and Mₚ = M_q | `coefficientRetraction_of_adjoint`, `ellipseConstant_conjugate` |
| Remark 3.2: no uniform constant at p = 2 | `hilbert_singleton_unbounded` (tensor powers of a 2×2 matrix instead of sgn(Sₙ)) |
| Duals not weakly sequentially complete | `Splitting.duals_not_weaklySequentiallyComplete` |
| Corollary 3.4 | `Splitting.complemented_corner_copies`, `Splitting.complemented_corner` |
| Corollary 3.5 | `mixed_norm_block_corollary` |
| Remark 3.6 (Polyrakis–Xanthos) | `polyrakisXanthos_operators`, `mem_tailDualCone_iff` |
| Definition of a Grothendieck space | `IsGrothendieck`, `isGrothendieck_iff_weakStar_tendsto_weak` |

The Lean block sum in Corollary 3.5 is indexed by n ≥ 0, so it has one extra
one-dimensional block compared with E_{p,r}; this does not affect the conclusions.

### Proved only in the paper

- That B(ℓ₂) is Grothendieck (Pfitzner's theorem), used for the case p = 2 of the abstract.
- In Remark 3.1: the equality ‖R_p‖ = ‖R_q‖, the fixed-ratio bound, Mₚ → 1 and the numerical values.
- In Remark 3.2: the norm formula for J(a) on ℓ₂ and the estimate via sgn(Sₙ).
- Remark 3.3, the averaging projection onto CV_p(G).
- The examples after Corollary 3.4 and the theorem of Arias and Farmer.
- After Corollary 3.5: E_{p,r} does not contain ℓₚ for r ≠ p, superreflexivity, and the von Neumann–Jordan constant.

## How the proof fits together

1. **Ellipse and coefficient extraction.** `Ellipse` proves that a norming pair
   for the two coordinates yields an ellipse containing a disc in its convex
   hull. Its optimised radius is
   $M_p=\max_{0\le t\le1}|t-t^{p-1}|/(1+t^p)$.
   `Tensor` evaluates products of these pairs on finite Boolean cubes.
   `Coefficients` bounds a multiaffine polynomial on the polydisc and applies the
   one-variable Cauchy estimate. `Finite` combines these results in
   `ellipseConstant_mul_sum_singleton_le`, using the actual operator norm on finite ℓₚ.
2. **Compression and averaging.** `Averaging` proves the finite translation average
   is contractive. `Compression`, `Coding` and `DyadicBound` identify its
   singleton coefficients with the XOR matrix averages. `PhaseMoment`,
   `Complexification`, `ExactReal` and `Real` prove the identical bound over ℝ
   by integrating the p-th power of the rotated real part.
3. **Infinite operators.** `Operators` constructs the norm-convergent synthesis
   of the digit flips. `Limit` builds an actual continuous linear map to
   mathlib’s ℓ₁ from the scalar coordinate ultralimits. In `Retraction`,
   `coefficientRetraction_formula` removes the finite-dimensional truncation for
   each fixed coordinate. `Positivity` proves both order statements, using the
   usual nonnegative real ray for complex matrix entries.
4. **Compact operators and the obstruction.** `Compact` proves uniform coordinate
   decay on compact subsets of ℓₚ and then decay of the relevant Cesàro averages.
   This gives a direct proof of compact vanishing. In `Grothendieck`, the tail
   functionals on ℓ₁ are weak-star null, while one bidual functional takes value
   one on every member of their pullback. The same argument applies after
   factoring the retraction through the quotient by mathlib’s `compactOperator`.

## Further results from the manuscript

- `mixed_norm_block_corollary` proves the operator and Calkin conclusions over both
  fields for an ℓᵣ-sum of dyadic ℓₚ blocks, including the case r = 2.
- `Splitting.duals_not_weaklySequentiallyComplete` constructs weakly Cauchy
  sequences without weak limits in the duals of both algebras.
- `Cone` and `ConeBase` prove the Polyrakis–Xanthos properties for any real space
  with a split copy of ℓ₁, and `polyrakisXanthos_operators` instantiates them for
  B(ℓₚ). The dual cone is closed, equals R*D (`mem_tailDualCone_iff`), and its
  bidual slice is bounded, convex and meets each nonzero ray exactly once. The positive prepolar is given by the tail
  inequalities and has empty interior. The order intervals about the geometric
  vector are dense both in norm and for the seminorm used in the criterion.
- `ellipseConstant_conjugate` proves the symmetry of Mₚ under conjugate
  exponents. `coefficientRetraction_of_adjoint` proves invariance under the
  bilinear adjoint relation for the same ultrafilter.

## The Hilbert exponent

`hilbert_singleton_unbounded` exhibits complex convolution matrices on finite
Hilbert cubes with operator norm at most `exp 1` and singleton ℓ₁ sums exceeding
any prescribed bound. The proof uses tensor powers of a two-by-two matrix.
The classical positive assertion that B(ℓ₂) is Grothendieck is invoked in the
paper through Pfitzner’s theorem and lies outside this formalisation.

## Axiom audit

`Audit.lean` prints the transitive axiom dependencies of the principal theorems.
It then checks every declaration in the namespace `GrothendieckLp` and fails on any
dependency outside `propext`, `Classical.choice` and `Quot.sound`, in particular on
`sorryAx`. The construction uses choice for the free ultrafilter.

To typeset the paper, run `pdflatex grothendieck_lp.tex` three times in [paper/](paper/).
