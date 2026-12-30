# Track A | Grothendieck bounds in Lean

This project uses Lean 4.36.0 and Mathlib v4.36.0. Import `Grothendieck`.
All public theorem names below belong to the `Grothendieck` namespace.
The complete list, with fully qualified names, is in [Audit.lean](Audit.lean).
The Lean output for each declaration is in [axioms.txt](axioms.txt).

## Main results

| Theorem | Statement or role |
| --- | --- |
| `exists_sphere_ge` | Replace both families of ball vectors by unit vectors without decreasing the score in positive dimension. |
| `KG_mem`, `Q_le_KG` | The infimum is admissible when the denominator dimension is positive. |
| `one_le_KG`, `KG_mono_left` | Lower bound one and monotonicity in the numerator dimension. |
| `re_left_eq_middle`, `embed_real`, `quaternion_bridge` | Cyclic real-part identity and the comparison `KG_inf 4 ≤ KG_H`. |
| `davie_reeds`, `KG_finite` | Invariant-measure inequality and its sphere specialization for every `1 ≤ n ≤ d`. |
| `davie_reeds_inf` | Gaussian inequality for every positive target dimension. |
| `rad_sq_law`, `KG42` | The squared two-coordinate radius on the unit sphere in dimension four is uniform on [0,1]. Hence `12125289 / 10520000 ≤ KG 4 2`. |
| `KG_inf_asymptotic` | For `n ≥ 2`, the lower bound is `1 + 1/n - 4 sqrt(log n)/(n sqrt n)`. |
| `deficit_isBigO` | The truncated deficit is at most a constant times `sqrt(log n)/(n sqrt n)` at infinity. |
| `KG_inf_4_fs8`, `hadmissible_ge_fs8`, `KG_H_ge_fs8` | Independent Gaussian proof of the rational bound `117839/100000`. |
| `KG_inf_4_cubic`, `hadmissible_ge_cubic`, `KG_H_ge_cubic` | The exact cubic bound `640/(171 π)`. |
| `cubic_gt_119133`, `hadmissible_ge_119133`, `KG_H_ge_119133` | The cubic expression strictly exceeds `119133/100000`. |

The parameterized Davie-Reeds theorems use the scalar stationarity inequality.
For the finite theorem it is
`E[r² / max(2l, tr)] ≤ n/d`, with `r` the projection radius under `sph d`.
For the limit it is `E[r² / max(2l, tr)] ≤ n`, with `r` the norm of a standard Gaussian in dimension n.
The numerical theorems prove their own analytic inputs. The extended constants are defined in ENNReal.
The deficit takes a truncated difference there before conversion to real numbers. No finiteness theorem for the extended constants is needed or claimed.

## Proof map

* [Defs](Grothendieck/Defs.lean) defines the real and quaternionic problems. The quaternionic convention uses left coefficients and conjugation in the first vector.
* [Envelope](Grothendieck/Envelope.lean) rotates the columns by Gram-Schmidt. A reflection within their coordinate subspace gives the weighted second moment. [Witness](Grothendieck/Witness.lean) pulls a finite cover into cones. The cell Jensen bound controls the denominator exactly. The trace loss tends to zero.
* [Gaussian](Grothendieck/Gaussian.lean) proves the radial density by Fourier uniqueness. Polar integration gives the moment recurrence. [DavieReeds](Grothendieck/DavieReeds.lean) uses the first four moments and a product decomposition for the limit.
* [RadialLaw](Grothendieck/RadialLaw.lean) integrates the two-dimensional radial density and uses the Gaussian Laplace transform for the independent second pair. [ExactRational42](Grothendieck/ExactRational42.lean) splits the uniform integral at `(4/11)²`.
* [Asymptotic](Grothendieck/Asymptotic.lean) uses a degree-six majorant, exponential lower-tail estimate and an explicit ratio inequality. [ChiFour](Grothendieck/ChiFour.lean) bounds the three truncated moments used by the independent FS8 calculation. It integrates ten Taylor terms with an absolute remainder at most `1/2000000` on `[0,32/25]`.
* [Quaternionic](Grothendieck/Quaternionic.lean) transfers both real bounds to every admissible quaternionic constant and to the extended infimum.

## Cubic proof

The proof uses the scaled integer matrices and radial integration. It works with the span of ridge Wick polynomials
`<v,x>³ - 3 ‖v‖² <v,x>`. The exact degree condition matters for the mixed term below.

1. [CubicWeight](Grothendieck/CubicWeight.lean) proves the reciprocal majorant centered at squared radius five, its four moments, and `E G = 171 π/640`. Here `α = 3 sqrt(π/2)/8`, `ε = 3/5`, `G(r) = α r (7/10+r²/20)` and `W(r) ≥ ε/G(r)` for positive r.
2. [CubicMatrices](Grothendieck/CubicMatrices.lean) gives the four matrices as real-valued functions with integer entries. The scale is 5054. The matrix orders are 1, 4, 10 and 20. Their certified row surpluses are at least 190, 1742, 1788 and 2919. The generic sum-of-squares identity proves the corresponding quadratic bounds.
3. [Angular](Grothendieck/Angular.lean) separates the angular and radial factors. [CubicSlice](Grothendieck/CubicSlice.lean) applies the matrix bounds directly to homogeneous components. In the odd part, the degree-one and square-free degree-three rows control the diagonal terms. In the even part, the constant row and the trace and mixed rows of degree two control the squares and angular variance. This avoids enumerating all pairs of tensor indices.
4. [Wick](Grothendieck/Wick.lean) proves orthogonality to every linear form. [Split](Grothendieck/Split.lean) splits off the four active coordinates after rotation. With the remaining coordinates fixed, the even quadratic part has conditional mean linear in those coordinates. The full conditional mean is in the third Wick span there. Their product integrates to zero, cancelling the mixed term.
5. [Collapse](Grothendieck/Collapse.lean) verifies the cubic trial function and its exact integrated cost. [Projection](Grothendieck/Projection.lean) uses orthogonal projection onto the closed Wick span in scalar Gaussian L². [Weighted](Grothendieck/Weighted.lean) extends the inequalities to this closure by continuity.
6. [CubicBell](Grothendieck/CubicBell.lean) forms the matrix from the Gram matrices of the linear moments and projected indicators. The half-sum and half-difference of unit-ball assignments share a pointwise squared-norm budget of one. [CubicLimit](Grothendieck/CubicLimit.lean) uses cone indicators and Bessel's inequality to obtain the finite bound `(1-2(1+ε)/d)/(171 π/640)` for every `d ≥ 4`, then passes to the supremum.

## Verification

The project pins Lean 4.36.0 (`lean-toolchain`) and Mathlib v4.36.0 (`lake-manifest.json`). From this directory (`lean/`), run:

```sh
lake exe cache get
lake --wfail build
lake env lean Audit.lean > axioms.txt
python3 audit.py
lake env leanchecker --fresh Grothendieck
```

The checker `audit.py` compares `axioms.txt` against all 228 theorem declarations in source and requires a matching Lean axiom report for every declaration. The only accepted axioms are `propext`, `Classical.choice`, and `Quot.sound` (zero `sorry`, zero `native_decide`). After adding declarations, regenerate `Audit.lean` with `python3 audit.py --generate` before rerunning Lean.

**Scope note:** `KG_H_ge_cubic`, `KG_H_ge_119133`, `KG42`, `KG_inf_asymptotic`, `KG_H_ge_fs8`, and `quaternion_bridge` are closed and unconditional in Lean 4.36.0. The parameterized theorems `KG_finite` and `davie_reeds_inf` carry explicit scalar stationarity hypotheses, which are discharged in the concrete numerical corollaries. The stronger computer-assisted bounds (`K_G^H >= 1.2106`, `K_G(3 -> 2) >= 1.1142`, `K_G(4 -> 2) >= 1.164`, and Theorems 5-6) are certified outside Lean via `flint.arb` interval arithmetic in `../track_b/`.
