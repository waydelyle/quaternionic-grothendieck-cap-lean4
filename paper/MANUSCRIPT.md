# Quaternionic and Vector-Valued Grothendieck Constant Lower Bounds via Negative Cubic Harmonics

**Wayde Lyle**  
Independent (Isle of Man)  
December 2026

## Abstract

We establish rigorous lower bounds on the quaternionic Grothendieck constant $K_G^{\mathbb{H}}$ and on finite- and infinite-dimensional real vector-valued Grothendieck constants $K_G(d \to n)$ by porting the negative cubic harmonic, radial-weight, and Wiener-chaos moment-bound paradigm (introduced in the complex setting by Heilman-Jones-Malavolta, arXiv:2609.25462, and Shengtao Guo, Ethan X. Fang, and Junwei Lu, arXiv:2609.07000, and also applied with $P_1 - \lambda P_3$ in the quaternionic and all-$m$ setting by Eriksson, Dec 2026) to quaternionic equivariant and vector-valued settings. Our verification combines two independent layers:

1. **Formal Lean 4.36.0 + Mathlib v4.36.0 library (Track A, `lean/`):** 228 formally verified theorems across 25 library modules (3,347 lines of Lean, zero `sorry`, zero `native_decide`, strictly on the three standard axioms `[propext, Classical.choice, Quot.sound]`), proving unconditionally:
   - $K_G^{\mathbb{H}} \ge K_G(\infty \to 4) \ge \frac{640}{171\pi} > 1.191335$ (`KG_H_ge_cubic`, `KG_H_ge_119133`), closing **70.1%** of the classical gap between Briet-Buhrman-Toner ($32/(9\pi) \approx 1.13176848$) and Friedland-Lai-Lim ($1.216786403$);
   - $K_G(4 \to 2) \ge \frac{12125289}{10520000} \approx 1.152594011$ (`KG42`), a new unconditional Lean 4 formalization of an essentially known value slightly below Erika Bene and Tamas Vertesi's Eq. (2.3) bound $1.152594031$ (`hexagon:2612.04502v1`);
   - $K_G(\infty \to n) \ge 1 + \frac{1}{n} - \frac{4\sqrt{\log n}}{n\sqrt{n}}$ for all $n \ge 2$ (`KG_inf_asymptotic`), sharpening Eriksson's $1 + 1/m - O(m^{-7/6})$ asymptotic with an explicit constant and Lean 4 proof;
   - $K_G^{\mathbb{H}} \ge K_G(\infty \to 4) \ge 1.17839$ (`KG_H_ge_fs8`, reproving our earlier Davie-Reeds companion bound).
2. **Standalone `python-flint` Arb interval-arithmetic computer-assisted proofs (Track B, `track_b/`):** Verified via strict ball enclosures at 64-bit (Theorems B, C), 80-bit (Theorems A, 4, 6, Lemma P5), and 90-bit (Theorem 5) `flint.arb` working precision in `verify_all_track_b.py` (with all positive jobs also verified when rerun at 280-bit precision, and 91/91 falsified negative controls rejected), proving:
   - **Theorem A:** $K_G^{\mathbb{H}} \ge 1.2106$, closing **92.7%** of the classical gap between Briet-Buhrman-Toner ($32/(9\pi) \approx 1.13176848$) and Friedland-Lai-Lim ($1.216786403$) (**87.4%** from the strongest earlier external composition bound $1.167514$, and **83.9%** from our own earlier Davie-Reeds bound $1.17839$), leaving only $0.00619$ unknown;
   - **Theorem B:** $K_G(3 \to 2) \ge 1.1142$, improving on both Tyler B. Hughes (Dec 2026, Lean-verified $109336/100000 = 1.09336$) and the Lasserre-SDP confirmed icosidodecahedron bound $1.1028$ of Designolle-Vertesi-Pokutta (*Phys. Rev. A* 113, 022401, Feb 2026, Table IV) by $+0.0114$;
   - **Theorem C and Lemma P5:** $K_G(4 \to 2) \ge 1.164$, the strongest certified (interval-arithmetic, zero floating-point SDP) lower bound for $K_G(4 \to 2)$, beating both Bene & Vertesi's Eq. (2.3) bound $1.152594031$ and Designolle-Vertesi-Pokutta's best Lasserre-SDP $4 \to 2$ entry ($1.1182$, 24-cell), and trailing only Designolle-Vertesi-Pokutta's heuristic-only 120-cell value $1.1741$ (no Lasserre confirmation in Table IV) and Bene & Vertesi's Eq. (2.3) upper ceiling $1.18655924$, paired with **Lemma P5** proving that any pointwise positive-definite matrix multiplier for $+c_5 P_5$ on $S^3$ incurs a dual cost of at least $c_5/2$ against a true harmonic signal of only $\frac{24}{1225} c_5 \approx 0.0196 c_5$;
   - **Theorems 4, 5, 6, and 7:** Exact rational verification of $640/(171\pi)$, nine radial-weight bounds for $K_G(d \to n)$ (including $K_G(\infty \to 3) \ge 1.25086816$, $K_G(\infty \to 4) \ge 1.19594143$, $K_G(\infty \to 8) \ge 1.10681164$, $K_G(4 \to 3) \ge 1.05752393$, and interval-arithmetic-certified improvements over Briet-Buhrman-Toner for $K_G(5 \to 2) \ge 1.19418171$ and $K_G(6 \to 2) \ge 1.21922752$, the latter also beating Bene & Vertesi Eq. (2.4)'s $1.210773642$), moment-free quaternionic bounds $K_G^{\mathbb{H}} \ge 1.20081536$ (80 cells) and $K_G^{\mathbb{H}} \ge 64/(17\pi) > 1.19834310$ (1 cell), and an elementary exact-arithmetic proof of the normalized real cubic Wiener chaos cumulant inequality $|\kappa_6| \le \frac{337}{5} \kappa_4^{3/2}$ ($0 \le \kappa_4 \le 90$).

---

## 1. Notation Guard, Definitions, and Prior Art

### 1.1 Explicit Notation Guard

Throughout this manuscript, $K_G(d \to n)$ denotes the real vector-valued Grothendieck constant for mapping unit vectors in $\mathbb{R}^d$ down to $\mathbb{R}^n$ ($1 \le n \le d$), and $K_G(\infty \to n) = \sup_{d \ge n} K_G(d \to n)$. In particular:

$$K_G(\infty \to n) \neq K_G(n) := K_G(n \to 1).$$

Here $K_G(n) = K_G(n \to 1)$ is the classical $n$-dimensional scalar Grothendieck constant (e.g., $K_G(2) = \sqrt{2}$, and $K_G(3) \le 1.455$ as quoted in Designolle-Vertesi-Pokutta [3]), whereas $K_G(\infty \to n)$ increases as $n$ decreases ($K_G(\infty \to 1) = K_G^{\mathbb{R}}$, $K_G(\infty \to 2) = K_G^{\mathbb{C}}$, and $K_G(\infty \to 4) \le K_G^{\mathbb{H}}$).

### 1.2 Real and Quaternionic Definitions

For a finite real matrix $M = (M_{ij})$ and integer $n \ge 1$, define

$$Q_n(M) := \max \left\{ \sum_{i,j} M_{ij} \langle u_i, v_j \rangle : u_i, v_j \in S^{n-1} \subset \mathbb{R}^n \right\}.$$

Then $K_G(d \to n)$ is the smallest constant $K$ such that $Q_d(M) \le K Q_n(M)$ for all finite real matrices $M$, and $K_G(\infty \to n) = \sup_{d \ge n} K_G(d \to n)$.

Following Friedland, Lai, and Lim (`arXiv:2212.00208`, Sections 2.3 and 2.7, equations (10)-(13)), for a finite quaternionic matrix $M = (M_{ij})$ with entries in $\mathbb{H}$, define

$$q(M) := \max_{a_i, b_j \in S^3 \subset \mathbb{H}} \left| \sum_{i,j} M_{ij} \overline{a_i} b_j \right|, \qquad Q(M) := \sup_{N \ge 1} \max_{u_i, v_j \in S(\mathbb{H}^N)} \left| \sum_{i,j} M_{ij} \sum_{k=1}^N \overline{u_{ik}} v_{jk} \right|.$$

Here $\mathbb{H}^N$ is a right quaternionic Hilbert space, the inner product conjugates the first argument, and matrix entries act on the left. $K_G^{\mathbb{H}}$ is the smallest constant $K$ such that $Q(M) \le K q(M)$ for all finite quaternionic matrices $M$.

**Remark 1.1 (Phase alignment before real-linearity in the ball-to-sphere reduction).** In the noncommutative quaternionic setting, multiplying all second vectors $b_j$ (or $v_j$) on the right by a single unit quaternion $c \in S^3$ multiplies the entire sum on the right by $c$, aligning it with the nonnegative real axis. Consequently, the supremum of the modulus $|\sum_{i,j} M_{ij} \overline{a_i} b_j|$ equals the supremum of its real part $\operatorname{Re}\sum_{i,j} M_{ij} \overline{a_i} b_j$. Once aligned to the real part, the objective is separately real-linear in each variable $a_i$ and $b_j$, so any maximizer on the closed unit ball can be pushed coordinate by coordinate to the unit sphere $S^3$ using its real support functional (picking an arbitrary unit quaternion whenever the support functional vanishes). A finite family of vectors spans a finite-dimensional right $\mathbb{H}$-space, and for real matrices $M$ the scalar optimum $q(M)$ coincides with $Q_4(M)$ while real vectors embed isometrically into $\mathbb{H}^N$, yielding the exact bridge $K_G(\infty \to 4) \le K_G^{\mathbb{H}}$ (`Grothendieck.quaternion_bridge`).

### 1.3 Prior Art, Baselines, and Scope

- **Methodological credit:** Our negative cubic harmonic kernels $T = P_1 - c P_3$ and $T = P_1 - \lambda I - c P_3$, the radial-weight dualization (Theorems 4 and 5), and the Wiener-chaos moment-bound framework (keeping the cubic component as a chaos variable, majorizing the pointwise potential by an even-type sextic, and controlling moments via a sixth-cumulant inequality in Theorem A) are directly ported from the September 2026 complex Grothendieck constant breakthroughs of **Heilman, Jones, and Malavolta** (`arXiv:2609.25462`, proving $1.4 < K_G^{\mathbb{C}} < 1.404899$) and **Shengtao Guo, Ethan X. Fang, and Junwei Lu** (`arXiv:2609.07000`, proving $K_G^{\mathbb{C}} > 1.355846$). In the quaternionic and all-$m$ vector-valued setting, **Lluis Eriksson** (`lluiseriksson/grothendieck-quaternionic-all-m`, Dec 10, 2026) independently used the negative cubic kernel $P_1 - \lambda P_3$ (with Lean files), obtaining $K_G^{\mathbb{H}} \ge K_G(\infty \to 4) \ge 1.13420$, $K_G(\infty \to 3) \ge 1.18104$, and $1 + 1/m - O(m^{-7/6})$; credit for introducing the negative cubic kernel in this setting is shared. Our contributions are the quaternionic equivariant fibre algebra (40-dimensional spin-decomposed space), the quaternionic chaos moment transfer, the finite-dimensional spherical harmonic dualization with degree-4 Bernstein certificates, the substantially sharper numerical bounds, the Lean 4.36.0 formalization of $640/(171\pi)$ and the explicit-constant asymptotic $1 + 1/n - 4\sqrt{\log n}/(n\sqrt{n})$, and Lemma P5.
- **Quaternionic baseline ($K_G^{\mathbb{H}}$):** The classical published lower bound is due to **Briet, Buhrman, and Toner** (`arXiv:0901.2009`, *Commun. Math. Phys.* 305:827-843, 2011):
  $$K_G^{\mathbb{H}} \ge K_G(\infty \to 4) \ge \frac{32}{9\pi} \approx 1.13176848.$$
  The best known upper bound is due to **Friedland, Lai, and Lim** (`arXiv:2212.00208`):
  $$K_G^{\mathbb{H}} \le \frac{64}{9\pi(1 + x_*)} \approx 1.216786403,$$
  where $x_* \approx 0.86025827$ solves $2x\, {}_2F_1(\tfrac{1}{2}, \tfrac{1}{2}; 3; x^2) = 1 + x$.
  Relative to this classical gap of $0.08501792$:
  - Our Lean 4.36.0 bound $K_G^{\mathbb{H}} \ge \frac{640}{171\pi} > 1.191335$ closes **70.1%** of the gap.
  - Our `flint.arb` CAP bound $K_G^{\mathbb{H}} \ge 1.2106$ closes **92.7%** of the gap, leaving only $0.00619$ unknown.
  Measured from the strongest earlier bounds to Friedland-Lai-Lim ($1.216786403$), $K_G^{\mathbb{H}} \ge 1.2106$ closes **87.4%** of the gap from the $1.167514$ composition bound (listed in our companion repository) and **83.9%** of the gap from our earlier pure Davie-Reeds companion repository (`waydelyle/generalized-grothendieck-davie-reeds`, DOI `10.5281/zenodo.25768065`, $K_G^{\mathbb{H}} \ge 1.17839$). Both $640/(171\pi)$ and $1.2106$ also substantially supersede Eriksson's $1.13420$.
- **Finite-dimensional comparisons:**
  - For $K_G(3 \to 2)$, Theorem B ($K_G(3 \to 2) \ge 1.1142$) beats both **Tyler B. Hughes** (Dec 2026, `mathdiscoveries/icosahedral-bloch-planar-grothendieck-bound`, Lean-verified $109336/100000 = 1.09336$) and the Lasserre-SDP confirmed icosidodecahedron bound $1.1028$ of **Designolle, Vertesi, and Pokutta** (`arXiv:2409.03739` / *Phys. Rev. A* 113, 022401, Feb 2026, Table IV), improving on Designolle-Vertesi-Pokutta by $+0.0114$.
  - For $K_G(4 \to 2)$, **Erika Bene and Tamas Vertesi** (`hexagon:2612.04502v1`, Dec 19, 2026, Eq. (2.3)) proved $1.152594031 < K_G(4 \to 2) < 1.18655924$. Our Lean 4 theorem `KG42` ($12125289/10520000 \approx 1.152594011$) is therefore a new unconditional formalization of an essentially known value slightly below Bene & Vertesi's Eq. (2.3) bound (by the same shifted-projection method). Theorem C ($K_G(4 \to 2) \ge 1.164$) cleanly improves on Bene & Vertesi's $1.152594031$ by $+0.0114$ and beats the best Lasserre-SDP entry for $4 \to 2$ in **Designolle, Vertesi, and Pokutta** (*Phys. Rev. A* 113, 022401, Feb 2026, Table IV: $1.1182$, 24-cell). It trails only Designolle-Vertesi-Pokutta's **heuristic-only** 120-cell value $1.1741$ (which has no Lasserre confirmation in Table IV) and lies below Bene & Vertesi's upper ceiling $1.18655924$. Theorem C is presented as the strongest **certified** (interval-arithmetic, zero floating-point SDP) lower bound for $K_G(4 \to 2)$, paired with **Lemma P5** showing why pointwise degree-5 multipliers cannot close the remaining gap on $S^3$.
  - For $K_G(5 \to 2) \ge 1.19418171$ and $K_G(6 \to 2) \ge 1.21922752$ (Theorem 5), we frame both as interval-arithmetic-certified improvements over Briet-Buhrman-Toner; $K_G(6 \to 2) \ge 1.21922752$ also improves on Bene & Vertesi's Eq. (2.4) lower bound ($1.210773642 < K_G(6 \to 2)$).
  - For $K_G(\infty \to 2) = K_G^{\mathbb{C}}$, Theorem 5 gives $1.35473514$, which is weaker than both `arXiv:2609.07000` ($1.355846$) and `arXiv:2609.25462` ($1.4$).
- **Contemporary Lean 4 Grothendieck formalizations:** Recent 2026 Lean 4 efforts include repositories targeting other constants (`agalatan/grothendieck-lean`, `lluiseriksson/grothendieck-kg3-record`, `joe-butler-23/grothendieck-constant-certificates` for $K_G^{\mathbb{R}}$ and $K_G(3) = K_G(3 \to 1)$) as well as repositories overlapping directly with constants bounded here: `lluiseriksson/grothendieck-quaternionic-all-m` (Dec 10, 2026, bounding $K_G^{\mathbb{H}} \ge K_G(\infty \to 4) \ge 1.13420$, $K_G(\infty \to 3) \ge 1.18104$, and $K_G(\infty \to m)$) and Tyler B. Hughes (Dec 2026, `mathdiscoveries/icosahedral-bloch-planar-grothendieck-bound`, formalizing $K_G(3 \to 2) \ge 109336/100000 = 1.09336$).

---

## 2. Summary of Certified Results and Verification Scope

| Result | Constant | Lower Bound | Kernel | Verification Layer | Comparison / Scope |
|---|---|---|---|---|---|
| **Theorem A** | $K_G^{\mathbb{H}}$ | $\ge 1.2106$ | $P_1 - \frac{4}{5} P_3$ | `flint.arb` CAP (outside Lean) | Closes **92.7%** of BBT-FLL gap (**87.4%** from $1.167514$, **83.9%** from $1.17839$; $0.00619$ remaining) |
| **Theorem 6 (80-cell)** | $K_G^{\mathbb{H}}$ | $\ge \frac{128}{3\pi(12 - 69/100)} > 1.20081536$ | $P_1 - \frac{69}{100} P_3$ | `flint.arb` CAP (moment-free) | Moment-free equivariant matrix-multiplier bound |
| **Theorem 6 (1-cell)** | $K_G^{\mathbb{H}}$ | $\ge \frac{64}{17\pi} > 1.19834310$ | $P_1 - \frac{2}{3} P_3$ | `flint.arb` CAP (1 cell) | Short 1-cell + endgame proof |
| **Theorem 4 / Track A** | $K_G^{\mathbb{H}} \ge K_G(\infty \to 4)$ | $\ge \frac{640}{171\pi} > 1.191335$ | $P_1 - \frac{3}{5} P_3$ | **Lean 4.36.0** (`KG_H_ge_cubic`, `KG_H_ge_119133`) & exact rationals | Unconditional in Lean 4; closes **70.1%** of BBT-FLL gap |
| **Track A (FS8)** | $K_G^{\mathbb{H}} \ge K_G(\infty \to 4)$ | $\ge 1.17839$ | Davie-Reeds | **Lean 4.36.0** (`KG_H_ge_fs8`) | Reproves companion DOI `10.5281/zenodo.25768065` |
| **Theorem B** | $K_G(3 \to 2)$ | $\ge 1.1142$ | $P_1 - \frac{59}{100} P_3$ | `flint.arb` CAP (91 cells) | Beats DVP Lasserre ($1.1028$) by $+0.0114$ and Hughes Lean ($1.09336$) |
| **Theorem C** | $K_G(4 \to 2)$ | $\ge 1.164$ | $P_1 - \frac{23}{50} P_3$ | `flint.arb` CAP (91 cells) | Strongest certified bound (beats Bene-Vertesi $1.152594031$ & DVP Lasserre $1.1182$; trails heuristic $1.1741$) |
| **Track A (`KG42`)** | $K_G(4 \to 2)$ | $\ge \frac{12125289}{10520000} \approx 1.152594011$ | Davie-Reeds | **Lean 4.36.0** (`KG42`) | Unconditional Lean 4 formalization of an essentially known value (Bene-Vertesi Eq. (2.3): $1.152594031$) |
| **Theorem 5** | $K_G(5 \to 2)$ | $\ge 1.19418171$ | $P_1 - \lambda I - c P_3$ | `flint.arb` CAP | Interval-certified improvement over BBT |
| **Theorem 5** | $K_G(6 \to 2)$ | $\ge 1.21922752$ | $P_1 - \lambda I - c P_3$ | `flint.arb` CAP | Interval-certified improvement over BBT & Bene-Vertesi Eq. (2.4) ($1.210773642$) |
| **Theorem 5** | $K_G(4 \to 3)$ | $\ge 1.05752393$ | $P_1 - \lambda I - c P_3$ | `flint.arb` CAP | Interval-certified radial bound |
| **Theorem 5** | $K_G(\infty \to 3)$ | $\ge 1.25086816$ | $P_1 - \lambda I - c P_3$ | `flint.arb` CAP | Interval-certified radial bound (beats Eriksson $1.18104$) |
| **Theorem 5** | $K_G(\infty \to 4)$ | $\ge 1.19594143$ | $P_1 - \lambda I - c P_3$ | `flint.arb` CAP | Strongest bound here for real $K_G(\infty \to 4)$ |
| **Theorem 5** | $K_G(\infty \to 8)$ | $\ge 1.10681164$ | $P_1 - \lambda I - c P_3$ | `flint.arb` CAP | Interval-certified radial bound |
| **Track A (Asymptotic)** | $K_G(\infty \to n)$ | $\ge 1 + \frac{1}{n} - \frac{4\sqrt{\log n}}{n\sqrt{n}}$ | Davie-Reeds | **Lean 4.36.0** (`KG_inf_asymptotic`) | Unconditional for all $n \ge 2$ (explicit constant; sharpens Eriksson's $O(m^{-7/6})$) |
| **Theorem 7** | Cubic Wiener chaos | $0 \le \kappa_4 \le 90,\; |\kappa_6| \le \frac{337}{5}\kappa_4^{3/2}$ | Exact multigraphs + Bernstein | Exact `Fraction` arithmetic | Sharpens $K=68$ (`arXiv:2609.25462`) to $67.4$ |
| **Lemma P5** | $S^3$ degree-5 barrier | $\mathbb{E}[\xi^T N_a \xi] \ge c_5/2$ vs $\frac{24}{1225} c_5$ | Exact spectral trace | Analytical + exact rationals | Explains pointwise multiplier ceiling on $S^3$ |

### 2.1 Transparency of Lean 4 vs. Track B Claims

In the Lean 4.36.0 library (`lean/`), **all 228 theorems** pass `lake --wfail build`, `lake env lean Audit.lean`, `python3 audit.py`, and `lake env leanchecker --fresh Grothendieck` strictly on `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `native_decide`). Specifically:
- `KG_H_ge_cubic`, `KG_inf_4_cubic`, `KG_H_ge_119133`, `cubic_gt_119133`, `KG42`, `KG_inf_asymptotic`, `KG_H_ge_fs8`, and `quaternion_bridge` are **closed and unconditional** theorems in Lean 4.
- The generic parameterized theorems `KG_finite` and `davie_reeds_inf` carry explicit scalar stationarity hypotheses ($\mathbb{E}[r^2/\max(2\ell, t r)] \le n/d$ and $\le n$, respectively), which are discharged analytically inside the concrete corollaries (`KG42`, `KG_inf_asymptotic`, `KG_H_ge_fs8`).
- The extended constants `KG_inf` and `KG_H` are formulated in `ENNReal` without formalizing an upper bound (finiteness is classical, e.g., Friedland-Lai-Lim); every lower bound holds unconditionally for every admissible constant (`hadmissible_ge_cubic`, `hadmissible_ge_119133`) as well as for the extended infimum.
- All Track B results (`1.2106`, `1.1142`, `1.164`, Theorems 5, 6, 7, and Lemma P5) are certified **outside Lean** by the standalone `python-flint` Arb + exact rational verifier in `track_b/`.

---

## 3. Analytic Exposition Remarks and Proof Architecture

Complete self-contained proofs of all Track B theorems are provided in [`track_b/TRACK_B_THEOREMS.md`](../track_b/TRACK_B_THEOREMS.md) and [`track_b/cumulant_proof_complete.md`](../track_b/cumulant_proof_complete.md), and the formal Lean 4 proof architecture is documented in [`lean/README.md`](../lean/README.md). Below we highlight the core mechanisms and record five precision remarks essential for airtight rigor:

1. **Positive denominator in the transfer lemma (Lemma 2.1):** For $T = \sum_k t_k P_k - \lambda I$, the implication $\mathbb{E}\langle f, T g \rangle \le C \implies K_G(d \to n) \ge t_1 / C$ requires $C > 0$, which holds in every concrete application (since $C \ge t_1 / K_G > 0$ and all certified bounds satisfy $C > 0$).
2. **Almost-everywhere equivariance and unit normalization at the origin (Lemma 3.1):** A strictly equivariant map $f(cx) = c f(x)$ for all $c \in S^3$ satisfies $f(0) = 0$ at $x = 0$, so it cannot simultaneously have $|f(0)| = 1$. Throughout the quaternionic reduction (Lemma 3.1), equivariance and unit-norm conditions are understood **almost everywhere** with respect to the standard Gaussian measure on $\mathbb{H}^N$ (for which $\{0\}$ has measure zero). When maximizing against $T g'$ on $\{x : T g'(x) = 0\}$, the fallback phase is chosen from the first nonzero coordinate $x_k / |x_k|$ off the origin, which is measurable, unit-valued, and equivariant almost everywhere.
3. **Order of quaternionic multiplication (Lemma 3.1(ii)):** The Haar-averaged kernel $B(x,y) = \int_{S^3} \overline{c} K(cx, y)\, dc$ appears in the middle of $\operatorname{Re}(\overline{f(x)} B(x,y) g(y))$, whereas $q(M)$ places $M_{ij}$ on the left. Moving $B$ directly fails due to noncommutativity; instead, conjugation and cyclic invariance of $\operatorname{Re}$ give the exact identity
   $$\operatorname{Re}(\overline{f} B g) = \operatorname{Re}(\overline{g}\, \overline{B} f) = \operatorname{Re}(\overline{B} f \overline{g}),$$
   so setting $M_{ij} = \overline{\int_{\text{cell}_i \times \text{cell}_j} B}$, $a_i = \overline{f_i}$, and $b_j = \overline{g_j}$ matches the left-coefficient definition of $q(M)$ and $Q(M)$ exactly (verified both analytically and in `Grothendieck.re_left_eq_middle`).
4. **The $\sigma = 0$ convention in Theorem A (Section 4.4):** For the equivariant cubic chaos $q(w) = \delta P_3^w c_0$ with $\sigma = \|q\|_2$, standardized fourth and sixth moments $m = \mathbb{E}|q|^4/\sigma^4$ and $x = \sqrt{2m-3}$ are defined for $\sigma > 0$. At $\sigma = 0$, we have $q = 0$ almost surely; we adopt the convention $x = 0$, under which $\mathbb{E}\Psi(|q|) - \sigma^2/\delta = \Psi(0) \le a_0 = J(0, 0)$, so the polynomial majorant $J(\sigma, x)$ holds uniformly for all $\sigma \ge 0$ without division by zero.
5. **Dummy Gaussian coordinates when $N < n$ (Theorems 4 and 5):** In the Gaussian case ($d = \infty$), when choosing an $n$-dimensional subspace $V \subset \mathbb{R}^N$ containing the row space of the $n \times N$ matrix $M$ representing $P_1 a = Mx$, if $N < n$ we append $n - N$ independent standard Gaussian dummy coordinates to embed $\mathbb{R}^N \hookrightarrow \mathbb{R}^n$ without altering the distribution of the original coordinates or the score $\mathbb{E}\langle f, T g \rangle$.

### 3.1 Why Theorem A Does Not Transfer to Real $K_G(\infty \to 4)$

Theorem A relies on quaternionic equivariance at three distinct steps: (i) reducing $P_1 h$ to a single scalar parameter $t z/2$ via $\operatorname{Sp}(N)$ Gram-Schmidt (whereas a general real $4 \times N$ matrix $P_1 h$ has up to four distinct singular values), (ii) restricting the fibre projections to the 40-dimensional equivariant space $W$, and (iii) rotating the cubic chaos $q(w)$ into the real axis via $f(z) \mapsto f(z \overline{c}) c$ while preserving the quadratic form $QF$ and transferring scalar sixth-cumulant bounds via transitive $S^3$ averaging. Consequently, $K_G^{\mathbb{H}} \ge 1.2106$ cannot be transferred backward across $K_G(\infty \to 4) \le K_G^{\mathbb{H}}$. The strongest lower bound established here for the real constant $K_G(\infty \to 4)$ is $1.19594143$ (Theorem 5, `flint.arb`), alongside the exact Lean 4 bound $640/(171\pi) > 1.191335$.

### 3.2 Overview of the Lean 4 Formalization of $640/(171\pi)$

The formal proof of `KG_H_ge_cubic` ($K_G^{\mathbb{H}} \ge 640/(171\pi)$) in `lean/Grothendieck/` eliminates all numerical quadrature by combining:
1. A closed-form reciprocal majorant $W(r) \ge \varepsilon / G(r)$ centered at squared radius $r^2 = 5$ for $\varepsilon = 3/5$, $\alpha = \frac{3\sqrt{\pi/2}}{8}$, and $G(r) = \alpha r (\tfrac{7}{10} + \tfrac{r^2}{20})$, giving $\mathbb{E}[G] = \frac{171\pi}{640}$ (`CubicWeight.lean`);
2. Four scaled integer positive-definite matrices of orders $1, 4, 10, 20$ (scale $5054$, certified row surpluses $\ge 190, 1742, 1788, 2919$) proving the six radial profile inequalities via an exact sum-of-squares identity (`CubicMatrices.lean`, `CubicSlice.lean`);
3. Orthogonal decomposition of the ridge Wick polynomial span $\operatorname{span}\{\langle v, x \rangle^3 - 3\|v\|^2 \langle v, x \rangle\}$ in Gaussian $L^2$ (`Wick.lean`, `Split.lean`, `Projection.lean`, `Weighted.lean`);
4. Discretization into finite cones via Bessel's inequality to establish $K_G(d \to 4) \ge \frac{1 - 2(1+\varepsilon)/d}{171\pi/640}$ for all $d \ge 4$, taking the supremum over $d$, and transferring across `quaternion_bridge` (`CubicBell.lean`, `CubicLimit.lean`, `Quaternionic.lean`).

---

## 4. References

1. J. Briet, H. Buhrman, and B. Toner, *A generalized Grothendieck inequality and nonlocal correlations that require high entanglement*, Commun. Math. Phys. 305 (2011), 827-843 (`arXiv:0901.2009`).
2. S. Friedland, Z. Lai, and L.-H. Lim, *Haagerup bound for quaternionic Grothendieck inequality* (`arXiv:2212.00208`).
3. S. Designolle, T. Vertesi, and S. Pokutta, *Better bounds on finite-order Grothendieck constants with applications to Bell nonlocality*, Phys. Rev. A 113, 022401 (Feb 2026) (`arXiv:2409.03739`, `doi:10.1103/m5mn-c5dx`).
4. S. Heilman, C. Jones, and G. Malavolta, *Sharper Bounds for the Complex Grothendieck Constant*, Sep 2026 (`arXiv:2609.25462`).
5. Shengtao Guo, Ethan X. Fang, and Junwei Lu, *An Improved Lower Bound for the Complex Grothendieck Constant*, Sep 2026 (`arXiv:2609.07000`).
6. T. B. Hughes, *Certified Six-Setting Bounds on $K_G(3 \to 2)$*, Dec 2026 (GitHub `mathdiscoveries/icosahedral-bloch-planar-grothendieck-bound`, `mathdiscoveries.org`).
7. Erika Bene and Tamas Vertesi, *The exact value of the complex Grothendieck constant of order two*, Dec 19, 2026 (`hexagon:2612.04502v1`, `hexagonmath.org`).
8. W. Lyle, *Generalized Grothendieck Constants via Davie-Reeds*, 2026, GitHub `waydelyle/generalized-grothendieck-davie-reeds`, DOI `10.5281/zenodo.25768065`.
9. L. Eriksson, *grothendieck-quaternionic-all-m*, Dec 10, 2026, GitHub `lluiseriksson/grothendieck-quaternionic-all-m`.
