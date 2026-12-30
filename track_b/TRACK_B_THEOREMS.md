# Lower bounds for vector-valued and quaternionic Grothendieck constants from negative cubic harmonics

Self-contained statement and proof of every Track B interval-arithmetic-certified bound.
Companion files: `cumulant_proof_complete.md` (proof of Theorem 7), `verify_all_track_b.py` (certificates), `verify_cumulant_exact.py` (audit of Theorem 7), `data/*.json` (untrusted certificate data).

**Notation guard:** Throughout this document, `K_G(inf -> n)` denotes the real Grothendieck constant from arbitrary Hilbert dimension to `R^n` (with `K_G(d -> n)` for finite `d >= n`). This is distinct from the classical `n`-dimensional Grothendieck constant `K_G(n) = K_G(n -> 1)` (the scalar target `R^1`).

## 1. Definitions and results

For a real matrix M and n <= d put

    Q_n(M) = max { sum_ij M_ij <u_i, v_j> : u_i, v_j unit vectors in R^n }.

K_G(d -> n) is the smallest K with Q_d(M) <= K Q_n(M) for all finite real M. K_G(inf -> n) is the same with d arbitrary. For a quaternionic matrix M let

    q(M) = max |sum M_ij bar(a_i) b_j| over unit quaternions,     Q(M) = max |sum_ij M_ij sum_k bar(u_ik) v_jk| over unit vectors u_i, v_j in H^N, all N.

K_G^H is the smallest K with Q(M) <= K q(M) for all finite quaternionic M (Friedland, Lai and Lim, arXiv:2212.00208). Maxima over unit balls and over unit spheres agree: multiplying all second vectors on the right by a single unit quaternion aligns the total sum with the nonnegative real axis, after which the real part of the sum is separately real-linear in each variable, allowing every coordinate to be pushed to the unit sphere via its support functional (choosing any unit quaternion if the functional vanishes).

| | bound | kernel T | proof | certificate |
|---|---|---|---|---|
| **Theorem A** | **K_G^H >= 1.2106** | P1 - (4/5) P3 | Sections 4, 5 | `data/KGH.json` |
| **Theorem B** | **K_G(3 -> 2) >= 1.1142** | P1 - (59/100) P3 | Section 6 | `data/K32.json` |
| **Theorem C** | **K_G(4 -> 2) >= 1.164** | P1 - (23/50) P3 | Section 6 | `data/K42.json` |
| **Theorem 4** | K_G^H >= K_G(inf -> 4) >= 640/(171 pi) > 1.191335 | P1 - (3/5) P3 | Section 7 | exact rationals |
| **Theorem 5** | K_G(3->2) >= 1.10664751, K_G(4->2) >= 1.15796316, K_G(5->2) >= 1.19418171, K_G(6->2) >= 1.21922752, K_G(4->3) >= 1.05752393, K_G(inf->2) >= 1.35473514, K_G(inf->3) >= 1.25086816, K_G(inf->4) >= 1.19594143, K_G(inf->8) >= 1.10681164 | P1 - lam I - c P3 | Section 8 | `data/theorem5.json` |
| **Theorem 6** | K_G^H >= 128/(3 pi (12 - 69/100)) > 1.20081536; with a single cell K_G^H >= 64/(17 pi) > 1.19834310 | P1 - eps P3 | Section 9 | `data/theorem6.json` |
| **Theorem 7** | kappa_6 <= (337/5) kappa_4^(3/2), 0 <= kappa_4 <= 90 for normalised real cubic chaos | | separate file | exact |
| **Lemma P5** | a pointwise multiplier for +c5 P5 on S^3 costs at least c5/2 | | Section 10 | exact |

Theorems B and C supersede the first two entries of Theorem 5, and Theorem A supersedes Theorems 4 and 6 for K_G^H. The older results are kept because their proofs are much shorter.

### Prior art and scope of comparisons
* **arXiv:2609.25462** (Heilman, Jones, Malavolta, Sep 2026, *Sharper Bounds for the Complex Grothendieck Constant*): `1.4 < K_G^C < 1.404899`, with a kernel `P_{1,0} - (37/50) P_{2,1}`. The cubic-harmonic / radial-weight / moment-bound paradigm of Section 5 (keeping the cubic part as a chaos variable, bounding a pointwise potential by an even-type sextic, and controlling moments via a cumulant inequality) is ported here from their complex-setting framework to the quaternionic and vector-valued settings. New here: the quaternionic fibre algebra, the quaternionic moment transfer, and the rigorous certificates.
* **arXiv:2609.07000** (Shengtao Guo, Ethan X. Fang, Junwei Lu, Sep 2026, *An Improved Lower Bound for the Complex Grothendieck Constant*): `K_G^C > 1.355846` with `P1 - lam I - sum c_k P_k` and a radial weight. Theorem 5 adapts this radial-weight mechanism to general `(d, n)`. Its value `1.35473514` for `K_G(inf -> 2) = K_G^C` is weaker than both Sep 2026 papers.
* **arXiv:2603.22616, 2603.30039, 2609.35399**: negative cubic harmonic kernels for the real constant `K_G^R`.
* **Eriksson (`lluiseriksson/grothendieck-quaternionic-all-m`, Dec 10, 2026)**: independently applied the negative cubic kernel `P1 - lam P3` in the quaternionic and all-`m` vector-valued setting (with Lean files), claiming `K_G^H >= K_G(inf -> 4) >= 1.13420`, `K_G(inf -> 3) >= 1.18104`, and `1 + 1/m - O(m^(-7/6))`. Credit for introducing the negative cubic kernel in this setting is shared; the numerical bounds here (`1.2106`, `640/(171 pi) > 1.191335`, `K_G(inf -> 3) >= 1.25086816`) are substantially stronger.
* **Quaternionic baseline (`K_G^H`)**: The classical published baseline is Briet-Buhrman-Toner (`arXiv:0901.2009`, *Commun. Math. Phys.* 305:827-843, 2011), `K_G^H >= K_G(inf -> 4) >= 32/(9 pi) ~= 1.13176848`, against the Friedland-Lai-Lim (`arXiv:2212.00208`, *Haagerup bound for quaternionic Grothendieck inequality*) upper bound `1.216786403`. Against this classical gap, `K_G^H >= 1.2106` (Theorem A) closes 92.7% of the gap (leaving `0.00619` unknown) and `K_G^H >= 640/(171 pi) > 1.191335` (Theorem 4, also formalized in Lean 4) closes 70.1%. Measured from the strongest earlier bounds to Friedland-Lai-Lim, `1.2106` closes 87.4% of the gap from the `1.167514` composition bound and 83.9% of the gap from our earlier pure Davie-Reeds companion bound `K_G^H >= 1.17839` (`waydelyle/generalized-grothendieck-davie-reeds`, DOI `10.5281/zenodo.25768065`).
* **Finite-dimensional comparisons (`K_G(3 -> 2)`, `K_G(4 -> 2)`, `K_G(5 -> 2)`, `K_G(6 -> 2)`)**:
  * For `K_G(3 -> 2)`, Theorem B (`>= 1.1142`) improves on both Tyler B. Hughes (Dec 2026, `mathdiscoveries/icosahedral-bloch-planar-grothendieck-bound`, Lean-verified `109336/100000 = 1.09336`) and the Lasserre-SDP confirmed icosidodecahedron bound `1.1028` of Designolle-Vertesi-Pokutta (`arXiv:2409.03739` / *Phys. Rev. A* 113, 022401, Feb 2026, Table IV), by `+0.0114`.
  * For `K_G(4 -> 2)`, Erika Bene and Tamas Vertesi (`hexagon:2612.04502v1`, Dec 19, 2026, Eq. (2.3)) proved `1.152594031 < K_G(4 -> 2) < 1.18655924`. Theorem C (`>= 1.164`) cleanly beats Bene-Vertesi Eq. (2.3) (`1.152594031`) and the best Lasserre-SDP entry for `4 -> 2` in Designolle-Vertesi-Pokutta (*Phys. Rev. A* 113, 022401, Feb 2026, Table IV: `1.1182`, 24-cell). It trails only Designolle-Vertesi-Pokutta's **heuristic-only** 120-cell value `1.1741` (no Lasserre confirmation in Table IV) and lies below Bene & Vertesi's Eq. (2.3) upper ceiling `1.18655924`. Theorem C is presented as the strongest certified (interval-arithmetic, zero floating-point SDP) lower bound, alongside Lemma P5 explaining the pointwise degree-5 obstruction on `S^3`.
  * `K_G(5 -> 2) >= 1.19418171` and `K_G(6 -> 2) >= 1.21922752` (Theorem 5) are framed as interval-arithmetic-certified improvements over Briet-Buhrman-Toner; `K_G(6 -> 2) >= 1.21922752` also improves on Bene & Vertesi's Eq. (2.4) bound (`1.210773642 < K_G(6 -> 2)`).
* **Lean 4 peers**: Contemporary 2026 Lean 4 Grothendieck formalizations include repositories targeting other constants (`agalatan/grothendieck-lean`, `lluiseriksson/grothendieck-kg3-record`, `joe-butler-23/grothendieck-constant-certificates` for `K_G^R` and `K_G(3)`) as well as repositories overlapping with constants bounded here (`lluiseriksson/grothendieck-quaternionic-all-m` for `K_G^H` and `K_G(inf -> m)`; Hughes Dec 2026 for `K_G(3 -> 2)`).

### What is trusted
The proofs below; python-flint ball arithmetic; exact `Fraction` arithmetic; the two verifier scripts. The JSON data were proposed by floating point optimisation (`generator/`) and are not trusted. No step rests on a hand-estimated error constant: Theorems A, B, C have no truncation at all, and the Gaussian tails of Theorems 5 and 6 are computed from an exact recursion (Section 8.3).

## 2. From kernels to matrices

**Notation.** x is uniform on S^(d-1), or standard Gaussian in R^N (written d = inf). E is expectation, |f|_2 the L^2 norm. P_k is the orthogonal projection onto spherical harmonics H_k (Hermite degree k in the Gaussian case), applied coordinatewise to vector-valued functions. D = d for the sphere and D = 1 for the Gaussian, so that P1 f = D E[f x^T] x.

**Lemma 2.1 (transfer).** Let T = sum_k t_k P_k be a finite sum, plus possibly a multiple -lam I of the identity. If E<f, T g> <= C with C > 0 for all measurable f, g with |f| = |g| = 1 almost everywhere in R^n, then K_G(d -> n) >= t_1/C on the sphere, where t_1 includes the term -lam. The same holds for d = inf if the hypothesis holds for every N. (Positivity C > 0 holds in every concrete application below.)

*Proof.* First let lam = 0. T has a continuous kernel K(x,y) (polynomial of finite degree). Partition the space into finitely many measurable cells, and put M_ij = integral over cell_i x cell_j of K dmu dmu.
For unit vectors a_i, b_j in R^n the functions f = sum a_i 1_(cell i), g = sum b_j 1_(cell j) are unit, so Q_n(M) <= C. For unit u_i, v_j in R^d the score is E<u, T v> for step functions u, v.
On the sphere take u, v -> the identity map x uniformly (refine the partition). E<x, Tx> = t_1, and T is bounded on L^2. So Q_d(M) >= t_1 - o(1).
In the Gaussian case take u(x) = x/|x| in R^N. The vector x/sqrt N is a unit eigenvector for t_1 and |u - x/sqrt N|_2^2 = 2 - 2E|x|/sqrt N <= 2/N (from E|x| >= sqrt N (1 - 1/N)). So E<u, Tu> -> t_1. Approximate u by unit step functions (finite nets), first for fixed N, then let N -> inf.
If lam > 0, the matrix M_ij - lam mu(cell_i) delta_ij replaces M. Its R^n score is E<f,Tg> for the step functions, and its R^d score converges to t_1 = 1 - lam as before. QED

**Lemma 2.2 (a, b).** For unit f, g put a = (f+g)/2, b = (f-g)/2. Then <a,b> = 0 and |a|^2 + |b|^2 = 1 pointwise, and E<f,Tg> = E<a,Ta> - E<b,Tb> because T is self-adjoint.

**Lemma 2.3 (pointwise dual).** Let <a,b> = 0, |a|^2 + |b|^2 = 1, lam >= 0, nu + lam > 0, p in R^n. Then

    2<p,a> - lam |a|^2 + nu |b|^2 + <p,b>^2/(nu+lam) <= nu + |p|^2/(nu+lam).

*Proof.* Put s = nu + lam. As nu|b|^2 = nu - nu|a|^2, s times the difference of the two sides is |p|^2 - 2s<p,a> + s^2|a|^2 - <p,b>^2 = |p - s a|^2 - <p - s a, b>^2 >= 0, since |b| <= 1 and <a,b> = 0. QED

**Moments.** With u = r^2 the squared norm of the projection of x to n fixed coordinates: E u^k = prod_{i<k}(n+2i) in the Gaussian case and prod_{i<k}(n+2i)/(d+2i) on the sphere.

## 3. The quaternionic reduction

Let x = (x_1, ..., x_N) in H^N be a row with standard Gaussian law on R^(4N), T = P1 - eps P3 with real kernel K(x,y). For H-valued functions <f,g> = Re(bar(f) g). Call f **equivariant** if f(cx) = c f(x) for all unit quaternions c.

**Lemma 3.1.** Suppose E<f,Tg> <= C (with C > 0) for every N and all measurable f, g that are unit-valued and equivariant almost everywhere (note that strict equivariance at x = 0 forces f(0) = 0, so unit norm and equivariance are understood almost everywhere off the origin, which has Gaussian measure zero). Then K_G^H >= 1/C.

*Proof.* (i) *Projection.* (Pi g)(x) = integral over unit quaternions c of bar(c) g(cx) dc is a self-adjoint idempotent on L^2, does not increase the sup of |g|, and its range consists of the equivariant functions. It commutes with P_k, because P_k is rotation invariant and real-linear in the values. So T' = Pi T Pi = Pi T has the quaternionic polynomial kernel B(x,y) = integral bar(c) K(cx,y) dc, with B(y,x) = bar(B(x,y)).

(ii) *Order of multiplication.* The real score is E Re(bar(f(x)) B(x,y) g(y)), with B in the middle. The definition of q(M) has the coefficient on the left. In general Re(bar(f) B g) differs from Re(B bar(f) g), so B cannot simply be moved. Conjugation and the cyclic invariance of Re give the exact identity

    Re(bar(f) B g) = Re(bar(g) bar(B) f) = Re(bar(B) f bar(g)).

So for a finite partition put **M_ij = bar(integral over cell_i x cell_j of B)** and **a_i = bar(f_i), b_j = bar(g_j)**. Then Re sum M_ij bar(a_i) b_j is the middle score of the step functions f, g. The map (f,g) -> (a,b) is a bijection of unit quaternions. The same identity holds coordinatewise for vectors in H^N. Multiplying all b_j on the right by one unit quaternion makes the sum real and nonnegative, so the modulus and the real part have the same maximum.

(iii) *Scalar side.* The real score of T' at (f,g) is E<Pi f, T Pi g>, where Pi f, Pi g are equivariant with values in the unit ball. For equivariant g' in the ball, Tg' is equivariant, and replacing Pi f by the phase Tg'/|Tg'| does not decrease the score. Where Tg' = 0 use x_1/|x_1| (defined off a null set), which is equivariant and unit. Do the same for the other factor by self-adjointness. So the scalar maximum is at most C.

(iv) *Vector side.* u(x) = x/|x| in H^N is unit and coordinatewise equivariant, and E<u,T'u> = E<u,Tu> -> 1 as in Lemma 2.1. The discretisation is that of Lemma 2.1. QED

**Lemma 3.2 (degree 1 part).** Let h be equivariant. After a measure preserving change of variables x -> xU with U in Sp(N), which preserves equivariance and commutes with P_k, P1 h = t x_1/2 with t >= 0.
*Proof.* P1 h is real-linear and equivariant. An equivariant real-linear map L on H satisfies L(c) = c L(1), so P1 h = sum x_i c_i, c_i in H. For the column c = (c_i), |c| > 0, complete c/|c| to a unitary matrix U (Gram-Schmidt in a right H-space). Then sum x_i c_i = |c| (xU)_1. QED
|x_1/2|_2 = 1, so t = |P1 h|_2 = E<x_1/2, h>.

## 4. Theorem A: reduction to one pointwise problem

### 4.1 Setup
Fix eps = 4/5, f, g equivariant and unit, h = (f+g)/2, k = (f-g)/2. Write x = (z,w), z = x_1 in H, w in H^(N-1), P1 h = t z/2. If |h| <= 1 then

    0 <= t = E<z/2,h> <= E|z|/2 = 3 sqrt(2 pi)/8 = 0.93998...

By Lemma 2.2, E<f,Tg> = t^2 - eps |P3 h|_2^2 - |P1 k|_2^2 + eps |P3 k|_2^2.

### 4.2 The part h
For real l, be let L(z) = (z/2)(l + be(|z|^2 - 6)). The function G = be (z/2)(|z|^2-6) is in H_3, with |G|_2^2 = (be^2/4) E|z|^2(|z|^2-6)^2 = 12 be^2.
From -eps|P3 h|_2^2 <= 2E<G,h> + |G|_2^2/eps and t^2 = t^2 - 2lt + 2E<l z/2, h>:

    E<f,Tg> <= t^2 - 2lt + 12 be^2/eps + 2E<L,h> + eps|P3 k|_2^2 - |P1 k|_2^2.                    (4.1)

### 4.3 The part k: fibre domination
For fixed w regard k(.,w) as a function of z. Let P^z_i, P^w_j be the Hermite projections in z and w. Then P_m = sum_{i+j=m} P^z_i P^w_j.

**Lemma 4.1.** Let F(z,w) = P^z_i P^w_j k with i + j = 3 or i + j = 1. For every fixed w the function F(.,w) lies in the 40-dimensional real space

    W = {v} + {(|z|^2-4) v} + {z e bar(z) v : e imaginary} + {all real-linear maps H -> H} + {(|z|^2-6) z v},    v in H,

with dimensions 4, 4, 12, 16, 4.
*Proof.* The projections commute with joint rotations, so F is equivariant. i = 0: constants. i = 1: linear maps.
i = 3 (j = 0): F depends on z only and is equivariant, so F(z) = (z/|z|) F(|z|). Its homogeneous part of degree 3 is |z|^2 z v, and the lower part is linear in z. Being orthogonal to linear functions, F = (|z|^2-6) z v.
i = 2 (j = 1): F(z,w) = sum_a F_a(z,w_a), with each F_a linear in w_a and equivariant (put the other w_b = 0). So let w be one quaternion, and Phi(z) = F(z,1). For unit c, F(z,c) = c Phi(bar(c) z), and this must be real-linear in c. Write Phi = (|z|^2-4) v + sum_{b=i,j,k} psi_b(z b bar(z)) with real-linear maps psi_b : Im H -> H. This is possible in a unique way: the components of the three imaginary quaternions z b bar(z) are 9 linearly independent traceless quadratic forms, hence a basis of these forms. The first term is allowed (c(|z|^2-4)v is linear in c). By uniqueness c psi_b(bar(c) a c) is linear in c for each b and each imaginary a.
Fix psi = psi_b. Let a, e be orthonormal imaginary units, c = cos s + e sin s. Then bar(c) a c = a cos 2s + (ae) sin 2s. The coefficient of cos 3s in c psi(bar(c) a c) is (psi(a) - e psi(ae))/2, and must vanish: psi(a) = e psi(ae). With (a,e) = (i,j) this gives psi(i) = j psi(k), i.e. psi(k) = -j psi(i). With (a,e) = (i,k) it gives psi(i) = -k psi(j), i.e. psi(j) = k psi(i). Put v = -i psi(i). Then psi(a) = a v for a = i, j, k. Let v_b denote this v for psi = psi_b. So the traceless part of Phi is sum_b z b bar(z) v_b, and that of F(z,w) = |w| c Phi(bar(c) z), c = w/|w|, is |w| sum_b z b bar(z) c v_b. The other part of F is of the form (|z|^2-4) v'. QED

**The form.** Orthonormal functions in W, for each v in {1,i,j,k}:

* the *vector block* v, (|z|^2-4)v/sqrt 8, (<z,v>z - |z|^2 v/4)/sqrt(9/2);
* the *radial block* z v/2, (|z|^2-6) z v/sqrt 48.

The orthogonal complement of these 20 functions in W has dimension 20 (12 linear and 8 quadratic functions). Let QF be the quadratic form on L^2 given on the coordinates of P_W k by the symmetric 3x3 matrix E_V on each of the four vector blocks, by the 2x2 matrix E_1 on the radial block v = 1 and E_2 on v = i, j, k, and by eps I on the remaining 20 dimensions. Require, for some 0 < dl < eps,

    E_V > diag(-1, eps, eps),   E_V > diag(eps-dl, 0, 0),   E_1, E_2 > diag(-1, eps),   E_1, E_2 > diag(eps, 0).          (4.2)

**Lemma 4.2.** With c0(w) = E_z k(z,w): eps|P3 k|_2^2 - |P1 k|_2^2 <= E_w QF(k(.,w)) + dl |P^w_3 c0|_2^2.
*Proof.* QF acts in z only, so E_w QF(k(.,w)) = sum_j E_w QF(P^w_j k), and both sides split over the w-degree j. Write k_j = P^w_j k. Every block value of QF is >= 0 by (4.2). On the left the contributions are:

* j = 0: eps|P^z_3 k_0|^2 - |P^z_1 k_0|^2. k_0 is an equivariant function of z, so P^z_1 k_0 = z v and P^z_3 k_0 = (|z|^2-6) z v' are described by the radial blocks. Use E_1, E_2 > diag(-1,eps).
* j = 1: eps|P^z_2 k_1|^2 - |P^z_0 k_1|^2. By Lemma 4.1 these parts are described by the vector blocks and the 8 quadratic functions. Use E_V > diag(-1,eps,eps) and eps I.
* j = 2: eps|P^z_1 k_2|^2. Use E_1, E_2 > diag(eps,0) and eps I on the 12 linear functions.
* j = 3: eps|P^z_0 k_3|^2, and P^z_0 k_3 = P^w_3 c0. Use E_V > diag(eps-dl,0,0) and the term dl|P^w_3 c0|^2.
* j >= 4: zero on the left. QED

### 4.4 The chaos variable
q(w) = dl P^w_3 c0 is an equivariant H-valued cubic chaos in w, because c0(cw) = E_z k(z,cw) = E_z k(cz,cw) = c c0(w). Let sigma = |q|_2. Then dl|P^w_3 c0|_2^2 = 2E<q,k> - sigma^2/dl.

**Moments.** Theorem 7 and Step 7 of `cumulant_proof_complete.md`: for sigma > 0, with m = E|q|^4/sigma^4 and x = sqrt(2m-3),

    m = (3+x^2)/2,    0 <= x <= sqrt 90 < 9.49,    E|q|^6/sigma^6 <= M_6(x) := 3 + 3x^2 + (337/25) x^3.          (4.3)

At sigma = 0, we have q = 0 almost surely; by convention we set x = 0, so every term in J(sigma, x) proportional to a positive power of sigma vanishes identically and the bound remains valid at (sigma, x) = (0, 0).

**Lemma 4.3.** E|q| <= rho sigma with rho = 0.982. Hence sigma <= dl rho, and |P3 k|_2 <= rho for every equivariant k with |k| <= 1.
*Proof.* The data give 13 intervals of x covering [0, 9.49], and for each real numbers a0, a2, a4, a6 with a6 >= 0 and s <= a0 + a2 s^2 + a4 s^4 + a6 s^6 for all s >= 0. For sigma = 1, E|q| <= a0 + a2 + a4 m + a6 M_6(x), a function const + alpha x^2 + beta x^3 with beta >= 0. Its derivative x(2 alpha + 3 beta x) changes sign at most once, from - to +, so its maximum on an interval is at an end. The certificate checks both ends.
If q is not 0, sigma = E<q/sigma, q> = E<q/sigma, dl P^w_3 c0> = dl E<q/sigma, k> <= dl E|q|/sigma <= dl rho. The last claim is the same argument with P3 k in place of P^w_3 c0. QED

Insert Lemma 4.2 and the identity for dl|P^w_3 c0|_2^2 into (4.1). For s >= 0 define

    Psi(s) = 12 be^2/eps + sup { E_z[2<L,h> + 2 s <1,k>] + QF(k) : h, k functions of z, |h+k| = |h-k| = 1 }.

**Lemma 4.4.** E<f,Tg> <= t^2 - 2lt + E Psi(|q(w)|) - sigma^2/dl.
*Proof.* For fixed w the integrand is at most the supremum with 2<q(w),k> in place of 2s<1,k>. Let c be a unit quaternion with q(w)c = |q(w)|, and put h'(z) = h(z bar(c))c, k'(z) = k(z bar(c))c. The Gaussian law of z and the conditions |h+-k| = 1 are preserved. L(z bar(c))c = L(z) gives E<L,h> = E<L,h'>, and E<q,k> = E<qc,k'> = |q| E<1,k'>. QF(k) = QF(k'), because f -> f(. bar(c))c is an orthogonal map of L^2 that permutes the pieces of QF as follows: the vector block of v is mapped to that of vc (by <z bar(c), v> = <z, vc>), so the four copies are rotated among themselves; z v goes to z(bar(c) v c), so v = 1 is fixed and imaginary v are rotated among themselves; W is invariant, hence so is the 20-dimensional complement. QED

### 4.5 A quadratic majorant of Psi
**Lemma 4.5.** Let u+, u- > 0 be functions of z, ubar = (u+ + u-)/2, udif = (u+ - u-)/2. Let D = QF^(-1) - Gram(ubar), where QF^(-1) is the inverse form on W (block matrices E_V^(-1), E_1^(-1), E_2^(-1), I/eps) and Gram(ubar)(v,v') = E ubar<v,v'>. If D is positive definite then Psi(s) <= c0 + c1 s + c2 s^2 for all s >= 0, where b0 and b1 in W represent v -> E udif<L,v> and v -> E ubar<1,v>, and

    c0 = 12 be^2/eps + E(1/u+ + 1/u-)/2 + E ubar|L|^2 + b0^T D^(-1) b0,   c1 = 2E udif<L,1> + 2 b0^T D^(-1) b1,   c2 = E ubar + b1^T D^(-1) b1.

*Proof.* QF(k) = sup_{v in W} (2E<v,k> - v^T QF^(-1) v). Put b = s + v, F = h+k, G = h-k. Then 2<L,h> + 2<b,k> = <L+b,F> + <L-b,G> <= |L+b| + |L-b| <= (u+|L+b|^2 + 1/u+ + u-|L-b|^2 + 1/u-)/2 = ubar(|L|^2+|b|^2) + 2 udif<L,b> + (1/u+ + 1/u-)/2.
Take expectations and expand b = s + v: the result is a constant, plus 2<b0 + s b1, v> - v^T D v, plus terms in s. The supremum over v is (b0+s b1)^T D^(-1) (b0+s b1). QED

**Finite computation.** u+ and u- are constant on the cells of a grid in (a, y) = (Re z, |Im z|). There are 210 x 105 product cells, the outer ones infinite, and they cover R x [0,oo). The density of (a,y) is y^2 exp(-(a^2+y^2)/2)/pi, so all integrals are finite sums of incomplete moments, evaluated by the recursion of Section 8.3. No truncation occurs.
The weights depend on (a,y) only, so the Gram matrix is invariant under z -> c z bar(c), f -> c f(c^(-1) . c) c^(-1). The verifier builds 40 explicit functions, checks exactly that they are orthogonal and span W, and checks that after averaging over the directions of Im z the Gram matrix consists of one 6x6 block, three equal 8x8 blocks and five 2x2 blocks (equal up to the scale of the basis functions). L and 1 couple only to the 6x6 block. D > 0 is checked by LDL^T.

### 4.6 Assembly
**Coverage of t.** [0, 0.23] and 18 windows [t1,t2] with exactly matching rational ends cover [0, 0.94], and 0.94 >= 3 sqrt(2 pi)/8 is an `arb` comparison.

* *On [0, 0.23]:* E<f,Tg> <= t^2 + eps |P3 k|_2^2 <= t^2 + eps rho^2 < 1/1.2106 by Lemma 4.3.
* *On a window:* the data are (dl, l, be, E_V, E_1, E_2), between 58 and 96 weight nodes giving quadratics psi_j(s), a partition of [0,oo) into pieces with one psi_j on each, and at least 40 cells in (sigma, x).

For each (sigma,x)-cell there is an even-type sextic A(s) = a0 + a1 s + a2 s^2 + a4 s^4 + a6 s^6 with a1, a6 >= 0 and A >= psi_j on the piece of psi_j. So Psi <= A on [0,oo), and by (4.3) and Lemma 4.3

    E Psi(|q|) - sigma^2/dl <= J(sigma,x) := a0 + a1 rho sigma + (a2 - 1/dl) sigma^2 + a4 (3+x^2)/2 sigma^4 + a6 M_6(x) sigma^6.

For fixed sigma this is const + alpha x^2 + beta x^3 with beta >= 0, so its maximum over the x-interval is at an end. t^2 - 2lt is convex, so its maximum over the window is at an end. The verifier proves t_i^2 - 2 l t_i + J(sigma,x_e) <= 1/1.2106 for the four combinations of ends and all sigma in the cell.
The cells cover [0, dl rho] x [0, 9.49], which contains all possible (sigma,x). Coverage is tested exactly on the common refinement.
Polynomial inequalities on intervals are proved by nonnegative Bernstein coefficients with bisection. On [s0,oo) the verifier also checks that all Taylor coefficients at max(100, 2 s0) are nonnegative.

**All 18 windows are certified, so E<f,Tg> <= 1/1.2106 and K_G^H >= 1.2106.** QED (Theorem A)

The smallest slack is 2.1e-5 (window [0.90,0.91]). The same data are rejected at 1.2107, and the generator does not find a certificate for that window at 1.2107. At 80 bits the ball radii are far below this slack.

## 5. Scope of Theorem A
Three steps use equivariance: P1 h = t z/2 (a real matrix P1 h has up to four different singular values), Lemma 4.1, and the moment transfer. So **Theorem A does not give 1.2106 for the real constant K_G(inf -> 4)**. The best bound proved here for that constant is 1.19594143 (Theorem 5).

## 6. Theorems B and C: K_G(3 -> 2) and K_G(4 -> 2)

### 6.1 The dual bound
T = P1 - cP3 on S^(d-1), d = 3 or 4, R^2-valued f, g, and a, b as in Lemma 2.2. The constant is g3 = 3 pi/8 or g4 = 4/3; write g_d for it.

**Normal form of P1 a.** P1 a = Mx with a real 2 x d matrix M. Rotate R^d and R^2 (T commutes with both) so that Mx = g_d (t1 x1, t2 x2), 0 <= t2 <= t1.

### 6.2 The compact region
g_d t_i = d E[a_i x_i]. So g_d (t1+t2) <= d E sqrt(x1^2+x2^2), and g_d t1 <= d E|x1|. The means are pi/4 and 1/2 for d = 3, and 2/3 and 4/(3 pi) for d = 4. In both cases this gives

    R = { 0 <= t2 <= t1,  t1 + t2 <= 2,  t1 <= 4/pi }.

The certificate consists of 91 closed rational rectangles. R is the closure of its interior. The verifier takes the grid spanned by all rectangle edges and proves that every open grid cell that may meet the interior of R lies in a rectangle; a grid cell is skipped only if t2 >= t1 on it, or t1+t2 >= 2 on it, or its left end is >= 4/pi by an `arb` comparison. It also proves that the grid reaches t1 >= 4/pi and t2 >= 1. A finite union of closed sets is closed, so R is covered.

### 6.3 Value and matrix inequality
Let F in H_3 be R^2-valued, p = Mx - cF, nu > 0 a function, N = nu I + p p^T/nu.

1. |P1 a|_2^2 = 2E<Mx,a> - |Mx|_2^2 and -c|P3 a|_2^2 <= -2cE<F,a> + c|F|_2^2.
2. Lemma 2.3 with lam = 0: 2<p,a> + b^T N b <= nu + |p|^2/nu.
3. **Lemma 6.1.** Let phi_i be an orthogonal basis of the R^2-valued functions H_3 + H_1 with squared norms n_i, N_3, N_1 the diagonal matrices of the n_i on the two parts, and G = (E phi_i^T N^(-1) phi_j). If for some real matrix Y, with R = [I; -Y],

        S(Y) := N_3/c - Y^T N_1 Y - R^T G R > 0,                                                             (6.1)

   then c|P3 b|_2^2 <= E b^T N b + |P1 b|_2^2 for all b.
   *Proof.* Let psi = P3 b = sum eta_i phi_i and chi = sum (Y eta)_j phi_j in H_1. Then |psi|_2^2 = E<psi,b> = E<psi - chi, b> + E<chi, P1 b>. By Cauchy-Schwarz the square is at most [E(psi-chi)^T N^(-1) (psi-chi) + |chi|_2^2] [E b^T N b + |P1 b|_2^2]. The first bracket is eta^T(R^T G R + Y^T N_1 Y)eta <= eta^T N_3 eta/c = |psi|_2^2/c. Divide by |psi|_2^2 if it is not 0. QED
   (The best Y is (N_1 + G_11)^(-1) G_13. With it, (6.1) becomes N_3/c - G_33 + G_31 (N_1+G_11)^(-1) G_13 > 0, the Schur complement form that the Woodbury formula gives for cP3 - P1 <= N. This remark is not needed for the proof.) The term -|P1 b|^2 enters through G_31.

Together, on the part of R where (6.1) holds,

    E<f,Tg> <= V(t) := E[nu + |p|^2/nu] - (g_d^2/d)(t1^2 + t2^2) + c|F|_2^2.                                     (6.2)

### 6.4 Finite form
F = (q0 f1 + q1 f1', q2 f2 + q3 f2') with f1 = x1 * (radial quadratic), f1' = x1^3 - 3 x1 x2^2, and f2, f2' with x1, x2 exchanged.
nu is constant on 56 x 56 product cells of the octant, extended evenly in all variables. The cell coordinates are |x3| (uniform on [0,1]) and the angle of (x1,x2) for d = 3, and sqrt u, u = x1^2+x2^2 (uniform on [0,1]), and that angle for d = 4. For d = 4 nothing depends on the angle psi of (x3,x4).

**Blocks.** p_i has the parity of x_i. So N^(-1) has even diagonal entries, and its off-diagonal entry has the parity of x1 x2. Hence G splits by parity, and for d = 4 also by the frequency m of cos(m psi), sin(m psi).
Block sizes (cubic + linear functions): d = 3: 4+2, 4+2, 3+1, 3+1. d = 4: 4+2 and 4+2 for m = 0, 3+1 and 3+1 for m = 1, 2 and 2 for m = 2, 1 and 1 for m = 3; blocks with m >= 1 occur twice (cos and sin). For d = 4 this gives 2*16 cubic and 2*4 linear functions.
The verifier lifts every function to a homogeneous polynomial on R^d and checks exactly: harmonic, homogeneous, pairwise orthogonal, 7 or 16 cubics and 3 or 4 linear functions per component (the full dimension), reduced norms, and the parity statement for every pair of functions in different blocks.

**Upper bound for G.** N^(-1) = I/nu - p p^T/(nu(nu^2+|p|^2)). From 1/y >= 2 sg - sg^2 y for y > 0 and any real sg,

    z^T N^(-1) z <= |z|^2/nu - (2 sg - sg^2 nu^2) <p,z>^2/nu + sg^2 |p|^2 <p,z>^2/nu.

With sg constant on the cells, the right side integrates to an exact finite sum of cell moments of polynomials. G enters (6.1) with a minus sign, so an upper bound is enough. p is linear in t, so the bound is a polynomial of degree 4 in t.

**A whole rectangle of t.** F, nu, sg, Y are frozen on each rectangle.
* V(t) is a constant plus a quadratic e_i(t_i) in each variable, with no cross term. The maximum of e(t) = 2bt + ht^2 over [A,B] is at most max(e(A), e(B)) + max(-h,0)((B-A)/2)^2.
* In S(Y), with t = centre + delta, the terms of degree 2 to 4 in delta are enclosed by balls. The rest is affine in delta, and positive definiteness is a convex condition, so LDL^T at the four vertices suffices.

**Result.** All 91 rectangles are certified for d = 3 (c = 59/100, V <= 1/1.1142), and all 91 for d = 4 (c = 23/50, V <= 1/1.164). By Lemma 2.1, **K_G(3 -> 2) >= 1.1142 and K_G(4 -> 2) >= 1.164**. QED (Theorems B, C)

Smallest value slacks: 6.4e-6 and 2.9e-5. The generator failed to find certificates at 1.11425 (for 3 -> 2) and at 1.1642 (for 4 -> 2).

## 7. Theorem 4: the closed form 640/(171 pi)

d = inf, T = P1 - eps P3, 0 < eps < 2. Let V be an n-dimensional subspace, r = |x_V|, j = r^2 - n - 2, and

    alpha = E[r]/n,  w1 = n alpha^2,  w3 = w1/(2(n+2)),  G(r) = alpha r (1 - eps/2 + eps r^2/(2(n+2))),  C0 = w1 - eps w3.

Since E r^3 = (n+1)E r, E[rj] = -E[r], and E[r^2 j^2] = 2n(n+2): for h = x_V/|x_V|, P1 h = alpha x_V, P3 h = -alpha j x_V/(2(n+2)), |P1 h|_2^2 = w1, |P3 h|_2^2 = w3, Th = G(r) h, E[G] = C0.

**Theorem 4.** If eps E[phi^2/G] <= 1 for the six normalised profiles
phi^2 = 1, r^2/n, r^4/(n(n+2)), (r^2-n)^2/(2n), r^6/(n(n+2)(n+4)), r^2 (r^2-n-2)^2/(2n(n+2)),
then E<f,Tg> <= C0 for all unit f, g : R^N -> R^n and all N, so K_G(inf -> n) >= 1/C0.

*Proof.* (i) *eps|P3 b|_2^2 <= E[G|b|^2].* Split x = (x_V, z). H_3 is the orthogonal sum of the spaces Y_l(x_V/r) r^l R_k(r^2) He(z) with Y_l a harmonic of degree l, He a Hermite polynomial of **exact** degree i in z, and l + 2k + i = 3. For given l and i there is exactly one k. Multiplication by 1/G(r) preserves Y_l and He, so q -> E[q^2/G] is diagonal on H_3 with the six values E[phi^2/G] for (l,k) = (0,0),(1,0),(2,0),(0,1),(3,0),(1,1). So eps E[q^2/G] <= |q|_2^2 on H_3. For q = P3 b (coordinatewise), |q|_2^2 = E<q,b> <= E[|q|^2/G]^(1/2) E[G|b|^2]^(1/2). (Exact Hermite degree matters: the statement is false for general polynomials of degree <= 3, e.g. 14 - u at eps = 3/5.)
(ii) *All M at once.* Let P1 a = Mx. If the ambient Gaussian dimension satisfies N < n, append independent standard Gaussian dummy coordinates so that an n-dimensional subspace V containing the rows of M always exists (without changing the law of the original coordinates). Put F = -j Mx/(2(n+2)) in H_3, p = Mx - eps F = (G/(alpha r)) Mx. As in Section 6.3 with nu = G, dropping -|P1 b|_2^2 and <p,b>^2/G: E<f,Tg> <= E[G] + E[|p|^2/G] - |M|^2 + eps|F|_2^2.
For radial weights E[w(r) x_i x_j] = delta_ij E[w r^2]/n on V. So E[|p|^2/G] = |M|^2 C0/w1, |F|_2^2 = |M|^2 w3/w1, and the last three terms sum to (|M|^2/w1)(C0 - w1 + eps w3) = 0. QED

**n = 4, eps = 3/5.** alpha = 3 sqrt(2 pi)/16, w1 = 9 pi/32, C0 = 3 pi (12-eps)/128. With c = 1 - eps/2, k = eps/12 and u = r^2, E_chi4[f/(alpha r (c+ku))] = (4/3) E_chi3[f/(c+ku)]. For a = c + km,

    1/(c+ku) = 1/a - k(u-m)/a^2 + k^2(u-m)^2/(a^2(c+ku)) <= 1/a - k(u-m)/a^2 + k^2(u-m)^2/(a^2 c).

The moments of u under chi-square(3) are 1, 3, 15, 105, 945, 10395. The bounds for eps E[phi^2/G] are exact rationals:

| (l,k) | (0,0) | (1,0) | (2,0) | (0,1) | (3,0) | (1,1) |
|---|---|---|---|---|---|---|
| m | 5 | 7 | 9 | 9 | 9 | 9 |
| bound | 128/133 | 32/49 | 80/161 | 2992/3703 | 425/1058 | 2182/3703 |

All are < 1. **K_G(inf -> 4) >= 128/(3 pi (57/5)) = 640/(171 pi) > 1.191335.** Real matrices are quaternionic matrices, their scalar quaternionic maximum is Q_4(M), and real vectors embed in H^N. So K_G^H >= K_G(inf -> 4).

## 8. Theorem 5: nine real bounds

### 8.1 Statement
T = P1 - lam I - cP3. Let j(u) = (d+2)u - (n+2) on the sphere and u - (n+2) in the Gaussian case, u = r^2.

**Theorem 5.** Let 0 <= lam < 1, c > 0, gam real, nu(r) = lam + S(r), S > 0. Suppose
1. c E[phi^2/S] <= E[phi^2] for the squared profile phi^2 of each block of H_3 (8.2);
2. E[u(1 - gam j)^2/(S + 2 lam)]/n + (gam^2/c) E[u j^2]/n <= 1/D.

Then K_G(d -> n) >= (1-lam)/E[nu].
*Proof.* As in Theorem 4(i), condition 1 gives lam|b|_2^2 + c|P3 b|_2^2 <= E[nu|b|^2]. With P1 a = Mx (appending independent dummy Gaussian coordinates when d = inf and N < n so that an n-plane V containing the rows of M exists), |P1 a|_2^2 = 2E<Mx,a> - |M|^2/D. Put F = (gam/c) j Mx in H_3, p = (1 - gam j)Mx, and use Lemma 2.3, dropping -|P1 b|^2 and <p,b>^2. By isotropy the terms in M are |M|^2 times (left side of 2) - 1/D <= 0. So E<f,Tg> <= E[nu]. Apply Lemma 2.1. QED

### 8.2 Blocks
*Gaussian:* the six profiles of Section 7.
*Sphere:* write x = (x_V, x') with |x_V|^2 = u, u ~ Beta(n/2,(d-n)/2). H_3 is the orthogonal sum of Y_l(x_V) Y'_i(x') R_k(u), with harmonics of degree l and i and l + i + 2k = 3. The squared profiles are, for (l,i): (3,0) u^3; (1,0) u j^2; (2,1) u^2(1-u); (0,1) (1-u)((d+2)u-n)^2; and, only if d-n >= 2, (1,2) u(1-u)^2 and (0,3) (1-u)^3. Different (l,i) stay orthogonal under every radial weight. The dimensions sum to dim H_3 = C(d+2,3) - d. The verifier checks this sum and E[u j] = 0 exactly.

### 8.3 Integrals and tails
S = sqrt(q0 + q1 u + q2 u^2 + q3 u^3) with rational q_i; positivity from q0 > 0, q1, q3 >= 0 and (q2 >= 0 or q2^2 < 4 q1 q3). Integrals are rigorous `acb.integral` enclosures, where the square root reports non-analyticity on its branch cut.
In the Gaussian case integrals run over [0,14] and the remainder is enclosed by |integrand| <= majorant polynomial, from S >= sqrt(q0) and S <= sqrt(q0) + sqrt(q1) r + sqrt|q2| r^2 + sqrt(q3) r^3, together with the exact recursion

    T_k(R) = int_R^oo r^k e^(-r^2/2) dr = R^(k-1) e^(-R^2/2) + (k-1) T_(k-2)(R),   T_1 = e^(-R^2/2),   T_0 = sqrt(pi/2) erfc(R/sqrt 2).

All terms are positive. The largest tail that occurs is 1.9e-28. All nine rows are certified. Running `python3 verify_all_track_b.py` prints the certified enclosure for each of the nine rows.

## 9. Theorem 6: equivariance and a matrix multiplier

**Theorem 6.** For eps = 69/100, K_G^H >= 1/C0 = 128/(3 pi (12-eps)) > 1.20081536. For eps = 2/3, K_G^H >= 64/(17 pi).

*Proof.* Use Lemma 3.1 and Lemma 3.2 with a = (f+g)/2: P1 a = tau alpha x_1 with 0 <= tau <= 1, since 4 tau alpha = E<a,x_1> <= E|x_1| = 4 alpha. Put r = |x_1|, h = x_1/r in R^4, n = 4, constants as in Section 7. For sigma >= 0 let F = -alpha sigma (r^2-6) x_1/12 in H_3, |F|_2^2 = w3 sigma^2, and

    p = P1 a - eps F = p(r) h,   p(r) = alpha r (tau + eps sigma (r^2-6)/12).

Let nu(r) > 0 and N = nu I + p^2 h h^T/nu. As in Section 6.3: if eps P3 <= N, then E<f,Tg> <= V(tau) = E[nu + p^2/nu] - w1 tau^2 + eps w3 sigma^2.

**The operator inequality.** By Cauchy-Schwarz it suffices that eps E[q^T N^(-1) q] <= |q|_2^2 for q in H_3 (R^4-valued). N^(-1) = (I - h h^T)/nu + h h^T/(nu + p^2/nu) is **not** diagonal for the six blocks: h h^T can couple functions of degree 0 and 2 in x_1 if their degrees in the other variables z agree. This coupling is avoided as follows. N^(-1) does not depend on z, so parts of q of different exact Hermite degree in z do not interact.
* *z-degree 3:* only block (0,0), whose elements are constant vectors in x_1. Averaging over the direction h gives the scalar (3/4)E[1/nu] + (1/4)E[1/(nu + p^2/nu)].
* *z-degree <= 2:* on the whole sum of the remaining blocks use N^(-1) <= I/nu **first**. The scalar weight 1/nu(r) is diagonal in the blocks.

So the conditions are eps((3/4)E[1/nu] + (1/4)E[1/(nu+p^2/nu)]) <= 1 and eps E[phi^2/nu] <= 1 for the other five profiles.

**Endgame, tau in [tau0,1].** Take sigma = tau and nu = G. Then p = tau G and V = C0(1+tau^2) - tau^2(w1 - eps w3) = C0. The constant block condition eps E[1/G](3/4 + 1/(4(1+tau^2))) <= 1 is monotone in tau and is checked at tau0 = 0.977 (0.707 for eps = 2/3).

**Cells, tau in [tl,th].** nu = sqrt(p_mid^2 + kappa^2) with p_mid = p at a fixed rational tm, so nu and sigma do not depend on tau. V is an exact quadratic in tau: its maximum is at most the larger end value plus max(-c2,0)(th-tl)^2/4. In the constant block, if tl >= eps sigma/2, then p(r) >= p(r)|_(tau=tl) >= 0 on the cell and p may be replaced by its value at tl; otherwise 1/(nu+p^2/nu) <= 1/nu is used. The 80 cells cover [0,0.977] with matching rational ends. For eps = 2/3 one cell [0,0.707] suffices (sigma = 1/2, kappa = 1959/5000). Tails as in Section 8.3 with R = 12 and nu >= kappa, r/G <= 1/(alpha(1-eps/2)); the largest is 4.8e-24. QED

## 10. A barrier for degree 5

Numerically the best kernels for 4 -> 2 contain a term +c5 P5, c5 > 0, about 0.2. Then c5|P5 a|_2^2 appears with a positive sign and needs an upper bound.

**Lemma P5.** Let N_a(x) be a positive definite 2x2 matrix function with c5 P5 <= N_a on L^2(S^3;R^2), c5 > 0. Then E xi^T N_a xi >= c5/2 for every unit field xi.
*Proof.* Let s > 0 and N = N_a + s I, so N^(-1) is bounded and c5 P5 <= N. For an orthonormal basis phi_i of the R^2-valued H_5 and q = sum eta_i phi_i, test this with b = N^(-1) q. With G = (E phi_i^T N^(-1) phi_j), c5|G eta|^2 <= eta^T G eta for all eta, hence c5 G <= I. Traces: dim H_5(S^3) = 36, and by the addition formula the sum of the squares of an orthonormal basis of H_5 is constant and equal to 36. So 36 c5 E tr N^(-1) <= 72. Let s -> 0: by monotone convergence E tr N_a^(-1) <= 2/c5.
Finally xi^T N_a xi >= 1/(xi^T N_a^(-1) xi) >= 1/tr N_a^(-1), and Jensen's inequality gives E xi^T N_a xi >= 1/E tr N_a^(-1) >= c5/2. QED

**Consequence.** Take a = h = x_V/|x_V|, b = 0. Every dual bound that replaces c5|P5 a|^2 by E a^T N_a a has value at least |P1 h|^2 - c3|P3 h|^2 + c5/2. The exact masses on S^3 are |P1 h|_2^2 = 8/9, |P3 h|_2^2 = 16/225, |P5 h|_2^2 = 24/1225 = 0.0196. So the pointwise method charges 0.5 c5 for a term worth 0.0196 c5.
This is a statement about pointwise multipliers on a. It is **not** an upper bound for K_G(4 -> 2). Floating point experiments suggest that pure cubic kernels stay below about 1.1733, but we have not proved a ceiling.

## 11. Verification

    python3 verify_cumulant_exact.py                         (about 5 s, one process)
    python3 verify_all_track_b.py [-j N] [positive|controls] (about 20 s, 4 processes)

Requirements: python-flint, numpy. No optimiser is run and no file outside this folder is read. The verifier contains 91 negative controls: inflated targets, falsified c, eps, dl, l, be, rho, x_max, cumulant constant, q0, gam, kappa, F, and removed or shortened windows, cells and pieces. All are rejected. Acceptance goes through one function that raises an exception, so the result does not depend on `assert` or on `python -O`.

**Not proved here:** any upper bound; the optimality of a kernel; 1.2106 for the real constant `K_G(inf -> 4)`. The shipped verifier runs at 64-bit (Theorems B, C), 80-bit (Theorems A, 4, 6, Lemma P5), and 90-bit (Theorem 5) `flint.arb` working precision by default, and all positive certification jobs also pass when forced to 280-bit `flint.arb` working precision.
