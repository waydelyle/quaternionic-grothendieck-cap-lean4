# The cumulant inequality for cubic chaos: a complete elementary proof

**Theorem.** Let x_1, ..., x_n be independent standard Gaussians, A a real symmetric n x n x n tensor with |A|^2 = sum A_ijk^2 = 1/6, and
`X = sum_ijk A_ijk :x_i x_j x_k:`, where `:x_i x_j x_k: = x_i x_j x_k - d_ij x_k - d_ik x_j - d_jk x_i`. Then E X = 0, E X^2 = 1 and

1. **0 <= kappa_4(X) <= 90**, with equality on the right for X = (g^3 - 3g)/sqrt 6;
2. **|kappa_6(X)| <= (337/5) kappa_4(X)^(3/2)**.

Every X in the homogeneous Wiener chaos of degree 3 over finitely many Gaussians with E X^2 = 1 has this form. Here kappa_4 = E X^4 - 3 and kappa_6 = E X^6 - 15 E X^4 + 30 (X is odd in x, so its odd moments vanish).

**Attribution.** The inequality with the constant 68, and the grouping used in Step 4, come from arXiv:2609.25462. The proof below does not rely on that paper. The constant 337/5 comes from the exact certificate in Step 6.
**Machine audit.** `verify_cumulant_exact.py`; the labels [1a], [2c], ... refer to its output lines.

## Step 1. The diagram formula

Give each of r factors X a vertex with 3 legs. For a pairing p of the 3r legs put `val(p) = sum over all indices of the product of the r entries of A`, where paired legs carry the same summation index.

**Lemma 1.** E X^r = sum of val(p) over all pairings p in which no pair joins two legs of the same vertex.
*Proof.* Wick's rule for Gaussian products gives `E prod_v (x_{i_v} x_{j_v} x_{k_v}) = sum over all pairings of the product of Kronecker deltas`.
In `:x_i x_j x_k:` each subtracted term d_ij x_k is the contribution of the pairs that join legs i and j of that vertex. A vertex has 3 legs, so it can carry at most one internal pair. Multiplying out the r Wick products therefore gives, for a pairing whose set of vertices with an internal pair is I, the total coefficient sum_{J subset I} (-1)^|J| = 0 unless I is empty. QED

**Lemma 2.** kappa_r(X) = sum of val(p) over the pairings of Lemma 1 whose graph on the r vertices is connected.
*Proof.* Let c_r be that sum. A pairing splits the vertex set into connected components, and val is multiplicative over components. Hence `E X^r = sum over set partitions of {1..r} of prod over blocks B of c_|B|`. This is the recursion that defines the cumulants from the moments, and it determines them uniquely. QED

**Lemma 3 (multiplicity).** For a loopless multigraph on r labelled vertices with all degrees 3 and edge multiplicities m_e, the number of pairings that give it is `6^r / prod_e m_e!`.
*Proof.* Distribute the 3 legs at each vertex to the 3 edge ends there: 6^r ways. Permuting the m_e parallel edges of a pair of vertices simultaneously at both ends gives the same pairing. QED

For r = 2 there is one graph, the triple edge, with 6^2/3! = 6 pairings. So E X^2 = 6|A|^2 = 1.

## Step 2. The two graphs of kappa_4 and the six graphs of kappa_6 [1a-1d]

A connected loopless cubic multigraph on 4 or 6 vertices has edge multiplicities 1 and 2 only (a triple edge is a component). The complete enumeration gives the following list.

| graph | edges | labelled copies | 6^r / prod m! | multiplicity |
|---|---|---:|---:|---:|
| **T1** | 01 01 23 23 02 13 (4-cycle, two opposite edges doubled) | 6 | 1296/4 = 324 | **1944** |
| **T2** | 01 02 03 12 13 23 (K4) | 1 | 1296 | **1296** |
| **J1** | 01 01 12 23 23 34 45 45 50 (hexagon, alternate edges doubled) | 120 | 46656/8 = 5832 | **699840** |
| **J2** | 01 01 02 12 23 34 35 45 45 (bridge 23, a double edge on each side) | 90 | 46656/4 = 11664 | **1049760** |
| **J3** | 01 01 23 23 04 15 24 35 45 (double edges 01 and 23; both are joined to 4 and to 5, and 45 is a simple edge) | 180 | 11664 | **2099520** |
| **J4** | 01 01 02 13 24 25 34 35 45 (one double edge) | 180 | 46656/2 = 23328 | **4199040** |
| **J5** | 01 12 20 34 45 53 03 14 25 (triangular prism) | 60 | 46656 | **2799360** |
| **J6** | all 9 edges between 012 and 345 (K_{3,3}) | 10 | 46656 | **466560** |

Totals: 3240 and 11314080. They agree with an independent count [1d]: the numbers of pairings without internal pairs are 6, 3348 and 11608920 for r = 2, 4, 6, and
3348 - 3*6^2 = 3240, 11608920 - 15*6*3240 - 15*6^3 = 11314080.
From now on T1, ..., J6 also denote the values (contractions of A) of these graphs. By Lemmas 2 and 3:
```
kappa_4 = 1944 T1 + 1296 T2,
kappa_6 = 699840 J1 + 1049760 J2 + 2099520 J3 + 4199040 J4 + 2799360 J5 + 466560 J6.          (1)
```
Both formulas also agree with exact moments computed from polynomials for random integer tensors [3].

## Step 3. kappa_4: positivity and the bound 90

Repeated indices are summed. |.| is the Euclidean (Hilbert-Schmidt) norm of a tensor.
```
G_ab    = A_axy A_bxy            symmetric positive semidefinite, tr G = |A|^2 = 1/6
F_ab,cd = A_abe A_cde
S_abcd  = (F_ab,cd + F_ac,bd + F_ad,bc)/3      totally symmetric
g = |G|,   s = |S|.
```
**(a) |G|^2 = T1 and |F|^2 = T1.** Write out: G_ab G_ab = A_axy A_bxy A_azw A_bzw has the double edges xy, zw and the simple edges a, b. F_ab,cd F_ab,cd = A_abe A_cde A_abf A_cdf has the double edges ab, cd and the simple edges e, f. Both are T1.
**(b) <F_ab,cd , F_ac,bd> = T2.** A_abe A_cde A_acf A_bdf: every two of the four factors share exactly one index (a, b, c, d, e, f). This is K4.
**(c) |S|^2 = (T1 + 2 T2)/3.** Squaring S gives (1/9)(3 squares + 6 cross terms) = (3 T1 + 6 T2)/9; each cross term is (b) after renaming indices.
**(d)** Therefore [2a, 2b]
```
kappa_4 = 1296 (T1 + (3/2)|S|^2) = 1296 g^2 (1 + (3/2) y^2),     y := s/g.                      (2)
```
In particular **kappa_4 >= 0**, and kappa_4 >= 1296 g^2 > 0 because tr G = 1/6 excludes G = 0.
**(e) |T2| <= T1.** Cauchy-Schwarz in (b); the two tensors are the same up to a permutation of the slots, so both have norm |F| = T1^(1/2).
**(f) T1 <= 1/36.** G is positive semidefinite with eigenvalues l_i >= 0, so T1 = sum l_i^2 <= (sum l_i)^2 = (tr G)^2 = 1/36.
**(g)** So **kappa_4 <= (1944 + 1296) T1 <= 3240/36 = 90**. For A = 1/sqrt 6 in dimension 1 all steps are equalities.
**(h) 0 <= y <= 1.** S is the average of three tensors of norm |F| = g.

**Consequence used in Theorem A.** kappa_4^(1/2) <= sqrt 90 < 9.49, since (949/100)^2 = 90.0601 [5c].

## Step 4. kappa_6 in terms of G, F, S [2c]

Regard F as the matrix F_(ab),e = A_abe from R^n to R^(n^2), and S as the symmetric matrix S_(ab),(cd) on R^(n^2). Then G = F^T F. Define
```
U = S F,  i.e. U_ab,c = S_abde A_dec          D = F G,  i.e. D_ab,c = A_abe G_ec
w = F^T vec(G), i.e. w_e = A_abe G_ab         Z = A_abc A_dec G_ad G_be .
```
Drawing the graphs, and expanding each S into its three terms, gives

| quantity | expansion | derivation |
|---|---|---|
| tr G^3 | J1 | three double edges (inside the G's) joined in a ring |
| \|w\|^2 | J2 | the summed index e is the bridge |
| Z | J3 | the factors A_abc, A_dec share c; G_ad and G_be carry the double edges |
| <D,U> | (J1 + 2 J4)/3 | S_abde = (F_ab,de + F_ad,be + F_ae,bd)/3. The first term gives <F G, F F^T F> = tr G^3; the other two are equal by symmetry of A and give J4 |
| \|U\|^2 | (J1 + 4 J4 + 4 J5)/9 | U = (1/3) F G + (2/3) R with R_ab,c = F_ad,be A_dec. <FG,FG> = J1, <FG,R> = J4, <R,R> = J5 |
| tr S^3 | (J1 + 6 J4 + 16 J5 + 4 J6)/27 | 27 terms: three "straight" factors: J1 (1 term); two straight: J4 (6 terms); one straight: J5 (12 terms); none: J5 (4 terms) and J6 (4 terms) |

The graph identifications are finite checks [2c, 2d, 2e]; the script does them in exact arithmetic by canonical forms, with no tensor entries involved, so they hold in every dimension.
Now insert the table into
```
kappa_6 = 6^6 [ (135/2) tr S^3 + 45 |U|^2 + (165/2) <D,U> + 25 tr G^3 + (45/2) |w|^2 + 45 (Z - tr G^3) ].      (3)
```
With 6^6 = 46656 the coefficients inside the bracket are

* J1: (135/2)/27 + 45/9 + (165/2)/3 + 25 - 45 = 5/2 + 5 + 55/2 - 20 = 15, and 15*46656 = 699840.
* J2: 45/2, giving 1049760.   J3: 45, giving 2099520.
* J4: (135/2)(6/27) + 45(4/9) + (165/2)(2/3) = 15 + 20 + 55 = 90, giving 4199040.
* J5: (135/2)(16/27) + 45(4/9) = 40 + 20 = 60, giving 2799360.   J6: (135/2)(4/27) = 10, giving 466560.

These are the numbers in (1), so (3) is an identity.

## Step 5. The spectral and Cauchy-Schwarz bounds

Let l_i >= 0 be the eigenvalues of G. ||.||_op is the operator norm. Recall ||M||_op <= |M| and |MN| <= |M| ||N||_op for matrices. Also ||F||_op^2 = ||F^T F||_op = ||G||_op <= g.

1. **|tr S^3| <= s^3.** With the eigenvalues m_i of the symmetric matrix S: |sum m_i^3| <= max|m_i| sum m_i^2 <= s * s^2.
2. **|U|^2 <= s^2 g.** |S F| <= |S| ||F||_op <= s g^(1/2).
3. **|D|^2 = tr G^3 <= g^3.** |F G|^2 = tr(G F^T F G) = tr G^3 = sum l_i^3 <= max l_i * sum l_i^2 <= g^3. This also bounds tr G^3 itself.
4. **|<D,U>| <= s g^2.** Cauchy-Schwarz with 2 and 3: g^(3/2) * s g^(1/2).
5. **|w|^2 <= g^3.** |F^T vec G|^2 <= ||F||_op^2 |G|^2 <= g * g^2.
6. **0 <= Z <= tr G^3.** Rotate coordinates so that G is diagonal (this replaces A by an equivalent tensor and changes no contraction). Then Z = sum_abc A_abc^2 l_a l_b >= 0, and l_a l_b <= (l_a^2 + l_b^2)/2 together with sum_bc A_abc^2 = G_aa = l_a gives Z <= sum_a l_a^2 * l_a = tr G^3.

By 6 the last term of (3) lies in [-45 tr G^3, 0].

* **Upper bound:** drop it. The bracket is at most `(135/2) s^3 + 45 s^2 g + (165/2) s g^2 + 25 g^3 + (45/2) g^3`.
* **Lower bound:** the bracket is at least `-(135/2) s^3 - (165/2) s g^2 + (25 - 45) tr G^3 >= -(135/2) s^3 - (165/2) s g^2 - 20 g^3`, since |U|^2, |w|^2, Z >= 0.

In both cases, with y = s/g in [0,1],
```
|kappa_6| <= 6^6 g^3 N(y),        N(y) = (135/2) y^3 + 45 y^2 + (165/2) y + 95/2 .                   (4)
```
(At X = (g^3-3g)/sqrt 6: g = 1/6, y = 1 and 216*N(1) = 52380 = kappa_6, so (4) is sharp there [4c].)

### Bounds for the six graphs separately
The proof needs only 1 to 6. For completeness, each sixth order graph is bounded by the fourth order graph T1 (recall |T2| <= T1):
**|J_i| <= T1^(3/2) for i = 1, ..., 6.**

* J1 = tr G^3 and J2 = |w|^2: items 3 and 5. J3 = Z: item 6.
* Let M_(ac),(bd) = F_ab,cd = A_abe A_cde, a matrix with |M| = |F| = g. It is symmetric: exchanging a with b and c with d does not change A_abe A_cde.
* J5 = tr M^3 is the prism (two rails a, c and three rungs e), so |J5| <= |M|^3 = g^3.
* J4 = <F G, R> with R_ab,c = F_ad,be A_dec. Reordering indices, R_ab,c = sum_de M_(ab),(de) A_dec, so |R| = |M F| <= |M| ||F||_op <= g^(3/2), and |J4| <= |FG| |R| <= g^3.
* J6: let P be the permutation (e,h) -> (h,e) of R^n tensor R^n. Crossing the two rails of the prism once turns it into K_{3,3}: J6 = tr(M^3 P). As |P N| = |N| and P is unitary, |tr(M^3 P)| <= |M^2| |M P| <= g^3.

## Step 6. The scalar inequality, exactly [5a, 5b]

By (2), kappa_4^(3/2) = 6^6 g^3 (1 + (3/2) y^2)^(3/2). By (4) it suffices that for 0 <= y <= 1
```
P_K(y) := K^2 (1 + (3/2) y^2)^3 - N(y)^2 > 0,       K = 337/5.                                       (5)
```
P_K has degree 6 and rational coefficients. On an interval [a,b], a polynomial `sum_i b_i C(6,i) v^i (1-v)^(6-i)`, v = (y-a)/(b-a), with all b_i > 0 is positive.
Split [0,1] into 64 equal intervals. All 64*7 Bernstein coefficients are positive rational numbers; the smallest is 50.66... for K = 337/5 and 254.80... for K = 68. This proves (5) and the Theorem. **QED**

The constant cannot be improved much along this route: sup N(y)/(1+3y^2/2)^(3/2) = 67.2560 at y about 0.5045, and K = 67 is rejected with an exact rational witness [6a].

## Step 7. Transfer to quaternionic chaos (used in Theorem A) [5d]

Let q : H^M -> H have components in the cubic chaos, q(cx) = c q(x) for unit quaternions c, and E|q|^2 = 1. Put m = E|q|^4.
Left multiplication by c preserves the Gaussian measure, so c q has the law of q. Averaging over c in S^3, E|<e,q>|^(2k) = E|q|^(2k) * E_(S^3)[theta_1^(2k)] for each unit e, and the sphere moments are 1/4, 1/8, 5/64 for k = 1, 2, 3.
Hence X = 2<e,q> is a real cubic chaos with E X^2 = 1, E X^4 = 16 m/8 = 2m, E X^6 = 64*(5/64) E|q|^6 = 5 E|q|^6. So kappa_4 = 2m - 3 and kappa_6 = 5 E|q|^6 - 30 m + 30, and the Theorem gives
```
m >= 3/2,     x := sqrt(2m-3) in [0, sqrt 90],     E|q|^6 <= 6m - 6 + (337/25) x^3 = 3 + 3x^2 + (337/25) x^3 .
```

## Audit status

| step | status |
|---|---|
| Lemmas 1 to 3 | proved above; cross-checked with exact polynomial moments [3] |
| graph list, multiplicities | proved by exhaustive enumeration [1a-1c], independent total [1d] |
| (2), (3), table of Step 4 | exact identities of multigraphs [2a-2e]; coefficient arithmetic shown above |
| (a)-(h), items 1-6, bounds of J1 to J6, (4) | proved above; stress-tested on 10000 structured and random tensors in dimensions 1 to 6 [4], with exact equality at the extremal tensor [4b, 4c]. Halved constants are caught by the same test [6d] |
| (5) | exact rational Bernstein certificate [5a, 5b] |

The stress test in [4] is floating point and is not part of the proof. No step is taken from the literature without proof, except Wick's rule for Gaussian moments and standard matrix norm inequalities.
