# Quaternionic and Vector-Valued Grothendieck Constant Lower Bounds (Lean 4.36.0 + Certified Arb CAP)

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-purple.svg)](lean/lean-toolchain)
[![Axioms: Standard 3](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](lean/Audit.lean)

Rigorous lower bounds for the quaternionic Grothendieck constant $K_G^{\mathbb{H}}$ and real vector-valued Grothendieck constants $K_G(d \to n)$, combining a **formal Lean 4.36.0 + Mathlib v4.36.0 library** (Track A, `lean/`) with a **standalone `python-flint` Arb interval-arithmetic computer-assisted proof suite** (Track B, `track_b/`).

> **Notation guard:** Throughout this repository, $K_G(d \to n)$ denotes the vector-valued Grothendieck constant from $\mathbb{R}^d$ to $\mathbb{R}^n$ ($K_G(\infty \to n) = \sup_{d \ge n} K_G(d \to n)$). In particular, **$K_G(\infty \to n) \neq K_G(n) = K_G(n \to 1)$**.

---

## Headline Results

![Quaternionic Grothendieck constant gap closure](figures/fig1_kgh_gap_closure.png)

| Constant | Lower Bound | Verification | Benchmark / Scope |
|---|---|---|---|
| **$K_G^{\mathbb{H}}$** | **$\ge 1.2106$** (Theorem A) | `flint.arb` CAP (`track_b/`) | Closes **92.7%** of the gap between Briet-Buhrman-Toner ($32/(9\pi) \approx 1.13176848$) and Friedland-Lai-Lim ($1.216786403$); only **$0.00619$** remaining |
| **$K_G^{\mathbb{H}}$** | **$\ge \frac{640}{171\pi} > 1.191335$** (Theorem 4) | **Lean 4.36.0** (`KG_H_ge_cubic`, `KG_H_ge_119133`) | Unconditional in Lean 4 (228/228 theorems on standard 3 axioms); closes **70.1%** of the BBT-FLL gap |
| **$K_G^{\mathbb{H}}$** | $\ge 1.20081536$ (80-cell) / $\frac{64}{17\pi} > 1.1983431$ (1-cell) | `flint.arb` CAP (Theorem 6) | Moment-free equivariant matrix-multiplier bounds |
| **$K_G(3 \to 2)$** | **$\ge 1.1142$** (Theorem B) | `flint.arb` CAP (91 cells) | Beats Designolle-Vertesi-Pokutta Lasserre-SDP ($1.1028$) by **$+0.0114$** and Hughes ($1.09336135$) by $+0.0208$ |
| **$K_G(4 \to 2)$** | **$\ge 1.164$** (Theorem C) + **Lemma P5** | `flint.arb` CAP (91 cells) | Strongest **interval-arithmetic-certified** bound (zero floating-point SDP); trails DVP Lasserre-SDP 120-cell ($1.1741$) and Bene-Vertesi ceiling ($1.18656205$); Lemma P5 proves pointwise $+c_5 P_5$ cost $\ge c_5/2$ vs signal $\frac{24}{1225} c_5$ |
| **$K_G(4 \to 2)$** | $\ge \frac{12125289}{10520000} > 1.152594$ | **Lean 4.36.0** (`KG42`) | Unconditional formal bound in Lean 4 |
| **$K_G(\infty \to n)$** | $\ge 1 + \frac{1}{n} - \frac{4\sqrt{\log n}}{n\sqrt{n}}$ ($n \ge 2$) | **Lean 4.36.0** (`KG_inf_asymptotic`) | Unconditional formal asymptotic rate |
| **$K_G(5 \to 2),\, K_G(6 \to 2)$** | $\ge 1.19418171$, $\ge 1.21922752$ | `flint.arb` CAP (Theorem 5) | Interval-arithmetic-certified improvements over Briet-Buhrman-Toner |
| **$K_G(\infty \to 3), (\infty \to 4), (\infty \to 8), (4 \to 3)$** | $\ge 1.25086816$, $1.19594143$, $1.10681164$, $1.05752393$ | `flint.arb` CAP (Theorem 5) | Interval-arithmetic-certified radial bounds ($1.19594143$ is our strongest real $K_G(\infty \to 4)$ bound) |
| **Cubic Wiener chaos** | $0 \le \kappa_4 \le 90,\; |\kappa_6| \le \frac{337}{5}\kappa_4^{3/2}$ | Exact `Fraction` arithmetic (Theorem 7) | Elementary multigraph + Bernstein certificate (sharpens $68 \to 67.4$) |

![Vector-valued Grothendieck constant landscape](figures/fig2_vector_grothendieck_landscape.png)

---

## Companion Work, Prior Art, and Transparency

1. **Quaternionic baseline & companion repository:** All $K_G^{\mathbb{H}}$ gap-closure figures are measured against the classical published baseline of **Briet-Buhrman-Toner** (`arXiv:0901.2009`, *Commun. Math. Phys.* 305:827-843, 2011), $K_G^{\mathbb{H}} \ge K_G(\infty \to 4) \ge \frac{32}{9\pi} \approx 1.13176848$, and the **Friedland-Lai-Lim** (`arXiv:2212.00208`) upper bound $1.216786403$. Both our Lean 4 bound $640/(171\pi) > 1.191335$ and our Arb CAP bound $1.2106$ supersede our earlier pure Davie-Reeds companion repository [`waydelyle/generalized-grothendieck-davie-reeds`](https://github.com/waydelyle/generalized-grothendieck-davie-reeds) (DOI `10.5281/zenodo.25768065`, $K_G^{\mathbb{H}} \ge 1.17839$, also formally reproved here as `KG_H_ge_fs8`).
2. **Methodological credit:** The negative cubic-harmonic, radial-weight, and Wiener-chaos moment-bound paradigm ported here to quaternionic and vector-valued settings builds directly on the September 2026 complex-constant ($K_G^{\mathbb{C}}$) papers of **Heilman-Jones-Malavolta** (`arXiv:2609.25462`) and **Guo-Fang-Lu** (`arXiv:2609.07000`).
3. **Finite-dimensional context:**
   - Theorem B ($K_G(3 \to 2) \ge 1.1142$) improves on both **Tyler B. Hughes** (Dec 2026, *Certified Six-Setting Bounds...*, `aqora.io` / `mathdiscoveries.org`, $1.09336135$) and the Lasserre-SDP confirmed icosidodecahedron bound ($1.1028$) of **Designolle-Vertesi-Pokutta** (*Phys. Rev. A* 113, 022401, Feb 2026, Table IV).
   - Theorem C ($K_G(4 \to 2) \ge 1.164$) trails the Lasserre-SDP confirmed 120-cell bound ($1.1741$) of **Designolle-Vertesi-Pokutta** (*Phys. Rev. A* 113, 022401, Feb 2026, Table IV) and lies below **Bene & Vertesi**'s Dec 2026 ceiling $K_G^{\mathbb{C}}(2) \approx 1.18656205$ (`hexagonmath.org`). It is presented strictly as the strongest interval-arithmetic-certified (zero floating-point SDP) lower bound alongside Lemma P5.
   - `K_G(5 -> 2) >= 1.19418171` and `K_G(6 -> 2) >= 1.21922752` are framed strictly as interval-arithmetic-certified improvements over Briet-Buhrman-Toner rather than unqualified overall records.
4. **Lean 4 scope and peers:** Contemporary 2026 Lean 4 Grothendieck repositories (`agalatan/grothendieck-lean`, `lluiseriksson/grothendieck-kg3-record`, `joe-butler-23/grothendieck-constant-certificates`, Hughes Dec 2026) target disjoint constants. Inside `lean/`, `KG_H_ge_cubic`, `KG_H_ge_119133`, `KG42`, `KG_inf_asymptotic`, and `KG_H_ge_fs8` are **closed and unconditional** (`228/228` theorems strictly on `[propext, Classical.choice, Quot.sound]`, `0` `sorry`, `0` `native_decide`). The generic theorems `KG_finite` and `davie_reeds_inf` carry explicit scalar stationarity hypotheses discharged in the concrete corollaries. All Track B bounds (`1.2106`, `1.1142`, `1.164`, Theorems 5-7, Lemma P5) are certified outside Lean via `flint.arb` (cross-checked up to 280-bit Arb precision).

---

## Repository Layout

```text
.
├── README.md                  # Overview, benchmark tables, verification quickstart
├── paper/
│   └── MANUSCRIPT.md          # Complete exposition, reframed benchmarks, proof summary
├── lean/                      # Track A: Lean 4.36.0 + Mathlib v4.36.0 library (228 theorems)
│   ├── Grothendieck.lean      # Root library import
│   ├── Grothendieck/*.lean    # 24 formal proof modules (3,347 LOC)
│   ├── Audit.lean             # #print axioms harness for all 228 declarations
│   ├── audit.py               # Automated source & axiom allowlist checker
│   ├── lean-toolchain         # leanprover/lean4:v4.36.0
│   ├── lakefile.toml          # Lake build configuration
│   └── lake-manifest.json     # Pinned Mathlib v4.36.0 manifest
├── track_b/                   # Track B: Standalone flint.arb CAP suite
│   ├── TRACK_B_THEOREMS.md    # Complete self-contained proofs of Theorems A, B, C, 4-6 & Lemma P5
│   ├── cumulant_proof_complete.md # Complete elementary proof of Theorem 7
│   ├── verify_all_track_b.py  # Standalone ball-arithmetic verifier + 91 negative controls
│   ├── verify_cumulant_exact.py # Exact rational & multigraph verifier for Theorem 7
│   ├── data/*.json            # Untrusted certificate proposals (re-proved from scratch)
│   └── generator/             # Untrusted floating-point certificate search scripts
├── figures/
│   ├── generate_figures.py    # Reproducible Matplotlib script
│   ├── fig1_kgh_gap_closure.png
│   └── fig2_vector_grothendieck_landscape.png
├── requirements.txt           # Python dependencies for Track B and figures
├── .zenodo.json               # Archival metadata
├── LICENSE                    # MIT License (Copyright 2026 Wayde Lyle)
└── SHA256SUMS                 # SHA-256 integrity manifest for all tracked files
```

---

## Quickstart Verification

### 1. Track A: Formal Lean 4.36.0 Verification

Requires `elan` / Lean `4.36.0` (automatically selected by `lean/lean-toolchain`).

```bash
cd lean
lake exe cache get
lake --wfail build
lake env lean Audit.lean > axioms.txt
python3 audit.py
lake env leanchecker --fresh Grothendieck
```

Expected result:
- `lake --wfail build` succeeds with zero warnings and zero errors.
- `python3 audit.py` reports `Checked 228 theorem declarations against their Lean reports. All dependencies are in the standard three-axiom allowlist.` (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`).
- `lake env leanchecker --fresh Grothendieck` exits 0 with zero rejected declarations.

### 2. Track B: Standalone `flint.arb` Interval-Arithmetic CAP Verification

Requires Python 3.10+ with `python-flint` and `numpy` (`pip install -r requirements.txt`).

```bash
cd track_b
python3 verify_cumulant_exact.py
python3 verify_all_track_b.py -j 4
```

Expected result:
- `verify_cumulant_exact.py`: `CUMULANT AUDIT ALL PASS` (exit code 0, ~5 s).
- `verify_all_track_b.py`: certifies Theorems A (`K_G^H >= 1.2106`), B (`K_G(3->2) >= 1.1142`), C (`K_G(4->2) >= 1.164`), Theorem 4 (`640/(171*pi)`), all 9 rows of Theorem 5, Theorem 6 (`1.20081536` and `64/(17*pi)`), Lemma P5, and rejects `91 of 91` falsified negative controls (`ALL OK`, exit code 0, ~20 s on 4 cores).

### 3. Integrity Check

```bash
shasum -a 256 -c SHA256SUMS
```

---

## Citation

If you use these proofs, Lean modules, or certified data, please cite this repository and `paper/MANUSCRIPT.md` (Wayde Lyle, 2026).

## License

MIT License. Copyright (c) 2026 Wayde Lyle. See [LICENSE](LICENSE).
