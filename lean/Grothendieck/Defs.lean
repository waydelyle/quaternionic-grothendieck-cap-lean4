module

public import Mathlib.Analysis.Quaternion
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.ENNReal.Real

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace ENNReal
open Finset
namespace Grothendieck

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Mat (m k : ℕ) := Matrix (Fin m) (Fin k) ℝ
variable {m k d n : ℕ}

def score (A : Mat m k) (u : Fin m → Vec d) (v : Fin k → Vec d) : ℝ :=
  ∑ i, ∑ j, A i j * ⟪u i,v j⟫

def scores (d : ℕ) (A : Mat m k) : Set ℝ :=
  {z | ∃ (u : Fin m → Vec d) (v : Fin k → Vec d),
    (∀ i, ‖u i‖ ≤ 1) ∧ (∀ j, ‖v j‖ ≤ 1) ∧ score A u v = z}

def Q (d : ℕ) (A : Mat m k) : ℝ := sSup (scores d A)

theorem zero_mem (d : ℕ) (A : Mat m k) : 0 ∈ scores d A :=
  ⟨0,0,by simp,by simp,by simp [score]⟩

theorem scores_bdd (d : ℕ) (A : Mat m k) : BddAbove (scores d A) := by
  refine ⟨∑ i, ∑ j, |A i j|, ?_⟩
  rintro _ ⟨u,v,hu,hv,rfl⟩
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  have h := (abs_real_inner_le_norm (u i) (v j)).trans
    (mul_le_mul (hu i) (hv j) (norm_nonneg _) zero_le_one)
  apply (le_abs_self _).trans
  rw [abs_mul]
  simpa using mul_le_mul_of_nonneg_left h (abs_nonneg (A i j))

theorem Q_nonneg (d : ℕ) (A : Mat m k) : 0 ≤ Q d A :=
  le_csSup (scores_bdd d A) (zero_mem d A)

theorem score_le_Q (A : Mat m k) {u : Fin m → Vec d} {v : Fin k → Vec d}
    (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) : score A u v ≤ Q d A :=
  le_csSup (scores_bdd d A) ⟨u,v,hu,hv,rfl⟩

theorem Q_le {A : Mat m k} {b : ℝ}
    (h : ∀ (u : Fin m → Vec d) (v : Fin k → Vec d),
      (∀ i, ‖u i‖ ≤ 1) → (∀ j, ‖v j‖ ≤ 1) → score A u v ≤ b) : Q d A ≤ b := by
  apply csSup_le ⟨0, zero_mem d A⟩
  rintro _ ⟨u,v,hu,hv,rfl⟩
  exact h u v hu hv

def admissible (d n : ℕ) : Set ℝ :=
  {K | 0 ≤ K ∧ ∀ (m k : ℕ) (A : Mat m k), Q d A ≤ K * Q n A}

/-- Dimension zero in the denominator is outside the domain. -/
def KG (d n : ℕ) : ℝ := sInf (admissible d n)

theorem dim_admissible (d : ℕ) (hn : 0 < n) : (d : ℝ) ∈ admissible d n := by
  refine ⟨Nat.cast_nonneg _, ?_⟩
  intro m k A
  apply Q_le
  intro u v hu hv
  let e : Vec n := EuclideanSpace.single ⟨0, hn⟩ 1
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.single]
  have lift (x : Vec d) (hx : ‖x‖ ≤ 1) (a : Fin d) : ‖x a • e‖ ≤ 1 := by
    rw [norm_smul, he, mul_one]
    exact (PiLp.norm_apply_le x a).trans hx
  calc
    score A u v = ∑ a : Fin d, ∑ i, ∑ j, A i j * (u i a * v j a) := by
      simp only [score, PiLp.inner_apply, Real.inner_apply, mul_sum]
      rw [sum_comm (f := fun a i => ∑ j, A i j * (u i a * v j a))]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ _a : Fin d, Q n A := by
      apply sum_le_sum
      intro a _
      have h := score_le_Q A (fun i => lift (u i) (hu i) a) (fun j => lift (v j) (hv j) a)
      simpa only [score, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_mul_norm, he, mul_one, one_mul, mul_comm] using h
    _ = _ := by simp

theorem KG_lower {b : ℝ} (hn : 0 < n) (h : ∀ K ∈ admissible d n, b ≤ K) :
    b ≤ KG d n := le_csInf ⟨d, dim_admissible d hn⟩ h

/-- Extended values avoid silently assigning zero to a potentially unbounded supremum. -/
def KG_inf (n : ℕ) : ℝ≥0∞ := ⨆ d : ℕ, ENNReal.ofReal (KG d n)

abbrev H := Quaternion ℝ

theorem quat_inner (a b : H) :
    (star a * b).re =
      ⟪Quaternion.linearIsometryEquivTuple a, Quaternion.linearIsometryEquivTuple b⟫ := by
  rw [LinearIsometryEquiv.inner_map_map, Quaternion.inner_def]
  simp

/-- Real part convention, right quaternionic Hilbert module.
Arbitrary scalar upper bounds B encode the supremum without division by zero. -/
def hadmissible (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ (m k d : ℕ) (A : Matrix (Fin m) (Fin k) H) (B : ℝ),
    (∀ (a : Fin m → H) (b : Fin k → H), (∀ i, ‖a i‖ ≤ 1) → (∀ j, ‖b j‖ ≤ 1) →
      (∑ i, ∑ j, (A i j * (star (a i) * b j)).re) ≤ B) →
    ∀ (u : Fin m → Fin d → H) (v : Fin k → Fin d → H),
    (∀ i, ∑ t, ‖u i t‖^2 ≤ 1) → (∀ j, ∑ t, ‖v j t‖^2 ≤ 1) →
    (∑ i, ∑ j, (A i j * ∑ t, star (u i t) * v j t).re) ≤ K * B

def KG_H : ℝ≥0∞ := ⨅ K : ℝ, ⨅ _ : hadmissible K, ENNReal.ofReal K

theorem embed_real {K : ℝ} (h : hadmissible K) (d : ℕ) : K ∈ admissible d 4 := by
  refine ⟨h.1, ?_⟩
  intro m k A
  apply Q_le
  intro u v hu hv
  have hb : ∀ (a : Fin m → H) (b : Fin k → H), (∀ i, ‖a i‖ ≤ 1) →
      (∀ j, ‖b j‖ ≤ 1) → (∑ i, ∑ j, ((A i j : H) * (star (a i) * b j)).re) ≤ Q 4 A := by
    intro a b ha hb
    have hh := score_le_Q A
      (u := fun i => Quaternion.linearIsometryEquivTuple (a i))
      (v := fun j => Quaternion.linearIsometryEquivTuple (b j))
      (fun i => (Quaternion.linearIsometryEquivTuple.norm_map _).le.trans (ha i))
      (fun j => (Quaternion.linearIsometryEquivTuple.norm_map _).le.trans (hb j))
    simp only [score, ← quat_inner] at hh
    simpa using hh
  have lift (x : Vec d) (hx : ‖x‖ ≤ 1) : ∑ t, ‖(x t : H)‖^2 ≤ 1 := by
    have hh := real_inner_self_eq_norm_mul_norm x
    rw [PiLp.inner_apply] at hh
    simp only [Real.inner_apply] at hh
    simpa [pow_two, ← norm_mul] using hh.le.trans
      (by simpa using mul_le_mul hx hx (norm_nonneg _) zero_le_one : ‖x‖ * ‖x‖ ≤ 1)
  have hh := h.2 m k d (fun i j => (A i j : H)) _ hb
    (fun i t => (u i t : H)) (fun j t => (v j t : H))
    (fun i => lift _ (hu i)) (fun j => lift _ (hv j))
  have hr (f : Fin d → H) : (∑ t, f t).re = ∑ t, (f t).re := by
    exact map_sum (QuaternionAlgebra.reₗ _ _ _ : H →ₗ[ℝ] ℝ) f univ
  simpa [score, PiLp.inner_apply, Real.inner_apply, hr, mul_comm] using hh

theorem quaternion_bridge : KG_inf 4 ≤ KG_H := by
  apply iSup_le
  intro d
  apply le_iInf
  intro K
  apply le_iInf
  intro h
  exact ENNReal.ofReal_le_ofReal (csInf_le (show BddBelow (admissible d 4) from
    ⟨0, fun _ hk => hk.1⟩) (embed_real h d))

def deficit (n : ℕ) : ℝ := (ENNReal.ofReal (1 + 1 / (n : ℝ)) - KG_inf n).toReal

theorem re_left_eq_middle (A a b : H) : (A * (star a * b)).re = (b * A * star a).re := by
  simp
  ring

theorem unit_support (hd : 0 < d) (w : Vec d) :
    ∃ e : Vec d, ‖e‖ = 1 ∧ ∀ x : Vec d, ‖x‖ ≤ 1 → ⟪x,w⟫ ≤ ⟪e,w⟫ := by
  by_cases h : w = 0
  · exact ⟨EuclideanSpace.single ⟨0,hd⟩ 1, by simp [EuclideanSpace.single], by simp [h]⟩
  have hw := norm_pos_iff.mpr h
  refine ⟨‖w‖⁻¹ • w, by simp [norm_smul, hw.ne'], ?_⟩
  intro x hx
  rw [real_inner_smul_left, real_inner_self_eq_norm_mul_norm, ← mul_assoc,
    inv_mul_cancel₀ hw.ne', one_mul]
  exact (real_inner_le_norm _ _).trans (mul_le_of_le_one_left hw.le hx)

theorem exists_sphere_ge (hd : 0 < d) (A : Mat m k) (u : Fin m → Vec d) (v : Fin k → Vec d)
    (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    ∃ (u' : Fin m → Vec d) (v' : Fin k → Vec d),
      (∀ i, ‖u' i‖ = 1) ∧ (∀ j, ‖v' j‖ = 1) ∧ score A u v ≤ score A u' v' := by
  choose a ha h using fun i => unit_support hd (∑ j, A i j • v j)
  choose b hb g using fun j => unit_support hd (∑ i, A i j • a i)
  refine ⟨a,b,ha,hb,le_trans (b := score A a v) ?_ ?_⟩
  · exact sum_le_sum fun i _ => by simpa only [inner_sum, real_inner_smul_right] using h i _ (hu i)
  · unfold score
    rw [sum_comm, sum_comm (f := fun i j => A i j * ⟪a i,b j⟫)]
    apply sum_le_sum
    intro j _
    have h' := g j _ (hv j)
    rw [real_inner_comm, real_inner_comm _ (b j)] at h'
    simpa only [sum_inner, real_inner_smul_left] using h'

theorem KG_mem (d : ℕ) (hn : 0 < n) : KG d n ∈ admissible d n := by
  have hc : IsClosed (admissible d n) := by
    simp only [admissible, Set.ofPred_and, Set.ofPred_forall]
    exact isClosed_Ici.inter (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.mul continuous_const))
  exact hc.csInf_mem ⟨d,dim_admissible d hn⟩ ⟨0,fun _ h => h.1⟩

theorem Q_le_KG (d : ℕ) (hn : 0 < n) (A : Mat m k) :
    Q d A ≤ KG d n * Q n A :=
  (KG_mem d hn).2 m k A

theorem one_le_KG (hd : 0 < d) (hn : 0 < n) : 1 ≤ KG d n := by
  let A : Mat 1 1 := fun _ _ => 1
  have eq (r : ℕ) (hr : 0 < r) : Q r A = 1 := by
    apply le_antisymm
    · apply Q_le
      intro u v hu hv
      simpa [score,A] using (real_inner_le_norm (u 0) (v 0)).trans
        (mul_le_mul (hu _) (hv _) (norm_nonneg _) zero_le_one)
    · obtain ⟨e,he,_⟩ := unit_support hr 0
      simpa [score,A,real_inner_self_eq_norm_sq,he] using
        (score_le_Q A (u := fun _ => e) (v := fun _ => e) (fun _ => he.le) (fun _ => he.le))
  simpa only [eq d hd, eq n hn, mul_one] using (KG_mem d hn).2 1 1 A

theorem KG_mono_left {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (hn : 0 < n) : KG d₁ n ≤ KG d₂ n := by
  let f (x : Vec d₁) : Vec d₂ := ∑ i, EuclideanSpace.single (Fin.castLE hd i) (x i)
  have hi (x y : Vec d₁) : ⟪f x,f y⟫ = ⟪x,y⟫ := by
    simp [f, sum_inner, Pi.single_apply, PiLp.inner_apply, mul_comm]
  have hf (x : Vec d₁) : ‖f x‖ = ‖x‖ := by
    have h := hi x x
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (f x), norm_nonneg x]
  apply csInf_le (show BddBelow (admissible d₁ n) from ⟨0,fun _ h => h.1⟩)
  refine ⟨(KG_mem d₂ hn).1, fun m k A => le_trans ?_ ((KG_mem d₂ hn).2 m k A)⟩
  apply Q_le
  intro u v hu hv
  simpa only [score,hi] using (score_le_Q A (u := fun i => f (u i)) (v := fun j => f (v j))
    (fun i => (hf _).le.trans (hu i)) (fun j => (hf _).le.trans (hv j)))
end Grothendieck
