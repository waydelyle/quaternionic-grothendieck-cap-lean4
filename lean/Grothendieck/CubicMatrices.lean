module

public import Grothendieck.Defs

@[expose] public section
noncomputable section
open Finset
namespace Grothendieck.Cubic

/-- Scaled differences of the angularly normalized even moments. -/
def d0 : ℝ := 5054*(1-128/133)
def d1 : ℝ := 5054*(1-(6624/2527)/4)
def d2 : ℝ := 5054*(1-(30720/2527)/24)
def d3 : ℝ := 5054*(1-(29280/361)/192)

theorem scaled_moments : d0 = 190 ∧ d1 = 1742 ∧ d2 = 2494 ∧ d3 = 2919 := by
  norm_num [d0,d1,d2,d3]

/-- Index the six mixed quadratics separately from the four centered squares. -/
abbrev I2 := Fin 4 ⊕ Fin 6
/-- A pair (i,j) represents the exponent vector e_i+2e_j. The last four
indices specify the absent variable of a square-free cubic. -/
abbrev I3 := (Fin 4 × Fin 4) ⊕ Fin 4

def D_0 (_ _ : Unit) : ℝ := d0
def D_1 (i j : Fin 4) : ℝ := if i = j then d1 else 0
def D_2 : I2 → I2 → ℝ
  | .inl i, .inl j => (if i = j then 3 else 1) * d2 - 2*d1 + d0
  | .inr i, .inr j => if i = j then d2 else 0
  | _, _ => 0

def block (i j k : Fin 4) : ℝ :=
  if j = k then
    if j = i then 15*d3-18*d2+9*d1 else 3*d3-2*d2+d1
  else if j = i ∨ k = i then 3*d3-6*d2+3*d1 else d3-2*d2+d1

def D_3 : I3 → I3 → ℝ
  | .inl (i,j), .inl (u,k) => if i = u then block i j k else 0
  | .inr i, .inr j => if i = j then d3 else 0
  | _, _ => 0

variable {ι : Type} [Fintype ι]
def form (A : ι → ι → ℝ) (c : ι → ℝ) := ∑ i, ∑ j, A i j * c i * c j

structure Certificate (A : ι → ι → ℝ) (b : ℝ) : Prop where
  symm : ∀ i j, A i j = A j i
  off : ∀ i j, i ≠ j → A i j ≤ 0
  surplus : ∀ i, b ≤ ∑ j, A i j

theorem sos {A : ι → ι → ℝ} (hs : ∀ i j, A i j = A j i) (c : ι → ℝ) :
    form A c = (∑ i, (∑ j, A i j)*c i^2) +
      ∑ i, ∑ j, (-A i j/2)*(c i-c j)^2 := by
  have h : (∑ i, ∑ j, A i j*c j^2) = ∑ i, ∑ j, A i j*c i^2 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs]
  simp only [sum_mul]
  have he : (∑ i, ∑ j, (-A i j/2)*(c i-c j)^2) =
      ∑ i, ∑ j, (A i j*c i*c j - A i j*c i^2/2 - A i j*c j^2/2) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [he]
  simp only [sum_sub_distrib,← sum_div,h,form]
  ring

theorem Certificate.bound {A : ι → ι → ℝ} {b : ℝ} (h : Certificate A b) (c : ι → ℝ) :
    b * ∑ i, c i^2 ≤ form A c := by
  rw [sos h.symm,mul_sum]
  refine le_add_of_le_of_nonneg (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (h.surplus i) (sq_nonneg _)) ?_
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro j _
  by_cases he : i = j
  · simp [he]
  exact mul_nonneg (div_nonneg (neg_nonneg.mpr (h.off i j he)) (by norm_num)) (sq_nonneg _)

theorem degree_zero : Certificate D_0 190 := by
  constructor
  · exact fun _ _ => rfl
  · exact fun i j h => (h (Subsingleton.elim i j)).elim
  · intro i
    norm_num [D_0,d0]

theorem degree_one : Certificate D_1 1742 := by
  constructor
  · exact fun i j => by simp [D_1,eq_comm]
  · exact fun i j h => by simp [D_1,h]
  · intro i
    norm_num [D_1,d1]

theorem degree_two : Certificate D_2 1788 := by
  obtain ⟨h0,h1,h2,_⟩ := scaled_moments
  constructor
  · rintro (i|i) (j|j) <;> simp [D_2,eq_comm]
  · rintro (i|i) (j|j) h <;> simp at h <;> norm_num [D_2,h,h0,h1,h2]
  · rintro (i|i)
    · have he (j : Fin 4) : D_2 (.inl i) (.inl j) =
          (if i = j then (4988:ℝ) else 0) - 800 := by
        simp only [D_2]
        split <;> norm_num [h0,h1,h2]
      rw [Fintype.sum_sum_type]
      simp only [he,sum_sub_distrib]
      norm_num [D_2]
    · norm_num [Fintype.sum_sum_type,D_2,h2]

theorem block_eq (i j k : Fin 4) :
    block i j k = (if j = k then (if j = i then (16206:ℝ) else 5838) else 0) -
      327 - (if j = i then 654 else 0) - (if k = i then 654 else 0) := by
  obtain ⟨_,h1,h2,h3⟩ := scaled_moments
  by_cases h : j = k
  · subst k
    by_cases h : j = i <;> norm_num [block,h,h1,h2,h3]
  by_cases hj : j = i
  · subst j
    norm_num [block,h,Ne.symm h,h1,h2,h3]
  by_cases hk : k = i
  · subst k
    norm_num [block,hj,h1,h2,h3]
  norm_num [block,h,hj,hk,h1,h2,h3]

theorem degree_three : Certificate D_3 2919 := by
  constructor
  · rintro (⟨i,j⟩|i) (⟨u,k⟩|k) <;> simp only [D_3]
    · by_cases h : i = u
      · subst u
        by_cases h : j = k
        · subst k; rfl
        simp [block,h,Ne.symm h,or_comm]
      simp [h,Ne.symm h]
    · simp [eq_comm]
  · rintro (⟨i,j⟩|i) (⟨u,k⟩|k) h
    · by_cases he : i = u
      · subst u
        have hj : j ≠ k := fun hh => h (by rw [hh])
        simp only [D_3,↓reduceIte,block_eq,hj]
        split <;> split <;> norm_num
      simp [D_3,he]
    · exact le_rfl
    · exact le_rfl
    · simp at h
      simp [D_3,h]
  · rintro (⟨i,j⟩|i)
    · rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
      simp only [D_3,← ite_sum_zero, sum_ite_eq,mem_univ,↓reduceIte,sum_const_zero,add_zero]
      simp only [block_eq,sum_sub_distrib]
      by_cases h : j = i <;> norm_num [h]
    · norm_num [Fintype.sum_sum_type,D_3,d3]
end Grothendieck.Cubic
