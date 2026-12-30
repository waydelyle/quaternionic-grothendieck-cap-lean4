module

public import Grothendieck.Defs
public import Grothendieck.Pointwise

@[expose] public section
noncomputable section
open Finset
open scoped RealInnerProductSpace
namespace Grothendieck
variable {m d n : ℕ}

/-- X i t is the mass times coordinate t of the cell barycenter. -/
def bell (D l : ℝ) (p : Fin m → ℝ) (X : Fin m → Fin d → ℝ) : Mat m m :=
  fun i j => D*(∑ t, X i t * X j t) - if i = j then l*p i else 0

def moment (X : Fin m → Fin d → ℝ) (u : Fin m → Vec n) (t : Fin d) :=
  ∑ i, X i t • u i

def fieldVec (D : ℝ) (x : Fin d → ℝ) (C : Fin d → Vec n) :=
  ∑ t, (D * x t) • C t

theorem bell_score (D l : ℝ) (p : Fin m → ℝ) (X : Fin m → Fin d → ℝ)
    (u v : Fin m → Vec n) :
    score (bell D l p X) u v =
      (∑ t, D * ⟪moment X u t, moment X v t⟫) - ∑ i, l*p i*⟪u i,v i⟫ := by
  simp only [score, bell, sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq,
    mem_univ, ite_true, moment, sum_inner, real_inner_smul_left]
  simp only [inner_sum, real_inner_smul_right,
    mul_sum, sum_mul]
  congr 1
  rw [sum_comm (s := (univ : Finset (Fin d))) (t := (univ : Finset (Fin m)))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro j _
  ring

theorem polarization (a b : Vec n) :
    ⟪a,b⟫ ≤ ⟪(2:ℝ)⁻¹ • (a+b),a⟫ + ⟪(2:ℝ)⁻¹ • (a+b),b⟫ -
      ‖(2:ℝ)⁻¹ • (a+b)‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
    real_inner_comm a b]
  have h := norm_sub_sq_real a b
  rw [← real_inner_self_eq_norm_sq a, ← real_inner_self_eq_norm_sq b] at h
  nlinarith [sq_nonneg ‖a-b‖]

theorem linearize (D : ℝ) (p : Fin m → ℝ) (x : Fin m → Fin d → ℝ)
    (u : Fin m → Vec n) (C : Fin d → Vec n) :
    (∑ t, D * ⟪C t, moment (fun i j => p i*x i j) u t⟫) =
      ∑ i, p i * ⟪fieldVec D (x i) C,u i⟫ := by
  simp only [moment, inner_sum, fieldVec, sum_inner, real_inner_smul_left,
    real_inner_smul_right, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro t _
  ring

/-- A uniform scalar envelope for all matrices C suffices for a Bell bound. -/
theorem finite_bound {D l B : ℝ} (hD : 0 ≤ D) (hl : 0 < l)
    {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i) (x : Fin m → Fin d → ℝ)
    (bound : ∀ C : Fin d → Vec n,
      (∑ i, p i * phi l (‖fieldVec D (x i) C‖^2)) ≤ B + ∑ t, D*‖C t‖^2) :
    Q n (bell D l p (fun i t => p i*x i t)) ≤ B := by
  apply Q_le
  intro u v hu hv
  let X := fun i t => p i*x i t
  let C := fun t => (2:ℝ)⁻¹ • (moment X u t + moment X v t)
  have h : (∑ t, D*⟪moment X u t,moment X v t⟫) ≤
      ∑ t, D*(⟪C t,moment X u t⟫ + ⟪C t,moment X v t⟫ - ‖C t‖^2) :=
    sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (polarization _ _) hD
  dsimp only [X] at h
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, linearize D p x u C, linearize D p x v C] at h
  have q : (∑ i, p i * (⟪fieldVec D (x i) C,u i⟫ + ⟪fieldVec D (x i) C,v i⟫ -
      l*⟪u i,v i⟫)) ≤ B + ∑ t, D*‖C t‖^2 := by
    apply le_trans _ (bound C)
    apply sum_le_sum
    intro i _
    rw [phi_eq _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left (pointwise hl _ _ _ (hu i) (hv i)) (hp i)
  simp only [mul_sub, mul_add, sum_add_distrib, sum_sub_distrib,
    ← mul_assoc, mul_comm (p _) l] at q
  rw [bell_score]
  linarith

/-- Scalar cancellation. Each column only needs the same weighted second moment. -/
theorem tangent_cancel {l D : ℝ} (hl : 0 < l) {p : Fin m → ℝ} (hp : ∀ i, 0 ≤ p i)
    (z : Fin m → Fin n → ℝ) (t s : Fin n → ℝ)
    (stationary : ∀ k, ∑ i, p i * slopePhi l (∑ j, s j*z i j) * z i k = D) :
    (∑ i, p i * phi l (∑ k, t k*z i k)) - D * ∑ k, t k ≤
      (∑ i, p i * phi l (∑ k, s k*z i k)) - D * ∑ k, s k := by
  let a := fun i => ∑ k, s k*z i k
  have he (w : Fin n → ℝ) :
      (∑ i, p i * (slopePhi l (a i) * ∑ k, w k*z i k)) = D * ∑ k, w k := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [← stationary k, sum_mul]
    apply sum_congr rfl
    intro i _
    dsimp [a]
    ring
  have h := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (tangent hl (∑ k, t k*z i k) (a i)) (hp i)
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib] at h
  dsimp only [a] at *
  linarith [he t, he s]
end Grothendieck
