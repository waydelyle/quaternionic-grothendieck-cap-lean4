module

public import Grothendieck.Weighted

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter
open scoped RealInnerProductSpace
namespace Grothendieck.Cubic
variable {n m d : ℕ}

def pair (u v : L n) := ⟪M n u,M n v⟫ - eps * ⟪P n u,P n v⟫
def plus (u v : L n) := (2:ℝ)⁻¹ • (u+v)
def minus (u v : L n) := (2:ℝ)⁻¹ • (u-v)

theorem polar_pair (u v : L n) :
    pair u v ≤ ‖M n (plus u v)‖^2 - eps*‖P n (plus u v)‖^2 + eps*‖P n (minus u v)‖^2 := by
  have h (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E) :
      ⟪x,y⟫ = ‖(2:ℝ)⁻¹ • (x+y)‖^2 - ‖(2:ℝ)⁻¹ • (x-y)‖^2 := by
    rw [norm_smul,norm_smul,mul_pow,mul_pow,norm_add_sq_real,norm_sub_sq_real]
    norm_num
    ring
  simp only [pair,plus,minus,map_smul,map_add,map_sub]
  rw [h _ (M n u) (M n v),h _ (P n u) (P n v)]
  linarith [sq_nonneg ‖(2:ℝ)⁻¹ • (M n u-M n v)‖]

def ball (u : Fin d → L n) : Prop := ∀ᵐ x ∂gauss n, ∑ i, (u i x)^2 ≤ 1

theorem polar_ball {u v : Fin d → L n} (hu : ball u) (hv : ball v) :
    ∀ᵐ x ∂gauss n, ∑ i, ((plus (u i) (v i) x)^2 + (minus (u i) (v i) x)^2) ≤ 1 := by
  have h (i : Fin d) : ∀ᵐ x ∂gauss n,
      (plus (u i) (v i) x)^2 + (minus (u i) (v i) x)^2 = ((u i x)^2 + (v i x)^2)/2 := by
    filter_upwards [Lp.coeFn_smul ((2:ℝ)⁻¹) (u i+v i),Lp.coeFn_smul ((2:ℝ)⁻¹) (u i-v i),
      Lp.coeFn_add (u i) (v i),Lp.coeFn_sub (u i) (v i)] with x h1 h2 h3 h4
    unfold plus minus
    rw [h1,h2,Pi.smul_apply,Pi.smul_apply,h3,h4,Pi.add_apply,Pi.sub_apply,smul_eq_mul,smul_eq_mul]
    ring
  filter_upwards [hu,hv,ae_all_iff.mpr h] with x hx hy he
  simp_rw [he,← sum_div,sum_add_distrib]
  linarith

/-- Use a single rotation for the four linear moments of the half-sum. The total pointwise
budget for the half-sum and half-difference is at most one. -/
theorem pair_bound {u v : Fin 4 → L (4+n)} (hu : ball u) (hv : ball v) :
    ∑ i, pair (u i) (v i) ≤ 171*Real.pi/640 := by
  let a := fun i => plus (u i) (v i)
  let b := fun i => minus (u i) (v i)
  have h := polar_ball hu hv
  have hab (i : Fin 4) : small (a i) ∧ small (b i) := by
    have hi : ∀ᵐ x ∂gauss (4+n), (a i x)^2 + (b i x)^2 ≤ 1 := by
      filter_upwards [h] with x hx
      exact (single_le_sum (f := fun j => (a j x)^2 + (b j x)^2)
        (fun _ _ => by positivity) (mem_univ i)).trans hx
    constructor
    · filter_upwards [hi] with x hx
      nlinarith [sq_abs (a i x),sq_nonneg (b i x)]
    · filter_upwards [hi] with x hx
      nlinarith [sq_abs (b i x),sq_nonneg (a i x)]
  obtain ⟨f,hf⟩ := rotate (show 4 ≤ 4+n by omega) (fun i => M _ (a i))
  have h1 (i : Fin 4) := bill_int f (hab i).1
  have h2 (i : Fin 4) := bill_int f (hab i).2
  have hi (i : Fin 4) (_ : i ∈ univ) := (h1 i).fun_add (h2 i)
  calc
    _ ≤ ∑ i, ∫ x, bill f (a i) x + bill f (b i) x ∂gauss (4+n) := by
      apply sum_le_sum
      intro i _
      rw [integral_add (h1 i) (h2 i)]
      exact (polar_pair _ _).trans (add_le_add (first_bill f (hab i).1 (hf i))
        (proj_bill f (hab i).2))
    _ ≤ ∫ x, price f x ∂gauss (4+n) := by
      rw [← integral_finsetSum _ hi]
      apply integral_mono_ae (integrable_finsetSum _ hi) (price_int f)
      filter_upwards [h] with x hx
      simp only [bill,← mul_add,← mul_sum]
      exact mul_le_of_le_one_right (price_nn f x) hx
    _ = _ := price_mean f

def matrix (p : Fin m → L n) : Mat m m := fun i j => pair (p i) (p j)

def step (p : Fin m → L n) (u : Fin m → Vec d) (k : Fin d) : L n :=
  ∑ i, u i k • p i

theorem pair_step (p : Fin m → L n) (u v : Fin m → Vec d) (k : Fin d) :
    pair (step p u k) (step p v k) =
      ∑ i, ∑ j, pair (p i) (p j) * (u i k * v j k) := by
  simp only [pair,step,map_sum,map_smul,sum_inner,inner_sum,real_inner_smul_left,
    real_inner_smul_right,mul_sum,← sum_sub_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem matrix_score (p : Fin m → L n) (u v : Fin m → Vec d) :
    score (matrix p) u v = ∑ k, pair (step p u k) (step p v k) := by
  simp only [score,PiLp.inner_apply,Real.inner_apply,mul_sum,pair_step,matrix]
  rw [sum_comm (s := (univ : Finset (Fin d))) (t := (univ : Finset (Fin m)))]
  exact sum_congr rfl fun _ _ => sum_comm

theorem step_eval (p : Fin m → L n) (u : Fin m → Vec d) :
    ∀ᵐ x ∂gauss n, ∀ k, step p u k x = ∑ i, u i k * p i x := by
  apply ae_all_iff.mpr
  intro k
  have h (i : Fin m) := Lp.coeFn_smul (u i k) (p i)
  filter_upwards [Lp.coeFn_finsetSum univ (fun i => u i k • p i),ae_all_iff.mpr h] with x hx he
  unfold step
  rw [hx]
  have heval (g : Fin m → Vec n → ℝ) : (∑ i, g i) x = ∑ i, g i x := Finset.sum_apply x univ g
  rw [heval]
  exact sum_congr rfl fun i _ => by rw [he,Pi.smul_apply,smul_eq_mul]

theorem matrix_lower (p : Fin m → L n) (u : Fin m → Vec n) (hu : ∀ i, ‖u i‖ = 1)
    (hs : ∀ᵐ x ∂gauss n, ∑ i, (step p u i x)^2 = 1) :
    (1+eps)*(∑ i, ‖M n (step p u i)‖^2)-eps ≤ Q n (matrix p) := by
  have h : (∑ i, ‖step p u i‖^2) = 1 := by
    have he (i : Fin n) : ‖step p u i‖^2 = ∫ x, (step p u i x)^2 ∂gauss n := by
      rw [← real_inner_self_eq_norm_sq,inner_int _ _ (.refl _ _) (.refl _ _)]
      simp only [pow_two]
    simp_rw [he]
    rw [← integral_finsetSum _ (fun i _ => (Lp.memLp (step p u i)).integrable_sq),
      integral_congr_ae (g := fun _ => 1) hs]
    simp
  apply le_trans _ (score_le_Q (matrix p) (fun i => (hu i).le) (fun i => (hu i).le))
  rw [matrix_score]
  have hb := sum_le_sum (s := univ) fun i _ => bessel (step p u i)
  rw [sum_add_distrib,h] at hb
  simp only [pair,real_inner_self_eq_norm_sq,sum_sub_distrib,← mul_sum]
  unfold eps
  linarith
end Grothendieck.Cubic
