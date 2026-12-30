module

public import Grothendieck.DavieReeds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
noncomputable section
open MeasureTheory Finset Set
namespace Grothendieck

theorem J_four : J 4 (fun _ => 1) = 2 := by
  have h := J_pow (show 0 < 4 by decide) 0
  norm_num [Real.Gamma_nat_eq_factorial] at h
  exact h

theorem mean_four :
    (∫ x, ‖x‖ ∂gauss 4) = 3/2 * √(Real.pi/2) := by
  have h := gauss_radial (show 0 < 4 by decide) (fun r => r^1)
  rw [J_four,J_pow (by decide)] at h
  rw [show -((↑(4:ℕ):ℝ)+↑(1:ℕ))/2 = -(1/2) + (-2) by norm_num,
    Real.rpow_add (by norm_num),Real.rpow_neg (by norm_num),← Real.sqrt_eq_rpow,
    show ((↑(4:ℕ):ℝ)+↑(1:ℕ))/2 = (1/2+1)+1 by norm_num,Real.Gamma_add_one (by norm_num),
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq] at h
  norm_num at h
  rw [Real.sqrt_div Real.pi_pos.le]
  have hp := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  apply mul_right_cancel₀ (show √2 ≠ 0 by positivity)
  rw [mul_assoc,div_mul_cancel₀ _ (by positivity : √2 ≠ 0)]
  linear_combination √2/2 * h + 3/4 * √Real.pi * hp

namespace FS
def s : ℝ := 32/25
def t : ℝ := 46063/100000
def l := t*s/2
def cut (j : ℕ) (x : Vec 4) := if ‖x‖ ≤ s then ‖x‖^j else 0
def T (j : ℕ) := ∫ x, cut j x ∂gauss 4

theorem cut_int (j : ℕ) : Integrable (cut j) (gauss 4) :=
  (gauss_pow 4 j).indicator (measurableSet_le measurable_norm measurable_const)

theorem T_integral (j : ℕ) :
    2*T j = ∫ r in (0:ℝ)..s, r^(3+j) * Real.exp (-(1/2)*r^2) := by
  have h := gauss_radial (show 0 < 4 by decide) (fun r => if r ≤ s then r^j else 0)
  rw [J_four] at h
  apply h.trans
  rw [J,intervalIntegral.integral_of_le (by norm_num [s] : 0 ≤ s),← Ioi_inter_Iic,
    ← setIntegral_indicator measurableSet_Iic]
  apply integral_congr_ae
  filter_upwards with r
  simp only [indicator,Set.mem_Iic,pow_add]
  split <;> norm_num ; ring

def P (r : ℝ) := ∑ i ∈ range 10, (-(1/2)*r^2)^i / i.factorial
def approx (k : ℕ) := ∑ i ∈ range 10,
    (-(1/2):ℝ)^i / i.factorial * (s^(k+2*i+1) / (k+2*(i:ℝ)+1))

theorem P_int (k : ℕ) : (∫ r in (0:ℝ)..s, r^k * P r) = approx k := by
  let f (i : ℕ) (r : ℝ) := (-(1/2):ℝ)^i / i.factorial * r^(k+2*i)
  have he (r : ℝ) : r^k * P r = ∑ i ∈ range 10, f i r := by
    rw [P,mul_sum]
    exact sum_congr rfl fun i _ => by simp only [f,mul_pow,pow_add,pow_mul]; ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (show Continuous (f i) by unfold f; fun_prop).intervalIntegrable _ _)]
  apply sum_congr rfl
  intro i _
  unfold f
  rw [intervalIntegral.integral_const_mul,integral_pow]
  simp

theorem P_bound {r : ℝ} (h : r ∈ Icc (0:ℝ) s) :
    |Real.exp (-(1/2)*r^2) - P r| ≤ 1/2000000 := by
  have hr : |-(1/2)*r^2| ≤ 1 := by
    rw [abs_le]
    have ht := pow_le_pow_left₀ h.1 h.2 2
    unfold s at ht
    constructor <;> nlinarith
  apply (Real.exp_bound hr (show 0 < 10 by decide)).trans
  have hp := pow_le_pow_left₀ (abs_nonneg _) hr 10
  norm_num [Nat.factorial] at hp ⊢
  linarith

theorem T_error (j : ℕ) :
    |2*T j - approx (3+j)| ≤ 1/2000000 * (s^(3+j+1)/(↑(3+j:ℕ)+1)) := by
  let k := 3+j
  let g (r : ℝ) := r^k * Real.exp (-(1/2)*r^2)
  let f (r : ℝ) := r^k * P r
  have hi : Continuous g := by unfold g; fun_prop
  have hj : Continuous f := by unfold f P; fun_prop
  have hk : Continuous (fun r : ℝ => 1/2000000*r^k) := by fun_prop
  rw [T_integral,← P_int]
  change |(∫ r in (0:ℝ)..s, g r) - ∫ r in (0:ℝ)..s, f r| ≤ _
  rw [← intervalIntegral.integral_sub (hi.intervalIntegrable _ _) (hj.intervalIntegrable _ _)]
  have he : (∫ r in (0:ℝ)..s, 1/2000000*r^k) =
      1/2000000 * (s^(3+j+1)/(↑(3+j:ℕ)+1)) := by
    rw [intervalIntegral.integral_const_mul,integral_pow]
    simp [k]
  rw [← he]
  apply le_trans (intervalIntegral.abs_integral_le_integral_abs (by norm_num [s] : 0 ≤ s))
  apply intervalIntegral.integral_mono_on (by norm_num [s])
    ((show Continuous (fun r => |g r-f r|) by fun_prop).intervalIntegrable _ _)
    (hk.intervalIntegrable _ _)
  intro r hr
  unfold f g
  rw [← mul_sub,abs_mul,abs_of_nonneg (pow_nonneg hr.1 _),mul_comm (1/2000000:ℝ)]
  exact mul_le_mul_of_nonneg_left (P_bound hr) (pow_nonneg hr.1 _)

theorem T_zero : 2*T 0 ≤ 396252/1000000 := by
  have h := (abs_le.mp (T_error 0)).2
  norm_num [approx,s,sum_range_succ,Nat.factorial] at h
  linarith

theorem T_one : 388900/1000000 ≤ 2*T 1 := by
  have h := (abs_le.mp (T_error 1)).1
  norm_num [approx,s,sum_range_succ,Nat.factorial] at h
  linarith

theorem T_two : 2*T 2 ≤ 401785/1000000 := by
  have h := (abs_le.mp (T_error 2)).2
  norm_num [approx,s,sum_range_succ,Nat.factorial] at h
  linarith

theorem mean_bound : (∫ x, ‖x‖ ∂gauss 4) ≤ 1879972/1000000 := by
  rw [mean_four]
  have hs := Real.sqrt_le_iff.mpr (show (0:ℝ) ≤ 1879972/1500000 ∧
    Real.pi / 2 ≤ (1879972/1500000)^2 from ⟨by norm_num,by linarith [Real.pi_lt_d6]⟩)
  linarith
end FS
end Grothendieck
