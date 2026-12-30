module

public import Grothendieck.ChiFour
public import Grothendieck.CubicMatrices

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Grothendieck.Cubic

def α : ℝ := 3/8 * √(Real.pi/2)
def eps : ℝ := 3/5
def G (r : ℝ) := α*r*(7/10+r^2/20)
def W (r : ℝ) := 12/(5054*α*r) * (361-24*r^2+r^4)

theorem alpha_pos : 0 < α := by unfold α; positivity

theorem G_pos {r : ℝ} (hr : 0 < r) : 0 < G r := by
  have := alpha_pos
  unfold G
  positivity

/-- Quadratic majorant of the reciprocal centered at squared radius five. -/
theorem W_major {r : ℝ} (hr : 0 < r) : eps/G r ≤ W r := by
  rw [div_le_iff₀ (G_pos hr)]
  have h := alpha_pos
  have he : W r * G r - eps = 3*(r^2)*(r^2-5)^2/25270 := by
    unfold G W eps
    field_simp
    ring
  apply sub_nonneg.mp
  rw [he]
  positivity

theorem W_nonneg (r : ℝ) (hr : 0 ≤ r) : 0 ≤ W r := by
  rcases hr.eq_or_lt with h|h
  · simp [← h,W]
  exact (div_nonneg (by norm_num [eps]) (G_pos h).le).trans (W_major h)

theorem J_three : J 3 (fun _ => 1) = (8/3)*α := by
  have h := gauss_radial (show 0 < 4 by decide) id
  rw [J_four] at h
  simp only [id_eq,mean_four] at h
  have h' : J 4 id = J 3 (fun r => r^2) := by
    unfold J
    apply integral_congr_ae
    filter_upwards with r
    norm_num
    ring
  rw [h',← gauss_radial (by decide),gauss_second (by decide)] at h
  unfold α
  norm_num at h ⊢
  linarith

def m (k : ℕ) := ∫ x, ‖x‖^k ∂gauss 3

theorem m_succ (k : ℕ) : m (k+2) = (3+(k:ℝ))*m k := by
  simpa [m] using gauss_recurrence (show 0 < 3 by decide) k

theorem J_weight (k : ℕ) :
    J 4 (fun r => W r * r^k) =
    12/(5054*α) * J 3 (fun r => 361*r^k - 24*r^(k+2) + r^(k+4)) := by
  unfold J
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr' : 0 < r := hr
  have := alpha_pos
  unfold W
  norm_num
  field_simp
  ring

theorem W_moment (k : ℕ) :
    (∫ x, W ‖x‖ * ‖x‖^k ∂gauss 4) = 16/5054*(361*m k-24*m (k+2)+m (k+4)) := by
  have h := gauss_radial (show 0 < 4 by decide) (fun r => W r * r^k)
  have hi : Integrable (fun x => 361*‖x‖^k - 24*‖x‖^(k+2)) (gauss 3) :=
    ((gauss_pow _ _).const_mul _).sub ((gauss_pow _ _).const_mul _)
  rw [J_four,J_weight,← gauss_radial (by decide),J_three,integral_add hi (gauss_pow 3 (k+4)),
    integral_sub ((gauss_pow _ _).const_mul _) ((gauss_pow _ _).const_mul _),
    integral_const_mul,integral_const_mul] at h
  have ha := alpha_pos
  change 2 * _ = 12/(5054*α) * (8/3*α * (361*m k-24*m (k+2)+m (k+4))) at h
  rw [show 12/(5054*α) * (8/3*α * (361*m k-24*m (k+2)+m (k+4))) =
    2*(16/5054*(361*m k-24*m (k+2)+m (k+4))) by field_simp; ring] at h
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) h

theorem W_table :
    (∫ x, W ‖x‖ ∂gauss 4) = 128/133 ∧
    (∫ x, W ‖x‖ * ‖x‖^2 ∂gauss 4) = 6624/2527 ∧
    (∫ x, W ‖x‖ * ‖x‖^4 ∂gauss 4) = 30720/2527 ∧
    (∫ x, W ‖x‖ * ‖x‖^6 ∂gauss 4) = 29280/361 := by
  have h0 : m 0 = 1 := by simp [m]
  have h2 : m 2 = 3 := by simpa [h0] using m_succ 0
  have h4 : m 4 = 15 := (m_succ 2).trans (by norm_num [h2])
  have h6 : m 6 = 105 := (m_succ 4).trans (by norm_num [h4])
  have h8 : m 8 = 945 := (m_succ 6).trans (by norm_num [h6])
  have h10 : m 10 = 10395 := (m_succ 8).trans (by norm_num [h8])
  have hw := W_moment 0
  norm_num [h0,h2,h4] at hw
  norm_num [W_moment,hw,h2,h4,h6,h8,h10]

theorem G_mean : (∫ x, G ‖x‖ ∂gauss 4) = 171*Real.pi/640 := by
  have h3 := gauss_recurrence (show 0 < 4 by decide) 1
  norm_num [mean_four] at h3
  rw [← Real.sqrt_div Real.pi_pos.le] at h3
  have he (r : ℝ) : G r = (α*7/10)*r + (α/20)*r^3 := by unfold G; ring
  simp_rw [he]
  rw [integral_add ((iso_gauss 4).first.const_mul _) ((gauss_pow 4 3).const_mul _),
    integral_const_mul,integral_const_mul,mean_four,h3]
  unfold α
  linear_combination 171/320 * Real.sq_sqrt (show 0 ≤ Real.pi/2 by positivity)
end Grothendieck.Cubic
