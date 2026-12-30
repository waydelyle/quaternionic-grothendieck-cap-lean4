module

public import Grothendieck.Split

@[expose] public section
noncomputable section
open MeasureTheory Finset
open scoped RealInnerProductSpace
namespace Grothendieck.Cubic
variable {n : ℕ}

def trial (u x : Vec n) := (6-rad 4 x ^ 2)/12*⟪u,x⟫
def cost (u x : Vec n) :=
  eps * trial u x^2 + (7/10 + rad 4 x^2/20)/(α*rad 4 x)*⟪u,x⟫^2

theorem head_lin {u : Vec (4+n)} (hu : Supported 4 u) (x : Vec (4+n)) :
    ⟪u,x⟫ = ⟪front u,front x⟫ := by
  have he : back u = 0 := by
    ext i
    exact hu _ (by simp)
  have h := inner_join u (front x) (back x)
  rw [join_split,he,inner_zero_left,add_zero] at h
  exact h

theorem head_norm {u : Vec (4+n)} (hu : Supported 4 u) : ‖u‖^2 = ‖front u‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using head_lin hu u

/-- Polarization of ridge Wick polynomials puts the trial function in exact degree three. -/
theorem third_trial {u : Vec (4+n)} (hu : Supported 4 u) : Third (trial u) := by
  let e (i : Fin 4) : Vec (4+n) := EuclideanSpace.single (i.castAdd n) 1
  let L (i : Fin 4) (x : Vec (4+n)) :=
    wick (u+e i) x + wick (u-e i) x + (-2)*wick u x
  have hl (i : Fin 4) : Third (L i) :=
    ((Third.ridge _).add (Third.ridge _)).add ((Third.ridge _).scale _)
  have he (i : Fin 4) (x : Vec (4+n)) :
      L i x = 6*⟪u,x⟫*((front x i)^2-1) - 12*(front u i*front x i) := by
    have hi (v : Vec (4+n)) : ⟪e i,v⟫ = front v i := by
      simp [e,EuclideanSpace.inner_single_left,front]
    simp only [L,wick,inner_add_left,inner_sub_left,norm_add_sq_real,norm_sub_sq_real,
      ← real_inner_comm u (e i),hi,show ‖e i‖ = 1 by simp [e]]
    ring
  have hr (x : Vec (4+n)) : ‖front x‖^2 = rad 4 x ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq,rad_sq_prefix (by omega)]
    rfl
  have hs := (third_sum univ hl).scale (-1/72)
  convert hs using 1
  funext x
  simp only [he,sum_sub_distrib,← mul_sum,← EuclideanSpace.real_norm_sq_eq,hr,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h := head_lin hu x
  conv_rhs at h => rw [PiLp.inner_apply]
  simp only [Real.inner_apply] at h
  rw [trial]
  norm_num
  rw [h]
  ring

def weight (r : ℝ) := eps*((6-r^2)/12)^2 + (7/10+r^2/20)/(α*r)

theorem weight_mean : (∫ y, weight ‖y‖ * ‖y‖^2 ∂gauss 4) = 4 := by
  have ha := alpha_pos
  have he (r : ℝ) : weight r * r^2 =
      (eps/144)*(36*r^2 - 12*r^4+r^6) + G r/α^2 := by
    by_cases h : r = 0
    · simp [h,G]
    unfold weight G
    field_simp
    ring
  have hG : Integrable (fun x => G ‖x‖) (gauss 4) :=
    .of_integral_ne_zero (by rw [G_mean]; positivity)
  have hi : Integrable (fun x => 36*‖x‖^2 - 12*‖x‖^4) (gauss 4) :=
    ((gauss_pow _ _).const_mul _).sub ((gauss_pow _ _).const_mul _)
  simp_rw [he]
  rw [integral_add ((hi.fun_add (gauss_pow 4 6)).const_mul _) (hG.div_const _),
    integral_const_mul,integral_div,G_mean,integral_add hi (gauss_pow 4 6),
    integral_sub ((gauss_pow _ _).const_mul _) ((gauss_pow _ _).const_mul _),
    integral_const_mul,integral_const_mul,gauss_recurrence (k := 4) (by decide),
    gauss_second (by decide),gauss_fourth (by decide)]
  unfold α eps
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  push_cast
  field_simp
  ring

theorem cost_mean {u : Vec (4+n)} (hu : Supported 4 u) :
    (∫ x, cost u x ∂gauss (4+n)) = ‖u‖^2 := by
  have h : Hom 2 (fun y => ⟪front u,y⟫^2) :=
    ⟨by fun_prop,fun r y => by rw [real_inner_smul_right,mul_pow]⟩
  have h' := h.moment
  rw [lin_second,gauss_second (by decide)] at h'
  let f (y : V) := weight ‖y‖ * ⟪front u,y⟫^2
  have hp := (measurePreserving_fst (μ := gauss 4) (ν := gauss n)).comp (gauss_split 4 n)
  have he (x : Vec (4+n)) : cost u x = f (front x) := by
    have hr : rad 4 x = ‖front x‖ := by
      apply (sq_eq_sq₀ (show 0 ≤ rad 4 x from Real.sqrt_nonneg _) (norm_nonneg _)).mp
      rw [rad_sq_prefix (by omega),EuclideanSpace.real_norm_sq_eq]
      rfl
    unfold cost trial f weight
    rw [head_lin hu,hr]
    ring
  have hm : Measurable f := by unfold f weight; fun_prop
  calc
    _ = ∫ y, f y ∂gauss 4 := by
      conv_rhs => rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
      exact integral_congr_ae (.of_forall he)
    _ = ‖u‖^2 := by
      unfold f
      rw [h.integral,weight_mean,head_norm hu]
      simpa using h'.symm

theorem cost_int {u : Vec (4+n)} (hu : Supported 4 u) :
    Integrable (cost u) (gauss (4+n)) := by
  by_cases h : u = 0
  · subst u; unfold cost trial; simp
  exact .of_integral_ne_zero (by rw [cost_mean hu]; positivity)

theorem square_bound (r L a : ℝ) (hr : 0 ≤ r) :
    2*L*a - eps*(2*((6-r^2)/12*L)*a) ≤ G r*a^2 + (7/10+r^2/20)/(α*r)*L^2 ∨ r = 0 := by
  rcases hr.eq_or_lt with h|h
  · exact Or.inr h.symm
  left
  have ha := alpha_pos
  have hs := mul_nonneg (by positivity : 0 ≤ 7/10+r^2/20) (sq_nonneg (α*r*a-L))
  unfold G eps
  field_simp
  linarith

theorem trial_bound {u : Vec (4+n)} (hu : Supported 4 u) (x : Vec (4+n)) (a : ℝ) :
    2*⟪u,x⟫*a - eps*(2*trial u x*a-trial u x^2) ≤ G (rad 4 x)*a^2 + cost u x := by
  rcases square_bound (rad 4 x) ⟪u,x⟫ a (Real.sqrt_nonneg _) with h|h
  · unfold cost trial
    linarith
  · have hz : front x = 0 := by
      apply norm_eq_zero.mp
      apply sq_eq_zero_iff.mp
      rw [← show rad 4 x ^ 2 = ‖front x‖^2 by
        rw [rad_sq_prefix (by omega),EuclideanSpace.real_norm_sq_eq]; rfl,h]
      simp
    simp [trial,cost,h,head_lin hu,hz,G]
end Grothendieck.Cubic
