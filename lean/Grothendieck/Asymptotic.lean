module

public import Grothendieck.RadialLaw

@[expose] public section
noncomputable section
open MeasureTheory Filter Asymptotics
open scoped ENNReal
namespace Grothendieck
variable {n : ℕ} {x u a v t l : ℝ}

theorem gauss_sixth (hn : 0 < n) :
    (∫ x, ‖x‖^6 ∂gauss n) = ((n:ℝ)+4)*(((n:ℝ)+2)*n) := by
  simpa [gauss_fourth hn] using gauss_recurrence hn 4

theorem sqrt_poly (s : ℝ) (hs : 0 ≤ s) :
    s ≤ 5/16 + 15/16*s^2 + (-5/16)*s^4 + 1/16*s^6 := by
  have hp : 0 ≤ (s-1)^4*(s^2+4*s+5) := by positivity
  linarith

def mcoef (u : ℝ) := 1-u/4+u^2/2

theorem mean_upper (hn : 0 < n) :
    (∫ x, ‖x‖ ∂gauss n) / √n ≤ mcoef (1/n) := by
  have hp : (0:ℝ) < n := by positivity
  have h₂ := (gauss_pow n 2).const_mul (15/16/(n:ℝ))
  have h₄ := (gauss_pow n 4).const_mul (-5/16/(n:ℝ)^2)
  have h₆ := (gauss_pow n 6).const_mul (1/16/(n:ℝ)^3)
  have h₀ := integrable_const (μ := gauss n) (5/16:ℝ)
  have h := integral_mono ((iso_gauss n).first.div_const (√n))
    (((h₀.fun_add h₂).fun_add h₄).fun_add h₆) (by
      intro x
      have h := sqrt_poly (‖x‖/√n) (by positivity)
      rw [show (‖x‖/√n)^6 = ((‖x‖/√n)^2)^3 by ring,
          show (‖x‖/√n)^4 = ((‖x‖/√n)^2)^2 by ring,div_pow,Real.sq_sqrt hp.le] at h
      apply h.trans
      apply le_of_eq
      ring)
  rw [integral_div, integral_add ((h₀.fun_add h₂).fun_add h₄) h₆,integral_add (h₀.fun_add h₂) h₄,
    integral_add h₀ h₂,integral_const,integral_const_mul,integral_const_mul,integral_const_mul,
    gauss_second hn,gauss_fourth hn,gauss_sixth hn,probReal_univ,one_smul] at h
  apply h.trans
  unfold mcoef
  apply le_of_eq
  field_simp
  ring

theorem stationary_of_mean (hl : 0 < l) (ht : 0 < t)
    (hm : (∫ x, ‖x‖ ∂gauss n) ≤ n*t) :
    (∫ x, ‖x‖^2 / max (2*l) (t*‖x‖) ∂gauss n) ≤ n := by
  have hp (r : ℝ) : 0 < max (2*l) r := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have he (x : Vec n) : ‖x‖^2 / max (2*l) (t*‖x‖) ≤ ‖x‖/t := by
    rw [div_le_div_iff₀ (hp _) ht]
    exact (show ‖x‖^2*t = ‖x‖*(t*‖x‖) by ring).le.trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))
  have hi := (iso_gauss n).first.div_const t
  have hi' := hi.mono_nonneg
    (show AEStronglyMeasurable (fun x => ‖x‖^2 / max (2*l) (t*‖x‖)) (gauss n) from (Measurable.aestronglyMeasurable (by fun_prop)))
    (.of_forall fun _ => div_nonneg (sq_nonneg _) (hp _).le) (.of_forall he)
  apply (integral_mono hi' hi he).trans
  rw [integral_div]
  exact (div_le_iff₀ ht).mpr hm

theorem chernoff (hx : 0 < x) (hv : 0 ≤ v) (hv' : 8*Real.log x ≤ x*v^2) :
    Real.exp (x*v*(1-v)/2) * (1+v)^(-(x/2)) ≤ (1/x)^2 := by
  have hlog : v*(1-v) + v^2/2 ≤ Real.log (1+v) := by
    apply le_trans _ (Real.le_log_one_add_of_nonneg hv)
    rw [le_div_iff₀ (by positivity : 0 < v+2)]
    linarith [show 0 ≤ v^3 by positivity]
  rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add,
    show (1/x)^2 = Real.exp (-(2*Real.log x)) by
      rw [Real.exp_neg,two_mul,Real.exp_add,Real.exp_log hx]; ring]
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left hlog hx.le]

theorem cap_major (hr : 0 ≤ x) (ht : 0 < t) (hl : 2*l ≤ 1) (hv : 0 ≤ v)
    {d : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ a) (ha' : a ≤ 1/2) (he : v = 3*a/2)
    (hs : 2*l ≤ t*((1-a)*√d)) :
    max l (t*x-l) ≤ t*x-l + Real.exp (d*v*(1-v)/2) * Real.exp (-(v/2)*x^2) := by
  apply max_le
  · by_cases hh : 2*l ≤ t*x
    · linarith [mul_pos (Real.exp_pos (d*v*(1-v)/2)) (Real.exp_pos (-(v/2)*x^2))]
    have hr' : x ≤ (1-a)*√d := le_of_mul_le_mul_left ((le_of_not_ge hh).trans hs) ht
    have hq := pow_le_pow_left₀ hr hr' 2
    rw [mul_pow,Real.sq_sqrt hd] at hq
    have hp : x^2 ≤ d*(1-v) := hq.trans (by
      rw [mul_comm,he]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hd)
    rw [← Real.exp_add]
    have he' : 1 ≤ Real.exp (d*v*(1-v)/2 + -(v/2)*x^2) :=
      Real.one_le_exp_iff.mpr (by linarith [mul_le_mul_of_nonneg_left hp hv])
    linarith [mul_nonneg ht.le hr]
  · exact le_add_of_nonneg_right (by positivity)

theorem cap_estimate (hn : 0 < n) (hu : u = 1/n) (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (ha₂ : 8*Real.log n ≤ (n:ℝ)*(3*a/2)^2)
    (ht : 0 < t) (he : t = mcoef u / √n) (hl : 2*l ≤ 1)
    (hs : 2*l ≤ t*((1-a)*√n)) :
    (∫ x, max l (t*‖x‖-l) ∂gauss n) ≤ mcoef u ^ 2 - l + u^2 := by
  let v := 3*a/2
  have hv : 0 ≤ v := by unfold v; positivity
  have hi := ((iso_gauss n).first.const_mul t).sub (integrable_const l)
  have hj := (laplace_int n hv).const_mul (Real.exp ((n:ℝ)*v*(1-v)/2))
  have h := integral_mono ((integrable_const l).sup hi) (hi.add hj)
    (fun x => cap_major (norm_nonneg x) ht hl hv (Nat.cast_nonneg n) ha ha' rfl hs)
  simp only [Pi.sup_apply, Pi.add_apply,Pi.sub_apply] at h
  rw [integral_add (by exact hi : Integrable (fun x => t*‖x‖-l) (gauss n)) hj,
    integral_sub ((iso_gauss n).first.const_mul t) (integrable_const _),
    integral_const_mul,integral_const,probReal_univ,one_smul,integral_const_mul,laplace n hv] at h
  apply h.trans
  rw [hu] at *
  refine add_le_add (sub_le_sub ?_ le_rfl) (chernoff (by positivity) hv ha₂)
  rw [he,div_mul_eq_mul_div, mul_div_assoc,pow_two]
  exact mul_le_mul_of_nonneg_left (mean_upper hn) (by
    have := (div_pos_iff_of_pos_right (show 0 < √n by positivity)).mp (he ▸ ht)
    exact this.le)


theorem ratio_estimate {C : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/10) (ha : 5*u ≤ a)
    (ha' : a ≤ 1/2) (hl : l = (1-a-u/4)/2) (hc : 0 < C)
    (hc' : C ≤ mcoef u ^ 2 - l + u^2) :
    1 + u*(1-2*a) ≤ (1-l)/C := by
  have hm : mcoef u ^ 2 + u^2 ≤ 1-u/2+17/8*u^2 := by
    unfold mcoef
    linarith [mul_nonneg (show 0 ≤ u^3 by positivity) (show 0 ≤ 1-u by linarith),sq_nonneg u]
  have hle : C ≤ 1-l := by nlinarith
  rw [le_div_iff₀ hc,add_mul,one_mul]
  have ht := mul_le_mul_of_nonneg_left hle
    (mul_nonneg hu (show 0 ≤ 1-2*a by linarith))
  apply (add_le_add le_rfl ht).trans
  subst l
  linarith [mul_nonneg hu (sub_nonneg.mpr ha),sq_nonneg u,
    mul_nonneg hu (sq_nonneg a),mul_nonneg (sq_nonneg u) (show 0 ≤ a by linarith)]

theorem asymptotic_large (hn : 0 < n) (hu : u = 1/n) (hu' : u ≤ 1/10)
    (ha : 5*u ≤ a) (ha' : a ≤ 1/2) (ha₂ : 8*Real.log n ≤ (n:ℝ)*(3*a/2)^2) :
    ENNReal.ofReal (1+u*(1-2*a)) ≤ KG_inf n := by
  have hp : (0:ℝ) < n := by positivity
  have hu₀ : 0 < u := hu.symm ▸ (by positivity : (0:ℝ) < 1/n)
  have ha₀ : 0 ≤ a := by linarith
  let l := (1-a-u/4)/2
  let t := mcoef u / √n
  have hl : 0 < l := by unfold l; linarith
  have hl' : 2*l ≤ 1 := by unfold l; linarith
  have hm : 0 < mcoef u := by unfold mcoef; nlinarith
  have ht : 0 < t := by unfold t; positivity
  have hs : 2*l ≤ t*((1-a)*√n) := by
    unfold t l mcoef
    rw [div_mul_eq_mul_div,← mul_assoc, mul_div_cancel_right₀ _ (by positivity : √n ≠ 0)]
    linarith [mul_nonneg ha₀ hu₀.le,mul_nonneg (sq_nonneg u) (show 0 ≤ 1-a by linarith)]
  have hmean : (∫ x, ‖x‖ ∂gauss n) ≤ n*t := by
    have h := (div_le_iff₀ (by positivity : 0 < √n)).mp (mean_upper hn)
    rw [← hu] at h
    apply h.trans
    unfold t
    rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < √n),mul_assoc,
      ← pow_two,Real.sq_sqrt hp.le,mul_comm]
  have hi := davie_reeds_inf hn ht hl (by linarith) (stationary_of_mean hl ht hmean)
  apply le_trans _ hi
  apply ENNReal.ofReal_le_ofReal
  apply ratio_estimate hu₀.le hu' ha ha' rfl _ (cap_estimate hn hu ha₀ ha' ha₂ ht rfl hl' hs)
  have hb := integral_mono (integrable_const l)
    ((integrable_const l).sup (((iso_gauss n).first.const_mul t).sub (integrable_const l)))
    (fun _ => le_max_left _ _)
  rw [integral_const,probReal_univ,one_smul] at hb
  exact hl.trans_le hb

theorem KG_inf_asymptotic (n : ℕ) (hn : 2 ≤ n) :
    ENNReal.ofReal (1 + 1 / (n : ℝ) - 4 * Real.sqrt (Real.log n) / ((n : ℝ) * Real.sqrt n)) ≤
      KG_inf n := by
  have h₂ : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hlog : 2/3 ≤ Real.log n := by
    apply le_trans _ (Real.log_le_log (by norm_num : (0:ℝ)<2) h₂)
    convert Real.le_log_one_add_of_nonneg (show (0:ℝ) ≤ 1 by norm_num) using 1 <;> norm_num
  have h₀ : 0 ≤ Real.log n := by linarith
  let a := 2*√(Real.log n)/√n
  have ha : 0 ≤ a := by unfold a; positivity
  have he : (n:ℝ)*a^2 = 4*Real.log n := by
    unfold a
    rw [div_pow,mul_pow,Real.sq_sqrt h₀,Real.sq_sqrt hp.le,mul_div_cancel₀ _ hp.ne']
    ring
  rw [show 1 + 1 / (n:ℝ) - 4 * √(Real.log n) / (n * √n) =
      1 + 1/(n:ℝ)*(1-2*a) by unfold a; ring]
  by_cases hh : a ≤ 1/2
  · have hx : (10:ℝ) ≤ n := by
      linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hh 2) hp.le]
    apply asymptotic_large (by omega) rfl ((div_le_iff₀ hp).mpr (by linarith)) _ hh
    · linarith
    · rw [← mul_div_assoc,div_le_iff₀ hp]
      have he' : (a*(n:ℝ))^2 = 4*Real.log n*n := by rw [← he]; ring
      nlinarith [mul_le_mul_of_nonneg_right hlog hp.le,mul_nonneg ha hp.le]
  · apply le_trans _ (le_iSup (fun d => ENNReal.ofReal (KG d n)) 1)
    apply ENNReal.ofReal_le_ofReal
    apply le_trans _ (one_le_KG (by decide) (by omega))
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))

theorem deficit_isBigO :
    deficit =O[Filter.atTop] fun n : ℕ => Real.sqrt (Real.log n) / ((n : ℝ) * Real.sqrt n) := by
  apply Asymptotics.IsBigO.of_bound 4
  filter_upwards [eventually_ge_atTop 2] with n hn
  let b := √(Real.log n) / ((n:ℝ)*√n)
  have hb : 0 ≤ b := by unfold b; positivity
  have h := KG_inf_asymptotic n hn
  rw [mul_div_assoc, ENNReal.ofReal_sub _ (mul_nonneg (by norm_num) hb),
    tsub_le_iff_right] at h
  have h' : ENNReal.ofReal (1 + 1/(n:ℝ)) - KG_inf n ≤ ENNReal.ofReal (4*b) := by
    exact tsub_le_iff_right.mpr (by rwa [add_comm _ (KG_inf n)])
  change ‖deficit n‖ ≤ 4*‖b‖
  rw [deficit,Real.norm_of_nonneg ENNReal.toReal_nonneg,Real.norm_of_nonneg hb]
  simpa only [ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hb)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h'
end Grothendieck
