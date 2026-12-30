module

public import Grothendieck.Projection

@[expose] public section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Grothendieck.Cubic
variable {n : ℕ}

abbrev Rot (n : ℕ) := Vec n ≃ₗᵢ[ℝ] Vec n

theorem change_rot (f : Rot n) {H : Vec n → ℝ} (hi : Integrable H (gauss n)) :
    (∫ x, H (f x) ∂gauss n) = ∫ x, H x ∂gauss n := by
  conv_rhs => rw [← (iso_gauss n).inv f,integral_map f.continuous.measurable.aemeasurable
    (by rw [(iso_gauss n).inv f]; exact hi.aestronglyMeasurable)]

theorem int_rot (f : Rot n) {H : Vec n → ℝ} (hi : Integrable H (gauss n)) :
    Integrable (fun x => H (f x)) (gauss n) :=
  (show MeasurePreserving f (gauss n) (gauss n) from
    ⟨f.continuous.measurable,(iso_gauss n).inv f⟩).integrable_comp_of_integrable hi

def price (f : Rot n) (x : Vec n) := G (rad 4 (f x))

theorem price_nn (f : Rot n) (x : Vec n) : 0 ≤ price f x := by
  have := alpha_pos
  unfold price G rad
  positivity

theorem price_mean (f : Rot (4+n)) :
    (∫ x, price f x ∂gauss (4+n)) = 171*Real.pi/640 := by
  have h := gauss_rad_integral (show 4 ≤ 4+n by omega) G (by unfold G; fun_prop)
  rw [G_mean] at h
  exact (change_rot f (.of_integral_ne_zero (by rw [h]; positivity))).trans h

theorem price_int (f : Rot (4+n)) : Integrable (price f) (gauss (4+n)) :=
  .of_integral_ne_zero (by rw [price_mean]; positivity)

def small (a : L n) := ∀ᵐ x ∂gauss n, |a x| ≤ 1
def bill (f : Rot n) (a : L n) (x : Vec n) := price f x * (a x)^2

theorem bill_int (f : Rot (4+n)) {a : L (4+n)} (ha : small a) :
    Integrable (bill f a) (gauss (4+n)) := by
  apply (price_int f).mono_nonneg
  · exact ((price_int f).aestronglyMeasurable.mul ((Lp.memLp a).aestronglyMeasurable.pow 2))
  · exact .of_forall fun x => mul_nonneg (price_nn f x) (sq_nonneg _)
  · filter_upwards [ha] with x hx
    exact mul_le_of_le_one_right (price_nn f x)
      (by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2)

/-- Use the estimate on each rotated slice. The auxiliary function H absorbs the singular
radial factor, so only H needs a global integrability proof. -/
theorem third_dominate (f : Rot (4+n)) {q H : Vec (4+n) → ℝ}
    (hq : Third q) (hi : Integrable H (gauss (4+n)))
    (hle : ∀ x, 5054*((1-W (rad 4 (f x)))*q x^2) ≤ H x ∨ rad 4 (f x) = 0) :
    0 ≤ ∫ x, H x ∂gauss (4+n) := by
  rw [← change_rot f.symm hi]
  apply (hq.rot f).integrated (int_rot f.symm hi)
  have hr : ∀ᵐ x ∂gauss (4+n), rad 4 x ≠ 0 := by
    have hh : ∀ᵐ r ∂(gauss (4+n)).map (rad 4), r ≠ 0 := by
      rw [gauss_rad_map (by omega)]
      apply (ae_map_iff (by fun_prop) (measurableSet_singleton _).compl).mpr
      simpa using gauss_ne_zero (by decide : 0 < 4)
    exact (ae_map_iff (continuous_rad 4).measurable.aemeasurable (measurableSet_singleton (0:ℝ)).compl).mp hh
  filter_upwards [hr] with y hy
  have he := hle (f.symm y)
  rw [f.apply_symm_apply] at he
  exact he.resolve_right hy

theorem square_price (r b q : ℝ) (hr : 0 < r) :
    5054*((1-W r)*q^2) ≤ (5054/eps)*(G r*b^2-eps*(2*q*b-q^2)) := by
  have hg := G_pos hr
  have h := (div_le_iff₀ hg).mp (W_major hr)
  unfold eps at h ⊢
  apply le_of_mul_le_mul_left _ hg
  linarith [sq_nonneg (G r*b-3/5*q),mul_le_mul_of_nonneg_right h (sq_nonneg q)]

theorem proj_bill (f : Rot (4+n)) {b : L (4+n)} (hb : small b) :
    eps * ‖P _ b‖^2 ≤ ∫ x, bill f b x ∂gauss (4+n) := by
  have h : eps * (2*⟪P _ b,b⟫ - ‖P _ b‖^2) ≤ ∫ x, bill f b x ∂gauss (4+n) := by
    apply proj_extend (f := fun y => eps * (2*⟪y,b⟫ - ‖y‖^2)) (g := fun _ =>
      ∫ x, bill f b x ∂gauss (4+n)) (by fun_prop) continuous_const _ b
    intro y q hq hy
    have h1 : Integrable (fun x => q x*b x) (gauss (4+n)) :=
      hq.mem.integrable_mul (Lp.memLp b)
    have h2 : Integrable (fun x => 2*(q x*b x) - q x^2) (gauss (4+n)) :=
      (h1.const_mul 2).sub hq.mem.integrable_sq
    have h3 : Integrable (fun x => bill f b x - eps*(2*(q x*b x)-q x^2)) (gauss (4+n)) :=
      (bill_int f hb).sub (h2.const_mul _)
    have h4 := third_dominate f hq (h3.const_mul (5054/eps)) (by
      intro x
      rcases (show 0 ≤ rad 4 (f x) from Real.sqrt_nonneg _).eq_or_lt with h|h
      · exact Or.inr h.symm
      · exact Or.inl (by simpa only [mul_assoc,bill,price] using square_price _ (b x) (q x) h))
    rw [integral_const_mul,integral_sub (bill_int f hb) (h2.const_mul eps),integral_const_mul,
      integral_sub (h1.const_mul _) hq.mem.integrable_sq,integral_const_mul] at h4
    rw [← real_inner_self_eq_norm_sq, inner_int y b hy (.refl _ _), inner_int y y hy hy]
    simp only [← pow_two] at *
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h4 (by norm_num [eps] : 0 < 5054/eps))
  rw [proj_inner b (proj_mem b),real_inner_self_eq_norm_sq] at h
  convert h using 1
  ring

theorem first_bill (f : Rot (4+n)) {a : L (4+n)} (ha : small a)
    (hu : Supported 4 (f (M _ a))) :
    ‖M _ a‖^2 - eps * ‖P _ a‖^2 ≤ ∫ x, bill f a x ∂gauss (4+n) := by
  let u := f (M _ a)
  let q := fun x => trial u (f x)
  have hq : Third q := (third_trial hu).rot f.symm
  have hi : Integrable (fun x => ⟪M _ a,x⟫*a x) (gauss (4+n)) :=
    (lin_mem _).integrable_mul (Lp.memLp a)
  have hj : Integrable (fun x => q x*a x) (gauss (4+n)) :=
    hq.mem.integrable_mul (Lp.memLp a)
  have hk : Integrable (fun x => 2*(q x*a x)-q x^2) (gauss (4+n)) :=
    (hj.const_mul 2).sub hq.mem.integrable_sq
  have he := integral_mono ((hi.const_mul 2).sub (hk.const_mul eps))
    ((bill_int f ha).add (int_rot f (cost_int hu))) (by
      intro x
      have h := trial_bound hu (f x) (a x)
      rw [f.inner_map_map] at h
      simpa only [mul_assoc,bill,price,Pi.sub_apply,Pi.add_apply,q,u] using h)
  simp only [Pi.sub_apply,Pi.add_apply] at he
  rw [integral_sub (hi.const_mul 2) (hk.const_mul eps), integral_const_mul,
    integral_const_mul,integral_sub (hj.const_mul 2) hq.mem.integrable_sq,
    integral_const_mul,integral_add (bill_int f ha) (int_rot f (cost_int hu)),
    change_rot f (cost_int hu),cost_mean hu,f.norm_map,← inner_lin,← M_inner,
    real_inner_self_eq_norm_sq] at he
  linarith [mul_le_mul_of_nonneg_left (proj_test hq a) (show 0 ≤ eps by norm_num [eps])]
end Grothendieck.Cubic
