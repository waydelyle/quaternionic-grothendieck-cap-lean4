module

public import Grothendieck.DavieReeds

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace Grothendieck

theorem laplace_int (n : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    Integrable (fun x => Real.exp (-(v/2)*‖x‖^2)) (gauss n) := by
  apply Integrable.of_bound (by fun_prop) 1
  filter_upwards with x
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

theorem laplace (n : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    (∫ x, Real.exp (-(v/2)*‖x‖^2) ∂gauss n) = (1+v)^(-((n:ℝ)/2)) := by
  have h := integral_smul_measure (μ := gauss n) (fun x => Real.exp (-(v/2)*‖x‖^2))
    (ENNReal.ofReal (mass n))
  rw [← gaussian_density, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top), ENNReal.toReal_ofReal (mass_pos n).le] at h
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le,← Real.exp_add] at h
  apply mul_left_cancel₀ (mass_pos n).ne'
  rw [← h,Real.rpow_neg (by positivity), ← div_eq_mul_inv,mass,
    ← Real.div_rpow (by positivity) (by positivity),
    show Real.pi / (1/2) / (1+v) = Real.pi / ((1+v)/2) by field_simp]
  have he := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Vec n)
    (show 0 < (1+v)/2 by positivity)
  rw [show Module.finrank ℝ (Vec n) = n by simp [Vec]] at he
  rw [← he]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Real.exp_eq_exp]
  ring

theorem J_two : J 2 (fun _ => 1) = 1 := by
  have h := J_pow (show 0 < 2 by decide) 0
  norm_num at h
  exact h

theorem chi_two {s : ℝ} (hs : 0 ≤ s) :
    (∫ x, if ‖x‖^2 ≤ s then (1:ℝ) else 0 ∂gauss 2) = 1 - Real.exp (-(s/2)) := by
  have h := gauss_radial (show 0 < 2 by decide) (fun r => if r^2 ≤ s then 1 else 0)
  rw [J_two,one_mul] at h
  rw [h,J]
  let g (r : ℝ) := r * Real.exp (-(1/2)*r^2)
  calc
    _ = ∫ r in Ioi (0:ℝ), (Iic (√s)).indicator g r := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      simp only [indicator,mem_Iic,Real.le_sqrt (le_of_lt hr) hs,g]
      split <;> norm_num
    _ = ∫ r in (0:ℝ)..√s, g r := by
      rw [setIntegral_indicator measurableSet_Iic,Ioi_inter_Iic,
        intervalIntegral.integral_of_le (Real.sqrt_nonneg _)]
    _ = _ := by
      have hd (r : ℝ) (_ : r ∈ uIcc (0:ℝ) (√s)) :
          HasDerivAt (fun x => -Real.exp (-(1/2)*x^2)) (g r) r := by
        convert (((hasDerivAt_id' r).pow 2).const_mul (-(1/2):ℝ)).exp.neg using 1
        simp only [Pi.pow_apply]
        unfold g
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((show Continuous g by unfold g; fun_prop).intervalIntegrable _ _)]
      rw [Real.sq_sqrt hs]
      simp
      ring_nf

theorem ratio_two {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) :
    (∫ z, if ‖z.1‖^2 ≤ (c/(1-c))*‖z.2‖^2 then (1:ℝ) else 0
      ∂(gauss 2).prod (gauss 2)) = c := by
  let v := c/(1-c)
  have hv : 0 ≤ v := div_nonneg hc (by linarith)
  have hi : Integrable (fun z : Vec 2 × Vec 2 =>
      if ‖z.1‖^2 ≤ v*‖z.2‖^2 then (1:ℝ) else 0) ((gauss 2).prod (gauss 2)) := by
    apply Integrable.of_bound (Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop))
      measurable_const measurable_const).aestronglyMeasurable 1
    filter_upwards with z
    split <;> simp
  rw [integral_prod_symm _ hi]
  calc
    _ = ∫ y, 1 - Real.exp (-(v/2)*‖y‖^2) ∂gauss 2 := by
      apply integral_congr_ae
      filter_upwards with y
      rw [chi_two (mul_nonneg hv (sq_nonneg ‖y‖))]
      congr 2
      ring
    _ = c := by
      rw [integral_sub (integrable_const _) (laplace_int 2 hv),laplace 2 hv]
      norm_num
      have hd : 0 < 1-c := by linarith
      rw [show 1+v = (1-c)⁻¹ by unfold v; field_simp; ring]
      simp [Real.rpow_neg_one]

theorem projected_cdf {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) :
    (∫ x, if rad 2 x ^ 2 ≤ c then (1:ℝ) else 0 ∂sph 4) = c := by
  let G (z : Vec 2 × Vec 2) := if ‖z.1‖^2 ≤ (c/(1-c))*‖z.2‖^2 then (1:ℝ) else 0
  have hm : Measurable G := Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop))
    measurable_const measurable_const
  have h := ratio_two hc hc'
  change (∫ z, G z ∂(gauss 2).prod (gauss 2)) = c at h
  rw [← (gauss_split 2 2).map_eq,integral_map (gauss_split 2 2).measurable.aemeasurable
    hm.aestronglyMeasurable] at h
  have hm' : Measurable (fun x : Vec 4 => if rad 2 x ^ 2 ≤ c then (1:ℝ) else 0) :=
    Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) measurable_const measurable_const
  rw [sph,integral_map (by fun_prop) hm'.aestronglyMeasurable]
  apply Eq.trans _ h
  apply integral_congr_ae
  filter_upwards [gauss_ne_zero (show 0 < 4 by decide)] with x hx
  unfold G
  rw [rad_sq_prefix (show 2 ≤ 4 by decide),EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  simp only [PiLp.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,inv_pow]
  have hp : 0 < ‖x‖^2 := by positivity
  simp only [inv_mul_le_iff₀ hp,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hc')]
  have he : ‖x‖^2 = (∑ i : Fin 2, x (Fin.castAdd 2 i)^2) + ∑ j : Fin 2, x (Fin.natAdd 2 j)^2 :=
    (EuclideanSpace.real_norm_sq_eq x).trans (Fin.sum_univ_add (a := 2) (b := 2) (fun i => x i ^ 2))
  congr 1
  apply propext
  change (∑ i : Fin 2, x (Fin.castAdd 2 i)^2) ≤ _ ↔
    (∑ i : Fin 2, x (Fin.castAdd 2 i)^2)*(1-c) ≤ c*(∑ j : Fin 2, x (Fin.natAdd 2 j)^2)
  rw [he]
  constructor <;> intro hh <;> linarith

theorem rad_sq_law : (sph 4).map (fun x => rad 2 x ^ 2) =
    volume.restrict (Icc (0:ℝ) 1) := by
  have := (iso_sph (show 0 < 4 by decide)).prob
  apply Measure.ext_of_Iic
  intro c
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic,
    Measure.restrict_apply measurableSet_Iic]
  have he : Iic c ∩ Icc (0:ℝ) 1 = Icc 0 (min c 1) := by
    ext x
    simp only [mem_inter_iff,mem_Iic,mem_Icc,le_min_iff]
    tauto
  rw [he,Real.volume_Icc,sub_zero]
  by_cases hn : c < 0
  · rw [show (fun x : Vec 4 => rad 2 x ^ 2) ⁻¹' Iic c = ∅ from
      eq_empty_of_forall_notMem (fun x h => hn.not_ge ((sq_nonneg _).trans h)),
      measure_empty, ENNReal.ofReal_of_nonpos ((min_le_left _ _).trans hn.le)]
  have hc := le_of_not_gt hn
  rw [ENNReal.toReal_ofReal (le_min hc zero_le_one)]
  rw [← measureReal_def, ← integral_indicator_one (measurableSet_Iic.preimage (by fun_prop))]
  by_cases hu : c < 1
  · rw [min_eq_left hu.le]
    exact projected_cdf hc hu
  · rw [min_eq_right (le_of_not_gt hu)]
    have hi : (∫ _x, (1:ℝ) ∂sph 4) = 1 := by simp
    apply Eq.trans _ hi
    apply integral_congr_ae
    filter_upwards [sph_unit (show 0 < 4 by decide)] with x hx
    apply indicator_of_mem
    exact (pow_le_pow_left₀ (show 0 ≤ rad 2 x from Real.sqrt_nonneg _) (rad_le 2 x) 2).trans
      (by simpa [hx] using le_of_not_gt hu)
end Grothendieck
