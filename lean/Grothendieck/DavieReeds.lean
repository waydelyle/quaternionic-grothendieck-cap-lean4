module

public import Grothendieck.Gaussian

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace ENNReal Topology
namespace Grothendieck
variable {n N : ℕ} {l t : ℝ}

def sph (N : ℕ) := (gauss N).map fun x => ‖x‖⁻¹ • x

theorem gauss_ne_zero (hN : 0 < N) : ∀ᵐ x ∂gauss N, x ≠ 0 := by
  have : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  have hz := congrArg (fun μ : Measure (Vec N) => μ {0}) (gaussian_density N)
  have hp := ENNReal.ofReal_ne_zero_iff.mpr (mass_pos N)
  simp [hp] at hz
  simpa [ae_iff] using hz

theorem sph_unit (hN : 0 < N) : ∀ᵐ x ∂sph N, ‖x‖ = 1 := by
  apply (ae_map_iff (by fun_prop) (isClosed_eq continuous_norm continuous_const).measurableSet).mpr
  filter_upwards [gauss_ne_zero hN] with x hx
  simp [norm_smul,hx]

theorem iso_sph (hN : 0 < N) : Iso (sph N) := by
  have hp : IsProbabilityMeasure (sph N) := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  refine ⟨hp,fun f => ?_,?_⟩
  · unfold sph
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    conv_rhs => rw [← (iso_gauss N).inv f,Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]
  · exact (integrable_const (1:ℝ)).congr ((sph_unit hN).mono fun x hx => by simp [hx])

theorem KG_finite (hn : 0 < n) (hN : n ≤ N) (_ht : 0 < t) (hl : 0 < l) (_hl1 : l < 1)
    (hs : (∫ x, rad n x ^ 2 / max (2*l) (t * rad n x) ∂sph N) ≤ (n:ℝ) / N) :
    (1-l) / (∫ x, max l (t*rad n x-l) ∂sph N) ≤ KG N n := by
  have hN' := hn.trans_le hN
  have hi := iso_sph hN'
  have := hi.prob
  have hp : (0:ℝ) < N := by positivity
  have h := davie_reeds hi hn hN hl hp.le
    ((le_div_iff₀' hp).mp hs)
  have hu : (∫ x, ‖x‖ ∂sph N) = 1 := by
    rw [integral_congr_ae (g := fun _ => 1) (sph_unit hN')]
    simp
  simpa [hu,hp.ne'] using h

theorem gauss_second (hn : 0 < n) : (∫ x, ‖x‖^2 ∂gauss n) = (n:ℝ) := by
  simpa using gauss_recurrence hn 0

theorem gauss_fourth (hn : 0 < n) : (∫ x, ‖x‖^4 ∂gauss n) = ((n:ℝ)+2)*n := by
  simpa [gauss_second hn] using gauss_recurrence hn 2

theorem mean_lower (hn : 0 < n) :
    1 - 2/(n:ℝ) ≤ (∫ x, ‖x‖ ∂gauss n)^2 / n := by
  have hp : (0:ℝ) < n := by positivity
  have hs := Real.sq_sqrt hp.le
  have h := integral_mono
    (((gauss_pow n 2).const_mul (3:ℝ)).sub ((gauss_pow n 4).div_const (n:ℝ)))
    ((iso_gauss n).first.const_mul (2*√n))
    (by
      intro x
      change 3*‖x‖^2 - ‖x‖^4/(n:ℝ) ≤ 2*√n*‖x‖
      rw [sub_le_comm,le_div_iff₀ hp]
      have e : ‖x‖^4 - (3*‖x‖^2 - 2*√n*‖x‖)*n =
          ‖x‖*(‖x‖-√n)^2*(‖x‖+2*√n) := by
        linear_combination (3*‖x‖^2-2*√n*‖x‖)*hs
      exact sub_nonneg.mp (e.symm ▸ (by positivity : 0 ≤ ‖x‖*(‖x‖-√n)^2*(‖x‖+2*√n))))
  simp only [Pi.sub_apply] at h
  rw [integral_sub ((gauss_pow n 2).const_mul 3) ((gauss_pow n 4).div_const (n:ℝ)),
    integral_const_mul, integral_div, integral_const_mul, gauss_second hn, gauss_fourth hn,
    mul_div_cancel_right₀ _ hp.ne'] at h
  rw [le_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne']
  nlinarith [sq_nonneg ((∫ x, ‖x‖ ∂gauss n)-√n)]

theorem gauss_rad_integral (hN : n ≤ N) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ x, f (rad n x) ∂gauss N) = ∫ x, f ‖x‖ ∂gauss n := by
  rw [← integral_map (continuous_rad n).measurable.aemeasurable hf.aestronglyMeasurable,
    gauss_rad_map hN, integral_map (by fun_prop) hf.aestronglyMeasurable]

theorem davie_reeds_inf (hn : 0 < n) (_ht : 0 < t) (hl : 0 < l) (_hl1 : l < 1)
    (hs : (∫ y, ‖y‖^2 / max (2*l) (t*‖y‖) ∂gauss n) ≤ n) :
    ENNReal.ofReal ((1-l) / ∫ y, max l (t*‖y‖ - l) ∂gauss n) ≤ KG_inf n := by
  let B := ∫ y, max l (t*‖y‖ - l) ∂gauss n
  have he : Tendsto (fun N : ℕ => ENNReal.ofReal ((1-2/(N:ℝ)-l)/B)) atTop
      (𝓝 (ENNReal.ofReal ((1-l)/B))) := by
    have h := ((tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ))).sub (tendsto_const_nhds (x := l))
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp (h.div_const B)
  apply le_of_tendsto he
  filter_upwards [eventually_ge_atTop n] with N hN
  apply le_trans _ (le_iSup (fun d => ENNReal.ofReal (KG d n)) N)
  apply ENNReal.ofReal_le_ofReal
  have hm : (1:ℝ) * (∫ x, rad n x ^ 2 / max (2*l) (t*rad n x) ∂gauss N) ≤ n := by
    rw [one_mul,gauss_rad_integral hN (fun r => r^2 / max (2*l) (t*r)) (by fun_prop)]
    exact hs
  have hh := davie_reeds (iso_gauss N) hn hN hl zero_le_one hm
  rw [one_mul, gauss_rad_integral hN (fun r => max l (t*r-l)) (by fun_prop)] at hh
  apply le_trans _ hh
  exact div_le_div_of_nonneg_right (sub_le_sub (mean_lower (hn.trans_le hN)) le_rfl)
    (integral_nonneg fun _ => hl.le.trans (le_max_left _ _))
end Grothendieck
