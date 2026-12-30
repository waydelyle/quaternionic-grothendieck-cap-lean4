module

public import Grothendieck.CubicWeight

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace
namespace Grothendieck.Cubic

abbrev V := Vec 4
def dir (x : V) := ‖x‖⁻¹ • x
abbrev vol := (volume : Measure V)
abbrev S := Metric.sphere (0 : V) 1

/-- Separate radial and directional factors under the standard Gaussian using the polar
decomposition of Lebesgue measure. -/
theorem polar_factor (f : V → ℝ) (g : ℝ → ℝ) :
    mass 4 * (∫ x, f (dir x) * g ‖x‖ ∂gauss 4) =
      (∫ u : S, f u ∂vol.toSphere) *
        ∫ r : Ioi (0:ℝ), (Real.exp (-(1/2)*r.val^2)*g r) ∂Measure.volumeIoiPow 3 := by
  have h := integral_smul_measure (μ := gauss 4) (fun x => f (dir x) * g ‖x‖)
    (ENNReal.ofReal (mass 4))
  rw [← gaussian_density, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top), ENNReal.toReal_ofReal (mass_pos 4).le] at h
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le] at h
  rw [← h,← integral_prod_mul]
  have he : Module.finrank ℝ V - 1 = 3 := by simp [V,Vec]
  rw [← he,← vol.measurePreserving_homeomorphUnitSphereProd.integral_comp
    (Homeomorph.measurableEmbedding _)]
  simp only [homeomorphUnitSphereProd_apply_fst_coe,homeomorphUnitSphereProd_apply_snd_coe]
  rw [integral_subtype_comap (measurableSet_singleton _).compl
    (fun x : V => f (‖x‖⁻¹ • x) * (Real.exp (-(1/2)*‖x‖^2)*g ‖x‖)),restrict_compl_singleton]
  exact integral_congr_ae (.of_forall fun x => mul_left_comm _ _ _)

theorem polar_indep (f : V → ℝ) (g : ℝ → ℝ) :
    (∫ x, f (dir x) * g ‖x‖ ∂gauss 4) =
      (∫ x, f (dir x) ∂gauss 4) * ∫ x, g ‖x‖ ∂gauss 4 := by
  have h := polar_factor f (fun _ => 1)
  have k := polar_factor (fun _ => 1) g
  have z := polar_factor (fun _ => 1) (fun _ => 1)
  simp only [mul_one,one_mul,integral_const,probReal_univ,smul_eq_mul] at h k z
  apply mul_left_cancel₀ (mul_ne_zero (mass_pos 4).ne' (mass_pos 4).ne')
  rw [mul_assoc,polar_factor,mul_mul_mul_comm (mass 4) (mass 4),h,k]
  conv_lhs => rw [z]
  ring

structure Hom (k : ℕ) (f : V → ℝ) : Prop where
  cont : Continuous f
  scale : ∀ (r : ℝ) (x : V), f (r • x) = r^k*f x

variable {i j : ℕ} {f g : V → ℝ}

theorem Hom.mul (h : Hom i f) (k : Hom j g) : Hom (i+j) (fun x => f x*g x) :=
  ⟨h.cont.mul k.cont, fun r x => by rw [h.scale,k.scale,pow_add]; ring⟩

theorem Hom.square (h : Hom i f) : Hom (i+i) (fun x => f x^2) := by
  simpa only [pow_two] using h.mul h

theorem Hom.rep (h : Hom i f) (x : V) (hx : x ≠ 0) : f x = f (dir x) * ‖x‖^i := by
  have he : ‖x‖ • dir x = x := smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x
  rw [mul_comm,← h.scale,he]

theorem Hom.integral (h : Hom i f) (w : ℝ → ℝ) :
    (∫ x, w ‖x‖ * f x ∂gauss 4) =
    (∫ x, f (dir x) ∂gauss 4) * ∫ x, w ‖x‖ * ‖x‖^i ∂gauss 4 := by
  rw [← polar_indep f (fun r => w r * r^i)]
  apply integral_congr_ae
  filter_upwards [gauss_ne_zero (show 0 < 4 by decide)] with x hx
  rw [h.rep x hx,mul_left_comm]

theorem Hom.integrable (h : Hom i f) {w : ℝ → ℝ} (hw : Measurable w)
    (hi : Integrable (fun x => w ‖x‖ * ‖x‖^i) (gauss 4)) :
    Integrable (fun x => w ‖x‖ * f x) (gauss 4) := by
  obtain ⟨C,hC⟩ := (isCompact_sphere (0 : V) 1).exists_bound_of_continuousOn h.cont.continuousOn
  apply (hi.norm.const_mul C).mono' (Measurable.aestronglyMeasurable
    ((hw.comp measurable_norm).mul h.cont.measurable))
  filter_upwards [gauss_ne_zero (show 0 < 4 by decide)] with x hx
  simp only [Pi.mul_apply,Function.comp_apply]
  rw [h.rep x hx,mul_left_comm,norm_mul]
  exact mul_le_mul_of_nonneg_right (hC _ (by simp [dir,norm_smul,hx])) (norm_nonneg _)

theorem Hom.int (h : Hom i f) : Integrable f (gauss 4) := by
  simpa using h.integrable (w := fun _ => 1) measurable_const (by simpa using gauss_pow 4 i)

theorem Hom.intW (h : Hom i f) (hi : i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 6) :
    Integrable (fun x => W ‖x‖ * f x) (gauss 4) := by
  apply h.integrable (by unfold W; fun_prop)
  apply Integrable.of_integral_ne_zero
  obtain ⟨h0,h2,h4,h6⟩ := W_table
  rcases hi with rfl|rfl|rfl|rfl <;> norm_num [h0,h2,h4,h6]

theorem Hom.moment (h : Hom i f) :
    (∫ x, f x ∂gauss 4) =
      (∫ x, f (dir x) ∂gauss 4) * ∫ x, ‖x‖^i ∂gauss 4 := by
  simpa using h.integral (fun _ => 1)

theorem Hom.diff (h : Hom i f) {d : ℝ}
    (he : (∫ x, ‖x‖^i ∂gauss 4) - (∫ x, W ‖x‖ * ‖x‖^i ∂gauss 4) =
      d/5054*(∫ x, ‖x‖^i ∂gauss 4)) :
    (∫ x, f x ∂gauss 4) - (∫ x, W ‖x‖ * f x ∂gauss 4) =
      d/5054*(∫ x, f x ∂gauss 4) := by
  rw [h.moment,h.integral,← mul_sub,he,mul_left_comm]
end Grothendieck.Cubic
