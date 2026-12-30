module

public import Grothendieck.Angular

@[expose] public section
noncomputable section
open MeasureTheory
namespace Grothendieck.Cubic

def signed (f : V → ℝ) (x : V) := 5054*((1-W ‖x‖)*f x)
def ang (f : V → ℝ) (x : V) := f (dir x)
abbrev E (f : V → ℝ) := ∫ x, f x ∂gauss 4

variable {i : ℕ} {f : V → ℝ}
theorem Hom.ang_int (h : Hom i f) : Integrable (ang f) (gauss 4) := by
  obtain ⟨C,hC⟩ := (isCompact_sphere (0 : V) 1).exists_bound_of_continuousOn h.cont.continuousOn
  apply Integrable.of_bound (h.cont.measurable.comp
    (show Measurable dir by unfold dir; fun_prop)).aestronglyMeasurable C
  filter_upwards [gauss_ne_zero (show 0 < 4 by decide)] with x hx
  exact hC _ (by simp [dir,norm_smul,hx])

theorem Hom.diff_int (h : Hom i f) (hi : i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 6) :
    Integrable (signed f) (gauss 4) := by
  unfold signed
  simp only [sub_mul,one_mul]
  exact (h.int.sub (h.intW hi)).const_mul _

theorem Hom.diff_eval (h : Hom i f) (hi : i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 6) :
    E (signed f) = 5054 * ((∫ x, ‖x‖^i ∂gauss 4) - (∫ x, W ‖x‖*‖x‖^i ∂gauss 4)) * E (ang f) := by
  unfold E signed ang
  simp only [sub_mul,one_mul]
  rw [integral_const_mul,integral_sub h.int (h.intW hi),h.moment,h.integral]
  ring

theorem diff0 (r : ℝ) : E (signed fun _ => r) = d0 * r := by
  have h : Hom 0 (fun _ => r) := ⟨continuous_const,by simp⟩
  rw [h.diff_eval (by decide)]
  norm_num [E,ang,W_table.1,d0]

theorem diff2 (h : Hom 2 f) : E (signed f) = (4*d1) * E (ang f) := by
  rw [h.diff_eval (by decide),gauss_second (by decide),W_table.2.1]
  norm_num [d1]

theorem diff4 (h : Hom 4 f) : E (signed f) = (24*d2) * E (ang f) := by
  rw [h.diff_eval (by decide),gauss_fourth (by decide),W_table.2.2.1]
  norm_num [d2]

theorem diff6 (h : Hom 6 f) : E (signed f) = (192*d3) * E (ang f) := by
  have h6 := gauss_recurrence (show 0 < 4 by decide) 4
  norm_num [gauss_fourth (by decide : 0 < 4)] at h6
  rw [h.diff_eval (by decide),W_table.2.2.2,h6]
  norm_num [d3]

theorem odd_form (b d : ℝ) :
    0 ≤ (4*d1)*b^2 + 2*((24*d2)*(b*d)) + (192*d3)*d^2 := by
  have h1 : 1742 ≤ d1 := by simpa [D_1] using degree_one.surplus 0
  have h3 : 2919 ≤ d3 := by
    simpa [Fintype.sum_sum_type,D_3] using degree_three.surplus (.inr 0)
  rw [scaled_moments.2.2.1]
  linarith [sq_nonneg (6968*b+59856*d),sq_nonneg d,
    mul_le_mul_of_nonneg_right h1 (sq_nonneg b),mul_le_mul_of_nonneg_right h3 (sq_nonneg d)]

/-- For a quadratic with angular mean z and angular second moment t, the
three remaining coefficients are the constant, trace and mixed row sums.
The cross term integrates to zero by orthogonality in the other variables. -/
theorem even_form (a z t : ℝ) (ht : z^2 ≤ t) :
    (2*d1-2*d0)*(z*4*(a+z*4)) ≤ d0*a^2 + 2*a*(4*d1*z) + 24*d2*t := by
  have h0 : 0 ≤ d0 := by
    have h := degree_zero.surplus ()
    simp [D_0] at h
    linarith
  have h2 : 0 ≤ d2 := by
    have h := degree_two.surplus (.inr 0)
    simp [Fintype.sum_sum_type,D_2] at h
    linarith
  have hr : 0 ≤ 6*d2-8*d1+4*d0 := by
    have h := degree_two.surplus (.inl 0)
    norm_num [Fintype.sum_sum_type,Fin.sum_univ_succ,D_2] at h
    linarith
  linarith [mul_nonneg h0 (sq_nonneg (a+4*z)),mul_nonneg hr (sq_nonneg z),
    mul_le_mul_of_nonneg_left ht h2]

theorem odd_bound {b d : V → ℝ} (hb : Hom 1 b) (hd : Hom 3 d) :
    Integrable (signed (fun x => (b x + d x)^2)) (gauss 4) ∧
    0 ≤ E (signed (fun x => (b x + d x)^2)) := by
  have he : signed (fun x => (b x+d x)^2) =
      fun x => signed (fun y => b y^2) x + 2*signed (fun y => b y*d y) x +
        signed (fun y => d y^2) x := by
    funext x
    unfold signed
    ring
  have h1 := hb.square.diff_int (by decide)
  have h2 := ((hb.mul hd).diff_int (by decide)).const_mul (2:ℝ)
  have h3 := hd.square.diff_int (by decide)
  rw [he]
  refine ⟨(h1.fun_add h2).fun_add h3,?_⟩
  unfold E
  rw [integral_add (h1.fun_add h2) h3,integral_add h1 h2,integral_const_mul]
  change 0 ≤ E _ + 2*E _ + E _
  rw [diff2 hb.square,diff4 (hb.mul hd),diff6 hd.square]
  have ha := hb.square.ang_int.const_mul ((4*d1):ℝ)
  have hc := ((hb.mul hd).ang_int.const_mul ((24*d2):ℝ)).const_mul (2:ℝ)
  have he' := hd.square.ang_int.const_mul ((192*d3):ℝ)
  have hs := integral_nonneg (μ := gauss 4) (f := fun x => (4*d1)*ang (fun y => b y^2) x + 2*((24*d2)*ang (fun y => b y*d y) x) + (192*d3)*ang (fun y => d y^2) x)
    (fun x => odd_form (b (dir x)) (d (dir x)))
  rw [integral_add (ha.fun_add hc) he',integral_add ha hc] at hs
  simp only [integral_const_mul] at hs
  exact hs

theorem even_bound (a : ℝ) {c : V → ℝ} (hc : Hom 2 c) :
    Integrable (signed (fun x => (a+c x)^2)) (gauss 4) ∧
    (2*d1-2*d0) * (E c * (a+E c)) ≤ E (signed (fun x => (a+c x)^2)) := by
  have he : signed (fun x => (a+c x)^2) =
      fun x => signed (fun _ => a^2) x + (2*a)*signed c x + signed (fun y => c y^2) x := by
    funext x
    unfold signed
    ring
  have h0 : Hom 0 (fun _ : V => a^2) := ⟨continuous_const,by simp⟩
  have h1 := h0.diff_int (by decide)
  have h2 := (hc.diff_int (by decide)).const_mul (2*a)
  have h3 := hc.square.diff_int (by decide)
  rw [he]
  refine ⟨(h1.fun_add h2).fun_add h3,?_⟩
  unfold E
  rw [integral_add (h1.fun_add h2) h3,integral_add h1 h2,integral_const_mul]
  change (2*d1-2*d0) * (E c * (a+E c)) ≤ E _ + (2*a)*E (signed c) + E _
  rw [diff0,diff2 hc,diff4 hc.square]
  have hm : E c = E (ang c)*4 := by
    simpa [E,ang,gauss_second (by decide : 0 < 4)] using hc.moment
  rw [hm]
  let z := E (ang c)
  have hp := integral_nonneg (μ := gauss 4) (f := fun x => ang (fun y => c y^2) x - (2*z)*ang c x + z^2)
    (show ∀ x, 0 ≤ ang (fun y => c y^2) x - (2*z)*ang c x + z^2 from fun x => by
      unfold ang
      nlinarith [sq_nonneg (c (dir x)-z)])
  have hi := (hc.ang_int.const_mul (2*z))
  rw [integral_add (show Integrable (fun x => ang (fun y => c y^2) x - 2*z*ang c x) (gauss 4)
      from hc.square.ang_int.sub hi) (integrable_const _),
    integral_sub hc.square.ang_int hi, integral_const_mul,integral_const,probReal_univ,one_smul] at hp
  change 0 ≤ E (ang (fun y => c y^2)) - 2*z*z + z^2 at hp
  dsimp [z] at hp
  exact even_form _ _ _ (by linarith)

theorem slice {q H b c d : V → ℝ} {a : ℝ}
    (hb : Hom 1 b) (hc : Hom 2 c) (hd : Hom 3 d)
    (hq : ∀ y, q y = a + c y + (b y + d y))
    (hi : Integrable H (gauss 4))
    (hle : ∀ᵐ y ∂gauss 4, signed (fun x => q x^2) y ≤ H y) :
    (2*d1-2*d0)*(E c * (a+E c)) ≤ E H := by
  let u := LinearIsometryEquiv.neg ℝ (E := V)
  have hu : Integrable (H ∘ u) (gauss 4) := by
    exact (integrable_map_measure (by rw [(iso_gauss 4).inv u]; exact hi.aestronglyMeasurable)
      u.continuous.measurable.aemeasurable).mp (by rwa [(iso_gauss 4).inv u])
  have hh := (iso_gauss 4).inv u
  have he : E (H ∘ u) = E H := by
    unfold E
    conv_rhs => rw [← hh,integral_map u.continuous.measurable.aemeasurable
      (by rw [hh];exact hi.aestronglyMeasurable)]
    rfl
  have hle' := (show MeasurePreserving u (gauss 4) (gauss 4) from
    ⟨u.continuous.measurable,hh⟩).quasiMeasurePreserving.ae hle
  obtain ⟨hi1,h1⟩ := even_bound a hc
  obtain ⟨hi2,h2⟩ := odd_bound hb hd
  have hv := integral_mono_ae (hi1.fun_add hi2) ((hi.fun_add hu).div_const 2) (by
    filter_upwards [hle,hle'] with y h h'
    have hm (i : ℕ) (f : V → ℝ) (hf : Hom i f) : f (-y) = (-1:ℝ)^i*f y := by
      simpa using hf.scale (-1) y
    change signed (fun x => q x^2) (-y) ≤ H (-y) at h'
    simp only [signed,hq,hm 1 b hb,hm 2 c hc,hm 3 d hd,norm_neg] at h h'
    simp only [signed,Function.comp_apply,show u y = -y from rfl]
    linarith)
  rw [integral_add hi1 hi2,integral_div,integral_add hi hu] at hv
  change E _ + E _ ≤ (E H+E (H ∘ u))/2 at hv
  rw [he] at hv
  linarith
end Grothendieck.Cubic
