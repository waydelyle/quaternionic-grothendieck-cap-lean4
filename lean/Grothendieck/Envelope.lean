module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Grothendieck.Cells
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

@[expose] public section
noncomputable section
open MeasureTheory Finset InnerProductSpace Submodule
open scoped RealInnerProductSpace
namespace Grothendieck
variable {N n : ℕ} {μ : Measure (Vec N)} {l D t : ℝ}

structure Iso (μ : Measure (Vec N)) : Prop where
  prob : IsProbabilityMeasure μ
  inv : ∀ f : Vec N ≃ₗᵢ[ℝ] Vec N, μ.map f = μ
  sq : Integrable (fun x => ‖x‖^2) μ

def rad (n : ℕ) (x : Vec N) : ℝ := √(∑ i : Fin N, if i.val < n then x i ^ 2 else 0)

theorem rad_sq (n : ℕ) (x : Vec N) :
    rad n x ^ 2 = ∑ i : Fin N, if i.val < n then x i ^ 2 else 0 :=
  Real.sq_sqrt (sum_nonneg fun i _ => by split <;> positivity)

theorem rad_sq_prefix (h : n ≤ N) (x : Vec N) :
    rad n x ^ 2 = ∑ i : Fin n, x (i.castLE h) ^ 2 := by
  rw [rad_sq]
  symm
  apply Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h)
  · intro i hi
    exact ite_eq_right fun h' => hi ⟨⟨i.val,h'⟩,rfl⟩
  · intro i
    exact (ite_eq_left i.isLt).symm

theorem rad_le (n : ℕ) (x : Vec N) : rad n x ≤ ‖x‖ := by
  apply Real.sqrt_le_iff.mpr
  rw [EuclideanSpace.real_norm_sq_eq]
  exact ⟨norm_nonneg _,sum_le_sum fun i _ => by split <;> simp [sq_nonneg]⟩

@[fun_prop] theorem continuous_rad (n : ℕ) : Continuous (rad n : Vec N → ℝ) := by
  apply Continuous.sqrt
  apply continuous_finsetSum
  intro i _
  by_cases h : i.val < n <;> simp only [h, ↓reduceIte] <;> fun_prop

def Supported (n : ℕ) (x : Vec N) : Prop := ∀ i : Fin N, n ≤ i.val → x i = 0

theorem rotate (hn : n ≤ N) (c : Fin n → Vec N) :
    ∃ f : Vec N ≃ₗᵢ[ℝ] Vec N, ∀ k, Supported n (f (c k)) := by
  let F (i : Fin N) : Vec N := if h : i.val < n then c ⟨i.val,h⟩ else 0
  have he : Module.finrank ℝ (Vec N) = Fintype.card (Fin N) := by simp [Vec]
  refine ⟨(gramSchmidtOrthonormalBasis he F).repr, ?_⟩
  intro k j hj
  have hk : Fin.castLE hn k < j := k.isLt.trans_le hj
  simpa [F,k.isLt] using gramSchmidtOrthonormalBasis_inv_triangular' he F hk

theorem rad_reflect {u v : Vec N} (hu : Supported n u) (hv : Supported n v) (x : Vec N) :
    rad n ((ℝ ∙ (u-v))ᗮ.reflection x) = rad n x := by
  let f := (ℝ ∙ (u-v))ᗮ.reflection
  have e (y : Vec N) : rad n y ^ 2 = ‖y‖ ^ 2 -
      ∑ i : Fin N, if i.val < n then 0 else y i ^ 2 := by
    rw [rad_sq, EuclideanSpace.real_norm_sq_eq, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by split <;> simp
  have h : rad n (f x) ^ 2 = rad n x ^ 2 := by
    rw [e,e,f.norm_map]
    congr 1
    apply sum_congr rfl
    intro i _
    split
    · rfl
    · rename_i hi
      simp [f, reflection_orthogonal_apply, reflection_singleton_apply, hu i (not_lt.mp hi),
        hv i (not_lt.mp hi)]
  exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp h

theorem iso_unit (hμ : Iso μ) {u v : Vec N} (hu : Supported n u) (hv : Supported n v)
    (he : ‖u‖ = ‖v‖) (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ x, ⟪u,x⟫^2 * g (rad n x) ∂μ) = ∫ x, ⟪v,x⟫^2 * g (rad n x) ∂μ := by
  let f := (ℝ ∙ (u-v))ᗮ.reflection
  have hf : f u = v := reflection_sub he
  conv_rhs => rw [← hμ.inv f, integral_map f.continuous.measurable.aemeasurable
    (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with x
  rw [rad_reflect hu hv, ← hf, f.inner_map_map]

/-- A reflection compares any supported column with each coordinate axis of the same length.
Sum the resulting second moments. -/
theorem iso_sq (hμ : Iso μ) (hn : n ≤ N) {c : Vec N} (hc : Supported n c)
    (g : ℝ → ℝ) (hg : Continuous g)
    (hi : ∀ v : Vec N, Integrable (fun x => ⟪v,x⟫^2 * g (rad n x)) μ) :
    (n:ℝ) * (∫ x, ⟪c,x⟫^2 * g (rad n x) ∂μ) =
      ‖c‖^2 * ∫ x, rad n x ^ 2 * g (rad n x) ∂μ := by
  let e (i : Fin n) : Vec N := EuclideanSpace.single (Fin.castLE hn i) 1
  have he (i : Fin n) : Supported n (‖c‖ • e i) := by
    intro j hj
    have hne : j ≠ Fin.castLE hn i := fun h => by subst j; exact i.isLt.not_ge hj
    simp [e,hne]
  have eq (i : Fin n) (x : Vec N) : ⟪‖c‖ • e i,x⟫^2 * g (rad n x) =
      ‖c‖^2 * (x (Fin.castLE hn i)^2 * g (rad n x)) := by
    simp [real_inner_smul_left,e,EuclideanSpace.inner_single_left,mul_pow,mul_assoc]
  calc
    _ = ∑ _i : Fin n, ∫ x, ⟪c,x⟫^2 * g (rad n x) ∂μ := by simp
    _ = ∑ i : Fin n, ∫ x, ⟪‖c‖ • e i,x⟫^2 * g (rad n x) ∂μ :=
      sum_congr rfl fun i _ => iso_unit hμ hc (he i) (by simp [norm_smul,e]) g hg
    _ = _ := by
      rw [← integral_finsetSum _ (fun i _ => hi (‖c‖ • e i)), ← integral_const_mul]
      simp only [eq, ← mul_sum, ← sum_mul, rad_sq_prefix hn]


theorem Iso.first (hμ : Iso μ) : Integrable (fun x => ‖x‖) μ := by
  have := hμ.prob
  apply (hμ.sq.add (integrable_const (1:ℝ))).mono' (by fun_prop)
  filter_upwards with x
  simp only [Real.norm_of_nonneg (norm_nonneg _), Pi.add_apply]
  nlinarith [sq_nonneg (‖x‖-1)]

theorem Iso.cap_int (hμ : Iso μ) (n : ℕ) (l t : ℝ) :
    Integrable (fun x => max l (t * rad n x - l)) μ := by
  have := hμ.prob
  have hr : Integrable (rad n) μ := hμ.first.mono_nonneg (by fun_prop)
    (.of_forall fun _ => Real.sqrt_nonneg _) (.of_forall (rad_le n))
  exact (integrable_const l).sup ((hr.const_mul t).sub (integrable_const l))

theorem dual_line (hl : 0 < l) {z : ℝ} (hz : 2*l ≤ z) (x : ℝ) :
    phi l x ≤ z - l + x / z := by
  have hp : 0 < z := by linarith
  have h := tangent hl x (z^2)
  rw [phi_right (x := z^2) hl (by rwa [Real.sqrt_sq hp.le]), slopePhi, Real.sqrt_sq hp.le,
    max_eq_right hz] at h
  apply h.trans
  exact le_of_eq (by field_simp; ring)

theorem weighted_int (hμ : Iso μ) (hl : 0 < l) (n : ℕ) (t : ℝ) (v : Vec N) :
    Integrable (fun x => ⟪v,x⟫^2 * (max (2*l) (t * rad n x))⁻¹) μ := by
  have hp (r : ℝ) : 0 < max (2*l) r := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  apply ((hμ.sq.const_mul (‖v‖^2)).div_const (2*l)).mono_nonneg
  · exact ((continuous_const.inner continuous_id).pow 2 |>.mul
      ((continuous_const.max (continuous_const.mul (continuous_rad n))).inv₀
        fun _ => (hp _).ne')).aestronglyMeasurable
  · exact .of_forall fun x => mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (hp _).le)
  · filter_upwards with x
    rw [← div_eq_mul_inv, ← mul_pow]
    apply div_le_div₀ (sq_nonneg _) _ (by positivity) (le_max_left _ _)
    exact sq_le_sq.mpr ((abs_real_inner_le_norm _ _).trans (le_abs_self _))

theorem col_bound (hμ : Iso μ) (hn : 0 < n) (hN : n ≤ N) (hl : 0 < l) (hD : 0 ≤ D)
    (hs : D * (∫ x, rad n x ^ 2 / max (2*l) (t*rad n x) ∂μ) ≤ n)
    {v : Vec N} (hv : Supported n v) :
    (∫ x, D^2 * (⟪v,x⟫^2 * (max (2*l) (t * rad n x))⁻¹) ∂μ) ≤ D * ‖v‖^2 := by
  have hg : Continuous (fun r : ℝ => (max (2*l) (t*r))⁻¹) :=
    (continuous_const.max (continuous_const.mul continuous_id)).inv₀
      fun r => ne_of_gt (lt_of_lt_of_le (by positivity : 0 < 2*l) (le_max_left _ _))
  have he := iso_sq hμ hN hv _ hg (weighted_int hμ hl n t)
  simp only [div_eq_mul_inv] at hs
  rw [integral_const_mul]
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hn : (0:ℝ) < n)
  rw [mul_left_comm,he]
  convert mul_le_mul_of_nonneg_left hs (mul_nonneg hD (sq_nonneg ‖v‖)) using 1 <;> ring

def col (C : Fin N → Vec n) (i : Fin n) : Vec N := WithLp.toLp 2 fun j => C j i

theorem col_energy (C : Fin N → Vec n) : ∑ i, ‖col C i‖^2 = ∑ j, ‖C j‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq,col]
  exact sum_comm

theorem field_sq (D : ℝ) (C : Fin N → Vec n) (f : Vec N ≃ₗᵢ[ℝ] Vec N) (x : Vec N) :
    ‖fieldVec D (f.symm x).ofLp C‖^2 = ∑ i, D^2 * ⟪f (col C i),x⟫^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  apply sum_congr rfl
  intro i _
  rw [f.inner_map_eq_flip, ← mul_pow]
  congr 1
  let p : Vec n →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) i
  change p (∑ j, (D * f.symm x j) • C j) = _
  simp only [map_sum,map_smul,smul_eq_mul,PiLp.inner_apply,Real.inner_apply,col,mul_sum]
  change ∑ j, D * f.symm x j * C j i = _
  exact sum_congr rfl fun _ _ => by ring

theorem envelope (hμ : Iso μ) (hn : 0 < n) (hN : n ≤ N) (hl : 0 < l) (hD : 0 ≤ D)
    (hs : D * (∫ x, rad n x ^ 2 / max (2*l) (t*rad n x) ∂μ) ≤ n)
    (C : Fin N → Vec n) :
    Integrable (fun x : Vec N => phi l (‖fieldVec D x.ofLp C‖^2)) μ ∧
    (∫ x, phi l (‖fieldVec D x.ofLp C‖^2) ∂μ) ≤
      (∫ x, max l (t*rad n x-l) ∂μ) + ∑ j, D * ‖C j‖^2 := by
  obtain ⟨f,hf⟩ := rotate hN (col C)
  let F (x : Vec N) := phi l (‖fieldVec D x.ofLp C‖^2)
  have hm : Continuous F := by
    apply (phi_C1 hl).continuous.comp
    unfold fieldVec
    fun_prop
  let W (i : Fin n) (x : Vec N) :=
    D^2 * (⟪f (col C i),x⟫^2 * (max (2*l) (t * rad n x))⁻¹)
  have hw (i : Fin n) (_ : i ∈ univ) : Integrable (W i) μ :=
    (weighted_int hμ hl n t _).const_mul _
  have bound (x : Vec N) : F (f.symm x) ≤ max l (t*rad n x-l) + ∑ i, W i x := by
    unfold F
    apply (dual_line hl (le_max_left _ (t*rad n x)) _).trans
    rw [field_sq, sum_div, ← max_sub_sub_right, show 2*l-l=l by ring]
    simp only [W,div_eq_mul_inv,mul_assoc,le_refl]
  have hib := (hμ.cap_int n l t).add (integrable_finsetSum _ hw)
  have hi : Integrable (F ∘ f.symm) μ := by
    apply hib.mono_nonneg (hm.comp f.symm.continuous).aestronglyMeasurable _ (.of_forall bound)
    filter_upwards with x
    simp only [Function.comp_apply,F,phi]
    split
    · positivity
    · rename_i h
      linarith [Real.sqrt_nonneg (‖fieldVec D (f.symm x).ofLp C‖^2)]
  constructor
  · rw [← hμ.inv f.symm]
    exact (integrable_map_measure hm.aestronglyMeasurable
      f.symm.continuous.measurable.aemeasurable).mpr hi
  · change (∫ x, F x ∂μ) ≤ _
    conv_lhs => rw [← hμ.inv f.symm, integral_map f.symm.continuous.measurable.aemeasurable
      hm.aestronglyMeasurable]
    apply (integral_mono hi hib bound).trans
    simp only [Pi.add_apply]
    rw [integral_add (hμ.cap_int n l t) (integrable_finsetSum _ hw), integral_finsetSum _ hw,
      ← mul_sum, ← col_energy, mul_sum]
    exact add_le_add le_rfl (sum_le_sum fun i _ => by
      simpa only [f.norm_map] using col_bound hμ hn hN hl hD hs (hf i))
end Grothendieck
