module

public import Grothendieck.Wick

@[expose] public section
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Grothendieck.Cubic
variable {n : ℕ}

def join (y : V) (z : Vec n) : Vec (4+n) := WithLp.toLp 2 (Fin.append y.ofLp z.ofLp)
def front (x : Vec (4+n)) : V := WithLp.toLp 2 fun i => x (i.castAdd n)
def back (x : Vec (4+n)) : Vec n := WithLp.toLp 2 fun i => x (i.natAdd 4)

theorem join_split (x : Vec (4+n)) : join (front x) (back x) = x := by
  simp only [join,front,back,WithLp.ofLp_toLp,Fin.append_castAdd_natAdd,WithLp.toLp_ofLp]

theorem join_preserving (n : ℕ) :
    MeasurePreserving (fun p : V × Vec n => join p.1 p.2)
      ((gauss 4).prod (gauss n)) (gauss (4+n)) := by
  have hm : Measurable (fun p : V × Vec n => join p.1 p.2) := by
    unfold join
    apply Measurable.comp (show Measurable (@WithLp.toLp 2 (Fin (4+n) → ℝ)) by fun_prop)
    apply Measurable.of_eval
    intro i
    cases i using Fin.addCases <;> simp [Fin.append_left,Fin.append_right] <;> fun_prop
  refine ⟨hm,?_⟩
  rw [← (gauss_split 4 n).map_eq,Measure.map_map hm (gauss_split 4 n).measurable]
  exact (congrArg (fun f => (gauss (4+n)).map f) (show
    (fun x : Vec (4+n) => join (front x) (back x)) = id from funext join_split)).trans Measure.map_id

theorem inner_join (v : Vec (4+n)) (y : V) (z : Vec n) :
    ⟪v,join y z⟫ = ⟪front v,y⟫ + ⟪back v,z⟫ := by
  simp only [PiLp.inner_apply,Real.inner_apply]
  rw [Fin.sum_univ_add]
  simp [join,front,back,Fin.append_left,Fin.append_right]

theorem sq_split (v : Vec (4+n)) : ‖v‖^2 = ‖front v‖^2 + ‖back v‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq,front,back]
  exact Fin.sum_univ_add _

theorem rad_join (y : V) (z : Vec n) : rad 4 (join y z) = ‖y‖ := by
  apply (sq_eq_sq₀ (show 0 ≤ rad 4 (join y z) from Real.sqrt_nonneg _) (norm_nonneg _)).mp
  rw [rad_sq_prefix (by omega),EuclideanSpace.real_norm_sq_eq]
  simp [join]

theorem Hom.add {k : ℕ} {f g : V → ℝ} (h : Hom k f) (h' : Hom k g) :
    Hom k (fun x => f x + g x) :=
  ⟨h.cont.add h'.cont,fun r x => by rw [h.scale,h'.scale,mul_add]⟩

theorem Hom.const_mul {k : ℕ} {f : V → ℝ} (h : Hom k f) (a : ℝ) :
    Hom k (fun x => a*f x) :=
  ⟨continuous_const.mul h.cont,fun r x => by rw [h.scale,mul_left_comm]⟩

/-- Split a ridge at the first four coordinates and extend by linearity. The conditional mean p
is cubic on the remaining variables. The quadratic part has mean linear in those variables. -/
theorem Third.split {q : Vec (4+n) → ℝ} (h : Third q) :
    ∃ (w : Vec n) (p : Vec n → ℝ), Third p ∧
      ∀ z : Vec n, ∃ b c d : V → ℝ, Hom 1 b ∧ Hom 2 c ∧ Hom 3 d ∧ E c = ⟪w,z⟫ ∧
        ∀ y, q (join y z) = (p z - ⟪w,z⟫) + c y + (b y+d y) := by
  induction h with
  | ridge v =>
    let u := front v
    let w := back v
    refine ⟨(3*‖u‖^2) • w, wick w, Third.ridge _, ?_⟩
    intro z
    have hu : Hom 1 (fun y => ⟪u,y⟫) :=
      ⟨by fun_prop,fun r y => by rw [pow_one,real_inner_smul_right]⟩
    refine ⟨_,_,fun y => ⟪u,y⟫^3, hu.const_mul (3*⟪w,z⟫^2-3*‖v‖^2),
      hu.square.const_mul (3*⟪w,z⟫), ⟨by fun_prop,fun r y => by rw [real_inner_smul_right,mul_pow]⟩,
      ?_,?_⟩
    · rw [E,integral_const_mul,lin_second,real_inner_smul_left]
      ring
    · intro y
      rw [wick,inner_join,wick,real_inner_smul_left,sq_split]
      unfold u w
      ring
  | add h k ih ik =>
    obtain ⟨w,p,hp,h⟩ := ih
    obtain ⟨w',p',hp',k⟩ := ik
    refine ⟨w+w',_,hp.add hp',?_⟩
    intro z
    obtain ⟨b,c,d,hb,hc,hd,he,hq⟩ := h z
    obtain ⟨b',c',d',hb',hc',hd',he',hq'⟩ := k z
    refine ⟨_,_,_,hb.add hb',hc.add hc',hd.add hd',?_,?_⟩
    · unfold E at *
      rw [integral_add hc.int hc'.int,he,he',inner_add_left]
    · intro y
      dsimp only
      rw [hq,hq',inner_add_left]
      ring
  | scale r h ih =>
    obtain ⟨w,p,hp,h⟩ := ih
    refine ⟨r • w,_,hp.scale r,?_⟩
    intro z
    obtain ⟨b,c,d,hb,hc,hd,he,hq⟩ := h z
    refine ⟨_,_,_,hb.const_mul r,hc.const_mul r,hd.const_mul r,?_,?_⟩
    · unfold E at he ⊢
      rw [integral_const_mul,he,real_inner_smul_left]
    · intro y
      dsimp only
      rw [hq,real_inner_smul_left]
      ring

theorem Third.integrated {q H : Vec (4+n) → ℝ} (hq : Third q)
    (hi : Integrable H (gauss (4+n)))
    (hle : ∀ᵐ x ∂gauss (4+n), 5054*((1-W (rad 4 x))*q x^2) ≤ H x) :
    0 ≤ ∫ x, H x ∂gauss (4+n) := by
  obtain ⟨w,p,hp,hs⟩ := hq.split
  have h := join_preserving n
  have hj := h.integrable_comp_of_integrable hi
  have hae := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (h.quasiMeasurePreserving.ae hle))
  have hz : Integrable (fun z => p z * ⟪w,z⟫) (gauss n) := hp.mem.integrable_mul (lin_mem w)
  have hb := integral_mono_ae (hz.const_mul (2*d1-2*d0)) hj.integral_prod_right (by
    filter_upwards [hj.prod_left_ae,hae] with z hz hz'
    obtain ⟨b,c,d,hb,hc,hd,he,he'⟩ := hs z
    have hu := slice (q := fun y => q (join y z)) hb hc hd he' hz (by
      filter_upwards [hz'] with y hy
      change 5054*((1-W (rad 4 (join y z)))*q (join y z)^2) ≤ H (join y z) at hy
      rw [rad_join] at hy
      exact hy)
    rw [he,sub_add_cancel,mul_comm ⟪w,z⟫] at hu
    exact hu)
  rw [integral_const_mul,hp.orth,mul_zero,← integral_prod_symm _ hj] at hb
  conv_rhs => rw [← h.map_eq,integral_map h.measurable.aemeasurable
    (by rw [h.map_eq];exact hi.aestronglyMeasurable)]
  exact hb
end Grothendieck.Cubic
