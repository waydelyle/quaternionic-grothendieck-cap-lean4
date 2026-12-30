module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace Topology
open Set Filter
namespace Grothendieck

def psi (l r : ℝ) := if r ≤ 2*l then r^2/(2*l)+l else 2*r-l

/-- The inequality also holds on the closed balls, even in dimension one. -/
theorem pointwise {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {l : ℝ} (hl : 0 < l) (w u v : E) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ⟪w,u⟫ + ⟪w,v⟫ - l*⟪u,v⟫ ≤ psi l ‖w‖ := by
  have h := real_inner_le_norm w (u+v)
  rw [inner_add_right] at h
  have p : ‖u+v‖^2 ≤ 2+2*⟪u,v⟫ := by
    rw [norm_add_sq_real]
    nlinarith [norm_nonneg u, norm_nonneg v]
  have q : ‖u+v‖ ≤ 2 := by linarith [norm_add_le u v]
  have z : ⟪w,u⟫ + ⟪w,v⟫ - l*⟪u,v⟫ ≤ ‖w‖*‖u+v‖-l/2*‖u+v‖^2+l := by
    nlinarith [mul_le_mul_of_nonneg_left p hl.le]
  apply z.trans
  unfold psi
  split
  · have e : ‖w‖*‖u+v‖-l/2*‖u+v‖^2 ≤ ‖w‖^2/(2*l) := by
      rw [le_div_iff₀ (by positivity : 0 < 2*l)]
      nlinarith [sq_nonneg (‖w‖-l*‖u+v‖)]
    linarith
  · rename_i hh
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hh)) (sub_nonneg.mpr q),
      mul_nonneg hl.le (sq_nonneg (2-‖u+v‖))]

/-- Linear extension to negative arguments for ordinary differentiability at zero. -/
def phi (l x : ℝ) := if √x ≤ 2*l then x/(2*l)+l else 2*√x-l

def slopePhi (l x : ℝ) := 1 / max (2*l) (√x)

theorem phi_eq {x : ℝ} (l : ℝ) (hx : 0 ≤ x) : phi l x = psi l (√x) := by
  simp only [phi, psi, Real.sq_sqrt hx]

theorem phi_right {l x : ℝ} (hl : 0 < l) (hx : 2*l ≤ √x) :
    phi l x = 2*√x-l := by
  unfold phi
  split
  · rename_i h
    have hp : 0 < x := Real.sqrt_pos.mp (by linarith)
    have he := le_antisymm h hx
    have hs := Real.sq_sqrt hp.le
    rw [he] at hs ⊢
    field_simp
    nlinarith
  · rfl

theorem phi_hasDerivAt {l : ℝ} (hl : 0 < l) (x : ℝ) :
    HasDerivAt (phi l) (slopePhi l x) x := by
  have hL (h : √x ≤ 2*l) :
      HasDerivWithinAt (phi l) (slopePhi l x) {y | √y ≤ 2*l} x := by
    rw [slopePhi, max_eq_left h]
    exact (HasDerivAt.hasDerivWithinAt (((hasDerivAt_id' x).div_const (2*l)).add_const l)).congr
      (fun _ hy => ite_eq_left hy) (ite_eq_left h)
  have hR (h : 2*l ≤ √x) :
      HasDerivWithinAt (phi l) (slopePhi l x) {y | 2*l ≤ √y} x := by
    have hp : 0 < x := Real.sqrt_pos.mp (by linarith)
    rw [slopePhi, max_eq_right h, show 1/√x = 2*(1/(2*√x)) by field_simp]
    exact (HasDerivAt.hasDerivWithinAt ((((hasDerivAt_id' x).sqrt hp.ne').const_mul 2).sub_const l)).congr
      (fun _ hy => phi_right hl hy) (phi_right hl h)
  rcases lt_trichotomy (√x) (2*l) with h|h|h
  · apply (hL h.le).hasDerivAt
    filter_upwards [Real.continuous_sqrt.continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact show √y ≤ 2*l from le_of_lt hy
  · apply ((hL h.le).union (hR h.ge)).hasDerivAt
    exact Filter.univ_mem' (fun y => le_total (√y) (2*l))
  · apply (hR h.le).hasDerivAt
    filter_upwards [Real.continuous_sqrt.continuousAt.eventually (lt_mem_nhds h)] with y hy
    exact show 2*l ≤ √y from le_of_lt hy

theorem phi_C1 {l : ℝ} (hl : 0 < l) : ContDiff ℝ 1 (phi l) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (phi_hasDerivAt hl x).differentiableAt, ?_⟩
  rw [show deriv (phi l) = slopePhi l from funext fun x => (phi_hasDerivAt hl x).deriv]
  exact continuous_const.div (continuous_const.max Real.continuous_sqrt)
    (fun x => ne_of_gt (lt_of_lt_of_le (by positivity : 0 < 2*l) (le_max_left _ _)))

theorem tangent {l : ℝ} (hl : 0 < l) (x y : ℝ) :
    phi l x ≤ phi l y + slopePhi l y * (x-y) := by
  have hp : 0 < 2*l := by positivity
  by_cases h : √y ≤ 2*l
  · rw [slopePhi, max_eq_left h, phi, phi, ite_eq_left h]
    split
    · exact le_of_eq (by ring)
    · rename_i hh
      have hx := Real.sq_sqrt (Real.sqrt_pos.mp (hp.trans (lt_of_not_ge hh))).le
      field_simp
      nlinarith [sq_nonneg (√x-2*l)]
  · have hy := hp.trans (lt_of_not_ge h)
    have ey := Real.sq_sqrt (Real.sqrt_pos.mp hy).le
    rw [slopePhi, max_eq_right (le_of_not_ge h), phi_right hl (le_of_not_ge h), phi]
    split
    · rename_i hh
      have hx : x ≤ (2*l)^2 := by
        rcases le_total 0 x with hx|hx
        · nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]
        · exact hx.trans (sq_nonneg _)
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr hx),
        mul_nonneg hl.le (sq_nonneg (√y-2*l)), congrArg (fun z => l*z) ey]
    · rename_i hh
      have hx := Real.sq_sqrt (Real.sqrt_pos.mp (hp.trans (lt_of_not_ge hh))).le
      field_simp
      nlinarith [sq_nonneg (√x-√y)]

theorem phi_concave {l : ℝ} (hl : 0 < l) : ConcaveOn ℝ (Ici 0) (phi l) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  let z := a*x+b*y
  calc
    _ ≤ a*(phi l z + slopePhi l z*(x-z)) + b*(phi l z + slopePhi l z*(y-z)) :=
      add_le_add (mul_le_mul_of_nonneg_left (tangent hl x z) ha)
        (mul_le_mul_of_nonneg_left (tangent hl y z) hb)
    _ = (a+b)*phi l z + slopePhi l z*(z-(a+b)*z) := by dsimp [z]; ring
    _ = _ := by rw [hab]; simp [z]
end Grothendieck
