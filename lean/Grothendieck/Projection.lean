module

public import Grothendieck.Collapse

@[expose] public section
noncomputable section
open MeasureTheory Submodule Finset
open scoped RealInnerProductSpace
namespace Grothendieck.Cubic

abbrev L (n : ℕ) := Lp ℝ 2 (gauss n)
variable {n : ℕ}

def plane (n : ℕ) : Submodule ℝ (L n) where
  carrier := {x | ∃ q : Vec n → ℝ, Third q ∧ x =ᵐ[gauss n] q}
  zero_mem' := ⟨_,third_zero n,Lp.coeFn_zero ..⟩
  add_mem' := by
    rintro x y ⟨f,hf,hx⟩ ⟨g,hg,hy⟩
    exact ⟨_,hf.add hg,(Lp.coeFn_add x y).trans (hx.add hy)⟩
  smul_mem' := by
    rintro r x ⟨f,hf,hx⟩
    refine ⟨_,hf.scale r,?_⟩
    filter_upwards [Lp.coeFn_smul r x,hx] with t ht he
    rw [ht,Pi.smul_apply,smul_eq_mul,he]

abbrev P (n : ℕ) := (plane n).topologicalClosure.starProjection
def linear (v : Vec n) : L n := (lin_mem v).toLp (lin v)

theorem inner_int (a b : L n) {f g : Vec n → ℝ} (ha : a =ᵐ[gauss n] f)
    (hb : b =ᵐ[gauss n] g) : ⟪a,b⟫ = ∫ x, f x*g x ∂gauss n := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha,hb] with x hx hy
  rw [hx,hy, Real.inner_apply]

theorem inner_lin (v : Vec n) (a : L n) :
    ⟪linear v,a⟫ = ∫ x, ⟪v,x⟫ * a x ∂gauss n :=
  inner_int _ _ (lin_mem v).coeFn_toLp (.refl _ _)

theorem norm_lin (v : Vec n) : ‖linear v‖^2 = ‖v‖^2 := by
  rw [← real_inner_self_eq_norm_sq,inner_int (linear v) (linear v) (lin_mem v).coeFn_toLp (lin_mem v).coeFn_toLp]
  simpa only [lin,pow_two] using lin_second v

def basis (i : Fin n) : Vec n := EuclideanSpace.single i 1
def M (n : ℕ) : L n →ₗ[ℝ] Vec n where
  toFun a := WithLp.toLp 2 fun i => ⟪linear (basis i),a⟫
  map_add' a b := by ext i; simp [inner_add_right]
  map_smul' r a := by ext i; simp [real_inner_smul_right]

theorem basis_eval (i : Fin n) (x : Vec n) : ⟪basis i,x⟫ = x i := by
  simp [basis,EuclideanSpace.inner_single_left]

theorem M_eval (a : L n) (i : Fin n) : M n a i = ∫ x, x i * a x ∂gauss n := by
  change ⟪linear (basis i),a⟫ = _
  simp_rw [inner_lin,basis_eval]

theorem coord_mem (i : Fin n) : MemLp (fun x : Vec n => x i) 2 (gauss n) := by
  simpa only [lin,basis_eval] using (show MemLp (fun x => ⟪basis i,x⟫) 2 (gauss n) from lin_mem _)

theorem M_inner (v : Vec n) (a : L n) : ⟪v,M n a⟫ = ⟪linear v,a⟫ := by
  have hi (i : Fin n) (_ : i ∈ univ) : Integrable (fun x => v i * x i * a x) (gauss n) :=
    ((coord_mem i).const_mul (v i)).integrable_mul (Lp.memLp a)
  rw [inner_lin]
  simp only [PiLp.inner_apply,Real.inner_apply,M_eval,sum_mul]
  rw [integral_finsetSum _ hi]
  simp only [mul_assoc,integral_const_mul]

theorem proj_inner (a : L n) {y : L n} (hy : y ∈ (plane n).topologicalClosure) :
    ⟪y,a⟫ = ⟪y,P n a⟫ := by
  have h := inner_right_of_mem_orthogonal hy (sub_starProjection_mem_orthogonal a)
  rwa [inner_sub_right,sub_eq_zero] at h

theorem proj_mem (a : L n) : P n a ∈ (plane n).topologicalClosure :=
  starProjection_apply_mem _ _

theorem proj_test {q : Vec n → ℝ} (hq : Third q) (a : L n) :
    2 * (∫ x, q x*a x ∂gauss n) - (∫ x, q x^2 ∂gauss n) ≤ ‖P n a‖^2 := by
  let y := hq.mem.toLp q
  have hy : y ∈ (plane n).topologicalClosure :=
    (plane n).le_topologicalClosure (show y ∈ plane n from ⟨q,hq,hq.mem.coeFn_toLp⟩)
  have ha : y =ᵐ[gauss n] q := hq.mem.coeFn_toLp
  have ht := norm_sub_sq_real y (P n a)
  rw [← proj_inner a hy,inner_int y a ha (.refl _ _),← real_inner_self_eq_norm_sq y,
    inner_int y y ha ha] at ht
  simp only [← pow_two] at ht
  linarith [sq_nonneg ‖y-P n a‖]

/-- The projection belongs to the closure of the Wick span. Extend continuous scalar
inequalities to this closure before testing the projection. -/
theorem proj_extend {f g : L n → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ (b : L n) (q : Vec n → ℝ), Third q → b =ᵐ[gauss n] q → f b ≤ g b)
    (a : L n) : f (P n a) ≤ g (P n a) := by
  apply le_on_closure (s := (plane n : Set (L n))) _ hf.continuousOn hg.continuousOn
  · exact proj_mem a
  · rintro b ⟨q,hq,hb⟩
    exact h b q hq hb

theorem proj_linear_orth (a : L n) (v : Vec n) : ⟪P n a,linear v⟫ = 0 := by
  apply le_antisymm
  · apply proj_extend (f := fun b => ⟪b,linear v⟫) (g := fun _ => 0) (by fun_prop)
      continuous_const _ a
    intro b q hq hb
    rw [inner_int b (linear v) hb (lin_mem v).coeFn_toLp]
    exact (hq.orth v).le
  · apply proj_extend (g := fun b => ⟪b,linear v⟫) (f := fun _ => 0) continuous_const
      (by fun_prop) _ a
    intro b q hq hb
    rw [inner_int b (linear v) hb (lin_mem v).coeFn_toLp]
    exact (hq.orth v).ge

theorem bessel (a : L n) : ‖M n a‖^2 + ‖P n a‖^2 ≤ ‖a‖^2 := by
  have hp := proj_inner a (proj_mem a)
  rw [real_inner_self_eq_norm_sq] at hp
  have h := sq_nonneg ‖a - (P n a + linear (M n a))‖
  rw [norm_sub_sq_real,inner_add_right,real_inner_comm _ a,real_inner_comm _ a,hp,
    ← M_inner,real_inner_self_eq_norm_sq,norm_add_sq_real,proj_linear_orth,norm_lin] at h
  linarith
end Grothendieck.Cubic
