module

public import Grothendieck.CubicSlice

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Submodule Finset
open scoped RealInnerProductSpace
namespace Grothendieck.Cubic
variable {n : ℕ}

def lin (u : Vec n) (x : Vec n) := ⟪u,x⟫
def wick (u : Vec n) (x : Vec n) := ⟪u,x⟫^3-3*‖u‖^2*⟪u,x⟫

inductive Third {n : ℕ} : (Vec n → ℝ) → Prop
  | ridge (u : Vec n) : Third (wick u)
  | add {f g} : Third f → Third g → Third (fun x => f x + g x)
  | scale (r : ℝ) {f} : Third f → Third (fun x => r * f x)

theorem lin_pow (u : Vec n) (k : ℕ) : Integrable (fun x => ⟪u,x⟫^k) (gauss n) := by
  apply ((gauss_pow n k).const_mul (‖u‖^k)).mono' (by fun_prop)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_pow,← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u x) _

theorem lin_mem (u : Vec n) : MemLp (lin u) 2 (gauss n) :=
  (memLp_two_iff_integrable_sq (by unfold lin; fun_prop)).mpr (lin_pow u 2)

theorem Third.mem {q : Vec n → ℝ} (hq : Third q) : MemLp q 2 (gauss n) := by
  induction hq with
  | ridge v =>
    have hc : MemLp (fun x => ⟪v,x⟫^3) 2 (gauss n) := by
      apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
      simp only [← pow_mul]
      exact lin_pow v 6
    exact hc.sub ((lin_mem v).const_mul _)
  | add _ _ h k => exact h.add k
  | scale r _ h => exact h.const_mul r

theorem lin_moment (v : Vec n) (k : ℕ) :
    (∫ x, ⟪v,x⟫^(2*k) ∂gauss n) =
      (∫ x, ‖x‖^(2*k) ∂gauss 1)*‖v‖^(2*k) := by
  by_cases hv : v = 0
  · cases k <;> simp [hv]
  have hn : 1 ≤ n := by
    cases n
    · exact (hv (Subsingleton.elim _ _)).elim
    · omega
  let i : Fin n := ⟨0,hn⟩
  let e : Vec n := EuclideanSpace.single i ‖v‖
  let f := (ℝ ∙ (e-v))ᗮ.reflection
  have he : f e = v := reflection_sub (by simp [e])
  conv_lhs => rw [← (iso_gauss n).inv f,integral_map (by fun_prop) (by fun_prop)]
  rw [← gauss_rad_integral hn (fun r => r^(2*k)) (by fun_prop),← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  have h := f.inner_map_map e x
  rw [he] at h
  rw [h,show ⟪e,x⟫ = ‖v‖*x i by simp [e,EuclideanSpace.inner_single_left],mul_pow,mul_comm, pow_mul (x i),
    pow_mul (rad 1 x),rad_sq_prefix hn]
  simp [i]; exact Or.inl rfl

theorem lin_second (u : Vec n) : (∫ x, ⟪u,x⟫^2 ∂gauss n) = ‖u‖^2 := by
  simpa [gauss_second (by decide : 0 < 1)] using lin_moment u 1

theorem lin_fourth (u : Vec n) : (∫ x, ⟪u,x⟫^4 ∂gauss n) = 3*‖u‖^4 := by
  have h := lin_moment u 2
  norm_num [gauss_fourth (by decide : 0 < 1)] at h
  exact h

theorem wick_self (v : Vec n) : (∫ x, wick v x * ⟪v,x⟫ ∂gauss n) = 0 := by
  have he (x : Vec n) : wick v x * ⟪v,x⟫ = ⟪v,x⟫^4 - 3*‖v‖^2 * ⟪v,x⟫^2 := by
    unfold wick
    ring
  simp_rw [he]
  rw [integral_sub (lin_pow v 4) ((lin_pow v 2).const_mul _),integral_const_mul,
    lin_fourth,lin_second]
  ring

/-- Reflection in the line through v reduces the mixed integral to the collinear case. -/
theorem wick_orth (v w : Vec n) : (∫ x, wick v x * ⟪w,x⟫ ∂gauss n) = 0 := by
  let f := (ℝ ∙ v).reflection
  have hf : f v = v := reflection_mem_subspace_eq_self (mem_span_singleton_self _)
  have h (x : Vec n) : wick v (f x) * ⟪w,f x⟫ =
      (2*⟪w,v⟫/‖v‖^2)*(wick v x*⟪v,x⟫) - wick v x*⟪w,x⟫ := by
    have hv := f.inner_map_map v x
    rw [hf] at hv
    have he : wick v (f x) = wick v x := by simp only [wick,hv]
    rw [he]; dsimp [f]; rw [reflection_singleton_apply]
    simp only [two_smul,inner_sub_right,inner_add_right,real_inner_smul_right]
    change wick v x * (⟪v,x⟫/‖v‖^2*⟪w,v⟫ + ⟪v,x⟫/‖v‖^2*⟪w,v⟫ - ⟪w,x⟫) = _
    ring
  have hi (u : Vec n) : Integrable (fun x => wick v x * ⟪u,x⟫) (gauss n) :=
    (Third.ridge v).mem.integrable_mul (lin_mem u)
  have he : (∫ x, wick v x * ⟪w,x⟫ ∂gauss n) =
      ∫ x, wick v (f x) * ⟪w,f x⟫ ∂gauss n := by
    conv_lhs => rw [← (iso_gauss n).inv f,integral_map (by fun_prop)
      (by unfold wick; fun_prop)]
  simp_rw [h] at he
  rw [integral_sub ((hi v).const_mul _) (hi w), integral_const_mul,wick_self] at he
  linarith

theorem Third.orth {q : Vec n → ℝ} (hq : Third q) (w : Vec n) :
    (∫ x, q x * ⟪w,x⟫ ∂gauss n) = 0 := by
  induction hq with
  | ridge v => exact wick_orth v w
  | add hf hg ih ik =>
    simp only [add_mul]
    have hu := integral_add (hf.mem.integrable_mul (lin_mem w)) (hg.mem.integrable_mul (lin_mem w))
    simpa [Pi.mul_apply,lin,ih,ik] using hu
  | scale r h ih =>
    simp only [mul_assoc,integral_const_mul,ih,mul_zero]

theorem Third.rot {q : Vec n → ℝ} (hq : Third q) (f : Vec n ≃ₗᵢ[ℝ] Vec n) :
    Third (fun x => q (f.symm x)) := by
  induction hq with
  | ridge v =>
    convert Third.ridge (f v) using 1
    funext x
    simp only [wick,f.norm_map,f.inner_map_eq_flip]
  | add _ _ h k => exact h.add k
  | scale r _ h => exact h.scale r

theorem third_zero (n : ℕ) : Third (fun _ : Vec n => 0) := by
  convert Third.ridge (0 : Vec n) using 1
  funext x
  simp [wick]

theorem third_sum {ι : Type} (s : Finset ι) {q : ι → Vec n → ℝ} (hq : ∀ i, Third (q i)) :
    Third (fun x => ∑ i ∈ s, q i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using third_zero n
  | insert i s hi ih => simpa only [sum_insert hi] using (hq i).add ih
end Grothendieck.Cubic
