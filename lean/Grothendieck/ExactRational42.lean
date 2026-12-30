module

public import Grothendieck.RadialLaw
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
noncomputable section
open Finset MeasureTheory
open scoped RealInnerProductSpace
namespace Grothendieck.Exact42

def rho : ℝ := 4/11
def beta : ℝ := 2/3-rho^3/6
def gamma : ℝ := 1-rho^2/2
def lam := rho*beta
def cap := 2*beta^2+lam*(1-2*gamma)

theorem beta_uniform :
    (∫ x : ℝ in 0..rho^2, x/rho) + (∫ x : ℝ in rho^2..1, √x) = beta := by
  rw [intervalIntegral.integral_div, integral_id]
  simp only [Real.sqrt_eq_rpow]
  rw [integral_rpow (Or.inl (by norm_num : (-1:ℝ) < 1/2)), Real.one_rpow,
    Real.rpow_add_one (by norm_num [rho] : rho^2 ≠ 0), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq (by norm_num [rho] : 0 ≤ rho)]
  norm_num [beta,rho]

theorem gamma_uniform :
    (∫ x : ℝ in 0..rho^2, x/rho^2) + (∫ _x : ℝ in rho^2..1, (1:ℝ)) = gamma := by
  rw [intervalIntegral.integral_div, integral_id, intervalIntegral.integral_const]
  norm_num [gamma,rho]

theorem ratio : 0 < lam ∧ lam < 1 ∧ 0 < cap ∧
    (1-lam)/cap = 12125289/10520000 := by
  norm_num [cap,lam,beta,gamma,rho]

theorem sqrt_integral : (∫ x : ℝ in rho^2..1, √x) = beta - rho^3/2 := by
  have h := beta_uniform
  rw [intervalIntegral.integral_div, integral_id] at h
  norm_num [rho,beta] at h ⊢
  linarith

theorem eval_rad (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x, f (rad 2 x) ∂sph 4) = ∫ x : ℝ in 0..1, f (√x) := by
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,← rad_sq_law,
    integral_map (by fun_prop) (by fun_prop)]
  exact integral_congr_ae (.of_forall fun _ => by
    dsimp only
    rw [Real.sqrt_sq (show 0 ≤ rad 2 _ from Real.sqrt_nonneg _) ])

theorem eval_piece (f a b : ℝ → ℝ) (hf : Continuous f)
    (h₁ : ∀ x, 0 ≤ x → x ≤ rho^2 → f (√x) = a x)
    (h₂ : ∀ x, rho^2 ≤ x → x ≤ 1 → f (√x) = b x) :
    (∫ x, f (rad 2 x) ∂sph 4) =
      (∫ x in (0:ℝ)..rho^2, a x) + ∫ x in rho^2..1, b x := by
  rw [eval_rad f hf]
  have hc := (show Continuous (fun x : ℝ => f (√x)) by fun_prop).intervalIntegrable (μ := volume)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc 0 (rho^2)) (hc _ 1)]
  congr 1
  · apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (sq_nonneg _)]
    exact fun x hx => h₁ x hx.1 hx.2
  · apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (by norm_num [rho] : rho^2 ≤ 1)]
    exact fun x hx => h₂ x hx.1 hx.2

theorem stationary :
    (∫ x, rad 2 x ^ 2 / max (2*lam) (2*beta*rad 2 x) ∂sph 4) ≤ (2:ℝ) / 4 := by
  have hb : 0 < beta := by norm_num [beta,rho]
  have hr : 0 < rho := by norm_num [rho]
  rw [eval_piece (fun r => r^2 / max (2*lam) (2*beta*r)) (fun x => x/rho/(2*beta))
    (fun x => √x/(2*beta)) (by
      exact (continuous_id.pow 2).div (continuous_const.max (continuous_const.mul continuous_id))
        fun _ => ne_of_gt (lt_of_lt_of_le (by have := ratio.1; positivity : 0 < 2*lam)
          (le_max_left _ _))) (by
      intro x hx hx'
      have hu := (Real.sqrt_le_iff.mpr ⟨hr.le,hx'⟩)
      rw [max_eq_left (show 2*beta*√x ≤ 2*lam by unfold lam; nlinarith),Real.sq_sqrt hx]
      unfold lam
      field_simp) (by
      intro x hx _
      have hx' : 0 < x := lt_of_lt_of_le (by positivity) hx
      have hu := (Real.le_sqrt hr.le hx'.le).mpr hx
      rw [max_eq_right (show 2*lam ≤ 2*beta*√x by unfold lam; nlinarith)]
      have hp := Real.sqrt_pos.mpr hx'
      field_simp)]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_div (f := fun x : ℝ => √x),
    ← add_div,beta_uniform]
  norm_num [beta,rho]

theorem cap_eq : (∫ x, max lam (2*beta*rad 2 x-lam) ∂sph 4) = cap := by
  have hb : 0 < beta := by norm_num [beta,rho]
  have hr : 0 < rho := by norm_num [rho]
  rw [eval_piece (fun r => max lam (2*beta*r-lam)) (fun _ => lam)
    (fun x => 2*beta*√x-lam) (by fun_prop) (by
      intro x _ hx
      have hu := (Real.sqrt_le_iff.mpr ⟨hr.le,hx⟩)
      exact max_eq_left (by unfold lam; nlinarith)) (by
      intro x hx _
      have hu := (Real.le_sqrt hr.le ((sq_nonneg _).trans hx)).mpr hx
      exact max_eq_right (by unfold lam; nlinarith))]
  rw [intervalIntegral.integral_const,intervalIntegral.integral_sub
    ((show Continuous (fun x : ℝ => 2*beta*√x) by fun_prop).intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const_mul, sqrt_integral,
    intervalIntegral.integral_const]
  norm_num [smul_eq_mul,cap,lam,beta,gamma,rho]
end Grothendieck.Exact42

namespace Grothendieck
open Exact42

theorem KG42 : (12125289 : ℝ) / 10520000 ≤ KG 4 2 := by
  have h := KG_finite (by decide) (by decide) (by norm_num [beta,rho]) ratio.1 ratio.2.1 stationary
  rwa [cap_eq,ratio.2.2.2] at h
end Grothendieck
