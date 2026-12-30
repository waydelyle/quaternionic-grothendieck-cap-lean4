module

public import Grothendieck.Witness
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory GaussianFourier
open scoped RealInnerProductSpace ENNReal
namespace Grothendieck
variable {n N : ℕ}

abbrev gauss (n : ℕ) := stdGaussian (Vec n)

theorem gauss_pow (n k : ℕ) : Integrable (fun x => ‖x‖^k) (gauss n) :=
  (IsGaussian.memLp_id (gauss n) k (by simp)).integrable_norm_pow'

theorem iso_gauss (n : ℕ) : Iso (gauss n) :=
  ⟨inferInstance, fun f => stdGaussian_map f, gauss_pow n 2⟩

theorem gauss_split (n m : ℕ) :
    MeasurePreserving (fun x : Vec (n+m) =>
      (WithLp.toLp 2 fun i : Fin n => x (Fin.castAdd m i),
       WithLp.toLp 2 fun j : Fin m => x (Fin.natAdd n j)))
      (gauss (n+m)) ((gauss n).prod (gauss m)) := by
  have hp (k : ℕ) : MeasurePreserving (@WithLp.toLp 2 (Fin k → ℝ))
      (Measure.pi fun _ => gaussianReal 0 1) (gauss k) :=
    ⟨by fun_prop,map_pi_eq_stdGaussian⟩
  have h₁ := (measurePreserving_piCongrLeft
    (fun _ : Fin (n+m) => gaussianReal 0 1) finSumFinEquiv).symm
  have h₂ := measurePreserving_sumPiEquivProdPi
    (fun _ : Fin n ⊕ Fin m => gaussianReal 0 1)
  have h₃ : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (n+m) → ℝ))
      (Measure.pi fun _ => gaussianReal 0 1) (gauss (n+m)) := hp _
  exact ((hp n).prod (hp m)).comp (h₂.comp (h₁.comp h₃.symm))

theorem gauss_rad_map (h : n ≤ N) :
    (gauss N).map (rad n) = (gauss n).map (fun x => ‖x‖) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  have hp := (measurePreserving_fst (μ := gauss n) (ν := gauss m)).comp (gauss_split n m)
  conv_rhs => rw [← hp.map_eq, Measure.map_map (by fun_prop) hp.measurable]
  congr 1
  funext x
  apply (sq_eq_sq₀ (show 0 ≤ rad n x from Real.sqrt_nonneg _) (norm_nonneg _)).mp
  rw [rad_sq_prefix h,EuclideanSpace.real_norm_sq_eq]
  rfl

def mass (n : ℕ) : ℝ := (Real.pi / (1/2)) ^ ((n:ℝ)/2)

theorem mass_pos (n : ℕ) : 0 < mass n := by unfold mass; positivity

theorem gaussian_density (n : ℕ) :
    (volume : Measure (Vec n)).withDensity
      (fun x => ENNReal.ofReal (Real.exp (-(1/2) * ‖x‖^2))) =
      ENNReal.ofReal (mass n) • gauss n := by
  let w := fun x : Vec n => Real.exp (-(1/2) * ‖x‖^2)
  have hw : (∫ x, w x) = mass n := by
    simpa [mass,w,Vec] using integral_rexp_neg_mul_sq_norm (V := Vec n) (show (0:ℝ)<1/2 by norm_num)
  have hf : IsFiniteMeasure ((volume : Measure (Vec n)).withDensity
      (fun x => ENNReal.ofReal (w x))) := by
    apply isFiniteMeasure_withDensity
    rw [← ofReal_integral_eq_lintegral_ofReal
      (show Integrable w volume by
        by_contra hh
        rw [integral_undef hh] at hw
        exact (mass_pos n).ne hw)
      (.of_forall fun _ => (Real.exp_pos _).le)]
    simp
  have hc : IsFiniteMeasure (ENNReal.ofReal (mass n) • gauss n) :=
    ⟨by simp⟩
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top), charFun_apply, integral_smul_measure,
    ENNReal.toReal_ofReal (mass_pos n).le, ← charFun_apply, charFun_stdGaussian]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul,
    Complex.ofReal_exp, Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_pow,← Complex.exp_add]
  have he := integral_cexp_neg_mul_sq_norm_add
    (show 0 < (1/2 : ℂ).re by norm_num) Complex.I t
  simp only [real_inner_comm _ t, mul_comm Complex.I] at he
  rw [he]
  congr 1
  · unfold mass
    rw [Complex.ofReal_cpow (by positivity)]
    simp [Vec]
  · rw [Complex.I_sq]
    congr 1
    ring

def J (n : ℕ) (f : ℝ → ℝ) :=
  ∫ r in Set.Ioi (0:ℝ), r^(n-1) * (Real.exp (-(1/2)*r^2) * f r)

theorem radial_integral (hn : 0 < n) (f : ℝ → ℝ) :
    mass n * (∫ x, f ‖x‖ ∂gauss n) =
    (n:ℝ) * volume.real (Metric.ball (0 : Vec n) 1) * J n f := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have h := integral_smul_measure (μ := gauss n) (fun x => f ‖x‖) (ENNReal.ofReal (mass n))
  rw [← gaussian_density, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top), ENNReal.toReal_ofReal (mass_pos n).le] at h
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le] at h
  rw [← h,integral_fun_norm_addHaar volume (fun r => Real.exp (-(1/2)*r^2)*f r)]
  simp [Vec,J,nsmul_eq_mul,smul_eq_mul,mul_assoc]

theorem gauss_radial (hn : 0 < n) (f : ℝ → ℝ) :
    J n (fun _ => 1) * (∫ x, f ‖x‖ ∂gauss n) = J n f := by
  have he := radial_integral hn (fun _ => 1)
  simp only [integral_const,probReal_univ,one_smul,mul_one] at he
  have h := radial_integral hn f
  rw [he,mul_assoc] at h
  exact mul_left_cancel₀ (left_ne_zero_of_mul (he ▸ (mass_pos n).ne')) h

theorem J_pow (hn : 0 < n) (k : ℕ) :
    J n (fun r => r^k) =
      (1/2:ℝ)^(-((n:ℝ)+k)/2) * (1/2) * Real.Gamma (((n:ℝ)+k)/2) := by
  have he := integral_rpow_mul_exp_neg_mul_rpow (show (0:ℝ)<2 by norm_num)
    (show (-1:ℝ) < ↑(n-1+k) by exact neg_one_lt_zero.trans_le (Nat.cast_nonneg _)) (show (0:ℝ)<1/2 by norm_num)
  rw [show ((n-1+k:ℕ):ℝ)+1 = (n:ℝ)+k by rw [Nat.cast_add,Nat.cast_sub hn]; push_cast; ring] at he
  rw [← he]
  simp only [J,Real.rpow_natCast,Real.rpow_two,pow_add]
  exact integral_congr_ae (.of_forall fun _ => by ring)

theorem gauss_recurrence (hn : 0 < n) (k : ℕ) :
    (∫ x, ‖x‖^(k+2) ∂gauss n) = ((n:ℝ)+k) * ∫ x, ‖x‖^k ∂gauss n := by
  have hp : 0 < J n (fun _ => 1) := by
    have h := J_pow hn 0
    simp only [pow_zero,Nat.cast_zero,add_zero] at h
    rw [h]
    exact mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity))
  apply mul_left_cancel₀ hp.ne'
  rw [gauss_radial hn (fun r => r^(k+2)),mul_left_comm,gauss_radial hn (fun r => r^k),
    J_pow hn,J_pow hn]
  push_cast
  rw [show ((n:ℝ)+(k+2))/2 = ((n:ℝ)+k)/2+1 by ring,Real.Gamma_add_one (by positivity),
    show -((n:ℝ)+(k+2))/2 = -((n:ℝ)+k)/2 + (-1) by ring,Real.rpow_add (by norm_num)]
  norm_num
  ring
end Grothendieck
