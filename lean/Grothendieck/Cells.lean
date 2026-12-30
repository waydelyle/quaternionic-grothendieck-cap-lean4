module

public import Grothendieck.FiniteMatrixBound
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
noncomputable section
open MeasureTheory Finset
open scoped RealInnerProductSpace
namespace Grothendieck

theorem psi_minor {l a : ℝ} (hl : 0 < l) (_ha : 0 ≤ a) (ha' : a ≤ 2) (r : ℝ) :
    a*r + (l-l/2*a^2) ≤ psi l r := by
  unfold psi
  split
  · have h : a*r-l/2*a^2 ≤ r^2/(2*l) := by
      rw [le_div_iff₀ (by positivity : 0 < 2*l)]
      nlinarith [sq_nonneg (r-l*a)]
    linarith
  · rename_i h
    nlinarith [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr (le_of_not_ge h)),
      mul_nonneg hl.le (sq_nonneg (2-a))]

theorem psi_support {l r : ℝ} (hl : 0 < l) (hr : 0 ≤ r) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 2 ∧ psi l r = a*r + (l-l/2*a^2) := by
  unfold psi
  split
  · rename_i h
    refine ⟨r/l, by positivity, (div_le_iff₀ hl).mpr h, ?_⟩
    field_simp
    ring
  · exact ⟨2, by norm_num, le_rfl, by ring⟩

theorem cell_jensen {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {n : ℕ} {W : Ω → Vec n} {l : ℝ} (hl : 0 < l)
    (hi : Integrable W μ) (hi' : Integrable (fun x => phi l (‖W x‖^2)) μ)
    (w : Vec n) (hw : (∫ x, W x ∂μ) = μ.real Set.univ • w) :
    μ.real Set.univ * phi l (‖w‖^2) ≤ ∫ x, phi l (‖W x‖^2) ∂μ := by
  obtain ⟨a,ha,ha',he⟩ := psi_support hl (norm_nonneg w)
  have hu : (∫ x, a*‖W x‖ + (l-l/2*a^2) ∂μ) ≤ ∫ x, phi l (‖W x‖^2) ∂μ := by
    apply integral_mono ((hi.norm.const_mul a).add (integrable_const _)) hi'
    intro x
    change a*‖W x‖ + (l-l/2*a^2) ≤ phi l (‖W x‖^2)
    rw [phi_eq _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    exact psi_minor hl ha ha' _
  rw [integral_add (hi.norm.const_mul a) (integrable_const _), integral_const_mul,
    integral_const, smul_eq_mul] at hu
  have hh := norm_integral_le_integral_norm (μ := μ) W
  rw [hw, norm_smul, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg] at hh
  rw [phi_eq _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), he]
  linarith [mul_le_mul_of_nonneg_left hh ha]

theorem field_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n d : ℕ} (D : ℝ) (C : Fin d → Vec n)
    {X : Ω → Fin d → ℝ} (hi : ∀ t, Integrable (fun x => X x t) μ)
    {b : Fin d → ℝ} (hb : ∀ t, (∫ x, X x t ∂μ) = μ.real Set.univ * b t) :
    (∫ x, fieldVec D (X x) C ∂μ) = μ.real Set.univ • fieldVec D b C := by
  unfold fieldVec
  rw [integral_finsetSum _ (fun t _ => ((hi t).const_mul D).smul_const (C t)), smul_sum]
  apply sum_congr rfl
  intro t _
  rw [integral_smul_const, integral_const_mul, hb, smul_smul, mul_left_comm]

/-- The denominator incurs zero cell approximation error. -/
theorem partition_bound {Ω : Type*} [MeasurableSpace Ω] {m d n : ℕ}
    {l D B : ℝ} (hl : 0 < l) (hD : 0 ≤ D)
    (μ : Fin m → Measure Ω) [∀ i, IsFiniteMeasure (μ i)]
    {X : Ω → Fin d → ℝ} (hi : ∀ i t, Integrable (fun x => X x t) (μ i))
    {b : Fin m → Fin d → ℝ}
    (hb : ∀ i t, (∫ x, X x t ∂μ i) = (μ i).real Set.univ * b i t)
    (hc : ∀ C : Fin d → Vec n, Integrable
      (fun x => phi l (‖fieldVec D (X x) C‖^2)) (∑ i, μ i))
    (hs : ∀ C : Fin d → Vec n,
      (∫ x, phi l (‖fieldVec D (X x) C‖^2) ∂(∑ i, μ i)) ≤ B + ∑ t, D*‖C t‖^2) :
    Q n (bell D l (fun i => (μ i).real Set.univ)
      (fun i t => (μ i).real Set.univ * b i t)) ≤ B := by
  apply finite_bound hD hl (fun _ => measureReal_nonneg) b
  intro C
  apply le_trans _ (hs C)
  have hc' := integrable_finsetSum_measure.mp (hc C)
  rw [integral_finsetSum_measure hc']
  apply sum_le_sum
  intro i h
  apply cell_jensen hl _ (hc' i h) _ (field_integral D C (hi i) (hb i))
  exact integrable_finsetSum _ (fun t _ => ((hi i t).const_mul D).smul_const (C t))
end Grothendieck
