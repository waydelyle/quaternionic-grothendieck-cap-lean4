module

public import Grothendieck.CubicBell

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter
open scoped RealInnerProductSpace Topology ENNReal
namespace Grothendieck.Cubic
variable {n m d : ℕ}

theorem simple_eval {A : Fin m → Set (Vec n)} (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) (hU : (⋃ i, A i) = Set.univ)
    (u : Fin m → Vec d) :
    let p := fun i => indicatorConstLp 2 (hA i) (measure_ne_top (gauss n) _) (1:ℝ)
    ∀ᵐ x ∂gauss n, ∃ i, x ∈ A i ∧ ∀ k, step p u k x = u i k := by
  intro p
  have h (i) : ∀ᵐ x ∂gauss n, p i x = (A i).indicator (fun _ => 1) x := indicatorConstLp_coeFn
  filter_upwards [ae_all_iff.mpr h,step_eval p u] with x hx he
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (show x ∈ ⋃ i, A i by rw [hU]; trivial)
  refine ⟨i,hi,fun k => ?_⟩
  rw [he,sum_eq_single i]
  · rw [hx,Set.indicator_of_mem hi,mul_one]
  · intro j _ hj
    have hj' : x ∉ A j := fun hxj => Set.disjoint_left.mp (hd hj) hxj hi
    rw [hx,Set.indicator_of_notMem hj',mul_zero]
  · simp

theorem matrix_upper {A : Fin m → Set (Vec (4+n))} (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) (hU : (⋃ i, A i) = Set.univ) :
    let p := fun i => indicatorConstLp 2 (hA i) (measure_ne_top (gauss (4+n)) _) (1:ℝ)
    Q 4 (matrix p) ≤ 171*Real.pi/640 := by
  intro p
  have hb (u : Fin m → Vec 4) (hu : ∀ i, ‖u i‖ ≤ 1) : ball (step p u) := by
    filter_upwards [simple_eval hA hd hU u] with x hx
    obtain ⟨i,_,he⟩ := hx
    change ∑ j, (step (fun i => indicatorConstLp 2 (hA i) (measure_ne_top (gauss (4+n)) _)
      (1:ℝ)) u j x)^2 ≤ 1
    simp_rw [he,← EuclideanSpace.real_norm_sq_eq]
    simpa using pow_le_pow_left₀ (norm_nonneg _) (hu i) 2
  apply Q_le
  intro u v hu hv
  rw [matrix_score]
  exact pair_bound (hb u hu) (hb v hv)

theorem step_trace {u : Fin n → L n} {ε : ℝ}
    (he : ε ≤ 1) (hn : 0 < n)
    (ht : ∀ᵐ x ∂gauss n, (1-ε)*‖x‖ ≤ ∑ j, x j*u j x) :
    ((1-ε)*(∫ x, ‖x‖ ∂gauss n))^2 / n ≤ ∑ i, ‖M n (u i)‖^2 := by
  have hi (j : Fin n) (_ : j ∈ univ) : Integrable (fun x => x j*u j x) (gauss n) :=
    (coord_mem j).integrable_mul (Lp.memLp _)
  have hb := integral_mono_ae ((iso_gauss n).first.const_mul (1-ε)) (integrable_finsetSum _ hi) ht
  rw [integral_const_mul,integral_finsetSum _ hi] at hb
  simp_rw [← M_eval] at hb
  have h0 := mul_nonneg (sub_nonneg.mpr he)
    (integral_nonneg (μ := gauss n) (fun x => norm_nonneg x))
  rw [div_le_iff₀' (by positivity : (0:ℝ) < n)]
  apply (pow_le_pow_left₀ h0 hb 2).trans
  have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun j => M n (u j) j)
  simp only [card_univ,Fintype.card_fin] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact sum_le_sum fun i _ => sq_le_sq.mpr (by simpa using PiLp.norm_apply_le (M n (u i)) i)

/-- Indicators of a finite cone partition produce an ordinary real matrix. Only the numerator
has an approximation error. -/
theorem approx_matrix (hn : 4 ≤ n) {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1) :
    (1+eps)*(((1-ε)*(∫ x, ‖x‖ ∂gauss n))^2 / n)-eps ≤ KG n 4*(171*Real.pi/640) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨m,u,A,hu,hA,hd,hU,hx⟩ := cones (show 0 < 4+k by omega) hε
  let p := fun i => indicatorConstLp 2 (hA i) (measure_ne_top (gauss (4+k)) _) (1:ℝ)
  have hh : ∀ᵐ x ∂gauss (4+k), ∃ i, x ∈ A i ∧ ∀ j, step p u j x = u i j :=
    simple_eval hA hd hU u
  have h1 : ∀ᵐ x ∂gauss (4+k), ∑ j, (step p u j x)^2 = 1 := by
    filter_upwards [hh] with x h
    obtain ⟨i,_,hi⟩ := h
    simp_rw [hi,← EuclideanSpace.real_norm_sq_eq,hu,one_pow]
  have h2 : ∀ᵐ x ∂gauss (4+k), (1-ε)*‖x‖ ≤ ∑ j, x j*step p u j x := by
    filter_upwards [hh] with x h
    obtain ⟨i,hx',hi⟩ := h
    simpa only [hi,PiLp.inner_apply,Real.inner_apply] using hx i x hx'
  have hk := KG_mem (4+k) (show 0 < 4 by decide)
  apply le_trans _ ((matrix_lower p u hu h1).trans
    ((hk.2 _ _ _).trans (mul_le_mul_of_nonneg_left (matrix_upper hA hd hU) hk.1)))
  exact sub_le_sub (mul_le_mul_of_nonneg_left (step_trace he (by omega) h2)
    (by norm_num [eps])) le_rfl

theorem cubic_finite (hn : 4 ≤ n) :
    (1-2*(1+eps)/(n:ℝ))/(171*Real.pi/640) ≤ KG n 4 := by
  let R := ∫ x, ‖x‖ ∂gauss n
  have ht : Tendsto (fun ε : ℝ => (1+eps)*(((1-ε)*R)^2 / n)-eps) (𝓝[>] 0)
      (𝓝 ((1+eps)*(R^2/n)-eps)) := by
    simpa only [ContinuousWithinAt,sub_zero,one_mul] using
      (show Continuous (fun ε : ℝ => (1+eps)*(((1-ε)*R)^2 / n)-eps) by fun_prop).continuousWithinAt
        (x := 0) (s := Set.Ioi 0)
  rw [div_le_iff₀ (by positivity : 0 < 171*Real.pi/640)]
  have hh : (1+eps)*(R^2/n)-eps ≤ KG n 4*(171*Real.pi/640) := by
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
      with ε hε he
    exact approx_matrix hn (show 0 < ε from hε) (show ε < 1 from he).le
  apply le_trans _ hh
  have h := mean_lower (show 0 < n by omega)
  unfold R
  rw [show 1-2*(1+eps)/(n:ℝ) = (1+eps)*(1-2/(n:ℝ))-eps by ring]
  exact sub_le_sub (mul_le_mul_of_nonneg_left h (by norm_num [eps])) le_rfl
end Grothendieck.Cubic

namespace Grothendieck
open Cubic

theorem KG_inf_4_cubic : ENNReal.ofReal (640 / (171 * Real.pi)) ≤ KG_inf 4 := by
  have ht : Tendsto (fun n : ℕ =>
      ENNReal.ofReal ((1-2*(1+eps)/(n:ℝ))/(171*Real.pi/640))) atTop
      (𝓝 (ENNReal.ofReal (640/(171*Real.pi)))) := by
    have h := ((tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (2*(1+eps)))).div_const (171*Real.pi/640)
    simpa [Function.comp_def,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using
      (ENNReal.continuous_ofReal.tendsto _).comp h
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop 4] with n hn
  exact (ENNReal.ofReal_le_ofReal (cubic_finite hn)).trans
    (le_iSup (fun d => ENNReal.ofReal (KG d 4)) n)
end Grothendieck
