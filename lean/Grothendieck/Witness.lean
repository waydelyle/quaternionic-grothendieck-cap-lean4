module

public import Grothendieck.Envelope
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter
open scoped RealInnerProductSpace Topology
namespace Grothendieck
variable {N n m : ℕ} {μ : Measure (Vec N)} {l D t : ℝ}

theorem trace_lower (hN : 0 < N) (hD : 0 ≤ D)
    (p : Fin m → ℝ) (X : Fin m → Fin N → ℝ) (u : Fin m → Vec N)
    (hu : ∀ i, ‖u i‖ = 1) (hp : ∑ i, p i = 1) :
    D * (∑ t, moment X u t t)^2 / N - l ≤ Q N (bell D l p X) := by
  apply le_trans _ (score_le_Q (bell D l p X) (fun i => (hu i).le) (fun i => (hu i).le))
  rw [bell_score]
  simp only [real_inner_self_eq_norm_sq, hu, one_pow, mul_one, ← mul_sum, hp]
  refine sub_le_sub ?_ le_rfl
  rw [div_le_iff₀ (by positivity : (0:ℝ) < N), mul_assoc, mul_comm _ (N:ℝ)]
  apply mul_le_mul_of_nonneg_left _ hD
  have h := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun j => moment X u j j)
  simp only [card_univ,Fintype.card_fin] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro i _
  exact sq_le_sq.mpr (by simpa using PiLp.norm_apply_le (moment X u i) i)

theorem cones (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (u : Fin m → Vec N) (A : Fin m → Set (Vec N)),
      (∀ i, ‖u i‖ = 1) ∧ (∀ i, MeasurableSet (A i)) ∧
      Pairwise (Function.onFun Disjoint A) ∧ (⋃ i, A i) = Set.univ ∧
      ∀ i, ∀ x ∈ A i, (1-ε)*‖x‖ ≤ ⟪x,u i⟫ := by
  classical
  let S := Metric.sphere (0 : Vec N) 1
  let U (a : S) : Set S := {x | 1-ε < ⟪(x : Vec N),(a : Vec N)⟫}
  have ho (a : S) : IsOpen (U a) :=
    isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)
  have hc : (Set.univ : Set S) ⊆ ⋃ a, U a := by
    intro x _
    apply Set.mem_iUnion.mpr
    refine ⟨x, ?_⟩
    change 1-ε < ⟪(x : Vec N),(x : Vec N)⟫
    rw [real_inner_self_eq_norm_sq, show ‖(x : Vec N)‖ = 1 from by simp]
    linarith
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho hc
  let e := Fintype.equivFin s
  let u := fun i => (e.symm i).val.val
  let V := fun i => {x : Vec N | (1-ε)*‖x‖ ≤ ⟪x,u i⟫}
  have hm (i) : MeasurableSet (V i) :=
    (isClosed_le (continuous_const.mul continuous_norm) (continuous_id.inner continuous_const)).measurableSet
  refine ⟨_,u,disjointed V, fun i => by simp [u], ?_,
    disjoint_disjointed V, ?_, fun i _ h => disjointed_subset V i h⟩
  · intro i
    rw [disjointed_eq_inter_compl]
    exact (hm _).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hm j).compl)
  · rw [iUnion_disjointed]
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨w,hw,_⟩ := unit_support hN x
    let y : S := ⟨if x = 0 then w else ‖x‖⁻¹ • x,by
      split
      · simp [S,hw]
      · rename_i hx
        simp [S,norm_smul,hx]⟩
    obtain ⟨a,ha,hy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
    refine Set.mem_iUnion.mpr ⟨e ⟨a,ha⟩, ?_⟩
    change (1-ε)*‖x‖ ≤ ⟪x,u _⟫
    by_cases hx : x = 0
    · simp [hx]
    · change 1-ε < ⟪(y : Vec N),(a : Vec N)⟫ at hy
      simp only [y,hx,↓reduceIte,real_inner_smul_left,← div_eq_inv_mul] at hy
      simpa [u] using ((lt_div_iff₀ (norm_pos_iff.mpr hx)).mp hy).le

theorem cell_trace (ν : Fin m → Measure (Vec N)) (u : Fin m → Vec N) (ε : ℝ)
    (hi : ∀ i t, Integrable (fun x : Vec N => x t) (ν i))
    (hi' : ∀ i, Integrable (fun x => ‖x‖) (ν i))
    (ha : ∀ i, ∀ᵐ x ∂ν i, (1-ε)*‖x‖ ≤ ⟪x, u i⟫) :
    (1-ε)*(∫ x, ‖x‖ ∂(∑ i, ν i)) ≤ ∑ t, moment (fun i j => ∫ x, x j ∂ν i) u t t := by
  have h (i : Fin m) : (1-ε)*(∫ x, ‖x‖ ∂ν i) ≤
      ∑ t, (∫ x, x t ∂ν i) * u i t := by
    have hil (t : Fin N) (_ : t ∈ univ) := (hi i t).mul_const (u i t)
    have hh := integral_mono_ae ((hi' i).const_mul (1-ε)) (integrable_finsetSum _ hil)
      (show ∀ᵐ x ∂ν i, (1-ε)*‖x‖ ≤ ∑ t, x t * u i t from by
        simpa only [PiLp.inner_apply, Real.inner_apply] using ha i)
    rw [integral_const_mul, integral_finsetSum _ hil] at hh
    simpa only [integral_mul_const] using hh
  rw [integral_finsetSum_measure (fun i _ => hi' i), mul_sum]
  apply (sum_le_sum (s := univ) (fun i _ => h i)).trans
  rw [sum_comm]
  apply sum_le_sum
  intro t _
  let f : Vec N →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) t
  change _ ≤ f (∑ i, (∫ x, x t ∂ν i) • u i)
  rw [map_sum]
  exact le_rfl

theorem davie_reeds (hμ : Iso μ) (hn : 0 < n) (hN : n ≤ N) (hl : 0 < l) (hD : 0 ≤ D)
    (hs : D * (∫ x, rad n x ^ 2 / max (2*l) (t*rad n x) ∂μ) ≤ n) :
    (D * (∫ x, ‖x‖ ∂μ)^2 / N - l) / (∫ x, max l (t * rad n x-l) ∂μ) ≤ KG N n := by
  have := hμ.prob
  have hpos := hn.trans_le hN
  let M := ∫ x, ‖x‖ ∂μ
  let B := ∫ x, max l (t * rad n x-l) ∂μ
  have hb' : 0 < B := hl.trans_le (by
    simpa [B] using integral_mono (integrable_const l) (hμ.cap_int n l t)
      (fun _ => le_max_left _ _))
  apply KG_lower hn
  intro K hK
  rw [div_le_iff₀ hb']
  have hlim : Tendsto (fun ε : ℝ => D * ((1-ε)*M)^2 / N - l) (𝓝[>] 0)
      (𝓝 (D * M^2 / N - l)) := by
    simpa only [ContinuousWithinAt, sub_zero,one_mul] using
      (show Continuous (fun ε : ℝ => D * ((1-ε)*M)^2 / N - l) by fun_prop).continuousWithinAt
        (x := 0) (s := Set.Ioi 0)
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with ε hε he
  obtain ⟨m,u,A,hu,hA,hd,hU,hx⟩ := cones hpos (show 0 < ε from hε)
  let ν := fun i => μ.restrict (A i)
  have hsum : ∑ i, ν i = μ := by
    rw [show ∑ i, ν i = μ.restrict (⋃ i, A i) by
      rw [Measure.restrict_iUnion hd hA, Measure.sum_fintype], hU, Measure.restrict_univ]
  let p := fun i => (ν i).real Set.univ
  have hp : ∑ i, p i = 1 := by
    have hh := integral_finsetSum_measure (μ := ν) (s := univ)
      (f := fun _ : Vec N => (1:ℝ)) (fun _ _ => integrable_const _)
    rw [hsum] at hh
    simpa [p, integral_const, measureReal_def] using hh.symm
  have hi (i : Fin m) (j : Fin N) : Integrable (fun x : Vec N => x j) (ν i) :=
    hμ.first.restrict.mono' (by fun_prop) (.of_forall fun x => PiLp.norm_apply_le x j)
  let b := fun i j => (∫ x, x j ∂ν i) / p i
  have hb (i : Fin m) (j : Fin N) : (∫ x, x j ∂ν i) = p i * b i j := by
    by_cases hz : p i = 0
    · have hn' : ν i = 0 := Measure.measure_univ_eq_zero.mp
        ((measureReal_eq_zero_iff (measure_ne_top (ν i) Set.univ)).mp hz)
      rw [hz,zero_mul,hn',integral_zero_measure]
    · exact (mul_div_cancel₀ _ hz).symm
  have ht := cell_trace ν u ε hi (fun _ => hμ.first.restrict) (fun i =>
    (ae_restrict_mem (μ := μ) (hA i)).mono fun x hxi => hx i x hxi)
  simp only [hsum,hb] at ht
  have hq : Q n (bell D l p (fun i j => p i*b i j)) ≤ B := by
    apply partition_bound hl hD ν (X := fun x => x.ofLp) hi hb
    · intro C
      rw [hsum]
      exact (envelope hμ hn hN hl hD hs C).1
    · intro C
      rw [hsum]
      exact (envelope hμ hn hN hl hD hs C).2
  apply le_trans _ ((trace_lower (l := l) hpos hD p (fun i j => p i*b i j) u hu hp).trans
    ((hK.2 m m _).trans (mul_le_mul_of_nonneg_left hq hK.1)))
  have hm : 0 ≤ (1-ε)*M := mul_nonneg (sub_nonneg.mpr (show ε < 1 from he).le)
    (integral_nonneg fun _ => norm_nonneg _)
  exact sub_le_sub (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm ht 2) hD) (Nat.cast_nonneg _)) le_rfl
end Grothendieck
