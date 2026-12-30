module

public import Grothendieck.ChiFour
public import Grothendieck.CubicLimit

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Grothendieck
namespace FS

theorem stationary :
    (∫ x, ‖x‖^2 / max (2*l) (t*‖x‖) ∂gauss 4) ≤ (4:ℝ) := by
  have ht : 0 < t := by norm_num [t]
  have hs : 0 < s := by norm_num [s]
  have he (x : Vec 4) :
      ‖x‖^2 / max (2*l) (t*‖x‖) = (‖x‖ - cut 1 x + cut 2 x/s)/t := by
    rw [show 2*l = t*s by unfold l; ring]
    by_cases hx : ‖x‖ ≤ s
    · rw [max_eq_left (mul_le_mul_of_nonneg_left hx ht.le)]
      simp only [cut,hx,↓reduceIte,pow_one,sub_self,zero_add]
      field_simp
    · have hp := hs.trans (lt_of_not_ge hx)
      rw [max_eq_right (mul_le_mul_of_nonneg_left (le_of_not_ge hx) ht.le)]
      simp only [cut,hx,↓reduceIte,sub_zero,zero_div,add_zero]
      field_simp
  simp_rw [he]
  have hi := (iso_gauss 4).first
  rw [integral_div,integral_add (show Integrable (fun x => ‖x‖ - cut 1 x) (gauss 4) from
    hi.sub (cut_int _)) ((cut_int 2).div_const s),integral_sub hi (cut_int 1),integral_div,
    div_le_iff₀ ht]
  change (∫ x, ‖x‖ ∂gauss 4) - T 1 + T 2 / s ≤ 4*t
  unfold t s
  linarith [T_one,T_two,mean_bound]

theorem cap_eq :
    (∫ x, max l (t*‖x‖-l) ∂gauss 4) =
      t*((∫ x, ‖x‖ ∂gauss 4) - T 1 + s*T 0)-l := by
  have ht : 0 < t := by norm_num [t]
  have he (x : Vec 4) : max l (t*‖x‖-l) = t*(‖x‖-cut 1 x+s*cut 0 x)-l := by
    by_cases hx : ‖x‖ ≤ s
    · rw [max_eq_left (show t*‖x‖-l ≤ l by unfold l; nlinarith)]
      simp only [cut,hx,↓reduceIte,pow_zero,pow_one,l]
      ring
    · rw [max_eq_right (show l ≤ t*‖x‖-l by unfold l; nlinarith)]
      simp [cut,hx]
  simp_rw [he]
  have hi := (iso_gauss 4).first
  have hj : Integrable (fun x => ‖x‖ - cut 1 x) (gauss 4) := hi.sub (cut_int 1)
  rw [integral_sub ((hj.fun_add ((cut_int 0).const_mul s)).const_mul t) (integrable_const _),
    integral_const_mul,integral_const,probReal_univ,one_smul,
    integral_add hj ((cut_int _).const_mul s), integral_sub hi (cut_int _),integral_const_mul]
  rfl
end FS

theorem KG_inf_4_fs8 : ENNReal.ofReal (117839/100000) ≤ KG_inf 4 := by
  open FS in
    have h := davie_reeds_inf (n := 4) (t := t) (l := l) (by decide)
      (by norm_num [t]) (by norm_num [l,t,s]) (by norm_num [l,t,s]) (by simpa using stationary)
    apply le_trans _ h
    apply ENNReal.ofReal_le_ofReal
    have hp : 0 < ∫ x, max l (t*‖x‖-l) ∂gauss 4 := by
      have hb := integral_mono (integrable_const l)
        ((integrable_const l).sup (((iso_gauss 4).first.const_mul t).sub (integrable_const l)))
        (fun _ => le_max_left _ _)
      rw [integral_const,probReal_univ,one_smul] at hb
      exact lt_of_lt_of_le (by norm_num [l,t,s]) hb
    rw [le_div_iff₀ hp,cap_eq]
    unfold l t s
    linarith [mean_bound,T_zero,T_one]

theorem hadmissible_of_inf {b K : ℝ} (hb : ENNReal.ofReal b ≤ KG_inf 4)
    (h : hadmissible K) : b ≤ K :=
  (ENNReal.ofReal_le_ofReal_iff h.1).mp ((hb.trans quaternion_bridge).trans
    (iInf₂_le K h))

theorem hadmissible_ge_fs8 {K : ℝ} (h : hadmissible K) : (117839 : ℝ) / 100000 ≤ K :=
  hadmissible_of_inf KG_inf_4_fs8 h

theorem KG_H_ge_fs8 : ENNReal.ofReal ((117839 : ℝ) / 100000) ≤ KG_H :=
  KG_inf_4_fs8.trans quaternion_bridge

theorem hadmissible_ge_cubic {K : ℝ} (h : hadmissible K) : 640 / (171 * Real.pi) ≤ K :=
  hadmissible_of_inf KG_inf_4_cubic h

theorem KG_H_ge_cubic : ENNReal.ofReal (640 / (171 * Real.pi)) ≤ KG_H :=
  KG_inf_4_cubic.trans quaternion_bridge

theorem cubic_gt_119133 : (119133 : ℝ) / 100000 < 640 / (171 * Real.pi) := by
  rw [lt_div_iff₀ (by positivity : 0 < 171 * Real.pi)]
  linarith [Real.pi_lt_d6]

theorem hadmissible_ge_119133 {K : ℝ} (h : hadmissible K) : (119133 : ℝ) / 100000 ≤ K :=
  cubic_gt_119133.le.trans (hadmissible_ge_cubic h)

theorem KG_H_ge_119133 : ENNReal.ofReal ((119133 : ℝ) / 100000) ≤ KG_H :=
  (ENNReal.ofReal_le_ofReal cubic_gt_119133.le).trans KG_H_ge_cubic
end Grothendieck
