import Angles.Wave

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

variable {s : Finset ℕ} {γ : ℕ → ℝ} {X h V B : ℝ}

theorem low_packet (hx : 0 < X) (hv : 1 ≤ V) (hb : 0 ≤ B) (hw : Wide s γ V)
    (hl : LocalCount s γ B) :
    Budget X (5*X) (fun x => ‖wave s γ x‖^2) (3600*V*B^2 / X) := by
  have hp := log_packet hx hv hb hw hl (c := fun _ => 1) (C := 1) (by simp)
  rw [one_pow,mul_one] at hp
  refine (hp.div hx.le).continuous_mono (fun x ht =>
    ((wave_cont s γ (hx.trans_le ht.1)).norm.pow 2).continuousWithinAt) ?_
  intro x ht
  have hy := hx.trans_le ht.1
  rw [wave_packet, norm_div,div_pow, Complex.norm_real,Real.norm_eq_abs, sq_abs,Real.sq_sqrt hy.le]
  exact div_le_div_of_nonneg_left (sq_nonneg _) hx ht.1

theorem low_budget (hx : 0 < X) (hh : 0 < h) (hx' : h ≤ X) (hb : 0 ≤ B)
    (hw : Wide s γ (X/h)) (hl : LocalCount s γ B) :
    Budget X (4*X) (fun y => ‖Z s γ h y‖^2) (3600*h*B^2) := by
  have hp := low_packet hx ((one_le_div hh).mpr hx') hb hw hl
  have hi := hp.short_average (fun _ ht =>
    (wave_cont s γ (hx.trans_le ht.1)).continuousWithinAt) hx hh hx'
  rw [show h^2 * (3600*(X/h)*B^2/X) = 3600*h*B^2 by field_simp] at hi
  refine hi.continuous_mono (fun _ ht =>
    ((Z_cont s γ hh.le (hx.trans_le ht.1)).norm.pow 2).continuousWithinAt) ?_
  intro y hy
  have hy' := hx.trans_le hy.1
  rw [Z_integral s γ hh.le hy']
  apply short_cauchy hh
  intro t ht
  exact ((wave_cont s γ (add_pos_of_pos_of_nonneg hy' ht.1)).comp
    (f := fun v => y+v) (continuousAt_const.add continuousAt_id)).continuousWithinAt

theorem high_packet (hx : 0 < X) (hv : 1 ≤ V) (hb : 0 ≤ B) (hw : Wide s γ V)
    (hl : LocalCount s γ B) (ha : ∀ i ∈ s, V ≤ |γ i|) :
    Budget X (5*X) (fun x => ‖strand s γ x‖^2) (18000*X*B^2/V) := by
  have hv' : 0 < V := by linarith
  have hc (i : ℕ) (hi : i ∈ s) : ‖(rho (γ i))⁻¹‖ ≤ V⁻¹ := by
    rw [norm_inv]
    exact one_div_le_one_div_of_le hv' ((ha i hi).trans (rho_norm _)) |>
      (fun h => by simpa only [one_div] using h)
  have hp := (log_packet hx hv hb hw hl hc).scale (show 0 ≤ 5*X by positivity)
  rw [show 5*X*(3600*V*B^2*(V⁻¹)^2) = 18000*X*B^2/V by field_simp; ring] at hp
  refine hp.continuous_mono (fun _ ht =>
    ((strand_cont s γ (hx.trans_le ht.1)).norm.pow 2).continuousWithinAt) ?_
  intro x ht
  rw [strand_packet,norm_mul,mul_pow, Complex.norm_real,Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (hx.trans_le ht.1).le]
  exact mul_le_mul_of_nonneg_right ht.2 (sq_nonneg _)

theorem high_budget (hx : 0 < X) (hh : 0 < h) (hx' : h ≤ X)
    (hv : 1 ≤ V) (hb : 0 ≤ B) (hw : Wide s γ V) (hl : LocalCount s γ B)
    (ha : ∀ i ∈ s, V ≤ |γ i|) :
    Budget X (4*X) (fun y => ‖Z s γ h y‖^2) (72000*X*B^2/V) := by
  have hp := high_packet hx hv hb hw hl ha
  have hl' := hp.shift_five (fun _ => sq_nonneg _) hx.le le_rfl hx.le
  have hr := hp.shift_five (fun _ => sq_nonneg _) hx.le hh.le hx'
  have hq := (hr.add hl').scale (by norm_num : (0:ℝ) ≤ 2)
  rw [show 2*(18000*X*B^2/V + 18000*X*B^2/V) = 72000*X*B^2/V by ring] at hq
  refine hq.continuous_mono (fun _ ht =>
    ((Z_cont s γ hh.le (hx.trans_le ht.1)).norm.pow 2).continuousWithinAt) ?_
  intro y _
  unfold Z
  rw [add_zero]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  linarith only [sq_nonneg (‖strand s γ (y+h)‖-‖strand s γ y‖)]

end Sato
