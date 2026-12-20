import Angles.Height

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

variable {E : Curve} {X h K : ℝ} {m : ℕ} {s s' : Finset ℕ} {γ : ℕ → ℝ}

theorem log_gain (he : E.Valid) (hx : 3 ≤ X) {t : ℝ} (j : ℕ)
    (ht : |t|+3 ≤ 6 * width j * X) (m : ℕ) :
    heightLog E m (|t|+3) ≤ 2*((j:ℝ)+1)*heightLog E m X := by
  have hx' : 0 < X := by linarith
  have hw := width_pos j
  have hs := T_height he hx m
  have hb : log 6 ≤ T X := Real.log_le_log (by norm_num) (by linarith)
  have ha : log 2 ≤ T X := Real.log_le_log (by norm_num) (by linarith)
  have hc := Real.log_le_log (by positivity) ht
  rw [Real.log_mul (by positivity) hx'.ne',Real.log_mul (by norm_num) hw.ne',
    width,Real.log_pow] at hc
  have hh : 0 ≤ (j:ℝ) := by positivity
  have hl := mul_le_mul_of_nonneg_left (ha.trans hs) hh
  have hp := mul_nonneg hh ((T_pos hx).le.trans hs)
  rw [height_eq he (by positivity)]
  have hi := height_eq he hx' m
  have hT : T X = log 2 + log X := Real.log_mul (by norm_num) hx'.ne'
  rw [show T (|t|+3) = log 2 + log (|t|+3) from Real.log_mul (by norm_num) (by positivity)]
  linarith

def localScale (E : Curve) (m : ℕ) (K X : ℝ) := 2*K*deg m*heightLog E m X

theorem localScale_nn (he : E.Valid) (hx : 3 ≤ X) (hk : 0 ≤ K) (m : ℕ) :
    0 ≤ localScale E m K X := by
  have ht := (T_pos hx).trans_le (T_height he hx m)
  have hd := deg_pos m
  unfold localScale
  positivity

theorem Density.band (he : E.Valid) (hx : 3 ≤ X) (hk : 0 ≤ K) (hh : 1 ≤ h)
    (hd : Density E m K s γ) (hs : s' ⊆ s) {j : ℕ}
    (hw : Wide s' γ (width j*(X/h))) :
    LocalCount s' γ (((j:ℝ)+1)*localScale E m K X) := by
  intro t
  have hi := localScale_nn he hx hk m
  by_cases ha : (neighborhood s' γ t).Nonempty
  · obtain ⟨i,hi'⟩ := ha
    obtain ⟨hi',hb⟩ := Finset.mem_filter.mp hi'
    have h0 : 0 ≤ X := by linarith
    have hc : X/h ≤ X := div_le_self h0 hh
    have hz := mul_le_mul_of_nonneg_left hc (width_pos j).le
    have hh' := mul_le_mul_of_nonneg_right (width_one j) h0
    have hu : |t|+3 ≤ 6*width j*X := by
      rw [abs_sub_comm] at hb
      have he' := abs_add_le (t-γ i) (γ i)
      rw [sub_add_cancel] at he'
      linarith [hw i hi']
    have hsub : neighborhood s' γ t ⊆ neighborhood s γ t := Finset.filter_subset_filter _ hs
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) ((hd t).trans ?_)
    refine (mul_le_mul_of_nonneg_left (log_gain he hx j hu m)
      (mul_nonneg hk (deg_pos m).le)).trans ?_
    exact le_of_eq (by unfold localScale; ring)
  · rw [Finset.not_nonempty_iff_eq_empty.mp ha,Finset.card_empty,Nat.cast_zero]
    positivity

end Sato
