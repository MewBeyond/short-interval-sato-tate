import Angles.Parts
import Angles.PrimitiveBound
import Angles.Mass

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

variable {u v r t : ℝ} {W : ℝ → ℝ} {m j : ℕ}

theorem jet_sine_est (hw : Test W u v r)
    (hu : 0 ≤ u) (ho : u ≤ v) (hv : v ≤ π) (hr : 0 < r)
    (hj : 0 < j) (hm : 0 < m) (ht : t ∈ Icc (0:ℝ) π) :
    |iteratedDeriv j W t * primSin m j t| ≤
    (jetBound j * (r⁻¹)^j * (((j:ℝ)+1) * (edge u v + 2*r) / (m:ℝ)^j)) *
      curtain u v r t := by
  rw [abs_mul, mul_right_comm _ _ (curtain _ _ _ _)]
  apply (mul_le_mul_of_nonneg_right (hw.jet j hj t) (abs_nonneg _)).trans
  by_cases h : t ∈ band u r ∨ t ∈ band v r
  · have h₁ := curtain_nn u v r t
    have h₂ := jetBound_pos j
    refine mul_le_mul_of_nonneg_left ((primSin_estimate hm j ht).trans ?_) (by positivity)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (edge_band hu ho hv h)
      (by positivity)) (by positivity)
  · simp [curtain_vanish h]

theorem jet_est (hw : Test W u v r)
    (hu : 0 ≤ u) (ho : u ≤ v) (hv : v ≤ π) (hr : 0 < r)
    (hj : 0 < j) (hm : 0 < m) :
    (2/π) * action W j (primSin m j) ≤
    (jetBound j * (r⁻¹)^j * (((j:ℝ)+1) * (edge u v + 2*r) / (m:ℝ)^j)) * (8*r) := by
  have h₁ := (edge_mem hu ho hv).1
  have h₂ := jetBound_pos j
  unfold action
  refine (mul_le_of_le_one_left (abs_nonneg _) normal_range.2).trans ?_
  exact area_abs hr (by positivity)
    ((hw.smooth.ct j).mul (primSin_ct m j)).integrableOn_Icc
    (fun _ ht => jet_sine_est hw hu ho hv hr hj hm ht)

def coeffC : ℝ := 128 * (jetBound 1 + jetBound 5)

theorem coeffC_one : 1 ≤ coeffC := by
  unfold coeffC
  linarith [jetBound_one 1, jetBound_one 5]

theorem coeffC_pos : 0 < coeffC := zero_lt_one.trans_le coeffC_one

theorem low_coefficient (hw : Test W u v r) (hu : 0 ≤ u)
    (ho : u ≤ v) (hv : v ≤ π) (hr : 0 < r) (hm : 0 < m) :
    |coef W m| ≤ coeffC * (edge u v + r) / m := by
  have ha : 0 < (m:ℝ) := by positivity
  have hs := (edge_mem hu ho hv).1
  rw [coef_first hw hm]
  apply (jet_est hw hu ho hv hr (by decide : 0 < 1) hm).trans
  push_cast
  unfold coeffC
  field_simp
  have h₁ := jetBound_pos 1
  have h₅ := jetBound_pos 5
  nlinarith only [mul_nonneg h₁.le hs, mul_pos h₁ hr,
    mul_nonneg h₅.le hs, mul_pos h₅ hr]

theorem high_coefficient (hw : Test W u v r) (hu : 0 ≤ u)
    (ho : u ≤ v) (hv : v ≤ π) (hr : 0 < r) (hm : 0 < m) :
    |coef W m| ≤ coeffC * (edge u v + r) / m * (r⁻¹ / m)^4 := by
  have ha : 0 < (m:ℝ) := by positivity
  have hs := (edge_mem hu ho hv).1
  rw [coef_fifth hw hm]
  apply (jet_est hw hu ho hv hr (by decide : 0 < 5) hm).trans
  push_cast
  unfold coeffC
  field_simp
  have h₁ := jetBound_pos 1
  have h₅ := jetBound_pos 5
  nlinarith only [mul_nonneg h₁.le hs, mul_pos h₁ hr,
    mul_nonneg h₅.le hs, mul_pos h₅ hr]

end Sato
