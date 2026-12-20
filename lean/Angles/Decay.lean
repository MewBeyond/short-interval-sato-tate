import Angles.Envelope

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

theorem scaled_coefficient {u v r : ℝ} {W : ℝ → ℝ} {m : ℕ}
    (hw : Test W u v r) (hu : 0 ≤ u) (ho : u ≤ v)
    (hv : v ≤ π) (hr : 0 < r) (hm : 0 < m) :
    |coef W m| ≤ 8 * coeffC * (edge u v / m + 1 / (m:ℝ)^2) / (1 + m*r)^3 := by
  have hp : 0 < (m:ℝ) := by positivity
  have hc := coeffC_pos
  have hs := (edge_mem hu ho hv).1
  rw [le_div_iff₀ (by positivity)]
  rcases le_total ((m:ℝ)*r) 1 with h | h
  · have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 1+(m:ℝ)*r)
      (show 1 + (m:ℝ)*r ≤ 2 by linarith) 3
    have h' : r ≤ 1 / (m:ℝ) := (le_div_iff₀ hp).mpr (by linarith)
    have hl := (low_coefficient hw hu ho hv hr hm).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_left h' (edge u v)) hc.le) hp.le)
    apply (mul_le_mul hl hh (by positivity) ((abs_nonneg _).trans hl)).trans
    apply le_of_eq
    field_simp
    ring
  · have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 1+(m:ℝ)*r)
      (show 1 + (m:ℝ)*r ≤ 2*((m:ℝ)*r) by linarith) 3
    have h' : edge u v + r ≤ edge u v * ((m:ℝ)*r) + r :=
      add_le_add_right (le_mul_of_one_le_right hs h) _
    have hl := (high_coefficient hw hu ho hv hr hm).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h' hc.le) hp.le) (by positivity))
    apply (mul_le_mul hl hh (by positivity) ((abs_nonneg _).trans hl)).trans
    apply le_of_eq
    field_simp
    ring

theorem coef_tail {u v M : ℝ} {W : ℝ → ℝ} {m : ℕ}
    (hw : Test W u v M⁻¹) (hu : 0 ≤ u) (ho : u ≤ v)
    (hv : v ≤ π) (hM : 1 ≤ M) (hm : 0 < m) :
    |coef W m| * deg m ≤ 6 * coeffC * M^4 / (m:ℝ)^4 := by
  have hp := zero_lt_one.trans_le hM
  have hc := coeffC_pos
  have hs := (edge_mem hu ho hv).1
  have hs' : 1 + edge u v * M ≤ 3*M := by
    linarith [mul_le_mul_of_nonneg_right (edge_mem hu ho hv).2 hp.le]
  apply (weighted_coef hw hu ho hv hp hm).trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ 2*coeffC))
    (weight_decay hp m) (weight_nn hp m) (by positivity)).trans
  apply le_of_eq
  ring

end Sato
