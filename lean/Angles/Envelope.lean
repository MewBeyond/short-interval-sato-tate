import Angles.Jets

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def weight (M : ℝ) (m : ℕ) : ℝ := M⁻¹ * min 1 ((M / (m:ℝ))^4)

theorem weight_nn {M : ℝ} (hM : 0 < M) (m : ℕ) : 0 ≤ weight M m := by
  unfold weight
  positivity

theorem weight_plateau {M : ℝ} (hM : 0 < M) (m : ℕ) : weight M m ≤ M⁻¹ :=
  mul_le_of_le_one_right (inv_nonneg.mpr hM.le) (min_le_left _ _)

theorem weight_decay {M : ℝ} (hM : 0 < M) (m : ℕ) :
    weight M m ≤ M ^ 3 / (m:ℝ) ^ 4 := by
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (inv_nonneg.mpr hM.le)).trans ?_
  rw [div_pow, ← mul_div_assoc, show M⁻¹ * M^4 = M^3 by field_simp]

theorem weight_degree {M : ℝ} (hM : 0 < M) {m : ℕ} (hm : 0 < m) :
    weight M m ≤ 1 / (m:ℝ) := by
  have hp : 0 < (m:ℝ) := by positivity
  rcases le_total (m:ℝ) M with h | h
  · exact (weight_plateau hM m).trans (by simpa only [one_div] using one_div_le_one_div_of_le hp h)
  · apply (weight_decay hM m).trans
    field_simp
    exact pow_le_pow_left₀ hM.le h 3

theorem coef_min {u v r : ℝ} {W : ℝ → ℝ} {m : ℕ}
    (hw : Test W u v r) (hu : 0 ≤ u) (ho : u ≤ v)
    (hv : v ≤ π) (hr : 0 < r) (hm : 0 < m) :
    |coef W m| ≤ coeffC * (edge u v+r) / m * min 1 ((r⁻¹/(m:ℝ))^4) := by
  rcases le_total 1 ((r⁻¹/(m:ℝ))^4) with h | h
  · rw [min_eq_left h, mul_one]
    exact low_coefficient hw hu ho hv hr hm
  · rw [min_eq_right h]
    exact high_coefficient hw hu ho hv hr hm

theorem weighted_coef {u v M : ℝ} {W : ℝ → ℝ} {m : ℕ}
    (hw : Test W u v M⁻¹) (hu : 0 ≤ u) (ho : u ≤ v)
    (hv : v ≤ π) (hM : 0 < M) (hm : 0 < m) :
    |coef W m| * deg m ≤ 2 * coeffC * (1 + edge u v*M) * weight M m := by
  have hs := (edge_mem hu ho hv).1
  have hc := coeffC_pos
  have hp : 0 < (m:ℝ) := by positivity
  have he : deg m ≤ 2 * (m:ℝ) := by
    unfold deg
    have : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    linarith
  have h := coef_min hw hu ho hv (inv_pos.mpr hM) hm
  rw [inv_inv] at h
  apply (mul_le_mul h he (deg_pos m).le ((abs_nonneg _).trans h)).trans
  unfold weight
  apply le_of_eq
  field_simp
  ring

end Sato
