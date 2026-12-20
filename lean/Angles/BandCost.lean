import Angles.Band
import Angles.Dyad
import Angles.Cauchy

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def tariff (j : ℕ) := ((3:ℝ)/4)^j
def bandPrice (j : ℕ) : ℝ := ((j:ℝ)+1)^2/width j

theorem tariff_pos (j : ℕ) : 0 < tariff j := by unfold tariff; positivity

theorem tariff_total (n : ℕ) : (∑ j ∈ Finset.range n, tariff j) ≤ 4 := by
  have he := geom_sum_mul ((3:ℝ)/4) n
  unfold tariff
  linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 3/4) n]

def remCost (j : ℕ) := ((2:ℝ)/3)^j * (3*(j:ℝ)^2 + 18*j + 45)

theorem price_step (j : ℕ) : bandPrice j / tariff j = remCost j - remCost (j+1) := by
  unfold bandPrice width tariff remCost
  rw [div_div,← mul_pow,div_eq_mul_inv,← inv_pow, show ((2:ℝ)*(3/4))⁻¹ = 2/3 by norm_num,
    pow_succ,Nat.cast_succ]
  ring

theorem price_total (n : ℕ) : (∑ j ∈ Finset.range n, bandPrice j / tariff j) ≤ 45 := by
  simp only [price_step, Finset.sum_range_sub']
  have hp : 0 ≤ remCost n := by unfold remCost; positivity
  have h0 : remCost 0 = 45 := by norm_num [remCost]
  linarith

theorem norm_packet_sum (n : ℕ) (z : ℕ → ℂ) :
    ‖∑ j ∈ Finset.range n, z j‖^2 ≤ 4 * ∑ j ∈ Finset.range n, ‖z j‖^2 / tariff j := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  have hc := weighted_cauchy (Finset.range n) tariff (fun j => ‖z j‖ / tariff j)
    (fun _ _ => (tariff_pos _).le)
  have he (j : ℕ) : tariff j * (‖z j‖ / tariff j) = ‖z j‖ := by
    have := tariff_pos j
    field_simp
  have hh (j : ℕ) : tariff j * (‖z j‖ / tariff j)^2 = ‖z j‖^2/tariff j := by
    have := tariff_pos j
    field_simp
  simp only [he,hh] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right (tariff_total n)
    (Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (tariff_pos j).le))

theorem sum_budget {X B : ℝ} {z : ℕ → ℝ → ℂ} (hx : 0 < X) (hb : 0 ≤ B) (n : ℕ)
    (hc : ∀ j, ContinuousOn (z j) (Icc X (4*X)))
    (hi : ∀ j, Budget X (4*X) (fun y => ‖z j y‖^2) (B * bandPrice j)) :
    Budget X (4*X) (fun y => ‖∑ j ∈ Finset.range n, z j y‖^2) (180*B) := by
  have hh := Budget.sum (Finset.range n) fun j _ => (hi j).div (tariff_pos j).le
  have hp := hh.scale (show (0:ℝ) ≤ 4 by norm_num)
  refine (hp.continuous_mono
    ((continuousOn_finset_sum _ fun j _ => hc j).norm.pow 2)
    (fun y _ => norm_packet_sum n (fun j => z j y))).relax hx.le ?_
  simp only [mul_div_assoc, ← Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_left (price_total n) hb]

end Sato
