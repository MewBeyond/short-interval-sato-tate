import Angles.Supremum
import Angles.Averages

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def maxC (K : ℝ) := √(charge (4050*K))

variable {E : Curve} {X K : ℝ}

theorem maximal_discrepancy (hx : 3 ≤ X) (he : E.Valid)
    (hk : 1 ≤ K) (hs : Fixed E X K) :
    Maximum E X (normal (T X)) (maxC K) := by
  apply maximum_of_bound hx (budget_charge hx hk hs) le_rfl
  intro y h hh u v I hi
  have hn := normal_pos (T_pos hx) (zero_lt_one.trans_le hh.1)
    (edge_mem hi.left hi.order hi.right).1
  exact (div_le_iff₀ (pow_pos hn 2)).mpr (pointwise_all hx he hh hi)

theorem common_discrepancy (hx : 3 ≤ X) (he : E.Valid)
    (hk : 1 ≤ K) (hs : Fixed E X K) :
    Maximum E X plain (maxC K * T X^(5/2:ℝ)) := by
  let B := T X ^ (5/2:ℝ)
  have ht := T_pos hx
  have hB : 0 < B := by unfold B; positivity
  have hb := (budget_charge hx hk hs).scale (sq_nonneg B)
  have hC : √(B^2 * charge (4050*K)) ≤ maxC K * T X^(5/2:ℝ) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB.le, mul_comm]
    exact le_rfl
  apply maximum_of_bound hx hb hC
  intro y h hh u v I hi
  have ha := zero_lt_one.trans_le hh.1
  have hq := (edge_mem hi.left hi.order hi.right).1
  have hp : 0 < plain h (edge u v) := by unfold plain; positivity
  rw [div_le_iff₀ (pow_pos hp 2)]
  apply (pointwise_all hx he hh hi).trans
  have hr := pow_le_pow_left₀ (normal_pos ht ha hq).le (normal_common (T_one hx) ha hq) 2
  apply (mul_le_mul_of_nonneg_left hr (charge_nn (total_nn _ hx y))).trans
  unfold B
  exact le_of_eq (by ring)

theorem original_maximum (hx : 3 ≤ X) (he : E.Valid)
    (hk : 1 ≤ K) (hs : Fixed E X K) :
    Maximum E X plain (maxC K * T X^10) := by
  have h := common_discrepancy hx he hk hs
  refine ⟨h.measurable,h.bounded,h.integrable,h.estimate.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [← Real.rpow_natCast (T X) 10]
  exact Real.rpow_le_rpow_of_exponent_le (T_one hx) (by norm_num)

end Sato
