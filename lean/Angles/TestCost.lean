import Angles.Averages

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def devC (K : ℝ) := 1445 * angularC * K

theorem devC_pos {K : ℝ} (hk : 1 ≤ K) : 0 < devC K := by
  have h := angularC_pos
  have h' := zero_lt_one.trans_le hk
  unfold devC
  positivity

def energy (E : Curve) (X H b : ℝ) (m : ℕ) (y : ℝ) :=
  S E X (y+b) H m^2 / (deg m ^ 2 * H)

def deviation (E : Curve) (X H b : ℝ) (W : ℝ → ℝ) (y : ℝ) :=
  P E X (y+b) H W - H * coef W 0

variable {X H b K : ℝ} {E : Curve}

theorem energy_cost (hx : 3 ≤ X) (hs : Fixed E X K)
    (hH : 1 ≤ H) (hu : H ≤ X) (hb : b ∈ Icc 0 (2*X)) {m : ℕ} (hm : m ≤ cutoff X) :
    Budget X (2*X) (energy E X H b m) (K * T X ^ 2) := by
  have h₁ := zero_lt_one.trans_le hH
  have h₂ := deg_pos m
  have ht := (hs m hm H hH hu).shift (fun _ => sq_nonneg _)
    (by linarith) hb.1 hb.2
  apply (ht.div (show 0 ≤ deg m ^2 * H by positivity)).relax (by linarith)
  exact le_of_eq (by field_simp)

theorem deviation_measurable (E : Curve) (X H b : ℝ) (W : ℝ → ℝ) :
    Measurable (deviation E X H b W) :=
  ((meas_P E X H W).comp (measurable_id.add measurable_const)).sub measurable_const

theorem smooth_average {M u v : ℝ} {W : ℝ → ℝ}
    (hx : 3 ≤ X) (he : E.Valid) (hk : 1 ≤ K) (hs : Fixed E X K)
    (hH : 1 ≤ H) (hX : H ≤ X) (hb : b ∈ Icc 0 (2*X))
    (hm : 1 ≤ M) (hmx : M ≤ 32*X) (hu : 0 ≤ u) (ho : u ≤ v) (hv : v ≤ π)
    (hw : Test W u v M⁻¹) (hw' : edge u v * M ≤ 16) :
    Budget X (2*X) (fun y => deviation E X H b W y ^ 2)
      (devC K * H * T X^2) := by
  have hxp : 0 ≤ X := by linarith
  have hp := zero_lt_one.trans_le hH
  have hM := zero_lt_one.trans_le hm
  have hk' : 1 ≤ K*T X^2 := one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ (T_one hx))
  have hf (i : ℕ) (hi : i ≤ cutoff X) := energy_cost hx hs hH hX hb hi
  have hq := weighted_cost hx hk' hf (weight M) (weight_nn hM)
  have hr := hq.relax hxp (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (weight_total hm (cutoff X))) (zero_le_one.trans hk'))
  have hc := angularC_pos
  have ht := hr.scale (show 0 ≤ angularC*H*17^2 by positivity)
  refine (ht.relax hxp (le_of_eq (by unfold devC; ring))).mono
    ((deviation_measurable _ _ _ _ _).pow_const 2) ?_
  intro y _
  refine ⟨sq_nonneg _,?_⟩
  let F := fun i => energy E X H b i y
  have h₁ (i : ℕ) : 0 ≤ F i := div_nonneg (sq_nonneg _) (by positivity)
  have h₂ (i : ℕ) (_ : i ≤ cutoff X) :
      S E X (y+b) H i ^ 2 ≤ deg i^2 * H * F i := by
    have hd := deg_pos i
    unfold F energy
    rw [mul_div_cancel₀ _ (by positivity)]
  apply (angular_variance hx he hw hu ho hv hm hmx hH h₁ h₂).trans
  have hl := (edge_mem hu ho hv).1
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith : 1 + edge u v*M ≤ 17) 2) (by positivity))
    (variance_nonneg hM _ h₁)

end Sato
