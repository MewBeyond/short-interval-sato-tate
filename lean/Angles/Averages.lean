import Angles.Pointwise
import Angles.Harmonic

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

theorem weighted_cost {X A : ℝ} (hx : 3 ≤ X) (ha : 1 ≤ A) {F : ℕ → ℝ → ℝ}
    (hf : ∀ i, i ≤ cutoff X → Budget X (2*X) (F i) A)
    (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Budget X (2*X) (fun y => 1 + F 0 y + ∑ i ∈ Finset.Icc 1 (cutoff X), w i * F i y)
      ((2 + ∑ i ∈ Finset.Icc 1 (cutoff X), w i) * A) := by
  have hh := Budget.sum (Finset.Icc 1 (cutoff X))
    (F := fun i y => w i * F i y) (B := fun i => w i * A)
    (fun i hi => (hf i (Finset.mem_Icc.mp hi).2).scale (hw i))
  have hh' := ((Budget.const (by linarith : 0 ≤ X) 1).add (hf 0 (Nat.zero_le _))).add hh
  apply hh'.relax (by linarith)
  rw [← Finset.sum_mul]
  linarith

variable {X K : ℝ} {E : Curve}

theorem budget_level (hx : 3 ≤ X) (hk : 1 ≤ K) (hs : Fixed E X K)
    {j : ℕ} (hj : j ∈ levels X) :
    Budget X (2*X) (levelCost E X j) (1350*K/T X) := by
  let M := lowScale (sixth (width j)) (sixth (T X))
  let A := 50*K*T X^4
  let F := fun i y => peak E X i j y
  have ht := T_one hx
  have hp := T_pos hx
  have ha : 1 ≤ A :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ ht)
  have hF : ∀ i, i ≤ cutoff X → Budget X (2*X) (F i) A :=
    fun _ hi => prefix_cost hx hk hs hi hj
  have hm : 1 ≤ M := low_one _ _
  have hm' := zero_lt_one.trans_le hm
  have hxp : 0 ≤ X := by linarith
  have hb := zero_le_one.trans ha
  have hy := (weighted_cost hx ha hF (weight M) (weight_nn hm')).relax hxp
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl (weight_total hm (cutoff X))) hb)
  have hz := (weighted_cost hx ha hF (fun i => 1/(i:ℝ)) (fun _ => by positivity)).relax hxp
    (mul_le_mul_of_nonneg_right (show 2 + (∑ i ∈ Finset.Icc 1 (cutoff X), 1/(i:ℝ))
      ≤ 22*T X by linarith [cut_logs hx]) hb)
  have hc := (hy.div (show 0 ≤ T X^5 by positivity)).add
    (hz.div (show 0 ≤ T X^6 by positivity))
  apply hc.relax hxp
  unfold A
  apply le_of_eq
  field_simp
  ring

theorem budget_total (hx : 3 ≤ X) (hk : 1 ≤ K) (hs : Fixed E X K) :
    Budget X (2*X) (total E X) (4050*K) := by
  have hp := T_pos hx
  have h₁ := zero_lt_one.trans_le hk
  have hb := Budget.sum (levels X) (F := levelCost E X)
    (B := fun _ => 1350*K/T X) (fun _ hj => budget_level hx hk hs hj)
  apply hb.relax (by linarith)
  rw [Finset.sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (levels_bound hx) (by positivity)).trans
  exact le_of_eq (by field_simp; ring)

theorem budget_charge (hx : 3 ≤ X) (hk : 1 ≤ K) (hs : Fixed E X K) :
    Budget X (2*X) (fun y => charge (total E X y)) (charge (4050*K)) :=
  (Budget.const (by linarith : 0 ≤ X) _).add
    ((budget_total hx hk hs).scale (mul_nonneg (by norm_num) angularC_pos.le))

end Sato
