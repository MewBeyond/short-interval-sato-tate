import Angles.Blocks
import Angles.Budget

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

variable {E : Curve} {X K : ℝ} {m j : ℕ}

theorem pieces_cost (hx : 3 ≤ X) (hs : Fixed E X K) (hm : m ≤ cutoff X)
    (hj : width j ≤ X) (b : ℝ) (h0 : 0 ≤ b) (h1 : b + 2 * width j ≤ 2 * X) :
    Budget X (2*X) (fun y => pieces E X m j (y+b))
      (((j:ℝ)+1) * (K * deg m ^ 2 * width j * T X ^ 2)) := by
  induction j generalizing b with
  | zero =>
    have ha := (hs m hm (width 0) (width_one 0) hj).shift
      (fun _ => sq_nonneg _) (by linarith) h0 (by linarith [width_pos 0])
    simpa only [width, pow_zero, pieces, blocks, Nat.cast_zero, zero_add, one_mul] using ha
  | succ j ih =>
    have hl := width_succ j
    have hp := width_pos j
    have b₁ := ih (by linarith) b h0 (by linarith)
    have b₂ := ih (by linarith) (b + width (j+1)) (by linarith) (by linarith)
    have b₃ := (hs m hm (width (j+1)) (width_one _) hj).shift
      (fun _ => sq_nonneg _) (by linarith) h0 (by linarith)
    have ha := b₃.add (b₁.add b₂)
    simp_rw [pieces_succ, add_assoc]
    apply ha.relax (by linarith)
    rw [Nat.cast_succ, hl]
    apply le_of_eq
    ring

theorem prefix_cost (hx : 3 ≤ X) (hk : 1 ≤ K) (hs : Fixed E X K) (hm : m ≤ cutoff X)
    (hj : j ∈ levels X) :
    Budget X (2*X) (peak E X m j) (50 * K * T X ^ 4) := by
  have hw := (width_mem (show 1 ≤ X by linarith)).mp hj
  have hw1 := width_one j
  have hp := width_pos j
  have hd := deg_pos m
  have ht := T_one hx
  have hp' : 0 < K := by linarith
  have hxp : 0 ≤ X := by linarith
  have h₁ := pieces_cost hx hs hm hw 0 le_rfl (by linarith)
  simp only [add_zero] at h₁
  have h₂ := (h₁.scale (show 0 ≤ 2*((j:ℝ)+1) by positivity)).add
    (Budget.const hxp (32 * deg m ^ 2 * T X ^ 2))
  apply (h₂.div (show 0 ≤ deg m^2*width j by positivity)).relax hxp
  rw [div_le_iff₀ (by positivity)]
  have a := pow_le_pow_left₀ (by positivity : 0 ≤ (j:ℝ)+1) (level_bound hx hj) 2
  have b := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk hw1)
    (one_le_pow₀ (n := 2) ht)
  nlinarith only [mul_le_mul_of_nonneg_right a
    (show 0 ≤ 2 * K * deg m ^ 2 * width j * T X ^ 2 by positivity),
    mul_le_mul_of_nonneg_right b (show 0 ≤ 32 * deg m ^ 2 * T X ^ 2 by positivity)]

theorem meas_peak (E : Curve) (X : ℝ) (m j : ℕ) :
    Measurable (peak E X m j) := by
  have hi : Measurable (pieces E X m j) := by
    induction j with
    | zero => exact (meas_S E X 1 m).pow_const 2
    | succ j ih =>
      simp only [show pieces E X m (j+1) = fun y =>
          S E X y (width (j+1)) m ^ 2 +
          (pieces E X m j y + pieces E X m j (y + width (j+1))) from
          funext (pieces_succ E X m j)]
      exact ((meas_S E X _ _).pow_const 2).add
        (ih.add (ih.comp (measurable_id.add measurable_const)))
  exact ((measurable_const.mul hi).add measurable_const).div_const _

end Sato
