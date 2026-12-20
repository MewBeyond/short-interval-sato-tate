import Angles.Bad

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

variable {E : Curve} {X y h : ℝ} {m : ℕ} {w : ℕ → ℝ}

theorem prime_pulse (X y h : ℝ) (hw : Coefficients E m w) :
    P E X y h (character m) =
    ∑ n ∈ box (5*X), if E.good n then w n * pulse n h y else 0 := by
  rw [← Finset.sum_filter]
  change P E X y h (character m) = ∑ n ∈ pool E X, w n * pulse n h y
  unfold P primes
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [pulse_val,hw.good n (pool_mem hn),mul_ite,mul_one,mul_zero]

theorem removed (X y h : ℝ) (hw : Coefficients E m w) :
    raw w m X h y - S E X y h m =
    ∑ n ∈ box (5*X), thrown E w n * pulse n h y := by
  have hm : mainTerm m*h = if m=0 then h else 0 := by simp [mainTerm,ite_mul]
  rw [raw,hm,S,sub_sub_sub_cancel_right,sumPowers,prime_pulse _ _ _ hw,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold thrown
  split <;> ring

theorem removed_bound (he : E.Valid) (hx : 3 ≤ X) (hw : Coefficients E m w) (y h : ℝ) :
    |raw w m X h y - S E X y h m| ≤ deg m * log E.conductor +
      3*deg m*T X * (powerCount X h 2 y + highCount X h y) := by
  have hd := deg_pos m
  have hp : 0 ≤ X := by linarith
  have hs (n : ℕ) (hn : n ∈ box (5*X)) : |thrown E w n * pulse n h y| ≤
      deg m*badLog E n + 3*deg m*T X * (multiplicityAt X 2 n * pulse n h y +
        aboveTwo X n * pulse n h y) := by
    have hh : pulse n h y ∈ Icc (0:ℝ) 1 := hit_mem _ _
    rw [abs_mul,abs_of_nonneg hh.1]
    refine (mul_le_mul_of_nonneg_right (thrown_cost he hx hw hn) hh.1).trans ?_
    rw [add_mul,mul_assoc (3*deg m*T X),add_mul]
    exact add_le_add_right (mul_le_of_le_one_right
      (mul_nonneg hd.le (badLog_nn _ _)) hh.2) _
  rw [removed X y h hw]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hs).trans ?_)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    Finset.sum_add_distrib, mult_sum hp,above_sum hp]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (badLog_sum he _) hd.le) _

end Sato
