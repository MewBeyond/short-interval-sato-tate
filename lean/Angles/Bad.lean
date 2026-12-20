import Angles.Composite
import Angles.Energy
import Angles.Prime

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def badLog (E : Curve) (n : ℕ) := if n ∈ E.conductor.primeFactors then log (n:ℝ) else 0

def thrown (E : Curve) (w : ℕ → ℝ) (n : ℕ) := if E.good n then 0 else w n

theorem badLog_nn (E : Curve) (n : ℕ) : 0 ≤ badLog E n := by
  unfold badLog
  split
  · next h => exact (Real.log_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_lt)).le
  · exact le_rfl

variable {E : Curve} {X K : ℝ} {m n : ℕ} {w : ℕ → ℝ}

theorem badLog_sum (he : E.Valid) (a : Finset ℕ) :
    ∑ n ∈ a, badLog E n ≤ log E.conductor := by
  have hh : (∏ n ∈ E.conductor.primeFactors, n) ≤ E.conductor :=
    Nat.le_of_dvd he.positive (Nat.prod_primeFactors_dvd _)
  have hn : (0:ℝ) < ∏ n ∈ E.conductor.primeFactors, (n:ℝ) :=
    Finset.prod_pos fun _ hi => by exact_mod_cast (Nat.prime_of_mem_primeFactors hi).pos
  have hi := Real.log_le_log hn (show (∏ n ∈ E.conductor.primeFactors, (n:ℝ)) ≤
      (E.conductor:ℝ) by rw [← Nat.cast_prod]; exact Nat.cast_le.mpr hh)
  rw [Real.log_prod _ _ fun _ ha => by exact_mod_cast (Nat.prime_of_mem_primeFactors ha).ne_zero] at hi
  unfold badLog
  rw [← Finset.sum_filter]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (fun _ ht => (Finset.mem_filter.mp ht).2)
    (fun _ ht _ => (Real.log_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors ht).one_lt)).le)).trans hi

theorem thrown_cost (he : E.Valid) (hx : 3 ≤ X) (hw : Coefficients E m w)
    (hn : n ∈ box (5*X)) :
    |thrown E w n| ≤ deg m * badLog E n +
      (3 * deg m * T X) * (multiplicityAt X 2 n + aboveTwo X n) := by
  have hd := deg_pos m
  have ht := T_pos hx
  have hi := mul_nonneg hd.le (badLog_nn E n)
  have ha := mul_nonneg (show 0 ≤ 3 * deg m * T X by positivity)
    (add_nonneg (mult_nn X 2 n) (above_nn X n))
  unfold thrown
  split
  · rw [abs_zero]
    exact add_nonneg hi ha
  next hbad =>
    by_cases hn0 : w n = 0
    · rw [hn0,abs_zero]
      exact add_nonneg hi ha
    obtain ⟨p,j,hp,hj,rfl,hw'⟩ := hw.support n hn0
    refine hw'.trans ?_
    rcases eq_or_lt_of_le (show 1 ≤ j from hj) with h1 | h2
    · subst j
      rw [pow_one] at hbad ⊢
      have hfac : p ∈ E.conductor.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, by by_contra h; exact hbad ⟨hp,h⟩,he.positive.ne'⟩
      rw [badLog,if_pos hfac]
      rw [pow_one] at ha
      exact le_add_of_nonneg_right ha
    · have hc := mult_cost hx hp h2 hn
      refine (mul_le_mul_of_nonneg_left hc.2 hd.le).trans ?_
      rw [show deg m * (3*T X) = 3*deg m*T X by ring]
      exact (le_mul_of_one_le_right (by positivity) hc.1).trans (le_add_of_nonneg_left hi)

end Sato
