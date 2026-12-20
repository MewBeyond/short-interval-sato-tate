import Angles.Prime

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

theorem sin_nat_bound (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 π) :
    |sin ((n : ℝ) * t)| ≤ n * sin t := by
  have hs := sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, sin_add]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg hs, add_mul, one_mul]
    apply add_le_add
    · exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans ih
    · exact mul_le_of_le_one_left hs (abs_cos_le_one _)

theorem character_bound (m : ℕ) {x : ℝ} (hx : x ∈ Ioo 0 π) :
    |character m x| ≤ deg m := by
  have hp := sin_pos_of_pos_of_lt_pi hx.1 hx.2
  rw [character, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  simpa only [deg, Nat.cast_succ] using sin_nat_bound (m+1) (Ioo_subset_Icc_self hx)

theorem character_zero {x : ℝ} (hx : x ∈ Ioo 0 π) : character 0 x = 1 := by
  simp [character, deg, (sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne']

theorem prime_unique {E : Curve} {X y h : ℝ} (hh : h < 1) {p q : ℕ}
    (hp : p ∈ primes E X y h) (hq : q ∈ primes E X y h) : p = q := by
  obtain ⟨_,hp₁,hp₂⟩ := prime_data hp
  obtain ⟨_,hq₁,hq₂⟩ := prime_data hq
  have a : (p : ℝ) < q + 1 := by linarith
  have b : (q : ℝ) < p + 1 := by linarith
  have a' : p < q + 1 := by exact_mod_cast a
  have b' : q < p + 1 := by exact_mod_cast b
  omega

theorem S_short {E : Curve} {X y h : ℝ} (hx : 3 ≤ X) (hv : E.Valid)
    (h0 : 0 ≤ h) (hh : h < 1) (m : ℕ) : |S E X y h m| ≤ 4 * deg m * T X := by
  have hd := deg_one m
  have ht := T_one hx
  have ht' := T_pos hx
  have hd' := deg_pos m
  have a : |P E X y h (character m)| ≤ 3*T X*deg m := by
    unfold P
    by_cases he : (primes E X y h).Nonempty
    · obtain ⟨p,hp⟩ := he
      rw [Finset.sum_eq_single_of_mem p hp fun q hq hn => (hn (prime_unique hh hq hp)).elim,
        abs_mul, abs_of_pos (log_pos_good (prime_data hp).1)]
      exact mul_le_mul (log_pool hx (Finset.mem_filter.mp hp).1)
        (character_bound m (hv.interior (prime_data hp).1)) (abs_nonneg _) (by positivity)
    · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty, abs_zero]
      positivity
  have b : |if m = 0 then h else (0:ℝ)| ≤ 1 := by
    split
    · rw [abs_of_nonneg h0]
      exact hh.le
    · norm_num
  exact (abs_sub _ _).trans ((add_le_add a b).trans (by nlinarith [one_le_mul_of_one_le_of_one_le hd ht]))

end Sato
