import Angles.Remainder

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

variable {E : Curve} {X y h u v M : ℝ} {W : ℝ → ℝ}

theorem primes_card (E : Curve) (y h : ℝ) (hx : 3 ≤ X) :
    ((primes E X y h).card : ℝ) ≤ 6 * X := by
  have hl : primes E X y h ⊆ Finset.range (⌊5*X⌋₊+1) :=
    fun _ hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  apply (Nat.cast_le.mpr (Finset.card_le_card hl)).trans
  rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
  linarith [Nat.floor_le (by linarith : 0 ≤ 5*X)]

theorem prime_mass (E : Curve) (y h : ℝ) (hx : 3 ≤ X) :
    (∑ p ∈ primes E X y h, log (p:ℝ)) ≤ 30 * X^2 := by
  have hh (p : ℕ) (hp : p ∈ primes E X y h) : log (p:ℝ) ≤ 5*X := by
    have ha : (0:ℝ) < p := by exact_mod_cast (prime_data hp).1.1.pos
    have hb := pool_le (by linarith : 0 ≤ X) (Finset.mem_filter.mp hp).1
    linarith [Real.log_le_sub_one_of_pos ha]
  refine (Finset.sum_le_sum hh).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  nlinarith [primes_card E y h hx]

theorem prime_cut_error (hx : 3 ≤ X) (he : E.Valid)
    (hw : Test W u v M⁻¹) (hu : 0 ≤ u) (ho : u ≤ v) (hv : v ≤ π)
    (hM : 1 ≤ M) (hMX : M ≤ 32*X) (y h : ℝ) :
    |P E X y h W - P E X y h (expansion W (cutoff X))| ≤ 360*coeffC := by
  have hc := coeffC_pos
  have hp : 0 < X := by linarith
  rw [P, P, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hf (p : ℕ) (h' : p ∈ primes E X y h) :
      |log (p:ℝ) * W (E.angle p) - log (p:ℝ) * expansion W (cutoff X) (E.angle p)| ≤
      log (p:ℝ) * (12*coeffC / X^2) := by
    have hl := log_pos_good (prime_data h').1
    rw [← mul_sub, abs_mul, abs_of_pos hl]
    exact mul_le_mul_of_nonneg_left (cutoff_error hx hw hu ho hv hM hMX
      (he.interior (prime_data h').1)) hl.le
  refine (Finset.sum_le_sum hf).trans ?_
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right (prime_mass E y h hx) (by positivity)).trans
    (le_of_eq (by field_simp; ring))

theorem centered_expansion (E : Curve) (X y h : ℝ) (W : ℝ → ℝ) (n : ℕ) :
    P E X y h (expansion W n) - h * coef W 0 =
    coef W 0 * S E X y h 0 + ∑ m ∈ Finset.Icc 1 n, coef W m * S E X y h m := by
  have ha : P E X y h (expansion W n) =
      ∑ m ∈ Finset.range (n+1), coef W m * P E X y h (character m) := by
    simp only [P, expansion, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => by ring
  rw [ha,fin_cut]
  have hb : ∑ m ∈ Finset.Icc 1 n, coef W m * S E X y h m =
      ∑ m ∈ Finset.Icc 1 n, coef W m * P E X y h (character m) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [S, if_neg (Nat.ne_of_gt (Finset.mem_Icc.mp hm).1), sub_zero]
  rw [hb,S,if_pos rfl]
  ring

theorem finite_transfer (hx : 3 ≤ X) (he : E.Valid)
    (hw : Test W u v M⁻¹) (hu : 0 ≤ u) (ho : u ≤ v) (hv : v ≤ π)
    (hM : 1 ≤ M) (hMX : M ≤ 32*X) (y h : ℝ) :
    |P E X y h W - h * coef W 0 - (coef W 0 * S E X y h 0 +
     ∑ m ∈ Finset.Icc 1 (cutoff X), coef W m * S E X y h m)| ≤ 360*coeffC := by
  rw [← centered_expansion, sub_sub_sub_cancel_right]
  exact prime_cut_error hx he hw hu ho hv hM hMX y h

end Sato
