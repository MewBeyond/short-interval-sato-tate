import Angles.Dyad
import Mathlib.NumberTheory.Harmonic.Bounds

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

theorem cut_logs {X : ℝ} (hx : 3 ≤ X) :
    (∑ m ∈ Finset.Icc 1 (cutoff X), 1/(m:ℝ)) ≤ 20 * T X := by
  have h₁ : 0 < X := by linarith
  have h₂ : 0 < (cutoff X : ℝ) := by linarith [cut_one hx]
  have h₃ : (cutoff X : ℝ) ≤ 2 * (32*X)^3 := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ (32 * X)^3)
    unfold cutoff
    linarith [show (1:ℝ) ≤ (32*X)^3 from one_le_pow₀ (by linarith)]
  have h₄ := Real.log_le_log h₂ h₃
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    Real.log_mul (by norm_num) h₁.ne', show (32:ℝ) = 2^5 by norm_num, Real.log_pow] at h₄
  have h₅ := harmonic_le_one_add_log (cutoff X)
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h₅
  simp only [Rat.cast_inv, Rat.cast_natCast] at h₅
  simp only [one_div]
  push_cast at h₄
  linarith [log_lower hx,Real.log_two_lt_d9,T_one hx]

end Sato
