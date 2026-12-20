import Angles.Primitive
import Angles.Character

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

theorem geometric_loss {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (n : ℕ) :
    1-q^n ≤ n*(1-q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right (pow_le_one₀ h0 h1 (n := n))
      (sub_nonneg.mpr h1)
    rw [pow_succ, Nat.cast_succ]
    linarith

theorem sine_pair {t : ℝ} (ht : t ∈ Icc 0 π) (a : ℝ) :
    |sin (a*t) - sin ((a+2)*t)| ≤ 2 * sin t := by
  rw [sin_sub_sin, show (a*t - (a+2)*t)/2 = -t by ring, sin_neg, abs_mul, abs_mul,
    abs_neg, abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)]
  exact mul_le_of_le_one_right (by have := sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2; positivity)
    (abs_cos_le_one _)

theorem primSin_estimate {m : ℕ} (hm : 0 < m) (j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 π) :
    |primSin m j t| ≤ (((j:ℝ)+1) * sin t) / (m:ℝ)^j := by
  have ham : 0 < (m:ℝ) := by positivity
  let a := (m : ℝ)
  have ha : 0 < a := ham
  let q := a / (a+2)
  have h0 : 0 ≤ q := by unfold q; positivity
  have h1 : q ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have ss := sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
  have hs : |sin ((a+2)*t)| ≤ (a+2)*sin t := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using sin_nat_bound (m+2) ht
  have hd : |sin ((a+2)*t) * (1-q^j)| ≤ 2*j*sin t := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ h0 h1))]
    apply (mul_le_mul hs (geometric_loss h0 h1 j)
      (sub_nonneg.mpr (pow_le_one₀ h0 h1)) (by positivity)).trans
    exact le_of_eq (by unfold q; field_simp; ring)
  have he : 2*(primSin m j t * a^j) =
      (sin (a*t) - sin ((a+2)*t)) + sin ((a+2)*t) * (1-q^j) := by
    unfold primSin q a
    rw [div_pow]
    field_simp
    ring
  have hb := (abs_add_le _ _).trans (add_le_add (sine_pair ht a) hd)
  rw [← he, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos (by positivity : 0 < a^j)] at hb
  rw [le_div_iff₀ (by positivity)]
  change |primSin m j t| * a^j ≤ _
  linarith

end Sato
