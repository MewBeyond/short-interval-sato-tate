import Angles.Powers

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def lowScale (U l : ℝ) : ℝ := max 1 (U / l^5)
def scale (U l a : ℝ) : ℝ := max (lowScale U l) (U*a/l^9)

theorem low_one (U l : ℝ) : 1 ≤ lowScale U l := le_max_left _ _
theorem scale_one (U l a : ℝ) : 1 ≤ scale U l a :=
  (low_one U l).trans (le_max_left _ _)

theorem low_le {U l : ℝ} (hU : 1 ≤ U) (hl : 1 ≤ l) :
    lowScale U l ≤ U := max_le hU (div_le_self (zero_le_one.trans hU) (one_le_pow₀ hl))

theorem scale_bound {U l a s X : ℝ} (hU : 1 ≤ U) (hl : 1 ≤ l) (hx : U^6 ≤ X)
    (ha : a^2 = U*s) (hs : s ≤ 2) : scale U l a ≤ 32*X := by
  have hu : 0 < U := by linarith
  have hu' : U^2 ≤ U^6 := pow_le_pow_right₀ hU (by decide)
  have h₂ : U ≤ U^2 := le_self_pow₀ hU (by decide)
  have h₃ : a ≤ 2*U := le_of_sq_le_sq
    (by nlinarith only [ha,h₂,mul_le_mul_of_nonneg_left hs hu.le,sq_nonneg U]) (by positivity)
  apply max_le
  · linarith [low_le hU hl]
  · rw [div_le_iff₀ (pow_pos (zero_lt_one.trans_le hl) _)]
    have hp : 0 ≤ X := by linarith
    have hb := le_mul_of_one_le_right (show 0 ≤ 32*X by positivity)
      (one_le_pow₀ (n := 9) hl)
    nlinarith only [hb, hu', hx, hp, mul_le_mul_of_nonneg_left h₃ hu.le]

theorem balance {U l a s : ℝ} (hU : 1 ≤ U) (hl : 1 ≤ l) (ha : 0 ≤ a)
    (he : a^2 = U*s) :
    U^3 * (s^2 * (scale U l a)⁻¹ + ((scale U l a)⁻¹)^3) ≤ price l a := by
  let M := scale U l a
  have hp : 0 < M := zero_lt_one.trans_le (scale_one U l a)
  have hu := zero_lt_one.trans_le hU
  have ht := zero_lt_one.trans_le hl
  have h₁ : U/l^5 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have h₂ : U*a/l^9 ≤ M := le_max_right _ _
  rw [div_le_iff₀ (by positivity)] at h₁ h₂
  have b₁ : U^3 * (M⁻¹)^3 ≤ l^15 := by
    field_simp
    linarith only [pow_le_pow_left₀ hu.le h₁ 3]
  have b₂ : U^3 * (s^2 * M⁻¹) ≤ a^3*l^9 := by
    field_simp
    have he' : U^3 * s^2 = U*a^4 := by rw [show a^4 = (a^2)^2 by ring,he]; ring
    linarith only [he',mul_le_mul_of_nonneg_right h₂ (show 0 ≤ a^3 by positivity)]
  change U^3 * (s^2 * M⁻¹ + (M⁻¹)^3) ≤ _
  rw [mul_add,price,add_comm]
  exact add_le_add b₁ b₂

theorem low_compare {U l a s : ℝ} (hU : 1 ≤ U) (hl : 1 ≤ l) (ha : 0 ≤ a)
    (he : a^2 = U*s) (hs : s ≤ 2) :
    (1+s * lowScale U l)*l^15 ≤ 4 * price l a := by
  have ht := zero_lt_one.trans_le hl
  have hu := zero_lt_one.trans_le hU
  have h₀ : 0 ≤ s := nonneg_of_mul_nonneg_right (by rw [← he]; positivity : 0 ≤ U*s) hu
  have hb : s * lowScale U l ≤ 2 + a^2/l^5 := by
    rw [lowScale,mul_max_of_nonneg _ _ h₀,he]
    simp only [mul_one, ← mul_div_assoc, mul_comm s U]
    exact max_le (by linarith [show 0 ≤ U*s/l^5 by positivity]) (by linarith)
  have hc : a^2*l ≤ l^6+a^3 := by
    rcases le_total a l with h | h
    · have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h 2) ht.le
      linarith only [hh, pow_le_pow_right₀ hl (show 3 ≤ 6 by decide),show 0 ≤ a^3 by positivity]
    · linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg a),show 0 ≤ l^6 by positivity]
  rw [price]
  have hd := mul_le_mul_of_nonneg_right hb (show 0 ≤ l^15 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hc (show 0 ≤ l^9 by positivity)
  field_simp at hd
  nlinarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ l^10 by positivity), h₃,show 0 ≤ a^3 * l^9 by positivity]

theorem high_compare {U l a s : ℝ} (hU : 1 ≤ U) (hl : 1 ≤ l)
    (he : a^2 = U*s) (h : lowScale U l < U*a/l^9) :
    (1+s*(U*a/l^9))*l^18 ≤ 2 * price l a := by
  have hp := zero_lt_one.trans_le hl
  have hu := zero_lt_one.trans_le hU
  have h₁ : l^4 ≤ a := by
    have hh := (le_max_right _ (U/l^5)).trans h.le
    apply le_of_mul_le_mul_left _ hu
    have hs := (div_le_div_iff₀ (by positivity) (by positivity)).mp hh
    exact le_of_mul_le_mul_right (by linarith only [hs]) (pow_pos hp 5)
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 3
  have h₃ : l^9 ≤ l^12 := pow_le_pow_right₀ hl (by decide)
  have h₄ : s*(U*a/l^9) = a^3/l^9 := by
    rw [← mul_div_assoc, show a^3 = a^2*a by ring, he]
    ring
  rw [h₄, price]
  field_simp
  linarith [show 0 ≤ l^6 by positivity]

end Sato
