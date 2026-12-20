import Angles.Lower
import Angles.Random

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

theorem choose_test {E : Curve} {X y h u v M : ℝ} {I : Set ℝ} (he : E.Valid)
    (hi : Window u v I) (hm : 0 < M) :
    ∃ W : ℝ → ℝ, Test W u v M⁻¹ ∧
      |err E X y h u v I| ≤ |P E X y h W - h * mass u v| := by
  have hr := inv_pos.mpr hm
  unfold err
  rcases le_total (h*mass u v) (P E X y h (hit I)) with h₁ | h₁
  · refine ⟨outer u v M⁻¹, outer_test hi.left hi.order hi.right hr, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
    exact (sub_le_sub (P_mono he (fun t _ => outer_major hi hr t)) le_rfl).trans
      (le_abs_self _)
  · refine ⟨inner u v M⁻¹, inner_test hi.left hi.right hr, ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr h₁), ← abs_neg (P _ _ _ _ _ - _)]
    exact (neg_le_neg (sub_le_sub (P_mono he (fun t _ => inner_minor hi hr t)) le_rfl)).trans
      (le_abs_self _)

theorem sandwich_variance {X h y u v B M : ℝ} {I : Set ℝ} {F : ℕ → ℝ} {E : Curve}
    (hx : 3 ≤ X) (he : E.Valid) (hi : Window u v I) (hh : 0 ≤ h)
    (hM : 1 ≤ M) (hMX : M ≤ 32*X) (hB : 1 ≤ B) (hF : ∀ i, 0 ≤ F i)
    (hS : ∀ m, m ≤ cutoff X → S E X y h m^2 ≤ deg m^2 * B * F m) :
    err E X y h u v I ^ 2 ≤
      2 * (angularC * B * (1 + edge u v*M)^2 * variance M (cutoff X) F +
        (h * (64 * (edge u v ^ 2 * M⁻¹ + (M⁻¹)^3))) ^ 2) := by
  have hm := zero_lt_one.trans_le hM
  obtain ⟨W,hw,ha⟩ := choose_test (X := X) (y := y) (h := h) he hi hm
  have hb := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs,sq_abs] at hb
  have hc := angular_variance hx he hw hi.left hi.order hi.right hM hMX hB hF hS
  have hd : |h * (coef W 0 - mass u v)| ≤ h * (64 * (edge u v ^ 2 * M⁻¹ + (M⁻¹)^3)) := by
    rw [abs_mul, abs_of_nonneg hh]
    exact mul_le_mul_of_nonneg_left
      (mass_error hw hi.left hi.order hi.right (inv_pos.mpr hm)) hh
  have hf := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hf
  apply hb.trans
  rw [show P E X y h W - h * mass u v =
      (P E X y h W - h * coef W 0) + h * (coef W 0 - mass u v) by ring]
  exact (square_pair _ _).trans (mul_le_mul_of_nonneg_left (add_le_add hc hf) (by norm_num))

theorem scale_charge {H h t s a : ℝ} (hH : 1 ≤ H) (ht : 1 ≤ t)
    (hh : h ≤ 2*H) (ha : 0 ≤ a) (he : a^2 = sixth H * s) :
    h * (64 * (s^2 * (scale (sixth H) (sixth t) a)⁻¹ +
            ((scale (sixth H) (sixth t) a)⁻¹)^3)) ≤
      128 * ((sixth H)^3 * price (sixth t) a) := by
  let M := scale (sixth H) (sixth t) a
  have hm : 0 < M := zero_lt_one.trans_le (scale_one _ _ _)
  let z := s^2*M⁻¹+(M⁻¹)^3
  have hz : 0 ≤ z := by unfold z; positivity
  have hb : (sixth H)^3*z ≤ price (sixth t) a := balance (sixth_one hH) (sixth_one ht) ha he
  have hu := sixth_pos hH
  apply (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 64*z)).trans
  have ha' := mul_le_mul_of_nonneg_left hb (show 0 ≤ (sixth H)^3 by positivity)
  have h₁ : (sixth H)^3 * ((sixth H)^3*z) = H*z := by
    rw [← mul_assoc, ← pow_add, sixth_power (zero_le_one.trans hH)]
  rw [h₁] at ha'
  linarith only [ha']

end Sato
