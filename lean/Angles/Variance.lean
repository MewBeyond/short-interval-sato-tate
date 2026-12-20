import Angles.Transfer
import Angles.Cauchy

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def angularC : ℝ := 400000 * coeffC^2

theorem angularC_one : 1 ≤ angularC := by
  unfold angularC
  nlinarith [coeffC_one]

theorem angularC_pos : 0 < angularC := zero_lt_one.trans_le angularC_one

def variance (M : ℝ) (n : ℕ) (F : ℕ → ℝ) : ℝ :=
  1 + F 0 + ∑ m ∈ Finset.Icc 1 n, weight M m * F m

theorem variance_nonneg {M : ℝ} (hM : 0 < M) (n : ℕ) {F : ℕ → ℝ}
    (hf : ∀ i, 0 ≤ F i) : 0 ≤ variance M n F :=
  add_nonneg (add_nonneg zero_le_one (hf _)) (Finset.sum_nonneg fun i _ =>
    mul_nonneg (weight_nn hM i) (hf i))

theorem combine_variance {x a b B q z f : ℝ} (hB : 1 ≤ B) (hq : 1 ≤ q)
    (hf : 0 ≤ f) (_hz : 0 ≤ z) (ha : a^2 ≤ B*f)
    (hb : b^2 ≤ 3*(2*coeffC*q)^2 * B*z) (he : |x-(a+b)| ≤ 360*coeffC) :
    x^2 ≤ angularC * B * q^2 * (1+f+z) := by
  have hc := coeffC_one
  have hB' : 0 < B := by linarith
  have hq' : 0 < q := by linarith
  have hc' := coeffC_pos
  have hb' : 1 ≤ B*q^2 := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hq)
  have hcq : 1 ≤ coeffC^2 * q^2 := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hc) (one_le_pow₀ hq)
  have e := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at e
  have h := square_three (x-(a+b)) a b
  rw [show x-(a+b)+a+b=x by ring] at h
  unfold angularC
  nlinarith only [h,ha,hb,e,
    mul_le_mul_of_nonneg_left hb' (sq_nonneg coeffC),
    mul_le_mul_of_nonneg_right hcq (mul_nonneg hB'.le hf),
    show 0 ≤ coeffC^2 * B * q^2 by positivity,
    show 0 ≤ coeffC^2 * B * q^2 * f by positivity,
    show 0 ≤ coeffC^2 * B * q^2 * z by positivity]

theorem angular_variance {W : ℝ → ℝ} {u v M B X y h : ℝ} {E : Curve} {F : ℕ → ℝ}
    (hx : 3 ≤ X) (he : E.Valid) (hw : Test W u v M⁻¹)
    (hu : 0 ≤ u) (ho : u ≤ v) (hv : v ≤ π)
    (hM : 1 ≤ M) (hMX : M ≤ 32*X) (hB : 1 ≤ B) (hF : ∀ i, 0 ≤ F i)
    (hS : ∀ m, m ≤ cutoff X → S E X y h m^2 ≤ deg m^2 * B * F m) :
    (P E X y h W - h * coef W 0)^2 ≤
      angularC * B * (1 + edge u v*M)^2 * variance M (cutoff X) F := by
  have hs := (edge_mem hu ho hv).1
  have hm := zero_lt_one.trans_le hM
  have hb := zero_lt_one.trans_le hB
  have hc := coeffC_pos
  have hq : 1 ≤ 1 + edge u v * M := le_add_of_nonneg_right (by positivity)
  apply combine_variance hB hq (hF 0)
    (Finset.sum_nonneg fun i _ => mul_nonneg (weight_nn hm i) (hF i)) _ _
    (finite_transfer hx he hw hu ho hv hM hMX y h)
  · rw [mul_pow]
    have h₀ := hS 0 (Nat.zero_le _)
    simp only [deg, Nat.cast_zero, zero_add, one_pow, one_mul] at h₀
    exact (mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (coef_mass_range hw).1 (coef_mass_range hw).2)).trans h₀
  · apply weighted_squares _ _ _ _ (by positivity) hb.le (fun i _ => weight_nn hm i)
      (fun i _ => hF i) _ (weight_total hM _)
    intro i hi
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hi
    rw [mul_pow (coef W i)]
    apply (mul_le_mul_of_nonneg_left (hS i h₂) (sq_nonneg _)).trans
    have h₃ := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (deg_pos i).le)
      (weighted_coef hw hu ho hv hm h₁) 2
    rw [mul_pow, sq_abs] at h₃
    exact (le_of_eq (by ring : coef W i ^ 2 * (deg i ^ 2 * B * F i) =
      (coef W i ^ 2 * deg i ^ 2) * (B * F i))).trans
      (mul_le_mul_of_nonneg_right h₃ (mul_nonneg hb.le (hF i)))

end Sato
