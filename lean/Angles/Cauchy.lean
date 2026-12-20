import Angles.Basic

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

theorem weighted_cauchy {ι : Type*} (s : Finset ι) (w g : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i * g i)^2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, w i * g i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => √(w i))
    (fun i => √(w i) * g i)
  have ha : (∑ i ∈ s, √(w i) * (√(w i)*g i)) = ∑ i ∈ s, w i * g i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  have hb : (∑ i ∈ s, (√(w i))^2) = ∑ i ∈ s, w i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hw i hi)
  have hc : (∑ i ∈ s, (√(w i)*g i)^2) = ∑ i ∈ s, w i * g i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rwa [ha,hb,hc] at h

theorem weighted_squares {ι : Type*} (s : Finset ι) (w R F : ι → ℝ) {L B : ℝ}
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ i ∈ s, 0 ≤ F i)
    (he : ∀ i ∈ s, R i ^ 2 ≤ (L * w i) ^ 2 * (B * F i)) (h : ∑ i ∈ s, w i ≤ 3) :
    (∑ i ∈ s, R i)^2 ≤ 3 * L^2 * B * ∑ i ∈ s, w i * F i := by
  have hx (i : ι) (hi : i ∈ s) :
      |R i| ≤ L * (w i * √(B * F i)) := by
    have h₁ := hw i hi
    have h₂ := hf i hi
    rw [← mul_assoc]
    have h₃ := Real.sqrt_le_sqrt (he i hi)
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity)] at h₃
  have hc := weighted_cauchy s w (fun i => √(B*F i)) hw
  have hh : (∑ i ∈ s, w i * √(B * F i) ^ 2) = B * ∑ i ∈ s, w i * F i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by
      rw [Real.sq_sqrt (mul_nonneg hB (hf i hi))]
      ring
  rw [hh] at hc
  have hu := (Finset.abs_sum_le_sum_abs R s).trans (Finset.sum_le_sum hx)
  rw [← Finset.mul_sum] at hu
  have hz := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs, mul_pow] at hz
  have hm : 0 ≤ ∑ i ∈ s, w i * F i := Finset.sum_nonneg fun i hi =>
    mul_nonneg (hw i hi) (hf i hi)
  exact hz.trans ((mul_le_mul_of_nonneg_left
    (hc.trans (mul_le_mul_of_nonneg_right h (mul_nonneg hB hm))) (sq_nonneg _)).trans
      (le_of_eq (by ring)))

theorem square_three (a b c : ℝ) :
    (a+b+c)^2 ≤ 3*(a^2+b^2+c^2) := by
  nlinarith only [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (a-c)]

theorem square_pair (a b : ℝ) : (a+b)^2 ≤ 2*(a^2+b^2) := by
  nlinarith only [sq_nonneg (a-b)]

end Sato
