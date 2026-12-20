import Angles.Scales
import Angles.Variance

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def bulk (n : ℕ) (F : ℕ → ℝ) : ℝ :=
  1 + F 0 + ∑ m ∈ Finset.Icc 1 n, 1/(m:ℝ) * F m

def cost (U t : ℝ) (n : ℕ) (F : ℕ → ℝ) : ℝ :=
  variance (lowScale U (sixth t)) n F / t^5 + bulk n F / t^6

theorem bulk_nn (n : ℕ) {F : ℕ → ℝ} (hf : ∀ i, 0 ≤ F i) : 0 ≤ bulk n F :=
  add_nonneg (add_nonneg zero_le_one (hf _))
    (Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hf i))

theorem cost_nn (U : ℝ) {t : ℝ} (ht : 1 ≤ t) (n : ℕ) {F : ℕ → ℝ} (hf : ∀ i, 0 ≤ F i) :
    0 ≤ cost U t n F := by
  have ht' := zero_lt_one.trans_le ht
  exact add_nonneg
    (div_nonneg (variance_nonneg (zero_lt_one.trans_le (low_one _ _)) n hf) (by positivity))
    (div_nonneg (bulk_nn n hf) (by positivity))

theorem bulk_le {M : ℝ} (hp : 0 < M) (n : ℕ) {F : ℕ → ℝ} (hf : ∀ i, 0 ≤ F i) :
    variance M n F ≤ bulk n F := by
  exact add_le_add le_rfl (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (weight_degree hp (Finset.mem_Icc.mp hi).1) (hf i))

theorem pay {a d c z : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (hz : 0 ≤ z) (h : a*d ≤ 4*c) :
    a^2*z ≤ 16*c^2 * (z / d^2) := by
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (mul_nonneg ha hd.le) h 2) hz]

theorem cost_point {t U a s : ℝ} {F : ℕ → ℝ}
    (ht : 1 ≤ t) (hU : 1 ≤ U) (ha : 0 ≤ a) (he : a^2 = U*s)
    (hs : s ∈ Icc 0 2) (n : ℕ) (hf : ∀ i, 0 ≤ F i) :
    (1+s*scale U (sixth t) a)^2 * variance (scale U (sixth t) a) n F ≤
    16 * price (sixth t) a ^ 2 * cost U t n F := by
  let l := sixth t
  have hl : 1 ≤ l := sixth_one ht
  have hp : 0 < l := zero_lt_one.trans_le hl
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hm := zero_lt_one.trans_le (low_one U l)
  have hv := variance_nonneg hm n hf
  have hz := bulk_nn n hf
  have h₀ := hs.1
  have hh : l^6 = t := sixth_power ht'.le
  unfold cost scale
  rcases le_or_gt (U*a/l^9) (lowScale U l) with h | h
  · rw [max_eq_left h]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (div_nonneg hz (by positivity))) (by positivity))
    have e₁ : (l^15)^2 = t^5 := by rw [← hh]; ring
    have h' := pay (by positivity : 0 ≤ 1+s*lowScale U l) (by positivity) hv
      (low_compare hU hl ha he hs.2)
    rwa [e₁] at h'
  · rw [max_eq_right h.le]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (div_nonneg hv (by positivity))) (by positivity))
    have e₂ : (l^18)^2 = t^6 := by rw [← hh]; ring
    have hu := zero_lt_one.trans_le hU
    have hb := bulk_le (hm.trans h) n hf
    apply (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans
    have hl' : (1+s*(U*a/l^9))*l^18 ≤ 4*price l a := by
      linarith [high_compare hU hl he h,price_positive hl ha]
    have h' := pay (by positivity : 0 ≤ 1+s*(U*a/l^9)) (by positivity) hz hl'
    rwa [e₂] at h'

end Sato
