import Angles.Decay
import Angles.Harmonic
import Angles.Weights

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def cubic (s M : ℝ) (m : ℕ) := (s/m + 1/(m:ℝ)^2) / (1 + m/M)^3

theorem cubic_decay {u v M : ℝ} {W : ℝ → ℝ} {m : ℕ}
    (hw : Test W u v M⁻¹) (hu : 0 ≤ u) (ho : u ≤ v) (hv : v ≤ π)
    (hM : 1 ≤ M) (hm : 0 < m) :
    |coef W m| ≤ 8 * coeffC * cubic (edge u v) M m := by
  have h := scaled_coefficient hw hu ho hv (inv_pos.mpr (zero_lt_one.trans_le hM)) hm
  simpa only [cubic,← mul_div_assoc,div_eq_mul_inv,mul_assoc] using h

def damp (M : ℝ) (m : ℕ) := 1 / (1 + m/M)^3

theorem damp_sum {M : ℝ} (hM : 1 ≤ M) (n : ℕ) :
    (∑ m ∈ Finset.Icc 1 n, damp M m) ≤ 3*M := by
  let k := ⌊M⌋₊
  have h0 : 0 < M := by linarith
  have hk : 1 ≤ k := Nat.le_floor (by simpa using hM)
  have hi : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hu : (k:ℝ) ≤ M := Nat.floor_le h0.le
  have ht : M < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hc (j : ℕ) : (∑ i ∈ Finset.Icc 1 j, damp M i) ≤ (j:ℝ) := by
    have hd (i : ℕ) (_ : i ∈ Finset.Icc 1 j) : damp M i ≤ 1 :=
      div_le_one_of_le₀ (one_le_pow₀ (le_add_of_nonneg_right (by positivity))) (by positivity)
    refine (Finset.sum_le_sum hd).trans ?_
    simp
  by_cases h : k ≤ n
  · rw [sum_split h]
    have htop : (∑ i ∈ Finset.Icc (k+1) n, damp M i) ≤ 2*M := by
      have hh (i : ℕ) (hi' : i ∈ Finset.Icc (k+1) n) : damp M i ≤ M^2 * (1/(i:ℝ)^2) := by
        have hp : 0 < (i:ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hi').1; omega : 0 < i)
        have hq : (1:ℝ) ≤ 1+i/M := le_add_of_nonneg_right (by positivity)
        have hb : ((i:ℝ)/M)^2 ≤ (1+i/M)^3 :=
          (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) 2).trans
            (pow_le_pow_right₀ hq (by decide))
        exact (one_div_le_one_div_of_le (by positivity) hb).trans (le_of_eq (by field_simp))
      refine (Finset.sum_le_sum hh).trans ?_
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left ((reciprocal_squares hk h).trans
        (sub_le_self _ (by positivity))) (sq_nonneg M)).trans ?_
      have : 0 < (k:ℝ) := by linarith
      field_simp
      linarith
    linarith [hc k]
  · have hn : (n:ℝ) ≤ k := by exact_mod_cast (le_of_not_ge h)
    linarith [hc n]

theorem cubic_nn {s M : ℝ} (hs : 0 ≤ s) (hp : 0 < M) (m : ℕ) :
    0 ≤ cubic s M m := by unfold cubic; positivity

theorem cubic_total {s M X : ℝ} (hx : 3 ≤ X) (hs : 0 ≤ s) (hm : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 (cutoff X), cubic s M m * deg m ≤ 6*s*M + 40*T X := by
  have hp : 0 < M := by linarith
  have hc (m : ℕ) (hm' : m ∈ Finset.Icc 1 (cutoff X)) :
      cubic s M m * deg m ≤ 2*s * damp M m + 2 * (1/(m:ℝ)) := by
    have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm').1
    have h2 : 0 < (m:ℝ) := by linarith
    have hd : damp M m ≤ 1 :=
      div_le_one_of_le₀ (one_le_pow₀ (le_add_of_nonneg_right (by positivity))) (by positivity)
    refine (mul_le_mul_of_nonneg_left (show deg m ≤ 2*m by unfold deg; linarith)
      (cubic_nn hs hp m)).trans ?_
    calc
      _ = 2*s*damp M m + (2*(1/(m:ℝ)))*damp M m := by
        unfold cubic damp
        field_simp
      _ ≤ _ := add_le_add_left (mul_le_of_le_one_right (by positivity) hd) _
  refine (Finset.sum_le_sum hc).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,← Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_left (damp_sum hm (cutoff X)) hs,cut_logs hx]

end Sato
