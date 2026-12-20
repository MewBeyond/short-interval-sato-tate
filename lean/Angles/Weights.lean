import Angles.Envelope

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

theorem sum_split {k n : ℕ} (h : k ≤ n) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 n, f i =
    ∑ i ∈ Finset.Icc 1 k, f i + ∑ i ∈ Finset.Icc (k+1) n, f i := by
  have he : Finset.Icc 1 n = Finset.Icc 1 k ∪ Finset.Icc (k+1) n := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  rw [he, Finset.sum_union]
  rw [Finset.disjoint_left]
  simp only [Finset.mem_Icc]
  omega

theorem reciprocal_squares {k n : ℕ} (hk : 1 ≤ k) (h : k ≤ n) :
    (∑ i ∈ Finset.Icc (k+1) n, 1/(i:ℝ)^2) ≤ 1/(k:ℝ) - 1/(n:ℝ) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega : k+1 ≤ n+1), Nat.cast_succ]
    have hp : 0 < (n:ℝ) := by exact_mod_cast hk.trans hn
    have hh : 1/((n:ℝ)+1)^2 ≤ 1/(n:ℝ) - 1/((n:ℝ)+1) := by
      field_simp
      linarith
    linarith

theorem reciprocal_two (n : ℕ) :
    (∑ i ∈ Finset.Icc 1 n, 1/(i:ℝ)^2) ≤ 2 := by
  by_cases h : 1 ≤ n
  · rw [sum_split h]
    have hi := reciprocal_squares (k := 1) le_rfl h
    simp only [Nat.cast_one, div_one] at hi
    rw [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one]
    linarith [show 0 ≤ 1/(n:ℝ) by positivity]
  · rw [Finset.Icc_eq_empty h, Finset.sum_empty]
    norm_num

theorem weight_first {M : ℝ} (hM : 0 < M) {n : ℕ} (h : (n:ℝ) ≤ M) :
    ∑ m ∈ Finset.Icc 1 n, weight M m ≤ 1 := by
  apply (Finset.sum_le_sum (s := Finset.Icc 1 n)
    (fun m _ => weight_plateau hM m)).trans
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    ← div_eq_mul_inv, div_le_one hM]
  exact h

theorem weight_after {M : ℝ} (hM : 0 < M) {m : ℕ} (h : M < (m:ℝ)) :
    weight M m ≤ M / (m:ℝ)^2 := by
  have hp := hM.trans h
  apply (weight_decay hM m).trans
  field_simp
  exact pow_le_pow_left₀ hM.le h.le 2

theorem weight_total {M : ℝ} (hM : 1 ≤ M) (n : ℕ) :
    (∑ m ∈ Finset.Icc 1 n, weight M m) ≤ 3 := by
  let k := ⌊M⌋₊
  have h₀ : 0 < M := by linarith
  have hl : 1 ≤ k := Nat.le_floor (by simpa using hM)
  have hu : (k:ℝ) ≤ M := Nat.floor_le h₀.le
  have h₁ : 1 ≤ (k:ℝ) := by exact_mod_cast hl
  have h₂ : M < (k:ℝ) + 1 := Nat.lt_floor_add_one _
  by_cases h : k ≤ n
  · rw [sum_split h]
    have htop : (∑ m ∈ Finset.Icc (k+1) n, weight M m) ≤ 2 := by
      have hh (m : ℕ) (hm : m ∈ Finset.Icc (k+1) n) :
          weight M m ≤ M * (1/(m:ℝ)^2) := by
        rw [mul_one_div]
        exact weight_after h₀ (Nat.lt_of_floor_lt (Finset.mem_Icc.mp hm).1)
      refine (Finset.sum_le_sum hh).trans ?_
      rw [← Finset.mul_sum]
      apply (mul_le_mul_of_nonneg_left (reciprocal_squares hl h) h₀.le).trans
      apply le_trans (b := M * (1/(k:ℝ)))
      · exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) h₀.le
      rw [mul_one_div, div_le_iff₀ (by linarith)]
      linarith
    linarith [weight_first h₀ hu]
  · have h' : (n:ℝ) ≤ M := (Nat.cast_le.mpr (by omega : n ≤ k)).trans hu
    linarith [weight_first h₀ h']

end Sato
