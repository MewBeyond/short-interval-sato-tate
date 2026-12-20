import Angles.Expansion
import Angles.Weights
import Angles.Decay
import Angles.Dyad

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

theorem fin_cut (k : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (k+1), f i = f 0 + ∑ i ∈ Finset.Icc 1 k, f i := by
  rw [Finset.sum_range_succ', Finset.range_eq_Ico, Finset.sum_Ico_add' f 0 k 1,
    Finset.Ico_add_one_right_eq_Icc, add_comm]

theorem expansion_delta {k n : ℕ} (hkn : k ≤ n) (W : ℝ → ℝ) (x : ℝ) :
    expansion W n x - expansion W k x =
      ∑ i ∈ Finset.Icc (k+1) n, coef W i * character i x := by
  rw [expansion, expansion, fin_cut, fin_cut, sum_split hkn]
  ring

variable {W : ℝ → ℝ} {u v M x : ℝ}

theorem expansion_error {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hw : Test W u v M⁻¹) (hu : 0 ≤ u) (ho : u ≤ v) (hv : v ≤ π)
    (hM : 1 ≤ M) (hx : x ∈ Ioo 0 π) :
    |expansion W n x - expansion W k x| ≤ 12 * coeffC * M^4 / (k:ℝ)^2 := by
  have hc := coeffC_pos
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  rw [expansion_delta hkn]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have h (i : ℕ) (hi : i ∈ Finset.Icc (k+1) n) :
      |coef W i * character i x| ≤ 6 * coeffC * M^4 / (k:ℝ)^2 * (1 / (i:ℝ)^2) := by
    have h' := (Finset.mem_Icc.mp hi).1
    have hi' : 0 < i := by omega
    have hi'' : (k:ℝ) ≤ i := by exact_mod_cast (by omega : k ≤ i)
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (character_bound _ hx) (abs_nonneg _)).trans
      ((coef_tail hw hu ho hv hM hi').trans ?_)
    rw [div_mul_div_comm,mul_one,show (i:ℝ)^4 = (i:ℝ)^2 * (i:ℝ)^2 by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hi'' _) (by positivity))
  refine (Finset.sum_le_sum h).trans ?_
  rw [← Finset.mul_sum]
  have hl : (∑ i ∈ Finset.Icc (k+1) n, 1/(i:ℝ)^2) ≤ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.Icc (k+1) n) (t := Finset.Icc 1 n)
      (f := fun i : ℕ => 1/(i:ℝ)^2)
      (fun i h' => Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp h').1; omega,
        (Finset.mem_Icc.mp h').2⟩) fun _ _ _ => by positivity).trans (reciprocal_two n)
  exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans (le_of_eq (by ring))

theorem cutoff_error {X : ℝ} (hX : 3 ≤ X)
    (hw : Test W u v M⁻¹) (hu : 0 ≤ u) (ho : u ≤ v) (hv : v ≤ π)
    (hM : 1 ≤ M) (hMX : M ≤ 32 * X) (hx : x ∈ Ioo 0 π) :
    |W x - expansion W (cutoff X) x| ≤ 12 * coeffC / X^2 := by
  have hc := coeffC_pos
  have hp : 0 < X := by linarith
  have hk : 1 ≤ cutoff X := by exact_mod_cast cut_one hX
  have h' := ((expansion_limit hw.smooth hx).sub_const (expansion W (cutoff X) x)).abs
  apply le_of_tendsto h'
  filter_upwards [eventually_ge_atTop (cutoff X)] with n hn
  apply (expansion_error hk hn hw hu ho hv hM hx).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hm := pow_le_pow_left₀ (by linarith : 0 ≤ M) hMX 4
  have hb := pow_le_pow_left₀ (by positivity : 0 ≤ (32*X)^3) (index_cut hX) 2
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (mul_le_mul_of_nonneg_right hm (sq_nonneg X)).trans
    (le_trans (by nlinarith [show 0 ≤ X^6 by positivity]) hb)

end Sato
