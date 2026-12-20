import Angles.Grid
import Angles.Dyad
import Angles.Budget

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def exponents (X : ℝ) := (levels (5*X)).filter (fun j => 3 ≤ j)

def highCount (X h y : ℝ) := ∑ j ∈ exponents X, powerCount X h j y

theorem highCount_nn (X h y : ℝ) : 0 ≤ highCount X h y :=
  Finset.sum_nonneg fun _ _ => powerCount_nn _ _ _ _

variable {X h y : ℝ} {j : ℕ}

theorem high_card (hx : 3 ≤ X) : ((exponents X).card : ℝ) ≤ 9*T X := by
  refine (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans ?_
  apply (levels_bound (by linarith : 3 ≤ 5*X)).trans
  have hu : 2*(5*X) ≤ (2*X)^3 := by
    linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hx 2) (by linarith : 0 ≤ X)]
  have he := Real.log_le_log (by linarith) hu
  rw [Real.log_pow] at he
  unfold T
  norm_num at he
  linarith

theorem high_cap (hx : 3 ≤ X) (hy : X ≤ y) (hh : 0 ≤ h) :
    highCount X h y ≤ 9*T X*(1+h/√X) := by
  have hu (j : ℕ) (hj : j ∈ exponents X) :
      powerCount X h j y ≤ 1+h/√X :=
    powerCount_cap (by linarith) hy ((by decide : 2 ≤ 3).trans (Finset.mem_filter.mp hj).2) hh
  refine (Finset.sum_le_sum hu).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (high_card hx) (by positivity)

theorem base_card (hx : 3 ≤ X) (hj : 3 ≤ j) :
    ((bases X j).card : ℝ) ≤ 3*(sixth X)^2 := by
  have hx' : 0 < X := by linarith
  have he := sixth_power hx'.le
  have hp := sixth_one (show 1 ≤ X by linarith)
  have hs : bases X j ⊆ box (2*(sixth X)^2) := by
    intro a ha
    obtain ⟨ha1,ha2⟩ := (Finset.mem_filter.mp ha).2
    have ha' : (1:ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
    have hi := (pow_le_pow_right₀ ha' hj).trans ha2
    rw [mem_box (by positivity),← pow_le_pow_iff_left₀ (by positivity) (by positivity)
      (show 3 ≠ (0:ℕ) by decide)]
    linarith
  refine (Nat.cast_le.mpr (Finset.card_le_card hs)).trans ?_
  rw [box,Finset.card_range,Nat.cast_succ]
  linarith [Nat.floor_le (show 0 ≤ 2*sixth X^2 by positivity),one_le_pow₀ hp (n := 2)]

theorem powerCount_int (X h : ℝ) (j : ℕ) :
    IntegrableOn (powerCount X h j) (Icc X (4*X)) :=
  integrable_finset_sum _ fun _ _ => pulse_int _ _ _ _

theorem high_int (X h : ℝ) : IntegrableOn (highCount X h) (Icc X (4*X)) :=
  integrable_finset_sum _ fun _ _ => powerCount_int _ _ _

theorem high_mean (hx : 3 ≤ X) (hh : 0 ≤ h) :
    (∫ y in Icc X (4*X), highCount X h y) ≤ 9*T X * (3*sixth X^2*h) := by
  have hi (j : ℕ) (hj : j ∈ exponents X) :
      (∫ y in Icc X (4*X), powerCount X h j y) ≤ 3*sixth X^2*h := by
    unfold powerCount
    rw [integral_finset_sum _ (fun a _ => pulse_int (a^j) h X (4*X))]
    refine (Finset.sum_le_sum (fun _ _ => pulse_mean _ hh X (4*X))).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (base_card hx (Finset.mem_filter.mp hj).2) hh
  unfold highCount
  rw [integral_finset_sum _ (fun j _ => powerCount_int X h j)]
  refine (Finset.sum_le_sum hi).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (high_card hx) (by positivity)

end Sato
