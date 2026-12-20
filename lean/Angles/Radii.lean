import Angles.Powers
import Angles.Dyad
import Angles.CapTests

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def critical (X h : ℝ) : ℝ := sixth (T X ^ 5 / h)
def initial (X H : ℝ) : ℝ := (sixth (T X)) ^ 5 / (16 * sixth H)
def radius (X H : ℝ) (i : ℕ) := width i * initial X H
def active (X : ℝ) : Finset ℕ := (levels X).filter (fun j => T X ^ 5 ≤ 2 * width j)
def radii (X H : ℝ) := levels (1/(8*initial X H))

variable {X H h δ : ℝ}

theorem critical_pos (hx : 3 ≤ X) (hh : 0 < h) : 0 < critical X h := by
  have hp := T_pos hx
  unfold critical sixth
  positivity

theorem critical_range (hx : 3 ≤ X) (ht : T X ^ 5 ≤ h) : critical X h ≤ 1 := by
  have hp := T_pos hx
  have hh : 0 < h := by linarith [pow_pos hp 5]
  apply le_of_pow_le_pow_left₀ (show 6 ≠ 0 by decide) zero_le_one
  rw [critical,sixth_power (by positivity),one_pow,div_le_one hh]
  exact ht

theorem initial_pos (hx : 3 ≤ X) (hH : 1 ≤ H) : 0 < initial X H := by
  have h := sixth_pos (T_one hx)
  have h' := sixth_pos hH
  unfold initial
  positivity

theorem initial_identity (hx : 3 ≤ X) (hH : 1 ≤ H) :
    H * initial X H ^ 6 = T X ^ 5 / 16^6 := by
  have hp := zero_lt_one.trans_le hH
  have hr := T_pos hx
  rw [initial, div_pow, mul_pow, ← pow_mul, Nat.mul_comm 5 6, pow_mul,
    sixth_power hr.le,sixth_power hp.le]
  field_simp

theorem initial_small (hx : 3 ≤ X) (hH : 1 ≤ H) (ha : T X ^ 5 ≤ 2*H) :
    8*initial X H ≤ 1 := by
  have hp := zero_lt_one.trans_le hH
  apply le_of_pow_le_pow_left₀ (show 6 ≠ 0 by decide) zero_le_one
  apply le_of_mul_le_mul_left _ hp
  linarith only [initial_identity hx hH,ha,hp]

theorem initial_le (hx : 3 ≤ X) (hH : 1 ≤ H) (hh : H ≤ h) (hu : h < 2*H) :
    8 * initial X H ≤ critical X h := by
  have hp := zero_lt_one.trans_le hH
  have hp' := hp.trans_le hh
  have ht := T_pos hx
  have hr := initial_pos hx hH
  apply le_of_pow_le_pow_left₀ (show 6 ≠ 0 by decide) (critical_pos hx hp').le
  rw [critical, sixth_power (by positivity), le_div_iff₀ hp']
  apply (mul_le_mul_of_nonneg_left hu.le (by positivity)).trans
  linarith only [initial_identity hx hH, pow_pos ht 5]

theorem initial_inverse (hx : 3 ≤ X) (hH : 1 ≤ H) (hu : H ≤ X) :
    (initial X H)⁻¹ ≤ 32*X := by
  have ht := one_le_pow₀ (n := 5) (sixth_one (T_one hx))
  have hi := sixth_pos hH
  rw [initial, inv_div]
  exact (div_le_self (by positivity) ht).trans
    (by linarith [sixth_le hH])

theorem radius_valid (hx : 3 ≤ X) (hH : 1 ≤ H) (hu : H ≤ X)
    (ha : T X ^ 5 ≤ 2*H) {i : ℕ} (hi : i ∈ radii X H) : Radius X (radius X H i) := by
  have hp := initial_pos hx hH
  have hw := width_one i
  have h₁ : 1 ≤ 1/(8*initial X H) := (le_div_iff₀ (by positivity)).mpr
    (by linarith [initial_small hx hH ha])
  have h₂ := (le_div_iff₀ (by positivity)).mp ((width_mem h₁).mp hi)
  have hl : initial X H ≤ radius X H i := le_mul_of_one_le_left hp.le hw
  exact ⟨hp.trans_le hl,by unfold radius; linarith,
    (inv_anti₀ hp hl).trans (initial_inverse hx hH hu)⟩

theorem select_radius (hx : 3 ≤ X) (hH : 1 ≤ H) (hl : H ≤ h)
    (hu : h < 2*H) (hd : critical X h ≤ δ) (hd' : δ ≤ 1) :
    ∃ i ∈ radii X H, 8 * radius X H i ≤ δ ∧ δ < 16 * radius X H i := by
  have hp := initial_pos hx hH
  have hi := (initial_le hx hH hl hu).trans hd
  have ht : 1 ≤ δ/(8*initial X H) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨i,h₀,h₁,h₂⟩ := choose_level ht (div_le_div_of_nonneg_right hd' (by positivity))
  rw [le_div_iff₀ (by positivity)] at h₁
  rw [div_lt_iff₀ (by positivity)] at h₂
  exact ⟨i,h₀,by unfold radius; linarith,by unfold radius; linarith⟩

theorem select_active (hx : 3 ≤ X) (ht : T X^5 ≤ h) (hu : h ≤ X) :
    ∃ j ∈ active X, width j ≤ h ∧ h < 2*width j := by
  obtain ⟨j,hj,a,b⟩ := choose_level ((one_le_pow₀ (T_one hx)).trans ht) hu
  exact ⟨j,Finset.mem_filter.mpr ⟨hj, ht.trans b.le⟩,a,b⟩

theorem critical_square (hx : 3 ≤ X) (hh : 0 < h) :
    critical X h^2 = h^(-(1/3):ℝ) * T X ^ (5/3:ℝ) := by
  have ht := T_pos hx
  rw [critical, sixth, ← Real.rpow_mul_natCast (by positivity),
    Real.div_rpow (by positivity) hh.le, ← Real.rpow_natCast_mul ht.le,
    Real.rpow_neg hh.le, div_eq_mul_inv, mul_comm]
  norm_num

end Sato
