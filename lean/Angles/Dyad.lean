import Angles.Basic

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def idx (x : ℝ) : ℕ := ⌊log x / log 2⌋₊
def width (j : ℕ) : ℝ := 2 ^ j
def levels (X : ℝ) : Finset ℕ := Finset.range (idx X + 1)

theorem width_one (j : ℕ) : 1 ≤ width j := one_le_pow₀ (by norm_num)
theorem width_pos (j : ℕ) : 0 < width j := zero_lt_one.trans_le (width_one j)

theorem width_succ (j : ℕ) : width (j+1) = 2 * width j := by
  simp [width, pow_succ']

theorem width_mem {j : ℕ} {X : ℝ} (hx : 1 ≤ X) : j ∈ levels X ↔ width j ≤ X := by
  have hp : 0 < X := zero_lt_one.trans_le hx
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  rw [levels, Finset.mem_range, Nat.lt_succ_iff, idx,
    Nat.le_floor_iff (div_nonneg (Real.log_nonneg hx) hl.le), le_div_iff₀ hl,
    ← Real.log_pow, Real.log_le_log_iff (by positivity) hp]
  rfl

theorem idx_mem {x : ℝ} (hx : 1 ≤ x) : width (idx x) ≤ x :=
  (width_mem hx).mp (Finset.mem_range.mpr (Nat.lt_succ_self _))

theorem idx_lt {x : ℝ} (hx : 1 ≤ x) : x < 2 * width (idx x) := by
  rw [← width_succ, ← not_le, ← width_mem hx]
  simp [levels]

theorem choose_level {x X : ℝ} (hx : 1 ≤ x) (hu : x ≤ X) :
    ∃ j ∈ levels X, width j ≤ x ∧ x < 2 * width j :=
  ⟨idx x, (width_mem (hx.trans hu)).mpr ((idx_mem hx).trans hu), idx_mem hx, idx_lt hx⟩

theorem log_lower {X : ℝ} (hx : 3 ≤ X) : log X ≤ T X :=
  Real.log_le_log (by linarith) (by linarith)

theorem levels_bound {X : ℝ} (hx : 3 ≤ X) :
    ((levels X).card : ℝ) ≤ 3 * T X := by
  rw [levels, Finset.card_range, Nat.cast_add, Nat.cast_one]
  have h := Real.log_le_log (width_pos _) (idx_mem (show 1 ≤ X by linarith))
  rw [width, Real.log_pow] at h
  have hi : (0 : ℝ) ≤ idx X := by positivity
  have h2 : 1/2 < log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [log_lower hx, T_one hx]

theorem level_bound {j : ℕ} {X : ℝ} (hx : 3 ≤ X) (hj : j ∈ levels X) :
    (j : ℝ) + 1 ≤ 3 * T X := by
  refine le_trans ?_ (levels_bound hx)
  rw [levels, Finset.card_range, Nat.cast_add, Nat.cast_one]
  exact add_le_add_right (Nat.cast_le.mpr (Nat.le_of_lt_succ
    (Finset.mem_range.mp hj))) 1

theorem index_cut {X : ℝ} (_hx : 3 ≤ X) :
    (32 * X) ^ 3 ≤ (cutoff X : ℝ) := Nat.le_ceil _

theorem cut_one {X : ℝ} (hx : 3 ≤ X) : 1 ≤ (cutoff X : ℝ) :=
  (one_le_pow₀ (by linarith)).trans (index_cut hx)

end Sato
