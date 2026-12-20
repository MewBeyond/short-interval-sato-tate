import Angles.Riesz
import Angles.Powers

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

variable {X y h : ℝ} {a b j : ℕ}

def ticket (X y : ℝ) (j a : ℕ) := ⌊((a:ℝ)^j - y) / √X⌋₊

theorem power_spacing (hj : 2 ≤ j) (ha : 2 ≤ a) (hb : a < b) (hs : X ≤ (a:ℝ)^j) :
    √X + (a:ℝ)^j ≤ (b:ℝ)^j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have h0 : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have h1 : (a:ℝ)+1 ≤ b := by exact_mod_cast hb
  have hh : √X ≤ (a:ℝ)^k := by
    rw [Real.sqrt_le_left (by positivity),← pow_mul]
    exact hs.trans (pow_le_pow_right₀ h0 (by omega))
  rw [pow_succ,pow_succ]
  calc
    _ ≤ (a:ℝ)^k * ((a:ℝ)+1) := by linarith
    _ ≤ (b:ℝ)^k * b := by gcongr

theorem ticket_lt (hx : 0 < X) (hy : X ≤ y) (hj : 2 ≤ j) (ha : 2 ≤ a) (hb : a < b)
    (hs : y < (a:ℝ)^j) : ticket X y j a < ticket X y j b := by
  have hp := Real.sqrt_pos_of_pos hx
  have hh := power_spacing hj ha hb (hy.trans hs.le)
  have hi := Nat.floor_le (div_nonneg (sub_nonneg.mpr hs.le) hp.le)
  exact Nat.le_floor (by
    rw [Nat.cast_succ]
    refine (add_le_add_right hi (1:ℝ) |>.trans ?_)
    rw [div_add_one hp.ne', div_le_div_iff_of_pos_right hp]
    linarith)

def bases (X : ℝ) (j : ℕ) :=
  (box (5*X)).filter (fun a : ℕ => 2 ≤ a ∧ (a:ℝ)^j ≤ 5*X)

def powerCount (X h : ℝ) (j : ℕ) (y : ℝ) :=
  ∑ a ∈ bases X j, pulse (a^j) h y

theorem powerCount_nn (X h : ℝ) (j : ℕ) (y : ℝ) :
    0 ≤ powerCount X h j y := by
  exact Finset.sum_nonneg fun _ _ => (hit_mem _ _).1

theorem powerCount_cap (hx : 0 < X) (hy : X ≤ y) (hj : 2 ≤ j) (hh : 0 ≤ h) :
    powerCount X h j y ≤ 1 + h/√X := by
  let s := (bases X j).filter fun a : ℕ => y < (a:ℝ)^j ∧ (a:ℝ)^j ≤ y+h
  have he : powerCount X h j y = (s.card:ℝ) := by
    simp only [powerCount, pulse_val,Nat.cast_pow,Finset.sum_boole,s]
  have hs (a b : ℕ) (ha : a ∈ s) (hab : a < b) :
      ticket X y j a < ticket X y j b :=
    ticket_lt hx hy hj (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.1 hab
      (Finset.mem_filter.mp ha).2.1
  have hn : s.card ≤ (box (h/√X)).card := by
    apply Finset.card_le_card_of_injOn (ticket X y j)
    · intro a ha
      have hh' := (Finset.mem_filter.mp ha).2.2
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
        (div_le_div_of_nonneg_right (by linarith : (a:ℝ)^j-y ≤ h) (Real.sqrt_nonneg _))))
    · intro a ha b hb he'
      rcases lt_trichotomy a b with h'|h'|h'
      · exact False.elim ((hs _ _ ha h').ne he')
      · exact h'
      · exact False.elim ((hs _ _ hb h').ne he'.symm)
  rw [he]
  refine (Nat.cast_le.mpr hn).trans ?_
  rw [box,Finset.card_range,Nat.cast_succ,add_comm]
  exact add_le_add_left (Nat.floor_le (by positivity)) _

end Sato
