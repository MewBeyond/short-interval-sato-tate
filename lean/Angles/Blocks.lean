import Angles.Character
import Angles.Dyad

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

/-- The blocks that can occur as bits of an integer prefix shorter than twice the scale. -/
def blocks (F : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ :=
  Nat.rec (motive := fun _ => ℝ → ℝ) (fun y => (F y 1)^2)
    (fun j prev y => (F y (width (j+1)))^2 + (prev y + prev (y+width (j+1))))

theorem blocks_zero (F : ℝ → ℝ → ℝ) (y : ℝ) : blocks F 0 y = (F y 1)^2 := rfl

theorem blocks_succ (F : ℝ → ℝ → ℝ) (j : ℕ) (y : ℝ) :
    blocks F (j+1) y = (F y (width (j+1)))^2 +
      (blocks F j y + blocks F j (y+width (j+1))) := rfl

theorem blocks_nonneg (F : ℝ → ℝ → ℝ) (j : ℕ) (y : ℝ) :
    0 ≤ blocks F j y := by
  induction j generalizing y with
  | zero => exact sq_nonneg _
  | succ j ih =>
    rw [blocks_succ]
    exact add_nonneg (sq_nonneg _) (add_nonneg (ih _) (ih _))

def pieces (E : Curve) (X : ℝ) (m j : ℕ) (y : ℝ) : ℝ :=
  blocks (fun z h => S E X z h m) j y

theorem pieces_nn (E : Curve) (X : ℝ) (m j : ℕ) (y : ℝ) :
    0 ≤ pieces E X m j y := blocks_nonneg _ _ _

theorem pieces_succ (E : Curve) (X : ℝ) (m j : ℕ) (y : ℝ) :
    pieces E X m (j+1) y = S E X y (width (j+1)) m ^ 2 +
    (pieces E X m j y + pieces E X m j (y + width (j+1))) := by
  rw [pieces, blocks_succ]
  rfl

theorem prefix_join {a b r t : ℝ} (ht : 0 < t) (hb : b^2 ≤ t*r) :
    (a+b)^2 ≤ (t+1)*(a^2+r) := by
  apply le_of_mul_le_mul_left _ ht
  nlinarith only [sq_nonneg (t*a-b), mul_le_mul_of_nonneg_left hb
    (show 0 ≤ t+1 by linarith)]

theorem bits (E : Curve) (X : ℝ) (m j : ℕ) (y : ℝ) (n : ℕ)
    (hn : n < 2^(j+1)) :
    S E X y (n : ℝ) m ^ 2 ≤ ((j:ℝ)+1)*pieces E X m j y := by
  induction j generalizing y n with
  | zero =>
    have h : n = 0 ∨ n = 1 := by norm_num at hn; omega
    rcases h with rfl | rfl
    · simp [S_zero, pieces, blocks_zero, sq_nonneg]
    · simp [pieces, blocks_zero]
  | succ j ih =>
    rw [Nat.cast_succ, pieces_succ]
    have c₁ := pieces_nn E X m j y
    have c₂ := pieces_nn E X m j (y + width (j+1))
    have c₃ := sq_nonneg (S E X y (width (j+1)) m)
    by_cases hn' : n < 2^(j+1)
    · apply (ih y n hn').trans
      apply mul_le_mul _ _ c₁ (by positivity) <;> linarith
    · let q := n - 2^(j+1)
      have eq : n = 2^(j+1) + q := (Nat.add_sub_of_le (le_of_not_gt hn')).symm
      have hq : q < 2^(j+1) := by
        rw [pow_succ] at hn
        omega
      have er : (n : ℝ) = width (j+1) + (q : ℝ) := by
        unfold width
        exact_mod_cast eq
      rw [er, S_add _ (width_pos _).le (Nat.cast_nonneg _)]
      apply prefix_join (by positivity)
      exact (ih (y + width (j+1)) q hq).trans
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

def peak (E : Curve) (X : ℝ) (m j : ℕ) (y : ℝ) : ℝ :=
  (2 * ((j:ℝ)+1)*pieces E X m j y + 32 * deg m ^ 2 * T X ^ 2) /
    (deg m ^ 2 * width j)

theorem peak_nn (E : Curve) (X : ℝ) (m j : ℕ) (y : ℝ) :
    0 ≤ peak E X m j y := by
  have h := pieces_nn E X m j y
  have hp := width_pos j
  unfold peak
  positivity

theorem prefix_point {E : Curve} {X h : ℝ} (hx : 3 ≤ X) (hv : E.Valid)
    (m j : ℕ) (y : ℝ) (h0 : 0 ≤ h) (hu : h < 2*width j) :
    S E X y h m ^ 2 ≤ deg m ^ 2 * width j * peak E X m j y := by
  let n := ⌊h⌋₊
  have hn : (n : ℝ) ≤ h := Nat.floor_le h0
  have hn' : n < 2^(j+1) := by
    rw [← width_succ, width] at hu
    exact_mod_cast hn.trans_lt hu
  have ht : h - (n : ℝ) < 1 := by
    have := Nat.lt_floor_add_one h
    unfold n
    linarith
  have ha := bits E X m j y n hn'
  have hb := S_short (y := y + n) hx hv (sub_nonneg.mpr hn) ht m
  have hc := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hc
  have dp := deg_pos m
  have wp := width_pos j
  rw [peak, mul_div_cancel₀ _ (by positivity : deg m ^ 2 * width j ≠ 0),
    show S E X y h m = S E X y n m + S E X (y+n) (h-n) m by
      rw [← S_add _ (Nat.cast_nonneg _) (sub_nonneg.mpr hn), add_sub_cancel]]
  nlinarith only [ha,hc,sq_nonneg (S E X y n m - S E X (y+n) (h-n) m)]

end Sato
