import Angles.Right
import Angles.Prefix

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def prefixValues (E : Curve) (X H : ℝ) (m : ℕ) (y : ℝ) : Set ℝ :=
  {v | ∃ h ∈ Icc 1 H, v = S E X y h m ^ 2 / (deg m ^ 2 * H)}

def prefixMaximum (E : Curve) (X H : ℝ) (m : ℕ) (y : ℝ) : ℝ :=
  sSup (prefixValues E X H m y)

theorem real_prefix {E : Curve} {X K H : ℝ} {m : ℕ} (hx : 3 ≤ X)
    (hv : E.Valid) (hk : 1 ≤ K) (hs : Fixed E X K) (hm : m ≤ cutoff X)
    (h1 : 1 ≤ H) (hX : H ≤ X) :
    Measurable (prefixMaximum E X H m) ∧
    (∀ y, BddAbove (prefixValues E X H m y)) ∧
    Budget X (2*X) (prefixMaximum E X H m) (50 * K * T X ^ 4) := by
  obtain ⟨j,hj,hl,hu⟩ := choose_level h1 hX
  have hp : 0 < H := by linarith
  have hd := deg_pos m
  have n (y : ℝ) : (prefixValues E X H m y).Nonempty :=
    ⟨_,1,⟨le_rfl,h1⟩,rfl⟩
  have p (y : ℝ) : ∀ v ∈ prefixValues E X H m y, v ≤ peak E X m j y := by
    rintro _ ⟨h,hh,rfl⟩
    rw [div_le_iff₀ (by positivity), mul_comm (peak _ _ _ _ _)]
    exact (prefix_point hx hv m j y (zero_le_one.trans hh.1) (hh.2.trans_lt hu)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (sq_nonneg _))
        (peak_nn _ _ _ _ _))
  have b (y : ℝ) : BddAbove (prefixValues E X H m y) := ⟨_,p y⟩
  have r : Measurable (prefixMaximum E X H m) := by
    apply moving_sup_measurable b n
    rintro y v ⟨h,hh,rfl⟩
    filter_upwards [P_right E X y h (character m)] with x e
    exact ⟨h,hh,by simp only [S,e]⟩
  refine ⟨r,b,(prefix_cost hx hk hs hm hj).mono r fun y _ =>
    ⟨?_,csSup_le (n y) (p y)⟩⟩
  exact le_trans (div_nonneg (sq_nonneg (S E X y 1 m)) (by positivity))
    (le_csSup (b y) ⟨1,⟨le_rfl,h1⟩,rfl⟩)

end Sato
