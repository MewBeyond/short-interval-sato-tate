import Angles.Plateau
import Angles.TestCost
import Angles.Exceptions

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def failSet (E : Curve) (X H r z : ℝ) (W : ℝ → ℝ) :=
  excess X (H*r^3) (deviation E X H z W)

def failCost (X K H r : ℝ) := devC K * X * T X ^ 2 / (H*r^6)

def oneSide (E : Curve) (X H r : ℝ) (b : Bool) : Set ℝ :=
  failSet E X H r 0 (lowerCap b r) ∪
    (failSet E X H r 0 (upperCap b r) ∪ failSet E X H r H (upperCap b r))

def twoSides (E : Curve) (X H r : ℝ) : Set ℝ :=
  oneSide E X H r true ∪ oneSide E X H r false

variable {X H r K z : ℝ} {E : Curve}

theorem fixed_excess {W : ℝ → ℝ} {b : Bool} {d : ℝ}
    (hx : 3 ≤ X) (he : E.Valid) (hk : 1 ≤ K) (hs : Fixed E X K)
    (hH : 1 ≤ H) (hu : H ≤ X) (hz : z ∈ Icc 0 (2*X)) (hr : Radius X r)
    (hd : 0 ≤ d) (hd' : d ≤ 16*r) (hw : Test W (front b d) (back b d) r) :
    Small X (failSet E X H r z W) (failCost X K H r) := by
  have hp := hr.pos
  have h₁ := zero_lt_one.trans_le hH
  have he' : edge (front b d) (back b d) * r⁻¹ ≤ 16 := by
    rw [cap_edge, ← div_eq_mul_inv, div_le_iff₀ hp]
    exact (sin_le hd).trans hd'
  obtain ⟨a,c,e⟩ := cap_bounds b hd (by linarith [hr.small,pi_gt_three])
  have hf := smooth_average hx he hk hs hH hu hz hr.resolution hr.range a c e
    (W := W) (by rwa [inv_inv]) he'
  exact (quadratic_markov (by positivity : 0 < H*r^3) (deviation_measurable _ _ _ _ _) hf).relax
    (le_of_eq (by unfold failCost; field_simp))

theorem lower_excess (hx : 3 ≤ X) (he : E.Valid) (hk : 1 ≤ K) (hs : Fixed E X K)
    (hH : 1 ≤ H) (hu : H ≤ X) (hr : Radius X r) (b : Bool) :
    Small X (failSet E X H r 0 (lowerCap b r)) (failCost X K H r) :=
  fixed_excess hx he hk hs hH hu ⟨le_rfl,by linarith⟩ hr (by linarith [hr.pos])
    (by linarith [hr.pos]) (hr.lower b)

theorem two_sides_excess (hx : 3 ≤ X) (he : E.Valid) (hk : 1 ≤ K) (hs : Fixed E X K)
    (hH : 1 ≤ H) (hu : H ≤ X) (hr : Radius X r) :
    Small X (twoSides E X H r) (6 * failCost X K H r) := by
  have a (b : Bool) := lower_excess hx he hk hs hH hu hr b
  have c (b : Bool) (z : ℝ) (hz : z ∈ Icc 0 (2*X)) :=
    fixed_excess hx he hk hs hH hu hz hr (by linarith [hr.pos]) le_rfl (hr.upper b)
  have e (b : Bool) : Small X (oneSide E X H r b) (3 * failCost X K H r) :=
    ((a b).union ((c b 0 ⟨le_rfl,by linarith⟩).union
      (c b H ⟨by linarith,by linarith⟩))).relax (le_of_eq (by ring))
  exact ((e true).union (e false)).relax (le_of_eq (by ring))

end Sato
