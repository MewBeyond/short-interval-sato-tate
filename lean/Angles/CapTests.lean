import Angles.Caps
import Angles.Lower

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def lowerCap (b : Bool) (r : ℝ) : ℝ → ℝ := inner (front b (8*r)) (back b (8*r)) r
def upperCap (b : Bool) (r : ℝ) : ℝ → ℝ := outer (front b (16*r)) (back b (16*r)) r

structure Radius (X r : ℝ) : Prop where
  pos : 0 < r
  small : r ≤ 1/8
  range : r⁻¹ ≤ 32*X

variable {X r t δ : ℝ} {b : Bool} {I : Set ℝ}

theorem Radius.lower (hr : Radius X r) (b : Bool) :
    Test (lowerCap b r) (front b (8*r)) (back b (8*r)) r := by
  obtain ⟨a,_,c⟩ := cap_bounds b (by linarith [hr.pos] : 0 ≤ 8*r) (by linarith [hr.small,pi_gt_three])
  exact inner_test a c hr.pos

theorem Radius.upper (hr : Radius X r) (b : Bool) :
    Test (upperCap b r) (front b (16*r)) (back b (16*r)) r := by
  obtain ⟨a,d,c⟩ := cap_bounds b (by linarith [hr.pos] : 0 ≤ 16*r) (by linarith [hr.small,pi_gt_three])
  exact outer_test a d c hr.pos

theorem Radius.resolution (hr : Radius X r) : 1 ≤ r⁻¹ := by
  rw [← one_div,le_div_iff₀ hr.pos]
  linarith [hr.small]

theorem cap_support (hr : 0 < r) (h : lowerCap b r t ≠ 0) :
    r < distance b t ∧ distance b t < 7*r := by
  have hi : t ∈ Ioo (front b (8*r)+r) (back b (8*r)-r) :=
    by_contra fun hn => h (inner_zero hr hn)
  cases b <;> simp [front,back,distance] at hi ⊢ <;> constructor <;> linarith [hi.1,hi.2]

theorem lower_in (hr : Radius X r) (hi : Window (front b δ) (back b δ) I)
    (hd : 8*r ≤ δ) (t : ℝ) : lowerCap b r t ≤ hit I t := by
  by_cases h : lowerCap b r t = 0
  · exact h.trans_le (hit_mem _ _).1
  have ht := cap_support hr.pos h
  have hm : t ∈ Ioo (front b δ) (back b δ) := by
    cases b <;> simp [front,back,distance] at ht ⊢ <;>
      constructor <;> linarith [ht.1,ht.2,hr.pos]
  rw [hit_one (hi.inner hm)]
  exact ((hr.lower b).range t).2

theorem upper_in (hr : Radius X r) (hi : Window (front b δ) (back b δ) I)
    (hd : δ ≤ 16*r) (t : ℝ) : hit I t ≤ upperCap b r t := by
  by_cases ht : t ∈ I
  · rw [hit_one ht]
    exact le_of_eq (outer_one hr.pos (cap_inclusion b hd (hi.outer ht))).symm
  · rw [hit_zero ht]
    exact ((hr.upper b).range t).1

theorem cap_plateau (hr : 0 < r) (ht : t ∈ Icc (front b (8*r)+2*r) (back b (8*r)-2*r)) :
    lowerCap b r t = 1 :=
  inner_one hr (by rw [cap_length]; linarith) ht.1 ht.2

end Sato
