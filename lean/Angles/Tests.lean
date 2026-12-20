import Angles.Ramp

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

structure Test (W : ℝ → ℝ) (u v r : ℝ) : Prop where
  smooth : Smooth W
  first : Flat W 0
  last : Flat W π
  jet : ∀ n : ℕ, 0 < n → ∀ t,
    |iteratedDeriv n W t| ≤ jetBound n * (r⁻¹)^n * curtain u v r t
  range : ∀ t, W t ∈ Icc 0 1
  away : ∀ t ∈ Icc 0 π, t ∉ band u r → t ∉ band v r → W t = hit (Icc u v) t

def leftRamp (u r : ℝ) : ℝ → ℝ := if u ≤ 2*r then fun _ => 1 else ramp (u-2*r) r
def rightRamp (v r : ℝ) : ℝ → ℝ := if π ≤ v+2*r then fun _ => 0 else ramp (v+r) r
def outer (u v r : ℝ) : ℝ → ℝ := leftRamp u r - rightRamp v r
def inner (u v r : ℝ) : ℝ → ℝ :=
  if v-u ≤ 4*r then fun _ => 0 else ramp (u+r) r - ramp (v-2*r) r

variable {u v r t : ℝ} {f g : ℝ → ℝ}

theorem Test.diff (hf : Piece f u r) (hg : Piece g v r)
    (h : ∀ t, (f - g) t ∈ Icc 0 1)
    (a : ∀ t ∈ Icc 0 π, t ∉ band u r → t ∉ band v r → (f-g) t = hit (Icc u v) t) :
    Test (f-g) u v r := by
  refine ⟨hf.smooth.sub hg.smooth, hf.first.sub hg.first, hf.last.sub hg.last, ?_, h, a⟩
  intro n hn t
  rw [iteratedDeriv_sub (hf.smooth n).contDiffAt (hg.smooth n).contDiffAt, curtain, mul_add]
  exact (abs_sub _ _).trans (add_le_add (hf.jet n hn t) (hg.jet n hn t))

theorem outer_range (ho : u ≤ v) (hr : 0 < r) (t : ℝ) : outer u v r t ∈ Icc 0 1 := by
  unfold outer leftRamp rightRamp
  simp only [Pi.sub_apply, mem_Icc]
  have h₁ := ramp_mem (u-2*r) r t
  have h₂ := ramp_mem (v+r) r t
  have h₃ := ramp_order hr (show u-2*r ≤ v+r by linarith) t
  split <;> split <;> constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

theorem outer_one (hr : 0 < r) (ht : t ∈ Icc u v) : outer u v r t = 1 := by
  have h₁ := ramp_one hr (show u-2*r+r ≤ t by linarith [ht.1])
  have h₂ := ramp_zero hr (show t ≤ v+r by linarith [ht.2])
  unfold outer leftRamp rightRamp
  simp only [Pi.sub_apply]
  split <;> split <;> linarith

theorem outer_major {I : Set ℝ} (hi : Window u v I) (hr : 0 < r) (t : ℝ) :
    hit I t ≤ outer u v r t := by
  by_cases ht : t ∈ I
  · rw [hit_one ht, outer_one hr (hi.outer ht)]
  · rw [hit_zero ht]
    exact (outer_range hi.order hr t).1

theorem outer_test (hu : 0 ≤ u) (ho : u ≤ v) (hv : v ≤ π) (hr : 0 < r) :
    Test (outer u v r) u v r := by
  have hf : Piece (leftRamp u r) u r := by
    unfold leftRamp
    split
    · exact constant_piece _ _ _ hr
    · exact ramp_piece hr (by linarith) (by linarith) (by linarith) (by linarith)
  have hg : Piece (rightRamp v r) v r := by
    unfold rightRamp
    split
    · exact constant_piece _ _ _ hr
    · exact ramp_piece hr (by linarith) (by linarith) (by linarith) (by linarith)
  apply Test.diff hf hg (outer_range ho hr)
  intro t ht hl hb
  change outer u v r t = _
  by_cases ha : t ∈ Icc u v
  · rw [outer_one hr ha, hit_one ha]
  rw [hit_zero ha]
  rcases lt_or_ge t u with h | h
  · have hm : t < u - 2*r := lt_of_not_ge fun k => hl ⟨k,by linarith⟩
    rw [outer, Pi.sub_apply, leftRamp, if_neg (by linarith [ht.1]),
      ramp_zero hr hm.le, rightRamp]
    split
    · norm_num
    · rw [ramp_zero hr (by linarith), sub_zero]
  · have hm : v + 2*r < t := lt_of_not_ge fun k => hb
      ⟨by have := lt_of_not_ge fun z => ha ⟨h,z⟩; linarith, k⟩
    rw [outer, Pi.sub_apply, rightRamp, if_neg (by linarith [ht.2]),
      ramp_one hr (by linarith), leftRamp]
    split
    · norm_num
    · rw [ramp_one hr (by linarith), sub_self]

end Sato
