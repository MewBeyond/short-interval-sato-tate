import Angles.Tests

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

variable {u v r t : ℝ}

theorem inner_range (u v : ℝ) (hr : 0 < r) (t : ℝ) :
    inner u v r t ∈ Icc 0 1 := by
  unfold inner
  split
  · exact ⟨le_rfl,zero_le_one⟩
  · exact ⟨sub_nonneg.mpr (ramp_order hr (by linarith) t),
      (sub_le_self _ (ramp_mem _ _ _).1).trans (ramp_mem _ _ _).2⟩

theorem inner_one (hr : 0 < r) (ha : 4*r < v-u) (hl : u+2*r ≤ t) (hb : t ≤ v-2*r) :
    inner u v r t = 1 := by
  rw [inner, if_neg ha.not_ge, Pi.sub_apply, ramp_one hr (by linarith), ramp_zero hr hb, sub_zero]

theorem inner_zero (hr : 0 < r) (ht : t ∉ Ioo (u+r) (v-r)) :
    inner u v r t = 0 := by
  unfold inner
  split
  · rfl
  rw [Pi.sub_apply]
  by_cases h : u+r < t
  · have hm : v-r ≤ t := not_lt.mp fun z => ht ⟨h,z⟩
    rw [ramp_one hr (by linarith), ramp_one hr (by linarith), sub_self]
  · rw [ramp_zero hr (le_of_not_gt h), ramp_zero hr (by linarith), sub_self]

theorem inner_minor {I : Set ℝ} (hi : Window u v I) (hr : 0 < r) (t : ℝ) :
    inner u v r t ≤ hit I t := by
  by_cases ht : t ∈ I
  · rw [hit_one ht]
    exact (inner_range _ _ hr _).2
  · rw [hit_zero ht, inner_zero hr (fun z => ht (hi.inner ⟨by linarith [z.1],by linarith [z.2]⟩))]

theorem inner_test (hu : 0 ≤ u) (hv : v ≤ π) (hr : 0 < r) :
    Test (inner u v r) u v r := by
  have ha : ∀ t ∈ Icc (0:ℝ) π, t ∉ band u r → t ∉ band v r →
      inner u v r t = hit (Icc u v) t := by
    intro t _ hl hb
    by_cases ht : t ∈ Icc u v
    · have a : u+2*r < t := lt_of_not_ge fun f => hl ⟨by linarith [ht.1],f⟩
      have b : t < v-2*r := lt_of_not_ge fun f => hb ⟨f,by linarith [ht.2]⟩
      rw [inner_one hr (by linarith) a.le b.le, hit_one ht]
    · rw [hit_zero ht, inner_zero hr (fun z => ht ⟨by linarith [z.1],by linarith [z.2]⟩)]
  have hb := inner_range u v hr
  unfold inner at ha hb ⊢
  by_cases h₀ : v-u ≤ 4*r <;> simp only [h₀, ↓reduceIte] at ha hb ⊢
  · refine ⟨fun _ => contDiff_const, flat_const _ _, flat_const _ _, ?_, hb, ha⟩
    intro n hn x
    rw [iter_const _ _ hn, abs_zero]
    have h := jetBound_pos n
    exact mul_nonneg (by positivity) (curtain_nn _ _ _ _)
  · exact Test.diff
      (ramp_piece hr (by linarith) (by linarith) (by linarith) (by linarith))
      (ramp_piece hr (by linarith) (by linarith) (by linarith) (by linarith)) hb ha

end Sato
