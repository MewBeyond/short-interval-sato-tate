import Angles.Prime

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

theorem right_open_measurable {s : Set ℝ}
    (h : ∀ y ∈ s, ∀ᶠ x in 𝓝[≥] y, x ∈ s) : MeasurableSet s := by
  have hc : (s \ interior s).Countable := by
    apply countable_setOf_isolated_right_within.mono
    intro x hx
    refine ⟨hx, ?_⟩
    obtain ⟨b,hb,hi⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp (h x hx.1)
    have hh : Ioo x b ⊆ interior s :=
      interior_maximal (Ioo_subset_Ico_self.trans hi) isOpen_Ioo
    rw [← empty_mem_iff_bot, mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Iio b, Iio_mem_nhds hb, ?_⟩
    intro z hz
    exact (hz.2.1.2 (hh ⟨hz.2.2,hz.1⟩)).elim
  have he : s = interior s ∪ (s \ interior s) := by
    have hi : interior s ⊆ s := interior_subset
    ext x
    simp only [mem_union, mem_diff]
    exact ⟨fun hx => or_iff_not_imp_left.mpr fun hn => ⟨hx,hn⟩,
      fun hx => hx.elim (@hi x) And.left⟩
  rw [he]
  exact isOpen_interior.measurableSet.union hc.measurableSet

theorem right_lt (y t : ℝ) : ∀ᶠ x in 𝓝[≥] y, x < t ↔ y < t := by
  by_cases h : y < t
  · filter_upwards [Ico_mem_nhdsGE h] with x hx
    exact iff_of_true hx.2 h
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact iff_of_false (not_lt.mpr ((not_lt.mp h).trans hx)) h

theorem primes_right (E : Curve) (X y h : ℝ) :
    ∀ᶠ x in 𝓝[≥] y, primes E X x h = primes E X y h := by
  have hs : ∀ᶠ x in 𝓝[≥] y, ∀ p ∈ pool E X,
      (x < (p : ℝ) ∧ (p : ℝ) ≤ x+h) ↔ (y < (p : ℝ) ∧ (p : ℝ) ≤ y+h) := by
    rw [Finset.eventually_all]
    intro p _
    filter_upwards [right_lt y p, right_lt y ((p : ℝ)-h)] with x hx hy
    exact and_congr hx (by simpa only [not_lt, sub_le_iff_le_add] using not_congr hy)
  filter_upwards [hs] with x hx
  exact Finset.filter_congr hx

theorem P_right (E : Curve) (X y h : ℝ) (W : ℝ → ℝ) :
    ∀ᶠ x in 𝓝[≥] y, P E X x h W = P E X y h W := by
  filter_upwards [primes_right E X y h] with x hx
  simp only [P,hx]

theorem moving_sup_measurable {V : ℝ → Set ℝ} (hb : ∀ y, BddAbove (V y))
    (he : ∀ y, (V y).Nonempty)
    (hr : ∀ y, ∀ v ∈ V y, ∀ᶠ x in 𝓝[≥] y, v ∈ V x) :
    Measurable (fun y => sSup (V y)) := by
  apply measurable_of_Ioi
  intro a
  apply right_open_measurable
  intro y hy
  obtain ⟨v,hv,ht⟩ := (lt_csSup_iff (hb y) (he y)).mp hy
  filter_upwards [hr y v hv] with x hx
  exact ht.trans_le (le_csSup (hb x) hx)

end Sato
