import Angles.Budget

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

structure Small (X : ℝ) (s : Set ℝ) (b : ℝ) : Prop where
  measurable : MeasurableSet s
  inside : s ⊆ Icc X (2*X)
  bound : volume.real s ≤ b

namespace Small

variable {X a b : ℝ} {s t : Set ℝ}

theorem finite (h : Small X s a) : volume s ≠ ⊤ :=
  measure_ne_top_of_subset h.inside measure_Icc_lt_top.ne

theorem relax (h : Small X s a) (hab : a ≤ b) : Small X s b :=
  ⟨h.measurable,h.inside,h.bound.trans hab⟩

theorem union (h : Small X s a) (k : Small X t b) : Small X (s ∪ t) (a+b) :=
  ⟨h.measurable.union k.measurable,union_subset h.inside k.inside,
    (measureReal_union_le s t).trans (add_le_add h.bound k.bound)⟩

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Set ℝ} {b : ι → ℝ}
    (h : ∀ i ∈ s, Small X (f i) (b i)) :
    Small X (⋃ i ∈ s, f i) (∑ i ∈ s, b i) :=
  ⟨s.measurableSet_biUnion fun i hi => (h i hi).measurable,
   iUnion₂_subset fun i hi => (h i hi).inside,
   (measureReal_biUnion_finset_le s f).trans (Finset.sum_le_sum fun i hi => (h i hi).bound)⟩

end Small

def excess (X a : ℝ) (f : ℝ → ℝ) : Set ℝ := {y ∈ Icc X (2*X) | a < |f y|}

theorem no_excess {X a y : ℝ} {f : ℝ → ℝ} (hy : y ∈ Icc X (2*X))
    (h : y ∉ excess X a f) : |f y| ≤ a :=
  le_of_not_gt fun k => h ⟨hy,k⟩

theorem quadratic_markov {X a b : ℝ} {f : ℝ → ℝ} (ha : 0 < a) (hf : Measurable f)
    (hb : Budget X (2*X) (fun y => f y ^ 2) b) :
    Small X (excess X a f) (X*b/a^2) := by
  have hm : MeasurableSet (excess X a f) :=
    measurableSet_Icc.inter (measurableSet_lt measurable_const (continuous_abs.measurable.comp hf))
  have hi : excess X a f ⊆ Icc X (2*X) := fun _ h => h.1
  have ht : volume (excess X a f) ≠ ⊤ :=
    measure_ne_top_of_subset hi measure_Icc_lt_top.ne
  have he : (∫ _ in excess X a f, a^2) ≤ ∫ y in excess X a f, f y ^ 2 := by
    refine setIntegral_mono_on (integrableOn_const ht) (hb.int.mono_set hi) hm fun y hy => ?_
    simpa only [sq_abs] using pow_le_pow_left₀ ha.le hy.2.le 2
  rw [setIntegral_const,smul_eq_mul] at he
  have hl := setIntegral_mono_set hb.int (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ => @hi _)
  exact ⟨hm,hi,(le_div_iff₀ (by positivity)).mpr (he.trans (hl.trans hb.bound))⟩

end Sato
