import Angles.Nodes

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def indices (E : Curve) (X : ℝ) (b : Bool) :=
  Finset.range ((signPrimes E X b).card+1)

def selected (E : Curve) (X : ℝ) (b : Bool) (H : ℝ) :=
  (indices E X b).filter (fun i => 2*H ≤ gap (line E X b) i ∧ gap (line E X b) i < 4*H)

def starts (p : ℕ → ℝ) (H : ℝ) (i : ℕ) : Set ℝ := Ico (p i) (p i+H)

variable {E : Curve} {X H : ℝ} {b : Bool}

theorem selected_long {i : ℕ} (hi : i ∈ selected E X b H) :
    line E X b i + 2*H ≤ line E X b (i+1) := by
  have hl := (Finset.mem_filter.mp hi).2.1
  unfold gap at hl
  linarith

theorem starts_excluded (hx : 3 ≤ X) (he : E.Valid) (hH : 1 ≤ H) {i : ℕ}
    (hi : i ∈ selected E X b H) :
    starts (line E X b) H i ⊆ forbidden E X H b := by
  intro y hy
  have hp := selected_long hi
  have hh : y+H < line E X b (i+1) := by linarith [hy.2]
  have h₁ := (line_bounds hx E b i).1.trans hy.1
  have h₂ : y ≤ 2*X := by linarith [(line_bounds hx E b (i+1)).2]
  apply empty_excluded hx he hH ⟨h₁,h₂⟩
  exact fun _ l u h => open_gap hx h (hy.1.trans_lt l) (u.trans_lt hh)

theorem disjoint_starts (hx : 3 ≤ X) (hH : 1 ≤ H) :
    (↑(selected E X b H) : Set ℕ).PairwiseDisjoint (starts (line E X b) H) := by
  intro i hi j hj hij
  have h (a d : ℕ) (ha : a ∈ selected E X b H) (had : a < d) :
      line E X b a + H ≤ line E X b d := by
    have hh := line_sorted hx E b (show a+1 ≤ d from had)
    linarith [selected_long ha]
  change Disjoint (Ico _ _) (Ico _ _)
  rw [Ico_disjoint_Ico]
  rcases lt_or_gt_of_ne hij with h' | h'
  · exact (min_le_left _ _).trans ((h i j hi h').trans (le_max_right _ _))
  · exact (min_le_right _ _).trans ((h j i hj h').trans (le_max_left _ _))

theorem packing (hx : 3 ≤ X) (he : E.Valid) (hH : 1 ≤ H) (b : Bool)
    (hf : volume (forbidden E X H b) ≠ ⊤) :
    ((selected E X b H).card : ℝ) * H ≤ volume.real (forbidden E X H b) := by
  let s := selected E X b H
  let f := starts (line E X b) H
  have hsub : (⋃ i ∈ s, f i) ⊆ forbidden E X H b :=
    iUnion₂_subset fun _ hi => starts_excluded hx he hH hi
  apply le_trans _ (measureReal_mono hsub hf)
  have hm : ∀ i ∈ s, MeasurableSet (f i) := fun _ _ => measurableSet_Ico
  have hfin : ∀ i ∈ s, volume (f i) ≠ ⊤ :=
    fun _ hi => measure_ne_top_of_subset (starts_excluded hx he hH hi) hf
  rw [measureReal_biUnion_finset (disjoint_starts hx hH) hm hfin]
  have hcost (i : ℕ) : volume.real (f i) = H := by
    unfold f starts
    rw [volume_real_Ico,add_sub_cancel_left,max_eq_left (by linarith)]
  calc
    _ = ∑ _i ∈ s, H := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, volume.real (f i) := Finset.sum_le_sum fun i _ => (hcost i).symm.le

theorem packed_cost {K : ℝ} (hx : 3 ≤ X) (he : E.Valid) (hk : 1 ≤ K)
    (hs : Fixed E X K) (hH : 1 ≤ H) (hu : H ≤ X) (b : Bool) :
    ∑ i ∈ selected E X b H, gap (line E X b) i^2 ≤ 16 * voidC K * X * T X ^ 2 := by
  have h₀ := zero_lt_one.trans_le hH
  have hm := empty_size hx he hk hs hH hu b
  have hc := (le_div_iff₀ h₀).mp ((packing hx he hH b hm.finite).trans hm.bound)
  have h (i : ℕ) (hi : i ∈ selected E X b H) :
      gap (line E X b) i^2 ≤ (4*H)^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr (line_sorted hx E b (Nat.le_succ _)))
      (Finset.mem_filter.mp hi).2.2.le _
  apply (Finset.sum_le_sum h).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  linarith only [hc]

end Sato
