import Angles.Packing

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def gapC (K : ℝ) := 2 + 48 * voidC K

def layer (d : ℝ) (j : ℕ) : ℝ := if 2*width j ≤ d ∧ d < 4*width j then d^2 else 0

theorem layer_nn (d : ℝ) (j : ℕ) : 0 ≤ layer d j := by
  unfold layer
  split <;> positivity

theorem layer_cover {X d : ℝ} (hd : 0 ≤ d) (hu : d ≤ X) :
    d^2 ≤ 2*d + ∑ j ∈ levels X, layer d j := by
  rcases lt_or_ge d 2 with h | h
  · exact le_add_of_le_of_nonneg (by nlinarith) (Finset.sum_nonneg fun _ _ => layer_nn _ _)
  obtain ⟨j,hj,ha,hb⟩ := choose_level (show 1 ≤ d/2 by linarith) (show d/2 ≤ X by linarith)
  have hl := Finset.single_le_sum (f := layer d) (fun j _ => layer_nn _ j) hj
  rw [layer, if_pos (by constructor <;> linarith)] at hl
  exact le_add_of_nonneg_of_le (by positivity) hl

variable {E : Curve} {X K : ℝ}

theorem gaps_total (E : Curve) (X : ℝ) (b : Bool) :
    ∑ i ∈ indices E X b, gap (line E X b) i = X := by
  rw [indices]
  unfold gap line
  rw [Finset.sum_range_sub,nodes_start,nodes_stop]
  ring

theorem gap_range (hx : 3 ≤ X) (E : Curve) (b : Bool) (i : ℕ) :
    gap (line E X b) i ∈ Icc 0 X := by
  refine ⟨sub_nonneg.mpr (line_sorted hx E b (Nat.le_succ _)),?_⟩
  unfold gap
  linarith [(line_bounds hx E b i).1,(line_bounds hx E b (i+1)).2]

theorem gapC_pos (hk : 1 ≤ K) : 0 < gapC K := by
  have hp := voidC_pos hk
  unfold gapC
  positivity

theorem squared_gaps (hx : 3 ≤ X) (he : E.Valid) (hk : 1 ≤ K) (hs : Fixed E X K)
    (b : Bool) : gapSum E X b ≤ gapC K * X * T X^3 := by
  have hp : 0 < X := by linarith
  have ht := T_pos hx
  have hc := voidC_pos hk
  have hi (j : ℕ) (hj : j ∈ levels X) :
      ∑ i ∈ indices E X b, layer (gap (line E X b) i) j ≤ 16 * voidC K * X * T X^2 := by
    have h := packed_cost hx he hk hs (width_one j)
      ((width_mem (by linarith : 1 ≤ X)).mp hj) b
    rwa [selected,Finset.sum_filter] at h
  have hl := Finset.sum_le_sum hi
  rw [Finset.sum_const,nsmul_eq_mul] at hl
  have h₁ := hl.trans (mul_le_mul_of_nonneg_right (levels_bound hx) (by positivity))
  have ha (i : ℕ) (_ : i ∈ indices E X b) := layer_cover (gap_range hx E b i).1 (gap_range hx E b i).2
  have h₂ := Finset.sum_le_sum ha
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, gaps_total, Finset.sum_comm] at h₂
  apply h₂.trans
  unfold gapC
  linarith only [h₁,le_mul_of_one_le_right hp.le (one_le_pow₀ (n := 3) (T_one hx))]

theorem original_gaps (hx : 3 ≤ X) (he : E.Valid) (hk : 1 ≤ K) (hs : Fixed E X K)
    (b : Bool) : gapSum E X b ≤ gapC K * X * T X^5 := by
  have hp := gapC_pos hk
  have ht : 0 < X := by linarith
  exact (squared_gaps hx he hk hs b).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (T_one hx) (by decide)) (by positivity))

theorem empty_list {b : Bool} (hempty : (signPrimes E X b).card = 0) :
    gapSum E X b = X^2 := by
  have ht := nodes_stop (signPrimes E X b) X
  rw [hempty] at ht
  rw [gapSum,hempty,Nat.zero_add,Finset.sum_range_one,gap,line,nodes_start,ht]
  ring

theorem singleton_list {b : Bool} (hone : (signPrimes E X b).card = 1) :
    gapSum E X b = (line E X b 1-X)^2 + (2*X-line E X b 1)^2 := by
  have ht := nodes_stop (signPrimes E X b) X
  rw [hone] at ht
  rw [gapSum,hone,Finset.sum_range_succ,Finset.sum_range_one,gap,gap,line,nodes_start,ht]

end Sato
