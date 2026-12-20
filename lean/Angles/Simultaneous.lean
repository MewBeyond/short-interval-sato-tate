import Angles.Radii
import Angles.Counts

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def scaleSet (E : Curve) (X H : ℝ) : Set ℝ :=
  ⋃ i ∈ radii X H, twoSides E X H (radius X H i)

def exceptional (E : Curve) (X : ℝ) : Set ℝ :=
  ⋃ j ∈ active X, scaleSet E X (width j)

def scaleC (K : ℝ) : ℝ := 6 * 16^6 * devC K

def exceptionalC (K : ℝ) : ℝ := 6 * scaleC K

theorem ratio_sum (z : ℝ) :
    ∑ i ∈ levels z, 1/(width i)^6 ≤ 2 := by
  have h (i : ℕ) : 1/(width i)^6 = ((1:ℝ)/64)^i := by
    rw [width,← pow_mul,Nat.mul_comm i 6,pow_mul,div_pow,one_pow]
    norm_num
  simp only [h,levels]
  have hh := geom_sum_mul ((1:ℝ)/64) (idx z+1)
  have hp : 0 ≤ ((1:ℝ)/64)^(idx z+1) := by positivity
  linarith

variable {E : Curve} {X H K : ℝ}

theorem scaleC_pos (hk : 1 ≤ K) : 0 < scaleC K := by
  have := devC_pos hk
  unfold scaleC
  positivity

theorem dyadic_cost (hx : 3 ≤ X) (hH : 1 ≤ H) (K : ℝ) (i : ℕ) :
    6 * failCost X K H (radius X H i) =
    scaleC K * X / T X ^ 3 * (1 / (width i)^6) := by
  have hp := width_pos i
  have ht := T_pos hx
  have he : H * (radius X H i)^6 = (width i)^6 * (T X ^ 5 / 16^6) := by
    rw [radius,mul_pow, mul_left_comm H,initial_identity hx hH]
  rw [failCost,he,scaleC]
  field_simp

theorem scale_small (hx : 3 ≤ X) (he : E.Valid) (hk : 1 ≤ K) (hs : Fixed E X K)
    (hH : 1 ≤ H) (hu : H ≤ X) (ha : T X^5 ≤ 2*H) :
    Small X (scaleSet E X H) (2 * scaleC K * X / T X^3) := by
  have hp := scaleC_pos hk
  have ht := T_pos hx
  have hxp : 0 < X := by linarith
  have hh := Small.sum (radii X H) (f := fun i => twoSides E X H (radius X H i))
    (b := fun i => 6 * failCost X K H (radius X H i))
    (fun i hi => two_sides_excess hx he hk hs hH hu (radius_valid hx hH hu ha hi))
  apply hh.relax
  simp only [dyadic_cost hx hH K, ← Finset.mul_sum, radii]
  exact (mul_le_mul_of_nonneg_left (ratio_sum _) (by positivity)).trans (le_of_eq (by ring))

theorem exceptional_size (hx : 3 ≤ X) (he : E.Valid) (hk : 1 ≤ K) (hs : Fixed E X K) :
    Small X (exceptional E X) (exceptionalC K * X / T X^2) := by
  have hp := scaleC_pos hk
  have ht := T_pos hx
  have hxp : 0 < X := by linarith
  have h₁ (j : ℕ) (hj : j ∈ active X) :=
    scale_small hx he hk hs (width_one j)
      ((width_mem (by linarith : 1 ≤ X)).mp (Finset.mem_filter.mp hj).1)
      (Finset.mem_filter.mp hj).2
  have hh := Small.sum (active X) (f := fun j => scaleSet E X (width j))
    (b := fun _ => 2 * scaleC K * X / T X^3) h₁
  have hl : ((active X).card : ℝ) ≤ 3*T X :=
    (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans (levels_bound hx)
  apply hh.relax
  rw [Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hl (by positivity)).trans
    (le_of_eq (by unfold exceptionalC; field_simp; ring))

theorem all_counts (hx : 3 ≤ X) (he : E.Valid) {y h δ : ℝ}
    (hy : y ∈ Icc X (2*X)) (hg : y ∉ exceptional E X)
    (hh : h ∈ Icc (T X^5) X) (hd : δ ∈ Icc (critical X h) 1)
    (b : Bool) (I : Set ℝ) (hi : Window (front b δ) (back b δ) I) :
    twoSided E X y h δ I := by
  obtain ⟨j,hj,h₁,h₂⟩ := select_active hx hh.1 hh.2
  obtain ⟨i,hidx,h₃,h₄⟩ := select_radius hx (width_one j) h₁ h₂ hd.1 hd.2
  have hr := radius_valid hx (width_one j) (h₁.trans hh.2) (Finset.mem_filter.mp hj).2 hidx
  refine count_both hx he hr (width_pos j) h₁ h₂ h₃ h₄ hi hy ?_
  intro hf
  exact hg (mem_iUnion₂.mpr ⟨j,hj,mem_iUnion₂.mpr ⟨i,hidx,hf⟩⟩)

end Sato
