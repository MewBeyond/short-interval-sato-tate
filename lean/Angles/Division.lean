import Angles.Density
import Angles.BandCost

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def basin (s : Finset ℕ) (γ : ℕ → ℝ) (V : ℝ) := s.filter (fun i => |γ i| ≤ V)

def outerBand (s : Finset ℕ) (γ : ℕ → ℝ) (V : ℝ) (j : ℕ) :=
  s.filter (fun i => width j * V < |γ i| ∧ |γ i| ≤ 2*(width j * V))

variable (s : Finset ℕ) (γ : ℕ → ℝ) (V h y : ℝ)

theorem Z_split (hv : 0 ≤ V) (j : ℕ) :
    Z (basin s γ (width (j+1)*V)) γ h y =
    Z (basin s γ (width j*V)) γ h y + Z (outerBand s γ V j) γ h y := by
    have hs := mul_nonneg (width_pos j).le hv
    have he : basin s γ (width (j+1)*V) = basin s γ (width j*V) ∪ outerBand s γ V j := by
      ext i
      simp only [basin, outerBand, Finset.mem_filter,Finset.mem_union,width_succ,mul_assoc]
      constructor
      · rintro ⟨hi,hg⟩
        rcases le_or_gt |γ i| (width j*V) with hd | hd
        · exact Or.inl ⟨hi,hd⟩
        · exact Or.inr ⟨hi,hd,hg⟩
      · rintro (⟨hi,hg⟩|⟨hi,_,hg⟩)
        · exact ⟨hi,by linarith⟩
        · exact ⟨hi,hg⟩
    have hd : Disjoint (basin s γ (width j*V)) (outerBand s γ V j) := by
      apply Finset.disjoint_left.mpr
      exact fun _ ha hb => (Finset.mem_filter.mp hb).2.1.not_ge (Finset.mem_filter.mp ha).2
    unfold Z strand
    rw [he,Finset.sum_union hd, Finset.sum_union hd]
    ring

theorem Z_divide (hv : 0 ≤ V) (n : ℕ) :
    Z (basin s γ (width n*V)) γ h y = Z (basin s γ V) γ h y +
      ∑ j ∈ Finset.range n, Z (outerBand s γ V j) γ h y := by
  induction n with
  | zero => simp [width]
  | succ n ih => rw [Z_split s γ V h y hv n,ih, Finset.sum_range_succ,add_assoc]

theorem Z_all (hv : 1 ≤ V) :
    ∃ n : ℕ, ∀ y, Z s γ h y = Z (basin s γ V) γ h y +
      ∑ j ∈ Finset.range n, Z (outerBand s γ V j) γ h y := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (∑ i ∈ s, |γ i|) (by norm_num : (1:ℝ) < 2)
  have he : basin s γ (width n*V) = s := by
    refine Finset.filter_true_of_mem fun i hi => ?_
    have hh : |γ i| ≤ ∑ k ∈ s, |γ k| := Finset.single_le_sum (f := fun k => |γ k|) (fun _ _ => abs_nonneg _) hi
    exact (hh.trans hn.le).trans (le_mul_of_one_le_right (width_pos n).le hv)
  refine ⟨n,fun x => ?_⟩
  simpa only [he] using Z_divide s γ V h x (zero_le_one.trans hv) n

end Sato
