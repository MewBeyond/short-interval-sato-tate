import Angles.Weights

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def neighborhood (s : Finset ℕ) (γ : ℕ → ℝ) (t : ℝ) :=
  s.filter (fun i => |γ i - t| ≤ 1)

def LocalCount (s : Finset ℕ) (γ : ℕ → ℝ) (B : ℝ) : Prop :=
  ∀ t, ((neighborhood s γ t).card : ℝ) ≤ B

def Wide (s : Finset ℕ) (γ : ℕ → ℝ) (V : ℝ) : Prop :=
  ∀ i ∈ s, |γ i| ≤ 2*V

def kernel (a b : ℝ) := 1 / (1+|a-b|)^2

theorem kernel_nn (a b : ℝ) : 0 ≤ kernel a b := by unfold kernel; positivity

theorem kernel_sym (a b : ℝ) : kernel a b = kernel b a := by
  rw [kernel,kernel,abs_sub_comm]

variable {s : Finset ℕ} {γ : ℕ → ℝ} {B V : ℝ}

theorem frequency_size (hb : 0 ≤ B) (hv : 1 ≤ V) (hw : Wide s γ V)
    (hl : LocalCount s γ B) : (s.card : ℝ) ≤ 5 * V * B := by
  let n := ⌊4*V⌋₊ + 1
  let slices := fun k : ℕ => neighborhood s γ ((k : ℝ)-2*V)
  have hh : s ⊆ (Finset.range n).biUnion slices := by
    intro i hi
    have hd := abs_le.mp (hw i hi)
    let k := ⌊γ i+2*V⌋₊
    have hm : k ≤ ⌊4*V⌋₊ := Nat.floor_mono (by linarith [hd.2] : γ i+2*V ≤ 4*V)
    apply Finset.mem_biUnion.mpr
    refine ⟨k,Finset.mem_range.mpr (Nat.lt_succ_of_le hm),Finset.mem_filter.mpr ⟨hi,?_⟩⟩
    have ha : (k:ℝ) ≤ γ i+2*V := Nat.floor_le (by linarith [hd.1])
    have hc : γ i+2*V < (k:ℝ)+1 := Nat.lt_floor_add_one _
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hn : (n:ℝ) ≤ 5 * V := by
    unfold n
    rw [Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (by linarith : 0 ≤ 4*V)]
  calc
    _ ≤ (((Finset.range n).biUnion slices).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hh)
    _ ≤ ∑ k ∈ Finset.range n, ((slices k).card:ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ Finset.range n, B := Finset.sum_le_sum fun k _ => hl _
    _ ≤ 5 * V * B := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hn hb

def shell (s : Finset ℕ) (γ : ℕ → ℝ) (t : ℝ) (j : ℕ) :=
  s.filter fun i => ⌊|t-γ i|⌋₊ + 1 = j

theorem shell_size (hl : LocalCount s γ B) (t : ℝ) (j : ℕ) :
    ((shell s γ t j).card:ℝ) ≤ 2*B := by
  have hh : shell s γ t j ⊆
      neighborhood s γ (t+j) ∪ neighborhood s γ (t-j) := by
    intro i hi
    obtain ⟨hi,hj⟩ := Finset.mem_filter.mp hi
    have he : (⌊|t-γ i|⌋₊:ℝ) + 1 = (j:ℝ) := by exact_mod_cast hj
    have ha := Nat.floor_le (abs_nonneg (t-γ i))
    have hb := Nat.lt_floor_add_one |t-γ i|
    apply Finset.mem_union.mpr
    rcases le_total t (γ i) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at he ha hb
      exact Or.inl (Finset.mem_filter.mpr ⟨hi,abs_le.mpr ⟨by linarith,by linarith⟩⟩)
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at he ha hb
      exact Or.inr (Finset.mem_filter.mpr ⟨hi,abs_le.mpr ⟨by linarith,by linarith⟩⟩)
  have ha := Nat.cast_le (α := ℝ) |>.mpr ((Finset.card_le_card hh).trans
    (Finset.card_union_le _ _))
  rw [Nat.cast_add] at ha
  linarith [hl (t+j),hl (t-j)]

theorem kernel_row (hb : 0 ≤ B) (hw : Wide s γ V)
    (hl : LocalCount s γ B) {i : ℕ} (hi : i ∈ s) :
    ∑ l ∈ s, kernel (γ i) (γ l) ≤ 4*B := by
  let n := ⌊4*V⌋₊ + 1
  let f := fun l j : ℕ => if ⌊|γ i-γ l|⌋₊ + 1 = j then 1/(j:ℝ)^2 else 0
  have hf (l : ℕ) (hl' : l ∈ s) :
      kernel (γ i) (γ l) ≤ ∑ j ∈ Finset.Icc 1 n, f l j := by
    let j := ⌊|γ i-γ l|⌋₊ + 1
    have hd : |γ i-γ l| ≤ 4*V := by
      linarith [abs_sub (γ i) (γ l),hw i hi,hw l hl']
    have hj : j ∈ Finset.Icc 1 n :=
      Finset.mem_Icc.mpr ⟨Nat.succ_pos _,Nat.add_le_add_right (Nat.floor_mono hd) _⟩
    refine le_trans ?_ (Finset.single_le_sum (f := f l) (s := Finset.Icc 1 n)
      (by intro b _; unfold f; split <;> positivity) hj)
    have hp : 0 < (j:ℝ) := by exact_mod_cast (Nat.succ_pos _ : 0 < j)
    have hq : (j:ℝ) ≤ 1+|γ i-γ l| := by
      dsimp [j]
      rw [Nat.cast_succ]
      linarith [Nat.floor_le (abs_nonneg (γ i-γ l))]
    change 1/(1+|γ i-γ l|)^2 ≤ if j = j then 1/(j:ℝ)^2 else 0
    rw [if_pos rfl]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hp.le hq _)
  have hg (j : ℕ) : ∑ l ∈ s, f l j ≤ (2*B)*(1/(j:ℝ)^2) := by
    unfold f
    rw [← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (shell_size hl _ j) (by positivity)
  refine (Finset.sum_le_sum hf).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun j _ => hg j)).trans ?_
  rw [← Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_left (reciprocal_two n) hb]

theorem kernel_sum (hb : 0 ≤ B) (hv : 1 ≤ V) (hw : Wide s γ V)
    (hl : LocalCount s γ B) :
    ∑ i ∈ s, ∑ l ∈ s, kernel (γ i) (γ l) ≤ 20*V*B^2 := by
  refine (Finset.sum_le_sum (fun _ hi => kernel_row hb hw hl hi)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  nlinarith only [mul_le_mul_of_nonneg_right (frequency_size hb hv hw hl) hb]

end Sato
