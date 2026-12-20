import Angles.Sign

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def signPrimes (E : Curve) (X : ℝ) (b : Bool) : Finset ℕ :=
  (pool E X).filter fun p => (p:ℝ) ∈ Icc X (2*X) ∧ 0 < signed E b p

def nodes (s : Finset ℕ) (X : ℝ) : ℕ → ℝ
  | 0 => X
  | i+1 => if h : i < s.card then (s.orderEmbOfFin rfl ⟨i,h⟩ : ℕ) else 2*X

def line (E : Curve) (X : ℝ) (b : Bool) := nodes (signPrimes E X b) X

def gap (p : ℕ → ℝ) (i : ℕ) : ℝ := p (i+1) - p i

def gapSum (E : Curve) (X : ℝ) (b : Bool) : ℝ :=
  ∑ i ∈ Finset.range ((signPrimes E X b).card+1), gap (line E X b) i ^ 2

variable {X : ℝ} {E : Curve} {b : Bool} {p : ℕ}

theorem signs_iff (hx : 3 ≤ X) :
    p ∈ signPrimes E X b ↔ (p:ℝ) ∈ Icc X (2*X) ∧ hasSign E b p := by
  rw [signPrimes, Finset.mem_filter]
  refine ⟨fun h => ⟨h.2.1,pool_mem h.1,h.2.2⟩,?_⟩
  rintro ⟨a,c,d⟩
  have hp : p ∈ pool E X := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (by linarith [a.2]))), c⟩
  exact ⟨hp,a,d⟩

theorem nodes_start (s : Finset ℕ) (X : ℝ) : nodes s X 0 = X := rfl

theorem nodes_stop (s : Finset ℕ) (X : ℝ) : nodes s X (s.card+1) = 2*X := by
  simp [nodes]

theorem nodes_entry {s : Finset ℕ} {i : ℕ} (hi : i < s.card) (X : ℝ) :
    nodes s X (i+1) = (s.orderEmbOfFin rfl ⟨i,hi⟩ : ℕ) := by
  rw [nodes,dif_pos hi]

theorem nodes_full {s : Finset ℕ} (hp : p ∈ s) (X : ℝ) :
    ∃ i < s.card, nodes s X (i+1) = p := by
  have hh : p ∈ Set.range (s.orderEmbOfFin rfl) := by rw [s.range_orderEmbOfFin]; exact hp
  obtain ⟨i,rfl⟩ := hh
  exact ⟨i.val,i.isLt,nodes_entry i.isLt X⟩

theorem nodes_strict {s : Finset ℕ} {i j : ℕ} (h : i < j) (hj : j < s.card) (X : ℝ) :
    nodes s X (i+1) < nodes s X (j+1) := by
  rw [nodes_entry (h.trans hj),nodes_entry hj,Nat.cast_lt]
  exact (s.orderEmbOfFin rfl).strictMono h

theorem line_bounds (hx : 3 ≤ X) (E : Curve) (b : Bool) (i : ℕ) :
    line E X b i ∈ Icc X (2*X) := by
  cases i with
  | zero => exact ⟨le_rfl,by rw [line,nodes_start]; linarith⟩
  | succ i =>
    rw [line,nodes]
    split
    · exact (signs_iff hx |>.mp ((signPrimes E X b).orderEmbOfFin_mem rfl _)).1
    · exact ⟨by linarith,le_rfl⟩

theorem line_sorted (hx : 3 ≤ X) (E : Curve) (b : Bool) : Monotone (line E X b) := by
  apply monotone_nat_of_le_succ
  intro i
  cases i with
  | zero => exact (line_bounds hx E b 1).1
  | succ i =>
    by_cases h : i+1 < (signPrimes E X b).card
    · exact (nodes_strict (Nat.lt_succ_self i) h X).le
    · change _ ≤ nodes (signPrimes E X b) X (i+1+1)
      conv_rhs => rw [nodes,dif_neg h]
      exact (line_bounds hx E b _).2

theorem open_gap (hx : 3 ≤ X) {i : ℕ} (hp : hasSign E b p)
    (hl : line E X b i < (p:ℝ)) (hu : (p:ℝ) < line E X b (i+1)) : False := by
  have hs := line_sorted hx E b
  have h : p ∈ signPrimes E X b := (signs_iff hx).mpr
    ⟨⟨(line_bounds hx E b i).1.trans hl.le, hu.le.trans (line_bounds hx E b _).2⟩,hp⟩
  obtain ⟨j,_,he⟩ := nodes_full h X
  change line E X b (j+1) = p at he
  rcases le_or_gt (j+1) i with h' | h'
  · exact hl.not_ge (he ▸ hs h' : (p:ℝ) ≤ line E X b i)
  · have := hs (show i+1 ≤ j+1 by omega)
    rw [he] at this
    exact hu.not_ge this

end Sato
