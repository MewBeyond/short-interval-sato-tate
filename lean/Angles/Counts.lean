import Angles.CapWindows

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def capPrimes (E : Curve) (X y h : ℝ) (I : Set ℝ) : Finset ℕ :=
  (primes E X y h).filter (fun p => E.angle p ∈ I)

theorem sum_cap (E : Curve) (X y h : ℝ) (I : Set ℝ) :
    P E X y h (hit I) = ∑ p ∈ capPrimes E X y h I, log (p:ℝ) := by
  rw [P,capPrimes,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases a : E.angle p ∈ I <;> simp [hit,a]

variable {E : Curve} {X y h H r δ : ℝ} {b : Bool} {I : Set ℝ}

theorem capPrimes_iff {p : ℕ} (hx : 3 ≤ X) (hy : y ∈ Icc X (2*X)) (hh : h ≤ X) :
    p ∈ capPrimes E X y h I ↔
    E.good p ∧ y < (p:ℝ) ∧ (p:ℝ) ≤ y+h ∧ E.angle p ∈ I := by
  rw [capPrimes, Finset.mem_filter, primes_iff (by linarith [hy.2])]
  simp only [and_assoc]

theorem from_weights (hx : 3 ≤ X) (hy : y ∈ Icc X (2*X)) (E : Curve) (h : ℝ) (I : Set ℝ) :
    ((capPrimes E X y h I).card:ℝ) * (T X/2) ≤ P E X y h (hit I) ∧
    P E X y h (hit I) ≤ ((capPrimes E X y h I).card:ℝ) * (3*T X) := by
  have h' (p : ℕ) (hp : p ∈ capPrimes E X y h I) :
      T X/2 ≤ log (p:ℝ) ∧ log (p:ℝ) ≤ 3*T X := by
    have hh := (Finset.mem_filter.mp hp).1
    have h₁ : 2*X ≤ (p:ℝ)^2 := by nlinarith [hy.1,(prime_data hh).2.1]
    have h₂ := Real.log_le_log (by linarith : 0 < 2*X) h₁
    rw [Real.log_pow] at h₂
    norm_num at h₂
    exact ⟨by unfold T; linarith,log_pool hx (Finset.mem_filter.mp hh).1⟩
  rw [sum_cap]
  have ha := Finset.sum_le_sum (s := capPrimes E X y h I) (fun p hp => (h' p hp).1)
  have hb := Finset.sum_le_sum (s := capPrimes E X y h I) (fun p hp => (h' p hp).2)
  rw [Finset.sum_const,nsmul_eq_mul] at ha hb
  exact ⟨ha,hb⟩

def twoSided (E : Curve) (X y h δ : ℝ) (I : Set ℝ) : Prop :=
  h*δ^3/(24576*T X) ≤ ((capPrimes E X y h I).card : ℝ) ∧
    ((capPrimes E X y h I).card : ℝ) ≤ 88004 * h*δ^3 / T X

theorem count_both (hx : 3 ≤ X) (he : E.Valid) (hr : Radius X r) (hH : 0 < H)
    (hl : H ≤ h) (hu : h < 2*H) (h₁ : 8*r ≤ δ) (h₂ : δ < 16*r)
    (hi : Window (front b δ) (back b δ) I)
    (hy : y ∈ Icc X (2*X)) (hf : y ∉ twoSides E X H r) : twoSided E X y h δ I := by
  have h₃ := weighted_windows he hr hH hl hu h₁ h₂ hi hy hf
  have h₄ := from_weights hx hy E h I
  have ht := T_pos hx
  have hp := hr.pos
  have hd : 0 ≤ δ := by linarith
  constructor
  · rw [div_le_iff₀ (by positivity)]
    have ha := mul_le_mul hu.le (pow_le_pow_left₀ hd h₂.le 3)
      (by positivity) (by positivity)
    linarith only [ha,h₃.1,h₄.2]
  · rw [le_div_iff₀ ht]
    have hb := mul_le_mul hl (pow_le_pow_left₀ hp.le (by linarith : r ≤ δ) 3)
      (by positivity) (by linarith)
    linarith only [hb,h₃.2,h₄.1]

end Sato
