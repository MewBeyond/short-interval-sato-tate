import Angles.CapException

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

variable {E : Curve} {X y h H r δ : ℝ} {b : Bool} {I : Set ℝ}

theorem positive_sum {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) (E : Curve) (X y h : ℝ) :
    0 ≤ P E X y h f :=
  Finset.sum_nonneg fun _ hp => mul_nonneg (log_pos_good (prime_data hp).1).le (hf _)

theorem longer {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) (E : Curve) (X y : ℝ)
    (h0 : 0 ≤ H) (hl : H ≤ h) : P E X y H f ≤ P E X y h f := by
  have he := P_add (E := E) (X := X) (y := y) f h0 (sub_nonneg.mpr hl)
  rw [add_sub_cancel] at he
  rw [he]
  exact le_add_of_nonneg_right (positive_sum hf _ _ _ _)

theorem lower_window (hr : Radius X r) (hH : 0 < H) (hy : y ∈ Icc X (2*X))
    (hf : y ∉ failSet E X H r 0 (lowerCap b r)) :
    H*r^3 ≤ P E X y H (lowerCap b r) := by
  have hh := no_excess hy hf
  rw [deviation,add_zero] at hh
  linarith only [(abs_le.mp hh).1, mul_le_mul_of_nonneg_left (lower_mass hr b) hH.le]

theorem upper_window {z : ℝ} (hr : Radius X r) (hH : 0 < H) (hy : y ∈ Icc X (2*X))
    (hf : y ∉ failSet E X H r z (upperCap b r)) :
    P E X (y+z) H (upperCap b r) ≤ 22001 * H*r^3 := by
  have hh := no_excess hy hf
  rw [deviation] at hh
  linarith only [(abs_le.mp hh).2, mul_le_mul_of_nonneg_left (upper_mass hr b) hH.le]

theorem weighted_windows (he : E.Valid) (hr : Radius X r) (hH : 0 < H)
    (hl : H ≤ h) (hu : h < 2*H) (h₁ : 8*r ≤ δ) (h₂ : δ < 16*r)
    (hi : Window (front b δ) (back b δ) I)
    (hy : y ∈ Icc X (2*X)) (hf : y ∉ twoSides E X H r) :
    H*r^3 ≤ P E X y h (hit I) ∧ P E X y h (hit I) ≤ 44002*H*r^3 := by
  have hn : y ∉ oneSide E X H r b := by
    intro h
    apply hf
    cases b
    · exact Or.inr h
    · exact Or.inl h
  have h₃ := lower_window hr hH hy (show y ∉ failSet E X H r 0 (lowerCap b r) from
    fun k => hn (Or.inl k))
  have h₄ := upper_window hr hH hy (show y ∉ failSet E X H r 0 (upperCap b r) from
    fun k => hn (Or.inr (Or.inl k)))
  have h₅ := upper_window hr hH hy (show y ∉ failSet E X H r H (upperCap b r) from
    fun k => hn (Or.inr (Or.inr k)))
  rw [add_zero] at h₄
  have h₆ (t : ℝ) := (hit_mem I t).1
  constructor
  · exact h₃.trans ((P_mono he (fun t _ => lower_in hr hi h₁ t)).trans
      (longer h₆ E X y hH.le hl))
  · apply (longer h₆ E X y (hH.le.trans hl) (show h ≤ H+H by linarith)).trans
    apply (P_mono he (fun t _ => upper_in hr hi h₂.le t)).trans
    rw [P_add _ hH.le hH.le]
    linarith

end Sato
