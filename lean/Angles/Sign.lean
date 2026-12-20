import Angles.Near

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def hasSign (E : Curve) (b : Bool) (p : ℕ) : Prop := E.good p ∧ 0 < signed E b p

def emptyAt (E : Curve) (b : Bool) (y H : ℝ) : Prop :=
  ∀ p : ℕ, y < (p:ℝ) → (p:ℝ) ≤ y+H → ¬ hasSign E b p

def forbidden (E : Curve) (X H : ℝ) (b : Bool) :=
  failSet E X H (1/16) 0 (lowerCap b (1/16))

def voidC (K : ℝ) := 16^6 * devC K

variable {X H K : ℝ} {E : Curve}

theorem voidC_pos (hk : 1 ≤ K) : 0 < voidC K := by
  have := devC_pos hk
  unfold voidC
  positivity

theorem fixed_radius (hx : 3 ≤ X) : Radius X (1/16) :=
  ⟨by norm_num, by norm_num, by norm_num; linarith⟩

theorem support_strict (he : E.Valid) (b : Bool) {p : ℕ} (hp : E.good p)
    (ht : lowerCap b (1/16) (E.angle p) ≠ 0) : hasSign E b p := by
  obtain ⟨_,hu⟩ := cap_support (by norm_num : 0 < (1:ℝ)/16) ht
  exact ⟨hp,sign_of_angle he hp (by linarith)⟩

theorem zero_trace {p : ℕ} (he : E.Valid) (b : Bool) (hp : E.good p) (ht : E.trace p = 0) :
    lowerCap b (1/16) (E.angle p) = 0 := by
  by_contra hn
  have h := (support_strict he b hp hn).2
  cases b <;> simp [signed,orient,ht] at h

theorem empty_excluded (hx : 3 ≤ X) (he : E.Valid) (hH : 1 ≤ H)
    {y : ℝ} {b : Bool} (hy : y ∈ Icc X (2*X)) (hf : emptyAt E b y H) :
    y ∈ forbidden E X H b := by
  by_contra hn
  have hp := zero_lt_one.trans_le hH
  have hh := lower_window (b := b) (fixed_radius hx) hp hy hn
  have hz : P E X y H (lowerCap b (1/16)) = 0 := by
    apply Finset.sum_eq_zero
    intro p h
    have a := prime_data h
    have ha : lowerCap b (1/16) (E.angle p) = 0 := by
      by_contra h'
      exact hf p a.2.1 a.2.2 (support_strict he b a.1 h')
    rw [ha,mul_zero]
  rw [hz] at hh
  exact (by positivity : 0 < H * ((1:ℝ)/16)^3).not_ge hh

theorem empty_size (hx : 3 ≤ X) (he : E.Valid) (hk : 1 ≤ K) (hs : Fixed E X K)
    (hH : 1 ≤ H) (hu : H ≤ X) (b : Bool) :
    Small X (forbidden E X H b) (voidC K * X * T X ^ 2 / H) := by
  have hp := zero_lt_one.trans_le hH
  apply (lower_excess hx he hk hs hH hu (fixed_radius hx) b).relax
  apply le_of_eq
  unfold failCost voidC
  field_simp

end Sato
