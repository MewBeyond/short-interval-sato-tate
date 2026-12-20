import Angles.Simultaneous

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def signed (E : Curve) (b : Bool) (p : ℕ) : ℝ := orient b (E.trace p : ℝ)

def defect (E : Curve) (b : Bool) (p : ℕ) : ℝ := 2 * √(p:ℝ) - signed E b p

def atEnd (E : Curve) (b : Bool) (y h D : ℝ) : Prop :=
  ∃ p : ℕ, E.good p ∧ y < (p:ℝ) ∧ (p:ℝ) ≤ y+h ∧
    0 < signed E b p ∧ 0 < defect E b p ∧ defect E b p ≤ D

def target (X h : ℝ) : ℝ := 2 * √X * h ^ (-(1/3):ℝ) * T X ^ (5/3:ℝ)

variable {E : Curve} {p : ℕ} {b : Bool} {X y h δ : ℝ}

theorem signed_formula (he : E.Valid) (hp : E.good p) (b : Bool) :
    signed E b p = 2 * √(p:ℝ) * cos (distance b (E.angle p)) := by
  rw [signed,he.hasse hp,sign_cos]

theorem sign_of_angle (he : E.Valid) (hp : E.good p)
    (ht : distance b (E.angle p) ≤ 1) : 0 < signed E b p := by
  have ht' := (cap_self b (he.interior hp)).1
  have hh : distance b (E.angle p) ∈ Ioo (-(π/2)) (π/2) :=
    ⟨by linarith [pi_pos],by linarith [pi_gt_three]⟩
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.1.pos
  rw [signed_formula he hp]
  exact mul_pos (by positivity) (cos_pos_of_mem_Ioo hh)

theorem defect_positive (he : E.Valid) (hp : E.good p) (b : Bool) :
    0 < defect E b p := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.1.pos
  have ht := cap_self b (he.interior hp)
  have hc := cos_lt_cos_of_nonneg_of_le_pi le_rfl ht.2.le ht.1
  rw [cos_zero] at hc
  rw [defect,signed_formula he hp]
  exact sub_pos.mpr (mul_lt_of_lt_one_right (by positivity) hc)

theorem defect_le (hx : 3 ≤ X) (he : E.Valid) (hp : E.good p) (hu : (p:ℝ) ≤ 3*X)
    (hd : E.angle p ∈ cap b δ) : defect E b p ≤ 2 * √X * δ^2 := by
  let t := distance b (E.angle p)
  have h₀ : 0 < t := (cap_self b (he.interior hp)).1
  have hs : √(p:ℝ) ≤ 2 * √X := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by linarith)]
    linarith
  rw [defect,signed_formula he hp]
  apply le_trans (b := √(p:ℝ)*t^2)
  · linarith only [mul_le_mul_of_nonneg_left (sharp_cos h₀.le) (Real.sqrt_nonneg (p:ℝ))]
  exact mul_le_mul hs (pow_le_pow_left₀ h₀.le (cap_angle hd) 2) (sq_nonneg _) (by positivity)

theorem witnesses (hx : 3 ≤ X) (he : E.Valid)
    (hy : y ∈ Icc X (2*X)) (hg : y ∉ exceptional E X)
    (hh : h ∈ Icc (T X^5) X) (b : Bool) : atEnd E b y h (target X h) := by
  have ht := T_pos hx
  have hp : 0 < h := (pow_pos ht 5).trans_le hh.1
  have hd := critical_pos hx hp
  have he' := critical_range hx hh.1
  have hw := cap_window b hd.le (by linarith [pi_gt_three])
  have hl := (all_counts hx he hy hg hh (δ := critical X h) ⟨le_rfl,he'⟩ b _ hw).1
  have hc := lt_of_lt_of_le (by positivity : 0 < h*(critical X h)^3/(24576*T X)) hl
  have hf : 0 < (capPrimes E X y h (cap b (critical X h))).card := by exact_mod_cast hc
  obtain ⟨p,h₁⟩ := Finset.card_pos.mp hf
  obtain ⟨h₂,h₃,h₄,h₅⟩ := (capPrimes_iff hx hy hh.2).mp h₁
  refine ⟨p,h₂,h₃,h₄,sign_of_angle he h₂ ((cap_angle h₅).trans he'),
    defect_positive he h₂ b,?_⟩
  have hb := defect_le hx he h₂ (by linarith [hy.2,hh.2]) h₅
  rwa [critical_square hx hp, ← mul_assoc] at hb

end Sato
