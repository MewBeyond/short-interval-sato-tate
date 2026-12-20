import Angles.Basic

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def sixth (x : ℝ) : ℝ := x ^ (1/6:ℝ)
def price (l a : ℝ) : ℝ := l^15 + a^3 * l^9
def normal (T h s : ℝ) : ℝ :=
  √h * T ^ (5/2:ℝ) + h ^ (3/4:ℝ) * s ^ (3/2:ℝ) * T ^ (3/2:ℝ)
def plain (h s : ℝ) : ℝ := √h + h ^ (3/4:ℝ) * s ^ (3/2:ℝ)

theorem sixth_one {x : ℝ} (h : 1 ≤ x) : 1 ≤ sixth x :=
  Real.one_le_rpow h (by norm_num)

theorem sixth_pos {x : ℝ} (h : 1 ≤ x) : 0 < sixth x :=
  zero_lt_one.trans_le (sixth_one h)

theorem sixth_power {x : ℝ} (h : 0 ≤ x) : (sixth x)^6 = x := by
  unfold sixth
  rw [← Real.rpow_mul_natCast h]
  norm_num

theorem sixth_cube {x : ℝ} (h : 0 ≤ x) : (sixth x)^3 = √x := by
  unfold sixth
  rw [← Real.rpow_mul_natCast h, sqrt_eq_rpow]
  norm_num

theorem sixth_le {x : ℝ} (h : 1 ≤ x) : sixth x ≤ x := by
  have hh := pow_le_pow_right₀ (sixth_one h) (show 1 ≤ 6 by decide)
  rwa [pow_one,sixth_power (zero_le_one.trans h)] at hh

theorem price_positive {l a : ℝ} (hl : 1 ≤ l) (ha : 0 ≤ a) : 0 < price l a := by
  have h : 0 < l := by linarith
  unfold price
  positivity

theorem normal_pos {t h s : ℝ} (ht : 0 < t) (hh : 0 < h) (hs : 0 ≤ s) :
    0 < normal t h s := by unfold normal; positivity

theorem normal_mono {t H h s : ℝ} (ht : 0 < t) (hH : 0 < H)
    (hh : H ≤ h) (hs : 0 ≤ s) : normal t H s ≤ normal t h s := by
  unfold normal
  gcongr

theorem normal_identity {t H s : ℝ} (ht : 0 < t) (hH : 0 < H) (hs : 0 ≤ s) :
    normal t H s =
      (sixth H)^3 * price (sixth t) (√(sixth H*s)) := by
  have hu : 0 ≤ sixth H := by unfold sixth; positivity
  have h₁ : (√(sixth H*s))^3 = H^(1/4:ℝ) * s^(3/2:ℝ) := by
    rw [sqrt_eq_rpow, ← Real.rpow_mul_natCast (mul_nonneg hu hs), Real.mul_rpow hu hs,
      sixth, ← Real.rpow_mul hH.le]
    norm_num
  rw [price, h₁, sixth_cube hH.le, sixth,
    ← Real.rpow_mul_natCast ht.le, ← Real.rpow_mul_natCast ht.le, normal,
    show (3/4:ℝ) = 1/2 + 1/4 by norm_num, Real.rpow_add hH, sqrt_eq_rpow]
  norm_num
  ring

theorem normal_common {t h s : ℝ} (ht : 1 ≤ t) (hh : 0 < h) (hs : 0 ≤ s) :
    normal t h s ≤ plain h s * t^(5/2:ℝ) := by
  rw [normal, plain, add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ht (by norm_num)) (by positivity))

end Sato
