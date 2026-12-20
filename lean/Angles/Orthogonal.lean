import Angles.SinePair

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

theorem cos_integral {a : ℝ} (ha : a ≠ 0) (hb : sin (a*π) = 0) :
    (∫ t in Icc (0:ℝ) π, cos (a*t)) = 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le pi_pos.le,
    intervalIntegral.integral_comp_mul_left cos ha, integral_cos, hb]
  simp

theorem degree_sine (n : ℕ) : sin (deg n*π) = 0 := by
  simpa only [deg, Nat.cast_succ] using sin_nat_mul_pi (n+1)

theorem pairing_tones (m n : ℕ) :
    pairing (tone m) (tone n) = if m = n then 1 else 0 := by
  have hd := deg_pos m
  have he := deg_pos n
  have hi (x : ℝ) : tone m x * tone n x =
      (cos ((deg m-deg n)*x) - cos ((deg m+deg n)*x)) / 2 := by
    rw [sub_mul, add_mul, cos_sub, cos_add, tone, tone]
    ring
  have ha := cos_integral (show deg m+deg n ≠ 0 by positivity)
    (by rw [add_mul, sin_add, degree_sine, degree_sine]; ring)
  have hc (a : ℝ) : IntegrableOn (fun x => cos (a*x)) (Icc (0:ℝ) π) :=
    (continuous_cos.comp (continuous_const.mul continuous_id')).integrableOn_Icc
  simp only [pairing, hi]
  rw [integral_div, integral_sub (hc _) (hc _), ha, sub_zero]
  by_cases h : m = n
  · subst n
    simp only [sub_self,zero_mul,cos_zero,if_true,setIntegral_const,
      volume_real_Icc,sub_zero,max_eq_left pi_pos.le,smul_eq_mul]
    field_simp
  · have hmn : deg m - deg n ≠ 0 := by
      simp only [sub_ne_zero, deg, ne_eq, add_left_inj, Nat.cast_inj]
      exact h
    rw [if_neg h,cos_integral hmn (by rw [sub_mul,sin_sub,degree_sine,degree_sine]; ring)]
    ring

end Sato
