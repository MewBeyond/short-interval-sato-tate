import Angles.Curtain

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

theorem coef_mass (W : ℝ → ℝ) :
    coef W 0 = (2/π) * ∫ t in Icc (0:ℝ) π, W t * sin t ^ 2 := by
  rw [coef, intervalIntegral.integral_of_le pi_pos.le, ← integral_Icc_eq_integral_Ioc]
  simp [deg, pow_two]

theorem coef_hit {u v : ℝ} (hu : 0 ≤ u) (ho : u ≤ v) (hv : v ≤ π) :
    coef (hit (Icc u v)) 0 = mass u v := by
  rw [coef_mass, mass, intervalIntegral.integral_of_le ho, ← integral_Icc_eq_integral_Ioc]
  have he : (fun x => hit (Icc u v) x * sin x ^ 2) =
      (Icc u v).indicator (fun x => sin x ^ 2) := by
    ext x
    by_cases h : x ∈ Icc u v <;> simp [hit,h]
  rw [he,setIntegral_indicator measurableSet_Icc, inter_eq_self_of_subset_right
    (Icc_subset_Icc hu hv)]

theorem normal_range : 2/π ∈ Icc (1/2 : ℝ) 1 :=
  ⟨(le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_four]),
   (div_le_iff₀ pi_pos).mpr (by linarith [pi_gt_three])⟩

theorem coef_mass_range {u v r : ℝ} {W : ℝ → ℝ} (hw : Test W u v r) :
    coef W 0 ∈ Icc (0:ℝ) 1 := by
  rw [coef_mass]
  have hp : 0 ≤ 2 / π := by positivity
  constructor
  · exact mul_nonneg hp (integral_nonneg fun x =>
      mul_nonneg (hw.range x).1 (sq_nonneg _))
  · have hc : Continuous (fun x : ℝ => sin x ^ 2) := continuous_sin.pow 2
    have hb := setIntegral_mono_on (μ := volume) (s := Icc (0:ℝ) π)
      (hw.smooth.con.mul hc).integrableOn_Icc hc.integrableOn_Icc measurableSet_Icc
      (fun x _ => mul_le_of_le_one_left (sq_nonneg _) (hw.range x).2)
    refine (mul_le_mul_of_nonneg_left hb hp).trans ?_
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le pi_pos.le,
      integral_sin_sq, sin_zero, sin_pi]
    exact le_of_eq (by field_simp; ring)

theorem mass_error {u v r : ℝ} {W : ℝ → ℝ} (hw : Test W u v r)
    (hu : 0 ≤ u) (ho : u ≤ v) (hv : v ≤ π) (hr : 0 < r) :
    |coef W 0 - mass u v| ≤ 64 * (edge u v ^ 2 * r + r ^ 3) := by
  let f := fun t : ℝ => W t * sin t ^ 2
  let g := fun t : ℝ => hit (Icc u v) t * sin t ^ 2
  have hc : Continuous (fun x : ℝ => sin x ^ 2) := continuous_sin.pow 2
  have hf : IntegrableOn f (Icc (0:ℝ) π) := (hw.smooth.con.mul hc).integrableOn_Icc
  have hg : IntegrableOn g (Icc (0:ℝ) π) := by
    have he : g = (Icc u v).indicator (fun x => sin x ^ 2) := by
      ext x
      by_cases h : x ∈ Icc u v <;> simp [g,hit,h]
    rw [he]
    exact hc.integrableOn_Icc.indicator measurableSet_Icc
  have hm (t : ℝ) (ht : t ∈ Icc (0:ℝ) π) :
      |f t - g t| ≤ (edge u v+2*r)^2 * curtain u v r t := by
    dsimp only [f,g]
    by_cases h : t ∈ band u r ∨ t ∈ band v r
    · rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg (sin t))]
      have h' := hit_mem (Icc u v) t
      have h'' := hw.range t
      apply le_trans (b := 1 * (edge u v + 2*r)^2)
      · exact mul_le_mul (abs_le.mpr ⟨by linarith [h'.2,h''.1],by linarith [h'.1,h''.2]⟩)
          (pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)
            (edge_band hu ho hv h) _) (sq_nonneg _) zero_le_one
      · rw [one_mul]
        exact le_mul_of_one_le_right (sq_nonneg _) (curtain_pos h)
    · rw [hw.away t ht (not_or.mp h).1 (not_or.mp h).2,
        sub_self, abs_zero, curtain_vanish h, mul_zero]
  rw [← coef_hit hu ho hv, coef_mass, coef_mass, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2/π), ← integral_sub hf hg]
  apply (mul_le_of_le_one_left (abs_nonneg _) normal_range.2).trans
  refine (abs_integral_le_integral_abs.trans (area_bound
    hr (sq_nonneg _) (hf.sub hg) hm)).trans ?_
  nlinarith only [mul_nonneg (sq_nonneg (edge u v - 2*r)) hr.le,
    mul_nonneg (sq_nonneg (edge u v)) hr.le]

end Sato
