import Angles.Tests

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

theorem sin_distance (x y : ℝ) : |sin x - sin y| ≤ |x-y| := by
  rw [sin_sub_sin, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  apply (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
  have hh := Real.abs_sin_le_abs (x := (x-y)/2)
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hh
  linarith

theorem sin_at_band {e r t : ℝ} (ht : t ∈ band e r) :
    sin t ≤ sin e + 2*r := by
  have hs : |t-e| ≤ 2*r := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans ((sin_distance t e).trans hs))

theorem edge_band {u v r t : ℝ} (hu : 0 ≤ u) (ho : u ≤ v) (hv : v ≤ π)
    (ht : t ∈ band u r ∨ t ∈ band v r) : sin t ≤ edge u v + 2*r := by
  unfold edge
  rcases ht with ht | ht
  · linarith [sin_at_band ht, sin_nonneg_of_nonneg_of_le_pi (hu.trans ho) hv]
  · linarith [sin_at_band ht, sin_nonneg_of_nonneg_of_le_pi hu (ho.trans hv)]

theorem curtain_pos {u v r t : ℝ} (ht : t ∈ band u r ∨ t ∈ band v r) :
    1 ≤ curtain u v r t := by
  unfold curtain
  rcases ht with ht | ht
  · rw [hit_one ht]
    exact le_add_of_nonneg_right (hit_mem _ _).1
  · rw [hit_one ht]
    exact le_add_of_nonneg_left (hit_mem _ _).1

theorem curtain_vanish {u v r t : ℝ} (ht : ¬ (t ∈ band u r ∨ t ∈ band v r)) :
    curtain u v r t = 0 := by
  rw [curtain, hit_zero (not_or.mp ht).1, hit_zero (not_or.mp ht).2, add_zero]

theorem band_int (e r : ℝ) :
    IntegrableOn (hit (band e r)) (Icc (0:ℝ) π) :=
  (integrableOn_const measure_Icc_lt_top.ne).indicator measurableSet_Icc

theorem band_cost (e : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ t in Icc (0:ℝ) π, hit (band e r) t ≤ 4*r := by
  rw [hit, setIntegral_indicator (t := band e r) measurableSet_Icc, setIntegral_const,
    smul_eq_mul, mul_one]
  apply (measureReal_mono inter_subset_right (measure_Icc_lt_top.ne)).trans
  rw [volume_real_Icc, max_le_iff]
  constructor <;> linarith

theorem curtain_cost (u v : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ t in Icc (0:ℝ) π, curtain u v r t ≤ 8*r := by
  unfold curtain
  rw [integral_add (band_int u r) (band_int v r)]
  linarith [band_cost u hr,band_cost v hr]

theorem area_bound {u v r C : ℝ} {F : ℝ → ℝ}
    (hr : 0 < r) (hc : 0 ≤ C) (hf : IntegrableOn F (Icc (0:ℝ) π))
    (h : ∀ t ∈ Icc (0:ℝ) π, |F t| ≤ C * curtain u v r t) :
    (∫ t in Icc (0:ℝ) π, |F t|) ≤ C * (8*r) := by
  have hI : IntegrableOn (curtain u v r) (Icc (0:ℝ) π) :=
    (band_int u r).add (band_int v r)
  refine (setIntegral_mono_on (Integrable.abs hf) (Integrable.const_mul hI C)
    measurableSet_Icc h).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (curtain_cost u v hr) hc

theorem area_abs {u v r C : ℝ} {F : ℝ → ℝ}
    (hr : 0 < r) (hc : 0 ≤ C) (hf : IntegrableOn F (Icc (0:ℝ) π))
    (h : ∀ t ∈ Icc (0:ℝ) π, |F t| ≤ C * curtain u v r t) :
    |∫ t in (0:ℝ)..π, F t| ≤ C * (8*r) := by
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, ← integral_Icc_eq_integral_Ioc]
  exact abs_integral_le_integral_abs.trans (area_bound hr hc hf h)

end Sato
