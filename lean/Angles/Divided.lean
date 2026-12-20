import Angles.Smooth
import Angles.SinePair

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def quotient (W : ℝ → ℝ) (x t : ℝ) := dslope W x t * sin t / (2 * dslope cos x t)

variable {x t : ℝ} {W : ℝ → ℝ}

theorem cos_slope_ne (hx : x ∈ Ioo 0 π) (ht : t ∈ Icc 0 π) : dslope cos x t ≠ 0 := by
  by_cases h : t = x
  · rw [h,dslope_same, Real.deriv_cos]
    exact neg_ne_zero.mpr (sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
  · intro hz
    have he := sub_smul_dslope cos x t
    rw [hz,smul_zero] at he
    exact h (strictAntiOn_cos.injOn ht (Ioo_subset_Icc_self hx) (sub_eq_zero.mp he.symm))

theorem slope_ct {f : ℝ → ℝ} (hf : Differentiable ℝ f) (x : ℝ) :
    Continuous (dslope f x) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases h : y = x
  · rw [h, continuousAt_dslope_same]
    exact hf x
  · exact (continuousAt_dslope_of_ne h).mpr (hf.continuous.continuousAt)

theorem quotient_reg (hw : Smooth W) (hx : x ∈ Ioo 0 π) : Regular (quotient W x) := by
  have hf : Differentiable ℝ W := by simpa using hw.df 0
  exact ((slope_ct hf x).mul continuous_sin).continuousOn.div
    (continuous_const.mul (slope_ct differentiable_cos x)).continuousOn
    (fun _ ht => mul_ne_zero (by norm_num) (cos_slope_ne hx ht))

theorem quotient_eval (W : ℝ → ℝ) (hx : x ∈ Ioo 0 π) (ht : t ∈ Icc 0 π) :
    quotient W x t * (2 * (cos t - cos x)) = (W t - W x) * sin t := by
  have hd := cos_slope_ne hx ht
  rw [quotient, ← sub_smul_dslope W x t, ← sub_smul_dslope cos x t,
    smul_eq_mul,smul_eq_mul]
  field_simp

end Sato
