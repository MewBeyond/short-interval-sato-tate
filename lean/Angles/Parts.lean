import Angles.Primitive
import Angles.Tests

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def action (W : ℝ → ℝ) (i : ℕ) (g : ℝ → ℝ) : ℝ :=
  |∫ t in (0:ℝ)..π, iteratedDeriv i W t * g t|

variable {u v r : ℝ} {W : ℝ → ℝ} {m : ℕ}

theorem jet_deriv (hs : Smooth W) (n : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv n W) (iteratedDeriv (n+1) W x) x := by
  rw [iteratedDeriv_succ]
  exact (hs.df n x).hasDerivAt

theorem act_sin (hs : Smooth W) (hm : 0 < m) (i j : ℕ) :
    action W i (primCos m j) = action W (i+1) (primSin m (j+1)) := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0:ℝ)) (b := π)
    (fun x _ => jet_deriv hs i x) (fun x _ => primSin_deriv hm j x)
    ((hs.ct _).intervalIntegrable _ _) ((primCos_ct m j).intervalIntegrable _ _)
  simp only [action, h, primSin_zero, primSin_pi, mul_zero, sub_zero, zero_sub, abs_neg]

theorem act_cos (hw : Test W u v r) (hm : 0 < m) {i : ℕ} (hi : 0 < i) (j : ℕ) :
    action W i (primSin m j) = action W (i+1) (primCos m (j+1)) := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0:ℝ)) (b := π)
    (v' := fun x => -primSin m j x)
    (fun x _ => jet_deriv hw.smooth i x) (fun x _ => primCos_deriv hm j x)
    ((hw.smooth.ct _).intervalIntegrable _ _) ((primSin_ct m j).neg.intervalIntegrable _ _)
  simp only [hw.first.zero hi, hw.last.zero hi, zero_mul, sub_zero, zero_sub, mul_neg,
    intervalIntegral.integral_neg, neg_inj] at h
  rw [action, h, action]

theorem coef_first (hw : Test W u v r) (hm : 0 < m) :
    |coef W m| = (2/π) * action W 1 (primSin m 1) := by
  rw [← act_sin hw.smooth hm 0 0, action, frequency_zero, iteratedDeriv_zero,
    coef, abs_mul, abs_of_pos (by positivity : 0 < 2/π)]

theorem coef_fifth (hw : Test W u v r) (hm : 0 < m) :
    |coef W m| = (2/π) * action W 5 (primSin m 5) := by
  rw [coef_first hw hm, act_cos hw hm (show 0 < 1 by decide) 1,
    act_sin hw.smooth hm 2 2, act_cos hw hm (show 0 < 3 by decide) 3,
    act_sin hw.smooth hm 4 4]

end Sato
