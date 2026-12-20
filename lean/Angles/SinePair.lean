import Angles.Basic

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def Regular (f : ℝ → ℝ) : Prop := ContinuousOn f (Icc 0 π)

def tone (m : ℕ) (x : ℝ) := sin (deg m*x)

def pairing (f g : ℝ → ℝ) : ℝ := (2/π) * ∫ x in Icc (0:ℝ) π, f x*g x

theorem tone_ct (m : ℕ) : Continuous (tone m) := by unfold tone; fun_prop

theorem tone_reg (m : ℕ) : Regular (tone m) := (tone_ct m).continuousOn

theorem tone_zero : tone 0 = sin := by funext x; simp [tone,deg]

theorem coef_pairing (W : ℝ → ℝ) (i : ℕ) :
    pairing (fun t => W t * sin t) (tone i) = coef W i := by
  rw [coef,intervalIntegral.integral_of_le pi_pos.le,← integral_Icc_eq_integral_Ioc]
  simp only [tone,pairing,mul_assoc]

theorem pairing_congr {f g h k : ℝ → ℝ}
    (he : ∀ x ∈ Icc (0:ℝ) π, f x*g x = h x*k x) : pairing f g = pairing h k := by
  unfold pairing
  rw [setIntegral_congr_fun measurableSet_Icc (show EqOn (fun x => f x*g x)
    (fun x => h x*k x) (Icc (0:ℝ) π) from fun x hx => he x hx)]

theorem pairing_nonneg (f : ℝ → ℝ) : 0 ≤ pairing f f :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => mul_self_nonneg _)

theorem pairing_symm (f g : ℝ → ℝ) : pairing f g = pairing g f :=
  pairing_congr fun _ _ => mul_comm _ _

theorem pairing_scale (f g : ℝ → ℝ) (c : ℝ) :
    pairing f (fun x => c * g x) = c * pairing f g := by
  unfold pairing
  simp only [mul_left_comm (f _) c, integral_const_mul, mul_left_comm (2/π) c]

theorem pair_integrable {f g : ℝ → ℝ} (hf : Regular f) (hg : Regular g) :
    IntegrableOn (fun x => f x*g x) (Icc (0:ℝ) π) :=
  (ContinuousOn.mul hf hg).integrableOn_compact isCompact_Icc

theorem pairing_sub {f g h : ℝ → ℝ} (hf : Regular f) (hg : Regular g) (hh : Regular h) :
    pairing f (g-h) = pairing f g - pairing f h := by
  simp only [pairing,Pi.sub_apply,mul_sub]
  rw [integral_sub (pair_integrable hf hg) (pair_integrable hf hh),mul_sub]

theorem pairing_sum (n : ℕ) {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ}
    (hf : Regular f) (hg : ∀ i, Regular (g i)) :
    pairing f (fun x => ∑ i ∈ Finset.range n, g i x) =
      ∑ i ∈ Finset.range n, pairing f (g i) := by
  simp only [pairing,Finset.mul_sum]
  rw [integral_finset_sum _ (fun i _ => pair_integrable hf (hg i)),Finset.mul_sum]

end Sato
