import Angles.Riesz
import Angles.Arch
import Angles.Spectrum

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

theorem real_deriv {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => (f t).re) f'.re x := by
  have hh := (hasDerivAt_const x Complex.reCLM).clm_apply hf
  simpa using hh

def smoothZero (s : Finset ℕ) (γ : ℕ → ℝ) (x : ℝ) :=
  (∑ i ∈ s, twice (γ i) x).re

def rest {m : ℕ} (b : Fin (m+1) → ℝ) (s : Finset ℕ) (γ : ℕ → ℝ) (x : ℝ) :=
  smoothZero s γ x + once (once (arch b)) x

def model {m : ℕ} (b : Fin (m+1) → ℝ) (s : Finset ℕ) (γ : ℕ → ℝ) (h y : ℝ) :=
  (Z s γ h y).re + residue b h y

variable {m : ℕ} (b : Fin (m+1) → ℝ) (s : Finset ℕ) (γ : ℕ → ℝ) {x h a d : ℝ}

theorem rest_deriv (hx : 1 < x) :
    HasDerivAt (rest b s γ) ((strand s γ x).re + once (arch b) x) x := by
  have hh : 0 < x := by linarith
  have hs : HasDerivAt (smoothZero s γ) (strand s γ x).re x := by
    unfold smoothZero strand
    apply real_deriv
    exact HasDerivAt.fun_sum (fun i _ => twice_deriv (γ i) hh)
  exact hs.add (arch_twice b hx)

theorem model_cont (hh : 0 ≤ h) (hx : 1 < x) :
    ContinuousAt (model b s γ h) x :=
  (Complex.continuous_re.continuousAt.comp
    (Z_cont s γ hh (by linarith : 0 < x))).add (res_cont b hh hx)

theorem model_jump (ha : 3 ≤ a) (had : a ≤ d) (hh : 0 ≤ h) :
    (∫ y in Icc a d, model b s γ h y) = jump (rest b s γ) h a d := by
  have hp (y : ℝ) (hy : y ∈ uIcc a d) : 1 < y := by
    rw [uIcc_of_le had] at hy
    linarith [hy.1]
  have hz (y : ℝ) (hy : y ∈ uIcc a d) :
      HasDerivAt (fun t => rest b s γ (t+h)-rest b s γ t) (model b s γ h y) y := by
    have hu := hp y hy
    have he := ((rest_deriv b s γ (show 1 < y+h by linarith)).comp_add_const y h).sub
      (rest_deriv b s γ hu)
    convert he using 1
    rw [model,Z,Complex.sub_re,residue]
    ring
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le had]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hz
    (ContinuousOn.intervalIntegrable fun t ht => (model_cont b s γ hh (hp _ ht)).continuousWithinAt)

end Sato
