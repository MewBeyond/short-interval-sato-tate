import Angles.LogGram

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def rho (g : ℝ) : ℂ := 1/2 + g*Complex.I

def mode (g x : ℝ) : ℂ := phase g (log x)/(√x : ℂ)

def primitive (g x : ℝ) : ℂ := (√x : ℂ)*phase g (log x) / rho g

def twice (g x : ℝ) : ℂ := x*primitive g x/(rho g + 1)

theorem rho_ne (g : ℝ) : rho g ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  norm_num [rho,div_eq_mul_inv] at this

theorem shift_ne (g : ℝ) : rho g + 1 ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  norm_num [rho,div_eq_mul_inv] at this

theorem rho_norm (g : ℝ) : |g| ≤ ‖rho g‖ := by
  have := Complex.abs_im_le_norm (rho g)
  simpa [rho,div_eq_mul_inv] using this

variable {x : ℝ}

theorem primitive_deriv (g : ℝ) (hx : 0 < x) :
    HasDerivAt (primitive g) (mode g x) x := by
  have dh := (phase_deriv g (log x)).scomp x (Real.hasDerivAt_log hx.ne')
  have hh := ((Real.hasDerivAt_sqrt hx.ne').ofReal_comp.mul dh).div_const (rho g)
  have hs : (√x : ℂ) ^ 2 = (x:ℂ) := by exact_mod_cast Real.sq_sqrt hx.le
  have hn : (√x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos hx).ne'
  have hg := rho_ne g
  have hp := Complex.ofReal_ne_zero.mpr hx.ne'
  convert hh using 1
  unfold mode
  rw [Function.comp_apply, Complex.real_smul]
  push_cast
  field_simp
  rw [hs]
  unfold rho
  ring

theorem twice_deriv (g : ℝ) (hx : 0 < x) :
    HasDerivAt (twice g) (primitive g x) x := by
  have hh := (((hasDerivAt_id' x).ofReal_comp).mul (primitive_deriv g hx)).div_const (rho g+1)
  have hs : (√x : ℂ) ^ 2 = (x:ℂ) := by exact_mod_cast Real.sq_sqrt hx.le
  have hn : (√x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos hx).ne'
  have hg := rho_ne g
  have hh' := shift_ne g
  convert hh using 1
  unfold primitive mode
  push_cast
  field_simp
  rw [hs]
  ring

end Sato
