import Angles.Frequency

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

open scoped ComplexConjugate

def phase (g t : ℝ) : ℂ := Complex.exp ((↑(g*t) : ℂ)*Complex.I)

theorem phase_norm (g t : ℝ) : ‖phase g t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_cont (g : ℝ) : Continuous (phase g) := by unfold phase; fun_prop

theorem phase_add (g t u : ℝ) : phase g (t+u) = phase g t * phase g u := by
  rw [phase,phase,phase,← Complex.exp_add,mul_add, Complex.ofReal_add,add_mul]

theorem phase_pair (g h t : ℝ) :
    phase g t * conj (phase h t) = phase (g-h) t := by
  rw [phase,phase,phase,← Complex.exp_conj,← Complex.exp_add,map_mul,
    Complex.conj_ofReal,Complex.conj_I,sub_mul,Complex.ofReal_sub,sub_mul,mul_neg,sub_eq_add_neg]

theorem phase_deriv (g t : ℝ) :
    HasDerivAt (phase g) (phase g t * (g * Complex.I)) t := by
  have hh := ((((hasDerivAt_id' t).const_mul g).ofReal_comp).mul_const Complex.I).cexp
  simpa only [phase,mul_one] using hh

def phInt (g a b : ℝ) := ∫ t in a..b, phase g t

theorem phase_integral (g a b : ℝ) (hab : |b-a| ≤ 3) :
    ‖phInt g a b‖ ≤ 6 / (1 + |g|) := by
  have hh : ‖phInt g a b‖ ≤ 3 := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t _ => (phase_norm g t).le)).trans
    simpa using hab
  have he : phInt g a b * (g * Complex.I) = phase g b - phase g a := by
    rw [phInt,← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => phase_deriv g t)
      (((phase_cont g).mul continuous_const).intervalIntegrable _ _)
  have hk := norm_sub_le (phase g b) (phase g a)
  rw [← he,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    phase_norm,phase_norm] at hk
  rw [le_div_iff₀ (by positivity)]
  linarith

end Sato
