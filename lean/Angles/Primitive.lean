import Angles.Smooth

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def primSin (m : ℕ) (j : ℕ) (x : ℝ) : ℝ :=
  (sin ((m:ℝ) * x) / (m:ℝ)^j - sin (((m:ℝ)+2)*x) / ((m:ℝ)+2)^j) / 2

def primCos (m : ℕ) (j : ℕ) (x : ℝ) : ℝ :=
  (cos ((m:ℝ) * x) / (m:ℝ)^j - cos (((m:ℝ)+2)*x) / ((m:ℝ)+2)^j) / 2

theorem frequency_zero (m : ℕ) :
    primCos m 0 = fun x => sin x * sin (deg m * x) := by
  funext x
  have hm : (m:ℝ)*x = deg m*x - x := by unfold deg; ring
  have hp : ((m:ℝ)+2)*x = deg m*x + x := by unfold deg; ring
  rw [primCos, hm, hp, cos_sub, cos_add]
  ring

theorem sine_primitive {a : ℝ} (ha : 0 < a) (j : ℕ) (x : ℝ) :
    HasDerivAt (fun t => sin (a*t) / a^(j+1)) (cos (a*x) / a^j) x := by
  have hd : HasDerivAt (fun t : ℝ => a*t) a x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul a
  convert hd.sin.div_const (a^(j+1)) using 1
  rw [pow_succ]
  field_simp

theorem cosine_primitive {a : ℝ} (ha : 0 < a) (j : ℕ) (x : ℝ) :
    HasDerivAt (fun t => cos (a*t) / a^(j+1)) (-(sin (a*x) / a^j)) x := by
  have hd : HasDerivAt (fun t : ℝ => a*t) a x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul a
  convert hd.cos.div_const (a^(j+1)) using 1
  rw [pow_succ]
  field_simp

theorem primSin_deriv {m : ℕ} (hm : 0 < m) (j : ℕ) (x : ℝ) :
    HasDerivAt (primSin m (j+1)) (primCos m j x) x :=
  ((sine_primitive (Nat.cast_pos.mpr hm) j x).sub
    (sine_primitive (show 0 < (m:ℝ)+2 by positivity) j x)).div_const 2

theorem primCos_deriv {m : ℕ} (hm : 0 < m) (j : ℕ) (x : ℝ) :
    HasDerivAt (primCos m (j+1)) (-primSin m j x) x := by
  have hh := ((cosine_primitive (Nat.cast_pos.mpr hm) j x).sub
    (cosine_primitive (show 0 < (m:ℝ)+2 by positivity) j x)).div_const 2
  unfold primCos primSin
  convert hh using 1
  ring

theorem primSin_zero (m j : ℕ) : primSin m j 0 = 0 := by simp [primSin]

theorem primSin_pi (m j : ℕ) : primSin m j π = 0 := by
  have hh := sin_nat_mul_pi (m+2)
  push_cast at hh
  simp [primSin, sin_nat_mul_pi, hh]

theorem primSin_ct (m j : ℕ) : Continuous (primSin m j) := by unfold primSin; fun_prop

theorem primCos_ct (m j : ℕ) : Continuous (primCos m j) := by unfold primCos; fun_prop

end Sato
