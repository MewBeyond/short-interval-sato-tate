import Angles.Sparse

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

variable {X y h : ℝ}

theorem log_gain_sixth (hx : 3 ≤ X) : T X^2 ≤ 144*sixth X := by
  have hu := sixth_pos (show 1 ≤ X by linarith)
  have hp : 0 < X := by linarith
  have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos hu)
  rw [Real.log_sqrt hu.le] at hs
  have ht : T X = log 2 + 6*log (sixth X) := by
    have hh := Real.log_pow (sixth X) 6
    rw [sixth_power hp.le] at hh
    unfold T
    rw [Real.log_mul (by norm_num) hp.ne',hh]
    norm_num
  have he : T X ≤ 12*√(sixth X) := by linarith [Real.log_two_lt_d9]
  apply (pow_le_pow_left₀ (T_pos hx).le he 2).trans
  rw [mul_pow, Real.sq_sqrt hu.le]
  norm_num

theorem grid_sqrt (hx : 3 ≤ X) (hh : 1 ≤ h) (hu : h ≤ X) :
    1+h/√X ≤ 2*√h := by
  have hp : 0 < X := by linarith
  have hs : 0 ≤ h := by linarith
  have h1 := Real.sqrt_le_sqrt hu
  have h2 : 1 ≤ √h := by simpa using Real.sqrt_le_sqrt hh
  have he : h/√X ≤ √h := by
    rw [div_le_iff₀ (Real.sqrt_pos_of_pos hp)]
    nlinarith [Real.sq_sqrt hs,Real.sqrt_nonneg h]
  linarith

theorem high_numeric (hx : 3 ≤ X) (hh : 1 ≤ h) (hu : h ≤ X) :
    9*T X*(1+h/√X) * (9*T X*(3*sixth X^2*h)) ≤ X*(70000*h) := by
  have hp : 0 < X := by linarith
  have hs : 0 ≤ h := by linarith
  have he := grid_sqrt hx hh hu
  have h0 : 1+h/√X ≤ 2*sixth X^3 := by
    rw [sixth_cube hp.le]
    linarith [Real.sqrt_le_sqrt hu]
  have ht := sixth_pos (show 1 ≤ X by linarith)
  calc
    _ = 243*T X^2*(1+h/√X)*sixth X^2*h := by ring
    _ ≤ 243*(144*sixth X)*(2*sixth X^3)*sixth X^2*h := by
      gcongr
      exact log_gain_sixth hx
    _ = 69984 * sixth X^6 * h := by ring
    _ ≤ X*(70000*h) := by rw [sixth_power hp.le]; nlinarith

theorem high_meas (X h : ℝ) : Measurable (highCount X h) := by
  unfold highCount powerCount pulse hit
  exact Finset.measurable_sum _ (fun _ _ => Finset.measurable_sum _ fun _ _ =>
    measurable_const.indicator measurableSet_Ico)

theorem high_energy (hx : 3 ≤ X) (hh : 1 ≤ h) (hu : h ≤ X) :
    Budget X (4*X) (fun y => highCount X h y ^ 2) (70000*h) := by
  have ht := T_pos hx
  have hh' : 0 ≤ h := by linarith
  let L := 9*T X*(1+h/√X)
  have hl : 0 ≤ L := by unfold L; positivity
  have hi : Budget X (4*X) (fun y => L * highCount X h y) (70000*h) := by
    refine ⟨(high_int _ _).const_mul _,?_⟩
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (high_mean hx hh') hl).trans (high_numeric hx hh hu)
  refine hi.mono ((high_meas X h).pow_const 2) ?_
  intro y hy
  rw [sq]
  exact ⟨mul_self_nonneg _,mul_le_mul_of_nonneg_right
    (high_cap hx hy.1 hh') (highCount_nn X h y)⟩

end Sato
