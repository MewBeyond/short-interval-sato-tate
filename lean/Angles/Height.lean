import Angles.Band
import Angles.Dyad

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def heightLog (E : Curve) (m : ℕ) (X : ℝ) :=
  log (2 * (E.conductor : ℝ) * ((m:ℝ)+2) * X)

def Density (E : Curve) (m : ℕ) (K : ℝ) (s : Finset ℕ) (γ : ℕ → ℝ) : Prop :=
  ∀ t, ((neighborhood s γ t).card : ℝ) ≤
    K * deg m * heightLog E m (|t|+3)

variable {E : Curve} {X A K : ℝ} {m : ℕ}

theorem height_eq (he : E.Valid) (hx : 0 < X) (m : ℕ) :
    heightLog E m X = T X + log E.conductor + log ((m:ℝ)+2) := by
  have hn : (0:ℝ) < E.conductor := by exact_mod_cast he.positive
  unfold heightLog T
  rw [Real.log_mul (by positivity) hx.ne',Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) hn.ne',Real.log_mul (by norm_num) hx.ne']
  ring

theorem T_height (he : E.Valid) (hx : 3 ≤ X) (m : ℕ) :
    T X ≤ heightLog E m X := by
  rw [height_eq he (by linarith)]
  have hn : (1:ℝ) ≤ E.conductor := by exact_mod_cast he.positive
  have hm : (1:ℝ) ≤ (m:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  linarith [Real.log_nonneg hn,Real.log_nonneg hm]

theorem cond_height (he : E.Valid) (hx : 3 ≤ X) (m : ℕ) :
    log E.conductor ≤ heightLog E m X := by
  rw [height_eq he (by linarith)]
  have hm : (1:ℝ) ≤ (m:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  linarith [T_one hx,Real.log_nonneg hm]

theorem degree_log (hx : 3 ≤ X) (hm : m ≤ cutoff X) :
    log ((m:ℝ)+2) ≤ 21*T X := by
  have hx' : 0 < X := by linarith
  have hb : (m:ℝ)+2 ≤ ((2:ℝ)^6*X)^3 := by
    have hi := Nat.cast_le (α := ℝ) |>.mpr hm
    have hj := Nat.ceil_lt_add_one (show 0 ≤ (32*X)^3 by positivity)
    unfold cutoff at hi
    linarith [one_le_pow₀ (by linarith : 1 ≤ X) (n := 3)]
  refine (Real.log_le_log (by positivity) hb).trans ?_
  rw [Real.log_pow,Real.log_mul (by norm_num) hx'.ne',Real.log_pow]
  norm_num
  have ht : log 2 ≤ T X := Real.log_le_log (by norm_num) (by linarith)
  linarith [log_lower hx]

theorem height_uniform (hr : Region A X E) (hm : m ≤ cutoff X) :
    heightLog E m X ≤ (A+22) * T X := by
  have h := hr.large
  have hn : (0:ℝ) < E.conductor := by exact_mod_cast hr.valid.positive
  have ha := Real.log_le_log hn hr.size
  rw [Real.log_rpow (by linarith : 0 < X)] at ha
  rw [height_eq hr.valid (by linarith)]
  linarith [mul_le_mul_of_nonneg_left (log_lower h) hr.power.le,degree_log h hm]

end Sato
