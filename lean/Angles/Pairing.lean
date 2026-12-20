import Angles.Input

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

variable {X h : ℝ} (w : ℕ → ℝ) (m : ℕ) {f : ℝ → ℝ} {F : ℕ → ℝ → ℝ}

theorem sumPowers_mul (X h : ℝ) (f : ℝ → ℝ) :
    (fun y => sumPowers w X h y * f y) =
    fun y => ∑ n ∈ box (5*X), w n * (pulse n h y * f y) := by
  ext y
  simp only [sumPowers,Finset.sum_mul,mul_assoc]

theorem pulse_mul_int (hf : IntegrableOn f (Icc X (4*X))) (h : ℝ) (n : ℕ) :
    IntegrableOn (fun y => w n * (pulse n h y * f y)) (Icc X (4*X)) := by
  have hi := hf.indicator (measurableSet_Ico (a := (n:ℝ)-h) (b := (n:ℝ)))
  rw [← pulse_mul n h] at hi
  exact hi.const_mul _

theorem raw_mul_int (hf : IntegrableOn f (Icc X (4*X))) (h : ℝ) :
    IntegrableOn (fun y => raw w m X h y * f y) (Icc X (4*X)) := by
  have he : (fun y => raw w m X h y * f y) =
      fun y => sumPowers w X h y*f y - (mainTerm m*h)*f y := by
    funext t
    rw [raw,sub_mul]
  rw [he]
  have hi : IntegrableOn (fun y => sumPowers w X h y * f y) (Icc X (4*X)) := by
    rw [sumPowers_mul]
    exact integrable_finset_sum _ (fun n _ => pulse_mul_int w hf h n)
  exact hi.sub (hf.const_mul _)

theorem raw_pair (hf : IntegrableOn f (Icc X (4*X))) (h : ℝ) :
    (∫ y in Icc X (4*X), raw w m X h y * f y) =
      (∑ k ∈ box (5*X), w k *
        (∫ y in Icc (max X ((k:ℝ)-h)) (min (4*X) (k:ℝ)), f y)) -
      mainTerm m * h * ∫ y in Icc X (4*X), f y := by
  simp only [raw,sub_mul,sumPowers,Finset.sum_mul,mul_assoc]
  rw [integral_sub (integrable_finset_sum _ (fun n _ => pulse_mul_int w hf h n))
    ((hf.const_mul h).const_mul (mainTerm m)),integral_finset_sum _ (fun n _ => pulse_mul_int w hf h n)]
  simp only [integral_const_mul,pulse_pair]

theorem WeakZero.slice (hF : WeakZero X F) (a b : ℝ) :
    Tendsto (fun n => ∫ y in Icc (max X a) (min (4*X) b), F n y) atTop (𝓝 0) := by
  by_cases hu : max X a ≤ min (4*X) b
  · exact hF _ _ (le_max_left _ _) hu (min_le_left _ _)
  · simp only [Icc_eq_empty hu, setIntegral_empty]
    exact tendsto_const_nhds

theorem WeakZero.pair (hF : WeakZero X F) (hx : 0 ≤ X)
    (hI : ∀ n, IntegrableOn (F n) (Icc X (4*X))) (h : ℝ) :
    Tendsto (fun n => ∫ y in Icc X (4*X), raw w m X h y * F n y) atTop (𝓝 0) := by
  have hs := tendsto_finset_sum (box (5*X)) (fun k _ =>
    (hF.slice ((k:ℝ)-h) k).const_mul (w k))
  have hc := (hF X (4*X) le_rfl (by linarith) le_rfl).const_mul (mainTerm m*h)
  have hh := hs.sub hc
  simp only [mul_zero,Finset.sum_const_zero,sub_zero] at hh
  convert hh using 1
  exact funext fun n => raw_pair w m (hI n) h

end Sato
