import Angles.Basic

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def pulse (n : ℕ) (h : ℝ) := hit (Ico ((n:ℝ)-h) (n:ℝ))

def hinge (n : ℕ) (x : ℝ) := max (x-n) 0

def jump (f : ℝ → ℝ) (h a b : ℝ) := f (b+h) - f b - (f (a+h) - f a)

variable {X h a b : ℝ} (n : ℕ)

theorem pulse_val (h y : ℝ) :
    pulse n h y = if y < n ∧ (n:ℝ) ≤ y+h then 1 else 0 := by
  simp [pulse,hit,Set.indicator,and_comm]

theorem pulse_int (h a b : ℝ) : IntegrableOn (pulse n h) (Icc a b) :=
  (integrableOn_const measure_Icc_lt_top.ne).indicator measurableSet_Ico

theorem pulse_mul (h : ℝ) (f : ℝ → ℝ) :
    (fun y => pulse n h y * f y) = (Ico ((n:ℝ)-h) (n:ℝ)).indicator f := by
  funext y
  simp [pulse,hit,Set.indicator]

theorem pulse_pair (h a b : ℝ) (f : ℝ → ℝ) :
    (∫ y in Icc a b, pulse n h y * f y) =
      ∫ y in Icc (max a ((n:ℝ)-h)) (min b (n:ℝ)), f y := by
  rw [pulse_mul, integral_Icc_eq_integral_Ico,setIntegral_indicator measurableSet_Ico,
    Ico_inter_Ico,← integral_Icc_eq_integral_Ico]

theorem pulse_length (h a b : ℝ) :
    (∫ y in Icc a b, pulse n h y) =
      max (min b (n:ℝ)-max a ((n:ℝ)-h)) 0 := by
  have he := pulse_pair n h a b (fun _ => 1)
  simp only [mul_one,setIntegral_const,volume_real_Icc,smul_eq_mul] at he
  exact he

theorem pulse_integral (hh : 0 ≤ h) (ha : a ≤ b) :
    (∫ y in Icc a b, pulse n h y) = jump (hinge n) h a b := by
  rw [pulse_length]
  unfold jump hinge
  simp only [min_def,max_def]
  split_ifs <;> linarith

theorem pulse_mean (hh : 0 ≤ h) (a b : ℝ) :
    (∫ y in Icc a b, pulse n h y) ≤ h := by
  rw [pulse_length]
  exact max_le (by linarith [min_le_right b (n:ℝ),le_max_right a ((n:ℝ)-h)]) hh

end Sato
