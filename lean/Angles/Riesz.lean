import Angles.Pulse

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def box (x : ℝ) := Finset.range (⌊x⌋₊+1)

def mainTerm (m : ℕ) : ℝ := if m=0 then 1 else 0

def sumPowers (w : ℕ → ℝ) (X h y : ℝ) :=
  ∑ n ∈ box (5*X), w n * pulse n h y

def raw (w : ℕ → ℝ) (m : ℕ) (X h y : ℝ) :=
  sumPowers w X h y - mainTerm m * h

def riesz (w : ℕ → ℝ) (m : ℕ) (x : ℝ) :=
  (∑ n ∈ box x, w n * hinge n x) - mainTerm m * x^2/2

theorem box_mono {x y : ℝ} (h : x ≤ y) : box x ⊆ box y :=
  Finset.range_mono (Nat.succ_le_succ (Nat.floor_mono h))

theorem mem_box {n : ℕ} {x : ℝ} (hx : 0 ≤ x) : n ∈ box x ↔ (n:ℝ) ≤ x := by
  rw [box,Finset.mem_range,Nat.lt_succ_iff,Nat.le_floor_iff hx]

variable (w : ℕ → ℝ) (m : ℕ) {X h a b x : ℝ}

theorem riesz_sum (hx : x ≤ 5*X) :
    riesz w m x = (∑ n ∈ box (5*X), w n * hinge n x) - mainTerm m * x^2/2 := by
  unfold riesz
  congr 1
  apply Finset.sum_subset (box_mono hx)
  intro n _ hn
  have hu : x ≤ (n:ℝ) := by
    by_contra! h
    exact hn (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h.le)))
  simp [hinge,max_eq_right (sub_nonpos.mpr hu)]

theorem raw_int (X h a b : ℝ) : IntegrableOn (raw w m X h) (Icc a b) := by
  exact (integrable_finset_sum (box (5*X)) fun n _ =>
    (pulse_int n h a b).const_mul (w n)).sub (integrableOn_const measure_Icc_lt_top.ne)

theorem raw_jump (hh : 0 ≤ h) (hab : a ≤ b) (hb : b+h ≤ 5*X) :
    (∫ y in Icc a b, raw w m X h y) = jump (riesz w m) h a b := by
  have hi (n : ℕ) (_ : n ∈ box (5*X)) :
      IntegrableOn (fun y => w n * pulse n h y) (Icc a b) :=
    (pulse_int n h a b).const_mul _
  have hc : IntegrableOn (fun _ => mainTerm m*h) (Icc a b) :=
    integrableOn_const measure_Icc_lt_top.ne
  unfold raw sumPowers
  rw [integral_sub (integrable_finset_sum _ hi) hc,integral_finset_sum _ hi,
    setIntegral_const,volume_real_Icc,max_eq_left (sub_nonneg.mpr hab),smul_eq_mul]
  simp only [integral_const_mul, pulse_integral _ hh hab,jump,
    riesz_sum w m hb, riesz_sum w m (by linarith : b ≤ 5*X),
    riesz_sum w m (by linarith : a+h ≤ 5*X), riesz_sum w m (by linarith : a ≤ 5*X),
    mul_sub,Finset.sum_sub_distrib]
  ring

end Sato
