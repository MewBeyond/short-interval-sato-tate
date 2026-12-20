import Angles.Basic

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

variable {E : Curve} {X y h k : ℝ} {p : ℕ}

theorem pool_mem (hp : p ∈ pool E X) : E.good p := (Finset.mem_filter.mp hp).2

theorem prime_data (hp : p ∈ primes E X y h) :
    E.good p ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ y + h := by
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hp
  exact ⟨pool_mem h1,h2⟩

theorem mem_primes (hp : E.good p) (hy : y < (p : ℝ)) (hh : (p : ℝ) ≤ y + h)
    (hu : y + h ≤ 5*X) : p ∈ primes E X y h :=
  Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Nat.le_floor (hh.trans hu))), hp⟩, hy, hh⟩

theorem primes_iff (hu : y + h ≤ 5*X) :
    p ∈ primes E X y h ↔ E.good p ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ y + h :=
  ⟨prime_data, fun h' => mem_primes h'.1 h'.2.1 h'.2.2 hu⟩

theorem pool_le (hx : 0 ≤ X) (hp : p ∈ pool E X) : (p : ℝ) ≤ 5 * X :=
  (Nat.cast_le.mpr (Nat.le_of_lt_succ
    (Finset.mem_range.mp (Finset.mem_filter.mp hp).1))).trans
      (Nat.floor_le (by positivity))

theorem log_pos_good (hp : E.good p) : 0 < log (p : ℝ) :=
  Real.log_pos (by exact_mod_cast hp.1.one_lt)

theorem log_pool (hx : 3 ≤ X) (hp : p ∈ pool E X) : log (p : ℝ) ≤ 3 * T X := by
  have h : (p : ℝ) ≤ (2*X)^3 := by
    apply (pool_le (by linarith) hp).trans
    have : X ≤ X^3 := le_self_pow₀ (by linarith) (by decide)
    linarith
  have ls := Real.log_le_log (by exact_mod_cast (pool_mem hp).1.pos) h
  rw [Real.log_pow] at ls
  norm_num at ls
  exact ls

theorem prime_angle (hv : E.Valid) (hp : p ∈ primes E X y h) : E.angle p ∈ Icc 0 π :=
  Ioo_subset_Icc_self (hv.interior (prime_data hp).1)

theorem P_mono {f g : ℝ → ℝ} (hv : E.Valid)
    (hh : ∀ x ∈ Icc (0:ℝ) π, f x ≤ g x) :
    P E X y h f ≤ P E X y h g :=
  Finset.sum_le_sum fun _ hp =>
    mul_le_mul_of_nonneg_left (hh _ (prime_angle hv hp)) (log_pos_good (prime_data hp).1).le

theorem P_add (f : ℝ → ℝ) (h0 : 0 ≤ h) (k0 : 0 ≤ k) :
    P E X y (h + k) f = P E X y h f + P E X (y + h) k f := by
  unfold P primes
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases a : y < (p : ℝ)
  · by_cases b : (p : ℝ) ≤ y+h
    · simp [a, b, not_lt.mpr b, show (p : ℝ) ≤ y + (h+k) by linarith]
    · simp [a, b, lt_of_not_ge b, add_assoc]
  · simp [a, show ¬ y + h < (p : ℝ) by linarith]

theorem S_add (m : ℕ) (h0 : 0 ≤ h) (k0 : 0 ≤ k) :
    S E X y (h + k) m = S E X y h m + S E X (y + h) k m := by
  unfold S
  rw [P_add _ h0 k0]
  split <;> ring

theorem S_zero (m : ℕ) : S E X y 0 m = 0 := by
  have hz : primes E X y 0 = ∅ := by
    ext p
    simp only [primes, Finset.mem_filter, Finset.notMem_empty, iff_false, add_zero]
    rintro ⟨_,h1,h2⟩
    exact h1.not_ge h2
  simp [S, P, hz]

theorem meas_P (E : Curve) (X h : ℝ) (W : ℝ → ℝ) :
    Measurable (fun y => P E X y h W) := by
  have hf : (fun y => P E X y h W) = fun y =>
      ∑ p ∈ pool E X, (Ico ((p : ℝ)-h) p).indicator
        (fun _ => log (p : ℝ) * W (E.angle p)) y := by
    funext y
    unfold P primes
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    simp [Set.indicator, and_comm]
  rw [hf]
  exact Finset.measurable_sum _ fun _ _ => measurable_const.indicator measurableSet_Ico

theorem meas_S (E : Curve) (X h : ℝ) (m : ℕ) :
    Measurable (fun y => S E X y h m) :=
  (meas_P E X h _).sub measurable_const

end Sato
