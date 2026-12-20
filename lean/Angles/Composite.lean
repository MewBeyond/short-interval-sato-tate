import Angles.Saving

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def multiplicityAt (X : ℝ) (j n : ℕ) : ℝ :=
  ∑ a ∈ bases X j, if n = a^j then 1 else 0

def aboveTwo (X : ℝ) (n : ℕ) := ∑ j ∈ exponents X, multiplicityAt X j n

variable {X : ℝ} {n p j : ℕ}

theorem mult_nn (X : ℝ) (j n : ℕ) : 0 ≤ multiplicityAt X j n :=
  Finset.sum_nonneg fun _ _ => by split <;> norm_num

theorem above_nn (X : ℝ) (n : ℕ) : 0 ≤ aboveTwo X n :=
  Finset.sum_nonneg fun _ _ => mult_nn _ _ _

theorem mult_sum (hx : 0 ≤ X) (j : ℕ) (h y : ℝ) :
    (∑ n ∈ box (5*X), multiplicityAt X j n * pulse n h y) = powerCount X h j y := by
  unfold multiplicityAt powerCount
  simp only [Finset.sum_mul, ite_mul,one_mul,zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hi : a^j ∈ box (5*X) := by
    rw [mem_box (by positivity),Nat.cast_pow]
    exact (Finset.mem_filter.mp ha).2.2
  rw [Finset.sum_ite_eq',if_pos hi]

theorem above_sum (hx : 0 ≤ X) (h y : ℝ) :
    (∑ n ∈ box (5*X), aboveTwo X n * pulse n h y) = highCount X h y := by
  unfold aboveTwo highCount
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => mult_sum hx j h y

theorem mult_cost (hx : 3 ≤ X) (hp : p.Prime) (hj : 2 ≤ j)
    (hn : p^j ∈ box (5*X)) :
    1 ≤ multiplicityAt X 2 (p^j) + aboveTwo X (p^j) ∧ log (p:ℝ) ≤ 3*T X := by
  have hi : (p:ℝ)^j ≤ 5*X := by
    rw [← Nat.cast_pow]
    exact (mem_box (by linarith)).mp hn
  have h₀ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hl : (p:ℝ) ≤ 5*X := (le_self_pow₀ (by linarith) (by omega : j ≠ 0)).trans hi
  have hm : p ∈ bases X j :=
    Finset.mem_filter.mpr ⟨(mem_box (by linarith)).mpr hl,hp.two_le,hi⟩
  have h1 : 1 ≤ multiplicityAt X j (p^j) := by
    have hu := Finset.single_le_sum (s := bases X j)
      (f := fun a => if p^j = a^j then (1:ℝ) else 0) (fun _ _ => by dsimp only; split <;> norm_num) hm
    simpa only [multiplicityAt,if_true] using hu
  constructor
  · rcases eq_or_lt_of_le hj with he | he
    · subst j
      exact h1.trans (le_add_of_nonneg_right (above_nn _ _))
    have hb : j ∈ exponents X := by
      refine Finset.mem_filter.mpr ⟨(width_mem (by linarith)).mpr ?_,he⟩
      exact (pow_le_pow_left₀ (by norm_num) h₀ j).trans hi
    exact h1.trans ((Finset.single_le_sum (f := fun k => multiplicityAt X k (p^j))
      (fun _ _ => mult_nn _ _ _) hb).trans (le_add_of_nonneg_left (mult_nn _ _ _)))
  · have hh := Real.log_le_log (by linarith : 0 < (p:ℝ))
      (hl.trans (show 5*X ≤ (2*X)^3 by
        linarith [le_self_pow₀ (by linarith : 1 ≤ X) (by decide : (3:ℕ) ≠ 0)]))
    rw [Real.log_pow] at hh
    norm_num at hh
    exact hh

end Sato
