import Angles.SchurForm

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

variable {s : Finset ℕ} {γ : ℕ → ℝ} {c : ℕ → ℂ} {V B C X : ℝ}

theorem log_packet (hx : 0 < X) (hv : 1 ≤ V) (hb : 0 ≤ B) (hw : Wide s γ V)
    (hl : LocalCount s γ B) (hc : ∀ i ∈ s, ‖c i‖ ≤ C) :
    Budget X (5*X) (fun x => ‖packet s γ c (log x)‖^2) (3600*V*B^2*C^2) := by
  let d := fun i => c i * phase (γ i) (log X)
  have hd (i : ℕ) (hi : i ∈ s) : ‖d i‖ ≤ C := by
    unfold d
    rw [norm_mul,phase_norm,mul_one]
    exact hc i hi
  have hsum : ∑ i ∈ s, ‖d i‖^2 ≤ 5*V*B*C^2 := by
    refine (Finset.sum_le_sum (fun i hi => pow_le_pow_left₀ (norm_nonneg _) (hd i hi) 2)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (frequency_size hb hv hw hl) (sq_nonneg _)
  have he : EqOn (fun x => ‖packet s γ c (log x)‖^2)
      (fun x => ‖packet s γ d (log (x/X))‖^2) (Icc X (5*X)) := by
    intro x h
    simp only [packet,d,mul_assoc,← phase_add,Real.log_div (hx.trans_le h.1).ne' hx.ne',
      show log X + (log x - log X) = log x by ring]
  have hi := log_squares d hx hb hw hl
  refine ⟨hi.int.congr_fun he.symm measurableSet_Icc,?_⟩
  rw [setIntegral_congr_fun measurableSet_Icc he]
  refine hi.bound.trans (mul_le_mul_of_nonneg_left ?_ hx.le)
  refine (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 720*B)).trans ?_
  exact le_of_eq (by ring)

end Sato
