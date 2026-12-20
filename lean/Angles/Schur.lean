import Angles.Gram

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

theorem log_five : log 5 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num), show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
  nlinarith [Real.exp_one_gt_d9]

theorem packet_cover (s : Finset ℕ) (γ : ℕ → ℝ) (c : ℕ → ℂ) :
    (∫ t in (0:ℝ)..log 5, ‖packet s γ c t‖^2) ≤
      ∫ u in (-1:ℝ)..0, innerGram s γ c u := by
  let f := fun t => ‖packet s γ c t‖^2
  have hc : Continuous f := (packet_cont s γ c).norm.pow 2
  have hu (u : ℝ) (hu : u ∈ Icc (-1:ℝ) 0) : (∫ t in (0:ℝ)..log 5, f t) ≤
      innerGram s γ c u := by
    change _ ≤ ∫ v in (0:ℝ)..3, f (u+v)
    rw [intervalIntegral.integral_comp_add_left]
    exact intervalIntegral.integral_mono_interval (by linarith [hu.2])
      (Real.log_nonneg (by norm_num)) (by linarith [hu.1, log_five])
      (Eventually.of_forall fun _ => sq_nonneg _) (hc.intervalIntegrable _ _)
  have hh := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1:ℝ) ≤ 0)
    intervalIntegrable_const ((innerGram_cont s γ c).intervalIntegrable _ _) hu
  simpa only [intervalIntegral.integral_const,smul_eq_mul,sub_neg_eq_add,zero_add,one_mul] using hh

end Sato
