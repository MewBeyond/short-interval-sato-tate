import Angles.Schur
import Angles.Budget

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

variable {s : Finset ℕ} {γ : ℕ → ℝ} {V B : ℝ} (c : ℕ → ℂ)

theorem major_entry (γ : ℕ → ℝ) (i j : ℕ) :
    ‖entry γ c i j * phInt (γ i-γ j) (-1) 0‖ ≤
      18*(‖c i‖^2 * kernel (γ i) (γ j) + ‖c j‖^2 * kernel (γ j) (γ i)) := by
  simp only [entry, norm_mul, Complex.norm_conj]
  let L := 6 / (1+|γ i-γ j|)
  have h1 : ‖phInt (γ i-γ j) 0 3‖ ≤ L := phase_integral _ _ _ (by norm_num)
  have h2 : ‖phInt (γ i-γ j) (-1) 0‖ ≤ L := phase_integral _ _ _ (by norm_num)
  have h0 : 0 ≤ L := by unfold L; positivity
  calc
    _ ≤ ‖c i‖ * ‖c j‖ * L * L := by gcongr
    _ = 36*‖c i‖*‖c j‖*kernel (γ i) (γ j) := by
      unfold L kernel
      field_simp
      ring
    _ ≤ _ := by
      rw [kernel_sym (γ j)]
      linarith only [mul_nonneg (sq_nonneg (‖c i‖-‖c j‖)) (kernel_nn (γ i) (γ j))]

theorem gram_squares (hb : 0 ≤ B) (hw : Wide s γ V) (hl : LocalCount s γ B) :
    (∫ t in (0:ℝ)..log 5, ‖packet s γ c t‖^2) ≤
      144*B*∑ i ∈ s, ‖c i‖^2 := by
  have hr : (∑ i ∈ s, ∑ j ∈ s, ‖c i‖^2 * kernel (γ i) (γ j)) ≤
      4*B*∑ i ∈ s, ‖c i‖^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [← Finset.mul_sum,mul_comm (4*B)]
    exact mul_le_mul_of_nonneg_left (kernel_row hb hw hl hi) (sq_nonneg _)
  let hs (i j : ℕ) := ‖c i‖^2 * kernel (γ i) (γ j)
  apply (packet_cover s γ c).trans
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs,← Complex.norm_real,doubleGram]
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, 18*(hs i j + hs j i) := by
      apply (norm_sum_le _ _).trans
      refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
      exact Finset.sum_le_sum fun j _ => major_entry c γ i j
    _ ≤ _ := by
      have he : (∑ i ∈ s, ∑ j ∈ s, hs j i) = ∑ i ∈ s, ∑ j ∈ s, hs i j :=
        Finset.sum_comm
      simp only [← Finset.mul_sum,Finset.sum_add_distrib,he]
      unfold hs
      linarith

theorem log_squares {X : ℝ} (hx : 0 < X) (hb : 0 ≤ B)
    (hw : Wide s γ V) (hl : LocalCount s γ B) :
    Budget X (5*X) (fun x => ‖packet s γ c (log (x/X))‖^2)
      (720*B*∑ i ∈ s, ‖c i‖^2) := by
  let f := fun t => ‖packet s γ c t‖^2
  let u := fun x => log x - log X
  have ha : X ≤ 5*X := by linarith
  have h0 (x : ℝ) (h : x ∈ uIcc X (5*X)) : x ≠ 0 := by
    rw [uIcc_of_le ha] at h
    exact ne_of_gt (hx.trans_le h.1)
  have hf : Continuous f := (packet_cont s γ c).norm.pow 2
  have hi : ContinuousOn (fun x : ℝ => x⁻¹) (uIcc X (5*X)) :=
    continuousOn_id.inv₀ h0
  have hc : ContinuousOn (f ∘ u) (uIcc X (5*X)) :=
    hf.comp_continuousOn ((continuousOn_id.log h0).sub continuousOn_const)
  have hu (x : ℝ) (h : x ∈ uIcc X (5*X)) : HasDerivAt u x⁻¹ x :=
    (Real.hasDerivAt_log (h0 x h)).sub_const _
  have hs : Budget X (5*X) (f ∘ u) (720*B*∑ i ∈ s, ‖c i‖^2) := by
    refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le ha).mp hc.intervalIntegrable,?_⟩
    have he := intervalIntegral.integral_comp_mul_deriv hu hi hf
    rw [show u X = 0 by simp [u], show u (5*X) = log 5 by
      simp [u,Real.log_mul (by norm_num : (5:ℝ) ≠ 0) hx.ne']] at he
    have hm : (∫ x in X..5*X, (f ∘ u) x) ≤
        (∫ x in X..5*X, (5*X)*((f ∘ u) x * x⁻¹)) := by
      apply intervalIntegral.integral_mono_on ha hc.intervalIntegrable
        (continuousOn_const.mul (hc.mul hi)).intervalIntegrable
      intro x h
      have hp := hx.trans_le h.1
      have hn : 0 ≤ (f ∘ u) x := sq_nonneg _
      rw [← mul_assoc,← div_eq_mul_inv,le_div_iff₀ hp,mul_comm (5*X)]
      exact mul_le_mul_of_nonneg_left h.2 hn
    rw [intervalIntegral.integral_const_mul,he] at hm
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ha]
    refine hm.trans ((mul_le_mul_of_nonneg_left (gram_squares c hb hw hl)
      (by positivity : 0 ≤ 5*X)).trans ?_)
    exact le_of_eq (by ring)
  have hsub : EqOn (fun x => ‖packet s γ c (log (x/X))‖^2) (f ∘ u) (Icc X (5*X)) := by
    intro x h
    exact congrArg f (Real.log_div (hx.trans_le h.1).ne' hx.ne')
  refine ⟨hs.int.congr_fun hsub.symm measurableSet_Icc,?_⟩
  rw [setIntegral_congr_fun measurableSet_Icc hsub]
  exact hs.bound

end Sato
