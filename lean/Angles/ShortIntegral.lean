import Angles.Mode
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

variable {h X : ℝ}

theorem short_cauchy (hh : 0 < h) {f : ℝ → ℂ} (hf : ContinuousOn f (Icc (0:ℝ) h)) :
    ‖∫ t in Icc (0:ℝ) h, f t‖^2 ≤ h * ∫ t in Icc (0:ℝ) h, ‖f t‖^2 := by
  let A := ∫ t in Icc (0:ℝ) h, ‖f t‖
  have hA : ‖∫ t in Icc (0:ℝ) h, f t‖ ≤ A := norm_integral_le_integral_norm _
  have hi : IntegrableOn (fun t => ‖f t‖) (Icc (0:ℝ) h) := hf.norm.integrableOn_compact isCompact_Icc
  have hj : IntegrableOn (fun t => ‖f t‖^2) (Icc (0:ℝ) h) :=
    (hf.norm.pow 2).integrableOn_compact isCompact_Icc
  have hs : IntegrableOn (fun _ => A^2) (Icc (0:ℝ) h) :=
    integrableOn_const measure_Icc_lt_top.ne
  have ha : (∫ t in Icc (0:ℝ) h, 2*h*A*‖f t‖) ≤
      ∫ t in Icc (0:ℝ) h, h^2*‖f t‖^2+A^2 := by
    apply setIntegral_mono_on (hi.const_mul _) ((hj.const_mul _).add hs) measurableSet_Icc
    intro t _
    change _ ≤ h^2*‖f t‖^2+A^2
    linarith only [sq_nonneg (h*‖f t‖-A)]
  rw [integral_add (hj.const_mul _) hs,integral_const_mul,integral_const_mul,
    setIntegral_const,volume_real_Icc,sub_zero,max_eq_left hh.le,smul_eq_mul] at ha
  refine (pow_le_pow_left₀ (norm_nonneg _) hA 2).trans ?_
  apply le_of_mul_le_mul_left _ hh
  unfold A at *
  linarith

theorem Budget.shift_five {B : ℝ} {f : ℝ → ℝ}
    (hf : Budget X (5*X) f B) (hn : ∀ x, 0 ≤ f x)
    (hx : 0 ≤ X) (h0 : 0 ≤ h) (h1 : h ≤ X) :
    Budget X (4*X) (fun x => f (x+h)) B := by
  have ha : X ≤ 4*X := by linarith
  have hsub : Icc (X+h) (4*X+h) ⊆ Icc X (5*X) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le
    (show X+h ≤ 4*X+h by linarith)).mpr (hf.int.mono_set hsub)
  constructor
  · rw [← intervalIntegrable_iff_integrableOn_Icc_of_le ha]
    simpa only [add_sub_cancel_right] using hint.comp_add_right h
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha,
      intervalIntegral.integral_comp_add_right, intervalIntegral.integral_of_le
        (show X+h ≤ 4*X+h by linarith), ← integral_Icc_eq_integral_Ioc]
    exact (setIntegral_mono_set hf.int
      (Eventually.of_forall hn) (Eventually.of_forall fun _ => @hsub _)).trans hf.bound

theorem Budget.short_average {B : ℝ} {f : ℝ → ℂ}
    (hf : Budget X (5*X) (fun x => ‖f x‖^2) B)
    (hc : ContinuousOn f (Icc X (5*X))) (hx : 0 < X) (h0 : 0 < h) (h1 : h ≤ X) :
    Budget X (4*X) (fun y => h * ∫ t in Icc (0:ℝ) h, ‖f (y+t)‖^2) (h^2*B) := by
  let F := fun y t => ‖f (y+t)‖^2
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Icc X (4*X))).prod (volume.restrict (Icc 0 h))) := by
    rw [Measure.prod_restrict]
    apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact (hc.norm.pow 2).comp (continuous_fst.add continuous_snd).continuousOn
      (fun _ ha => ⟨by linarith [ha.1.1,ha.2.1],by linarith [ha.1.2,ha.2.2]⟩)
  refine ⟨hi.integral_prod_left.const_mul _,?_⟩
  change (∫ y in Icc X (4*X), h * ∫ t in Icc 0 h, F y t) ≤ _
  rw [integral_const_mul,integral_integral_swap hi]
  have hh : (∫ t in Icc 0 h, ∫ y in Icc X (4*X), F y t) ≤
      (∫ _ in Icc 0 h, X*B) := by
    apply setIntegral_mono_on hi.integral_prod_right
      (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
    exact fun t ht => (hf.shift_five (fun _ => sq_nonneg _) hx.le ht.1 (ht.2.trans h1)).bound
  rw [setIntegral_const,volume_real_Icc,sub_zero,max_eq_left h0.le,smul_eq_mul] at hh
  exact (mul_le_mul_of_nonneg_left hh h0.le).trans (le_of_eq (by ring))

end Sato
