import Angles.WaveTerm
import Angles.Circle

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

theorem term_point (W : ℝ → ℝ) (hs : Smooth W) (t : ℝ) :
    |iteratedDeriv 5 (fun t => W t * sin t) t| ≤
    ∑ i ∈ Finset.range 6, (Nat.choose 5 i : ℝ) * waveTerm W i t := by
  rw [fifth_formula hs]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _), mul_assoc,waveTerm]

theorem fifth_derivative {u v M : ℝ} {W : ℝ → ℝ} (hw : Test W u v M⁻¹)
    (hu : 0 ≤ u) (ho : u ≤ v) (hv : v ≤ π) (hM : 1 ≤ M) :
    (∫ t in (0:ℝ)..π, |iteratedDeriv 5 (fun t => W t * sin t) t|) ≤
    fifthC * (edge u v * M^4 + M^3) := by
  have hs : Smooth (fun t => W t * sin t) := fun n => (hw.smooth n).mul contDiff_sin
  have hi (i : ℕ) (_ : i ∈ Finset.range 6) :
      Integrable (fun t => (Nat.choose 5 i : ℝ) * waveTerm W i t)
        (volume.restrict (Icc (0:ℝ) π)) :=
    (continuous_const.mul (waveTerm_ct hw.smooth i)).integrableOn_Icc

  rw [intervalIntegral.integral_of_le pi_pos.le, ← integral_Icc_eq_integral_Ioc]
  apply (setIntegral_mono_on (hs.ct 5).abs.integrableOn_Icc
    (integrable_finset_sum _ hi) measurableSet_Icc fun t _ => term_point _ hw.smooth t).trans
  rw [integral_finset_sum _ hi, fifthC, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i h
  rw [integral_const_mul]
  have h₀ : i ≤ 5 := by have := Finset.mem_range.mp h; omega
  exact (mul_le_mul_of_nonneg_left (waveTerm_cost hw hu ho hv hM i h₀)
    (Nat.cast_nonneg (α := ℝ) _)).trans (le_of_eq (by ring))

theorem wave_agrees {u v r x : ℝ} {W : ℝ → ℝ} (hw : Test W u v r) (hx : x ∈ Icc 0 π) :
    oddWave W =ᶠ[𝓝 x] fun t => W t * sin t := by
  by_cases he : x = 0 ∨ x = π
  · have hb : Flat W x := he.elim (fun h => h.symm ▸ hw.first) (fun h => h.symm ▸ hw.last)
    have ha : Flat W (arccos (cos x)) := by rwa [arccos_cos hx.1 hx.2]
    have hr := reflection_flat ha
    unfold Flat at hr hb
    filter_upwards [hr, hb] with t ht hg
    rw [oddWave,ht,hg,reflected _ hx]
  · have h₁ : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm (not_or.mp he).1)
    have h₂ : x < π := lt_of_le_of_ne hx.2 (not_or.mp he).2
    filter_upwards [Ioo_mem_nhds h₁ h₂] with t ht
    rw [oddWave,reflected _ (Ioo_subset_Icc_self ht)]

theorem periodic_fifth {u v M : ℝ} {W : ℝ → ℝ} (hw : Test W u v M⁻¹)
    (hu : 0 ≤ u) (ho : u ≤ v) (hv : v ≤ π) (hM : 1 ≤ M) :
    (∫ t in (0:ℝ)..π, |iteratedDeriv 5 (oddWave W) t|) ≤
    fifthC * (edge u v * M^4 + M^3) := by
  apply le_trans _ (fifth_derivative hw hu ho hv hM)
  apply le_of_eq
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le pi_pos.le] at ht
  exact congrArg abs ((wave_agrees hw ht).iteratedDeriv_eq 5)

end Sato
