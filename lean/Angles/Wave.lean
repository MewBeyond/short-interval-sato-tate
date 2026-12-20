import Angles.ShortIntegral

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def wave (s : Finset ℕ) (γ : ℕ → ℝ) (x : ℝ) := ∑ i ∈ s, mode (γ i) x

def strand (s : Finset ℕ) (γ : ℕ → ℝ) (x : ℝ) :=
  ∑ i ∈ s, primitive (γ i) x

def Z (s : Finset ℕ) (γ : ℕ → ℝ) (h y : ℝ) :=
  strand s γ (y+h) - strand s γ y

variable (s : Finset ℕ) (γ : ℕ → ℝ) {x h y : ℝ}

theorem mode_cont (g : ℝ) (hx : 0 < x) : ContinuousAt (mode g) x :=
  ((phase_cont g).continuousAt.comp (Real.continuousAt_log hx.ne')).div
    (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousAt
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos hx).ne')

theorem wave_cont (hx : 0 < x) : ContinuousAt (wave s γ) x :=
  (continuousOn_finset_sum _ fun _ _ t ht =>
    (mode_cont _ (show 0 < t from ht)).continuousWithinAt).continuousAt (Ioi_mem_nhds hx)

theorem strand_cont (hx : 0 < x) : ContinuousAt (strand s γ) x :=
  (continuousOn_finset_sum _ fun _ _ t ht =>
    (primitive_deriv _ (show 0 < t from ht)).continuousAt.continuousWithinAt).continuousAt (Ioi_mem_nhds hx)

theorem Z_cont (hh : 0 ≤ h) (hx : 0 < x) : ContinuousAt (Z s γ h) x :=
  ((strand_cont s γ (add_pos_of_pos_of_nonneg hx hh)).comp (f := fun t => t+h)
    (continuousAt_id.add continuousAt_const)).sub (strand_cont s γ hx)

theorem Z_integral (hh : 0 ≤ h) (hy : 0 < y) :
    Z s γ h y = ∫ t in Icc 0 h, wave s γ (y+t) := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hh,
    intervalIntegral.integral_comp_add_left,add_zero]
  have hp (t : ℝ) (ht : t ∈ uIcc y (y+h)) : 0 < t := by
    rw [uIcc_of_le (by linarith : y ≤ y+h)] at ht
    exact hy.trans_le ht.1
  have hi (i : ℕ) : IntervalIntegrable (mode (γ i)) volume y (y+h) :=
    ContinuousOn.intervalIntegrable fun t ht =>
      (mode_cont (γ i) (hp t ht)).continuousWithinAt
  unfold Z strand wave
  rw [intervalIntegral.integral_finset_sum (fun i _ => hi i),← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := primitive (γ i))
    (fun x hx => primitive_deriv _ (hp x hx)) (hi i)).symm

theorem wave_packet (x : ℝ) :
    wave s γ x = packet s γ (fun _ => 1) (log x) / (√x:ℂ) := by
  simp only [packet,one_mul,Finset.sum_div,wave,mode]

theorem strand_packet (x : ℝ) :
    strand s γ x = (√x:ℂ) * packet s γ (fun i => (rho (γ i))⁻¹) (log x) := by
  unfold strand primitive packet
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Budget.continuous_mono {X Y B : ℝ} {f g : ℝ → ℝ} (hb : Budget X Y g B)
    (hc : ContinuousOn f (Icc X Y)) (h : ∀ x ∈ Icc X Y, f x ≤ g x) : Budget X Y f B := by
  have hi : IntegrableOn f (Icc X Y) := hc.integrableOn_compact isCompact_Icc
  exact ⟨hi, (setIntegral_mono_on hi hb.int measurableSet_Icc h).trans hb.bound⟩

end Sato
