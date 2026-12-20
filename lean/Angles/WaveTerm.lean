import Angles.Leibniz
import Angles.Curtain

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

theorem norm_jets_trig (n : ℕ) (x : ℝ) :
    |iteratedDeriv n sin x| ≤ 1 ∧ |iteratedDeriv n cos x| ≤ 1 := by
  induction n with
  | zero => exact ⟨Real.abs_sin_le_one _, Real.abs_cos_le_one _⟩
  | succ n ih =>
    have h : deriv cos = -sin := funext fun _ => Real.deriv_cos
    rw [iteratedDeriv_succ',iteratedDeriv_succ',Real.deriv_sin,h,
      iteratedDeriv_neg,abs_neg]
    exact ih.symm

def waveTerm (W : ℝ → ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  |iteratedDeriv i W t| * |iteratedDeriv (5-i) sin t|

def fifthC : ℝ := 16 * ∑ i ∈ Finset.range 6,
  (Nat.choose 5 i : ℝ) * jetBound i

theorem smooth_sin : Smooth sin := fun _ => contDiff_sin

theorem waveTerm_ct {W : ℝ → ℝ} (h : Smooth W) (i : ℕ) :
    Continuous (waveTerm W i) :=
  (h.ct i).abs.mul (smooth_sin.ct (5-i)).abs

theorem waveTerm_zero {u v r : ℝ} {W : ℝ → ℝ} (hw : Test W u v r) :
    (∫ t in Icc (0:ℝ) π, waveTerm W 0 t) ≤ 4 := by
  have hh (x : ℝ) (_ : x ∈ Icc (0:ℝ) π) : waveTerm W 0 x ≤ (fun _ => (1:ℝ)) x := by
    unfold waveTerm
    rw [iteratedDeriv_zero, abs_of_nonneg (hw.range x).1]
    exact (mul_le_of_le_one_right (hw.range x).1
      (norm_jets_trig _ x).1).trans (hw.range x).2
  apply (setIntegral_mono_on (waveTerm_ct hw.smooth 0).integrableOn_Icc
    (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc hh).trans
  rw [setIntegral_const,volume_real_Icc,sub_zero,max_eq_left pi_pos.le,smul_eq_mul,mul_one]
  exact pi_lt_four.le

theorem waveTerm_high {u v r t : ℝ} {W : ℝ → ℝ} (hw : Test W u v r)
    (hu : 0 ≤ u) (ho : u ≤ v) (hv : v ≤ π) (hr : 0 < r)
    (ht : t ∈ Icc (0:ℝ) π) :
    waveTerm W 5 t ≤ jetBound 5 * (r⁻¹)^5 * (edge u v+2*r) * curtain u v r t := by
  rw [waveTerm, Nat.sub_self, iteratedDeriv_zero, mul_right_comm _ _ (curtain _ _ _ _)]
  apply (mul_le_mul_of_nonneg_right (hw.jet 5 (by decide) t) (abs_nonneg _)).trans
  by_cases h : t ∈ band u r ∨ t ∈ band v r
  · have hj := jetBound_pos 5
    have hc := curtain_nn u v r t
    rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)]
    exact mul_le_mul_of_nonneg_left (edge_band hu ho hv h) (by positivity)
  · rw [curtain_vanish h]
    simp

theorem waveTerm_cost {u v M : ℝ} {W : ℝ → ℝ} (hw : Test W u v M⁻¹)
    (hu : 0 ≤ u) (ho : u ≤ v) (hv : v ≤ π) (hM : 1 ≤ M)
    (i : ℕ) (hi : i ≤ 5) :
    (∫ t in Icc (0:ℝ) π, waveTerm W i t) ≤
      16 * jetBound i * (edge u v*M^4 + M^3) := by
  have hp := zero_lt_one.trans_le hM
  have hj := jetBound_pos i
  have hs := (edge_mem hu ho hv).1
  by_cases h0 : i = 0
  · subst i
    have h := one_le_mul_of_one_le_of_one_le (jetBound_one 0) (one_le_pow₀ (n := 3) hM)
    apply (waveTerm_zero hw).trans
    nlinarith [show 0 ≤ jetBound 0 * edge u v * M^4 by positivity]
  have hl : 0 < i := Nat.pos_of_ne_zero h0
  have hs' : (fun t => |waveTerm W i t|) = waveTerm W i :=
    funext fun _ => abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hf (C : ℝ) (hc : 0 ≤ C)
      (hb : ∀ t ∈ Icc (0:ℝ) π, waveTerm W i t ≤ C * curtain u v M⁻¹ t) :
      (∫ t in Icc (0:ℝ) π, waveTerm W i t) ≤ C * (8*M⁻¹) := by
    have hall := area_bound (inv_pos.mpr hp) hc (waveTerm_ct hw.smooth i).integrableOn_Icc
      (u := u) (v := v) (fun t ht => by
        rw [abs_of_nonneg (show 0 ≤ waveTerm W i t from mul_nonneg (abs_nonneg _) (abs_nonneg _))]
        exact hb _ ht)
    simpa only [hs'] using hall
  by_cases h5 : i = 5
  · subst i
    have hh := hf _ (by positivity : 0 ≤ jetBound 5 * ((M⁻¹)⁻¹)^5 * (edge u v+2*M⁻¹))
      (fun _ ht => waveTerm_high hw hu ho hv (inv_pos.mpr hp) ht)
    apply hh.trans
    rw [inv_inv]
    field_simp
    nlinarith
  · have hm : M ^ i ≤ M ^ 4 := pow_le_pow_right₀ hM (by omega)
    have hh := hf (jetBound i * M^i) (by positivity) (fun t _ => by
      apply (mul_le_of_le_one_right (abs_nonneg _) (norm_jets_trig (5-i) t).1).trans
      simpa only [inv_inv] using hw.jet i hl t)
    apply hh.trans
    field_simp
    nlinarith only [hm, show 0 ≤ edge u v * M^5 by positivity, show 0 ≤ M^4 by positivity]

end Sato
