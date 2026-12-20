import Angles.Basic

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def arch {m : ℕ} (b : Fin (m+1) → ℝ) (x : ℝ) :=
  (∑ i, x ^ (-b i)) / (x * (1-(x^2)⁻¹))

def once (f : ℝ → ℝ) (x : ℝ) := ∫ t in (2:ℝ)..x, f t

def residue {m : ℕ} (b : Fin (m+1) → ℝ) (h y : ℝ) :=
  once (arch b) (y+h) - once (arch b) y

variable {m : ℕ} (b : Fin (m+1) → ℝ) {x X y h : ℝ}

theorem denom_pos (hx : 1 < x) : 0 < x * (1-(x^2)⁻¹) := by
  have hh : 1 < x^2 := by nlinarith
  exact mul_pos (by linarith) (sub_pos.mpr (inv_lt_one_of_one_lt₀ hh))

theorem arch_cont (hx : 1 < x) : ContinuousAt (arch b) x := by
  have hh : x ≠ 0 := by linarith
  apply ContinuousAt.div (f := fun t : ℝ => ∑ i, t ^ (-b i))
    (g := fun t => t * (1-(t^2)⁻¹)) _ _ (denom_pos hx).ne'
  · have h1 : ContinuousOn (fun t : ℝ => ∑ i, t ^ (-b i)) (Ioi 1) :=
      continuousOn_finset_sum _ (fun i _ => fun t ht =>
        (continuousAt_id.rpow_const (p := -b i)
          (Or.inl (by change t ≠ 0; linarith [show 1 < t from ht]))).continuousWithinAt)
    exact h1.continuousAt (Ioi_mem_nhds hx)
  · exact continuousAt_id.mul (continuousAt_const.sub
      ((continuousAt_id.pow 2).inv₀ (pow_ne_zero _ hh)))

theorem to_once {f : ℝ → ℝ} (hc : ∀ t, 1 < t → ContinuousAt f t) (hx : 1 < x) :
    HasDerivAt (once f) (f x) x := by
  have h1 : ContinuousOn f (Ioi 1) := fun t ht => (hc _ ht).continuousWithinAt
  have h2 : uIcc (2:ℝ) x ⊆ Ioi 1 :=
    fun _ ht => lt_of_lt_of_le (lt_min (by norm_num) hx) ht.1
  exact intervalIntegral.integral_hasDerivAt_right (h1.mono h2).intervalIntegrable
    (h1.stronglyMeasurableAtFilter isOpen_Ioi x hx) (hc _ hx)

theorem arch_once (hx : 1 < x) : HasDerivAt (once (arch b)) (arch b x) x :=
  to_once (fun _ => arch_cont b) hx

theorem arch_twice (hx : 1 < x) :
    HasDerivAt (once (once (arch b))) (once (arch b) x) x :=
  to_once (fun _ ht => (arch_once b ht).continuousAt) hx

theorem arch_bound (hb : ∀ i, 0 ≤ b i) (hx : 2 ≤ x) :
    arch b x ∈ Icc (0:ℝ) (2*deg m/x) := by
  have hh : 0 < x := by linarith
  have hi := denom_pos (by linarith : 1 < x)
  unfold arch
  refine ⟨by positivity,?_⟩
  have h1 : ∑ i, x ^ (-b i) ≤ deg m := by
    apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith : 1 ≤ x) (neg_nonpos.mpr (hb i)))).trans
    simp [deg]
  have h2 : (x^2)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  rw [div_le_div_iff₀ hi hh]
  linarith only [mul_le_mul_of_nonneg_right h1 hh.le,
    mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2*deg m*x from
      mul_nonneg (mul_nonneg (by norm_num) (deg_pos m).le) hh.le)]


theorem res_cont (hh : 0 ≤ h) (hx : 1 < x) : ContinuousAt (residue b h) x :=
  ((arch_once b (show 1 < x+h by linarith)).continuousAt.comp
    (f := fun v => v+h) (continuousAt_id.add continuousAt_const)).sub
     (arch_once b hx).continuousAt

theorem res_bound (hb : ∀ i, 0 ≤ b i) (hy : 3 ≤ y) (hh : 0 ≤ h) (hu : h ≤ y) :
    |residue b h y| ≤ 2*deg m := by
  have hp : 0 < y := by linarith
  have ha : y ≤ y+h := by linarith
  have ht (t : ℝ) (hh' : t ∈ uIcc y (y+h)) : 1 < t := by
    rw [uIcc_of_le ha] at hh'
    linarith [hh'.1]
  have hi : IntervalIntegrable (arch b) volume y (y+h) :=
    ContinuousOn.intervalIntegrable fun t hh' => (arch_cont b (ht _ hh')).continuousWithinAt
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t hh' => arch_once b (ht t hh')) hi
  unfold residue
  rw [← he,← Real.norm_eq_abs]
  have hd := deg_pos m
  have hz (t : ℝ) (hc : t ∈ uIoc y (y+h)) : ‖arch b t‖ ≤ 2*deg m/y := by
    rw [uIoc_of_le ha] at hc
    obtain ⟨h1,h2⟩ := arch_bound b hb (show 2 ≤ t by linarith [hc.1])
    rw [Real.norm_eq_abs,abs_of_nonneg h1]
    exact h2.trans (div_le_div_of_nonneg_left (by positivity) hp hc.1.le)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hz).trans ?_
  rw [add_sub_cancel_left,abs_of_nonneg hh,div_mul_eq_mul_div, div_le_iff₀ hp]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

end Sato
