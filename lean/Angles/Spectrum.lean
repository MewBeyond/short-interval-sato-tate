import Angles.Division

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

variable {s : Finset ℕ} {γ : ℕ → ℝ} {E : Curve} {K X h : ℝ} {m : ℕ}

theorem outer_budget (he : E.Valid) (hx : 3 ≤ X) (hk : 0 ≤ K) (hh : 1 ≤ h)
    (hx' : h ≤ X) (hd : Density E m K s γ) (j : ℕ) :
    Budget X (4*X) (fun y => ‖Z (outerBand s γ (X/h) j) γ h y‖^2)
      (72000*h*(localScale E m K X)^2 * bandPrice j) := by
  have hh' : 0 < h := by linarith
  have hp : 0 < X := by linarith
  have hw : Wide (outerBand s γ (X/h) j) γ (width j*(X/h)) :=
    fun _ hi => (Finset.mem_filter.mp hi).2.2
  have hv := one_le_mul_of_one_le_of_one_le (width_one j) ((one_le_div hh').mpr hx')
  have hl := hd.band he hx hk hh (Finset.filter_subset _ _) hw
  have hu := localScale_nn he hx hk m
  have ha := high_budget hp hh' hx' hv (by positivity) hw hl
    (fun _ hi => (Finset.mem_filter.mp hi).2.1.le)
  refine ha.relax hp.le (le_of_eq ?_)
  unfold bandPrice
  have := width_pos j
  field_simp

theorem inner_budget (he : E.Valid) (hx : 3 ≤ X) (hk : 0 ≤ K) (hh : 1 ≤ h)
    (hx' : h ≤ X) (hd : Density E m K s γ) :
    Budget X (4*X) (fun y => ‖Z (basin s γ (X/h)) γ h y‖^2)
      (3600*h*(localScale E m K X)^2) := by
  have hw : Wide (basin s γ (X/h)) γ (X/h) := by
    intro i hi
    linarith [(Finset.mem_filter.mp hi).2,abs_nonneg (γ i)]
  have hl := hd.band he hx hk hh (j := 0) (Finset.filter_subset _ _)
    (by simpa only [width,pow_zero, one_mul] using hw :
      Wide (basin s γ (X/h)) γ (width 0*(X/h)))
  rw [Nat.cast_zero,zero_add,one_mul] at hl
  exact low_budget (by linarith) (by linarith) hx' (localScale_nn he hx hk m) hw hl

theorem zero_budget (he : E.Valid) (hx : 3 ≤ X) (hk : 0 ≤ K) (hh : 1 ≤ h)
    (hx' : h ≤ X) (hd : Density E m K s γ) :
    Budget X (4*X) (fun y => ‖Z s γ h y‖^2)
      (104000000*K^2*deg m^2*h*(heightLog E m X)^2) := by
  have hh' : 0 < h := by linarith
  have hp : 0 < X := by linarith
  obtain ⟨n,hn⟩ := Z_all s γ (X/h) h ((one_le_div hh').mpr hx')
  let z := fun j => Z (outerBand s γ (X/h) j) γ h
  have hc (j : ℕ) : ContinuousOn (z j) (Icc X (4*X)) :=
    fun _ ht => (Z_cont _ _ hh'.le (hp.trans_le ht.1)).continuousWithinAt
  have hf := sum_budget hp (by positivity) n hc (outer_budget he hx hk hh hx' hd)
  have hl := inner_budget he hx hk hh hx' hd
  have ha := (hl.add hf).scale (by norm_num : (0:ℝ) ≤ 2)
  refine (ha.relax hp.le ?_).continuous_mono (fun _ ht =>
    ((Z_cont s γ hh'.le (hp.trans_le ht.1)).norm.pow 2).continuousWithinAt) ?_
  · unfold localScale
    have hi : 0 ≤ K^2*deg m^2*h*(heightLog E m X)^2 := by positivity
    linarith only [hi]
  · intro y _
    rw [hn]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    unfold z
    linarith only [sq_nonneg (‖Z (basin s γ (X/h)) γ h y‖ -
      ‖∑ j ∈ Finset.range n, Z (outerBand s γ (X/h) j) γ h y‖)]

end Sato
