import Angles.Smooth

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def ramp (c r x : ℝ) : ℝ := smoothTransition (r⁻¹ * (x + -c))

variable {r c d e t : ℝ}

theorem ramp_smooth (c r : ℝ) : Smooth (ramp c r) :=
  fun n => (step_smooth n).comp (contDiff_const.mul (contDiff_id.add contDiff_const))

theorem ramp_mem (c r t : ℝ) : ramp c r t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem ramp_zero (hr : 0 < r) (ht : t ≤ c) : ramp c r t = 0 :=
  smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hr.le) (by linarith))

theorem ramp_one (hr : 0 < r) (ht : c + r ≤ t) : ramp c r t = 1 :=
  smoothTransition.one_of_one_le ((le_inv_mul_iff₀ hr).mpr (by linarith))

theorem ramp_order (hr : 0 < r) (hc : c ≤ d) (t : ℝ) :
    ramp d r t ≤ ramp c r t :=
  smoothTransition.monotone
    (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hr.le))

theorem ramp_flat (hr : 0 < r) (ht : t ∉ Icc c (c+r)) : Flat (ramp c r) t := by
  rcases lt_or_ge t c with h | h
  · apply flat_of_local (a := 0)
    filter_upwards [Iio_mem_nhds h] with x hx
    exact ramp_zero hr (le_of_lt hx)
  · have hi : c+r < t := lt_of_not_ge fun k => ht ⟨h,k⟩
    apply flat_of_local (a := 1)
    filter_upwards [Ioi_mem_nhds hi] with x hx
    exact ramp_one hr (le_of_lt hx)

theorem ramp_jet (c r t : ℝ) (n : ℕ) :
    iteratedDeriv n (ramp c r) t =
    (r⁻¹)^n * iteratedDeriv n smoothTransition (r⁻¹ * (t + -c)) := by
  have ht := iteratedDeriv_comp_add_const n
    (fun z => smoothTransition (r⁻¹ * z)) (-c)
  rw [iteratedDeriv_comp_const_mul (step_smooth n)] at ht
  exact congrFun ht t

structure Piece (W : ℝ → ℝ) (e r : ℝ) : Prop where
  smooth : Smooth W
  first : Flat W 0
  last : Flat W π
  jet : ∀ n : ℕ, 0 < n → ∀ t,
    |iteratedDeriv n W t| ≤ jetBound n * (r⁻¹)^n * hit (band e r) t

theorem constant_piece (e r a : ℝ) (hr : 0 < r) :
    Piece (fun _ => a) e r := by
  refine ⟨fun _ => contDiff_const, flat_const _ _, flat_const _ _, ?_⟩
  intro n hn t
  rw [iter_const _ _ hn, abs_zero]
  have h := jetBound_pos n
  exact mul_nonneg (by positivity) (hit_mem _ _).1

theorem ramp_piece (hr : 0 < r) (hc : 0 < c) (hd : c+r < π)
    (hl : e-2*r ≤ c) (hu : c+r ≤ e+2*r) : Piece (ramp c r) e r := by
  refine ⟨ramp_smooth _ _, ramp_flat hr (by simp [hc.not_ge]),
    ramp_flat hr (by simp [hd.not_ge]), ?_⟩
  intro n hn t
  by_cases ht : t ∈ Icc c (c+r)
  · have hb : t ∈ band e r := ⟨hl.trans ht.1,ht.2.trans hu⟩
    rw [ramp_jet, hit_one hb, mul_one, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (r⁻¹)^n),
      mul_comm (jetBound n)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply jet_bound
    exact ⟨mul_nonneg (by positivity) (by linarith [ht.1]),
      (inv_mul_le_iff₀ hr).mpr (by linarith [ht.2])⟩
  · rw [(ramp_flat hr ht).zero hn,abs_zero]
    have h := jetBound_pos n
    exact mul_nonneg (by positivity) (hit_mem _ _).1

end Sato
