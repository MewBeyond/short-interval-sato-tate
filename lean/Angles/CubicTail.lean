import Angles.EnvelopeTerms

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

variable {E : Curve} {X H s M : ℝ} {m : ℕ}

theorem cubic_major (hs : s ∈ Icc (0:ℝ) 2) (hp : 0 < M) (hm : 0 < m) :
    cubic s M m * deg m ≤ 6 * M^3 / (m:ℝ)^3 := by
  have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have h2 : 0 < (m:ℝ) := by positivity
  have hs' := hs.1
  have hu : s/m + 1/(m:ℝ)^2 ≤ 3/m := by
    field_simp
    linarith [mul_le_mul_of_nonneg_right hs.2 h2.le]
  have hd : deg m ≤ 2*m := by unfold deg; linarith
  have h3 : ((m:ℝ)/M)^3 ≤ (1+m/M)^3 :=
    pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) 3
  unfold cubic
  refine (mul_le_mul (div_le_div₀ (by positivity) hu (by positivity) h3) hd
    (deg_pos _).le (by positivity)).trans ?_
  exact le_of_eq (by field_simp; ring)

theorem term_major (he : E.Valid) (hx : 3 ≤ X) (hH : 1 ≤ H)
    (hs : s ∈ Icc (0:ℝ) 2) (hp : 0 < M) (hM : M ≤ 32*X)
    (hm : cutoff X < m) (y : ℝ) :
    maximalTerm E X H s M m y ≤ 180*(1/(m:ℝ)^2) * (cutoff X:ℝ) := by
  have hx' : 0 < X := by linarith
  have hm' := (Nat.zero_le _).trans_lt hm
  have hh := ((prefix_elementary he hx hm' hH).2 y).2.2
  have hr := sqrt_le_sqrt hh
  rw [Real.sqrt_sq (by positivity)] at hr
  refine (mul_le_mul (cubic_major hs hp hm') hr (sqrt_nonneg _)
    (by positivity)).trans ?_
  have hg := (pow_le_pow_left₀ hp.le hM 3).trans (index_cut hx)
  have hc : (0:ℝ) < m := by positivity
  have hi : X^2 ≤ m := by
    have ht : X^2 ≤ X^3 := pow_le_pow_right₀ (by linarith) (by decide)
    exact ht.trans ((pow_le_pow_left₀ hx'.le (by linarith : X ≤ 32*X) _).trans
      ((index_cut hx).trans (Nat.cast_le.mpr hm.le)))
  field_simp
  linarith [mul_le_mul hg hi (sq_nonneg X) (by positivity : 0 ≤ (cutoff X:ℝ))]

def finiteEnvelope (E : Curve) (X H s M y : ℝ) :=
  ∑ m ∈ Finset.Icc 1 (cutoff X), maximalTerm E X H s M m y

theorem term_sum (he : E.Valid) (hx : 3 ≤ X) (hH : 1 ≤ H)
    (hs : s ∈ Icc (0:ℝ) 2) (hp : 0 < M) (hM : M ≤ 32*X) (y : ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, maximalTerm E X H s M (i+1) y ≤
      finiteEnvelope E X H s M y + 180 := by
  rw [Finset.range_eq_Ico,Finset.sum_Ico_add' (fun k => maximalTerm E X H s M k y) 0 n 1,
    Finset.Ico_add_one_right_eq_Icc,zero_add]
  by_cases hk : cutoff X ≤ n
  · rw [sum_split hk]
    refine add_le_add_left ?_ _
    refine (Finset.sum_le_sum (fun m hm =>
      term_major he hx hH hs hp hM (Finset.mem_Icc.mp hm).1 y)).trans ?_
    rw [← Finset.sum_mul,← Finset.mul_sum]
    have hj := cut_one hx
    have hk' : 1 ≤ cutoff X := by exact_mod_cast hj
    have hr := (reciprocal_squares hk' hk).trans (sub_le_self _ (by positivity))
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 180)) (by positivity)).trans ?_
    have : 0 < (cutoff X:ℝ) := by linarith
    exact le_of_eq (by field_simp)
  · apply le_add_of_le_of_nonneg _ (by norm_num)
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl (le_of_not_ge hk))
    exact fun i _ _ => maximalTerm_nn _ _ _ hs.1 hp i y

theorem envelope_converges (he : E.Valid) (hx : 3 ≤ X) (hH : 1 ≤ H)
    (hs : s ∈ Icc (0:ℝ) 2) (hp : 0 < M) (hM : M ≤ 32*X) (y : ℝ) :
    Summable (fun n => maximalTerm E X H s M (n+1) y) :=
  summable_of_sum_range_le (fun _ => maximalTerm_nn _ _ _ hs.1 hp _ _)
    (term_sum he hx hH hs hp hM y)

theorem envelope_measurable (he : E.Valid) (hx : 3 ≤ X) (hH : 1 ≤ H)
    (hs : s ∈ Icc (0:ℝ) 2) (hp : 0 < M) (hM : M ≤ 32*X) :
    Measurable (absoluteEnvelope E X H s M) := by
  apply measurable_of_tendsto_metrizable (f := fun n y =>
    ∑ i ∈ Finset.range n, maximalTerm E X H s M (i+1) y)
  · exact fun n => Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (prefix_elementary he hx (Nat.succ_pos i) hH).1.sqrt
  · rw [tendsto_pi_nhds]
    exact fun y => (envelope_converges he hx hH hs hp hM y).hasSum.tendsto_sum_nat

end Sato
