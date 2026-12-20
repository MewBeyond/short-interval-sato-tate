import Angles.CubicTail
import Angles.Cauchy

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

variable {E : Curve} {X H K s M : ℝ}

theorem finite_envelope (he : E.Valid) (hx : 3 ≤ X) (hH : 1 ≤ H) (hu : H ≤ X)
    (hk : 1 ≤ K) (hf : Fixed E X K)
    (hs : 0 ≤ s) (hM : 1 ≤ M) :
    Budget X (2*X) (fun y => finiteEnvelope E X H s M y ^ 2)
      ((6*s*M+40*T X)^2*(50*K*T X^4)) := by
  let v := fun m => cubic s M m * deg m
  let u := Finset.Icc 1 (cutoff X)
  let D := 6*s*M+40*T X
  have hm : 0 < M := by linarith
  have ht := T_pos hx
  have hK : 0 < K := by linarith
  have h0 : 0 ≤ D := by unfold D; positivity
  have hv (m : ℕ) (_ : m ∈ u) : 0 ≤ v m :=
    mul_nonneg (cubic_nn hs hm _) (deg_pos _).le
  have ha : (∑ m ∈ u, v m) ≤ D := cubic_total hx hs hM
  have hB := (Budget.sum u (fun m h =>
    ((real_prefix hx he hk hf (Finset.mem_Icc.mp h).2 hH hu).2.2).scale (hv m h))).scale h0
  rw [← Finset.sum_mul] at hB
  refine (hB.relax (by linarith) ?_).mono ?_ ?_
  · rw [← mul_assoc, sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha h0) (by positivity)
  · exact (Finset.measurable_sum u fun m h =>
      measurable_const.mul (prefix_elementary he hx (Finset.mem_Icc.mp h).1 hH).1.sqrt).pow_const 2
  · intro y _
    refine ⟨sq_nonneg _,?_⟩
    have hi := weighted_cauchy u v (fun m => √(prefixMaximum E X H m y)) hv
    have hn (m : ℕ) (hh : m ∈ u) : 0 ≤ prefixMaximum E X H m y :=
      ((prefix_elementary he hx (Finset.mem_Icc.mp hh).1 hH).2 y).2.1
    have hq : (∑ m ∈ u, v m * √(prefixMaximum E X H m y)^2) =
        ∑ m ∈ u, v m * prefixMaximum E X H m y :=
      Finset.sum_congr rfl fun m hh => by rw [Real.sq_sqrt (hn m hh)]
    rw [hq] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right ha (Finset.sum_nonneg
      (fun m hh => mul_nonneg (hv m hh) (hn m hh))))

theorem absolute_envelope (he : E.Valid) (hx : 3 ≤ X) (hH : 1 ≤ H) (hu : H ≤ X)
    (hk : 1 ≤ K) (hf : Fixed E X K) (hs : s ∈ Icc (0:ℝ) 2) (hM : 1 ≤ M) (hm : M ≤ 32*X) :
    Budget X (2*X) (fun y => absoluteEnvelope E X H s M y ^ 2)
      (2*((6*s*M+40*T X)^2*(50*K*T X^4)+180^2)) := by
  have h0 := zero_lt_one.trans_le hM
  have ha := finite_envelope he hx hH hu hk hf hs.1 hM
  have hb := Budget.const (show 0 ≤ X by linarith) (180^2)
  refine ((ha.add hb).scale (by norm_num : (0:ℝ) ≤ 2)).mono
    ((envelope_measurable he hx hH hs h0 hm).pow_const 2) ?_
  intro y _
  refine ⟨sq_nonneg _,?_⟩
  have hi := (envelope_converges he hx hH hs h0 hm y).tsum_le_of_sum_range_le
    (term_sum he hx hH hs h0 hm y)
  have hn : 0 ≤ absoluteEnvelope E X H s M y :=
    tsum_nonneg fun _ => maximalTerm_nn _ _ _ hs.1 h0 _ _
  exact (pow_le_pow_left₀ hn hi 2).trans (square_pair _ _)

end Sato
