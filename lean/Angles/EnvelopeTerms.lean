import Angles.CubicDecay
import Angles.Transfer
import Angles.RealPrefix

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def maximalTerm (E : Curve) (X H s M : ℝ) (m : ℕ) (y : ℝ) :=
  cubic s M m * deg m * √(prefixMaximum E X H m y)

def absoluteEnvelope (E : Curve) (X H s M y : ℝ) :=
  ∑' i : ℕ, maximalTerm E X H s M (i+1) y

variable {E : Curve} {X H s M : ℝ} {m : ℕ}

theorem positive_prime_bound (he : E.Valid) (hx : 3 ≤ X) (hm : 0 < m) (y h : ℝ) :
    |S E X y h m| ≤ 30 * X^2 * deg m := by
  rw [S,if_neg hm.ne',sub_zero,P]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hh (p : ℕ) (hp : p ∈ primes E X y h) :
      |log (p:ℝ) * character m (E.angle p)| ≤ log (p:ℝ) * deg m := by
    have hg := (prime_data hp).1
    rw [abs_mul,abs_of_pos (log_pos_good hg)]
    exact mul_le_mul_of_nonneg_left (character_bound _ (he.interior hg)) (log_pos_good hg).le
  refine (Finset.sum_le_sum hh).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (prime_mass E y h hx) (deg_pos _).le

theorem prefix_elementary (he : E.Valid) (hx : 3 ≤ X) (hm : 0 < m) (hH : 1 ≤ H) :
    Measurable (prefixMaximum E X H m) ∧ ∀ y,
    BddAbove (prefixValues E X H m y) ∧
    prefixMaximum E X H m y ∈ Icc (0:ℝ) ((30*X^2)^2) := by
  have h0 := zero_lt_one.trans_le hH
  have hd := deg_pos m
  have n (y : ℝ) : (prefixValues E X H m y).Nonempty :=
    ⟨_,1,⟨le_rfl,hH⟩,rfl⟩
  have h (y v : ℝ) (hv : v ∈ prefixValues E X H m y) : v ≤ (30*X^2)^2 := by
    obtain ⟨t,_,rfl⟩ := hv
    rw [div_le_iff₀ (by positivity)]
    have ht := pow_le_pow_left₀ (abs_nonneg _) (positive_prime_bound he hx hm y t) 2
    rw [sq_abs,mul_pow] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (sq_nonneg _) hH)
      (sq_nonneg _))
  have b (y : ℝ) : BddAbove (prefixValues E X H m y) := ⟨_,h y⟩
  refine ⟨?_,fun y => ⟨b y,?_,csSup_le (n y) (h y)⟩⟩
  · apply moving_sup_measurable b n
    rintro y v ⟨h',hh,rfl⟩
    filter_upwards [P_right E X y h' (character m)] with x e
    exact ⟨h',hh,by simp only [S,e]⟩
  · exact le_trans (div_nonneg (sq_nonneg (S E X y 1 m)) (by positivity))
      (le_csSup (b y) ⟨1,⟨le_rfl,hH⟩,rfl⟩)

theorem maximalTerm_nn (E : Curve) (X H : ℝ) (hs : 0 ≤ s) (hp : 0 < M)
    (m : ℕ) (y : ℝ) : 0 ≤ maximalTerm E X H s M m y :=
  mul_nonneg (mul_nonneg (cubic_nn hs hp _) (deg_pos _).le) (sqrt_nonneg _)

theorem prefix_dominates (he : E.Valid) (hx : 3 ≤ X) (hm : 0 < m) (hH : 1 ≤ H)
    (hs : 0 ≤ s) (hp : 0 < M) {h : ℝ} (hh : h ∈ Icc 1 H) (y : ℝ) :
    cubic s M m * |S E X y h m| / √H ≤ maximalTerm E X H s M m y := by
  have h0 := zero_lt_one.trans_le hH
  have hd := deg_pos m
  have hu : S E X y h m ^ 2 / (deg m ^ 2 * H) ≤ prefixMaximum E X H m y :=
    le_csSup ((prefix_elementary he hx hm hH).2 y).1 ⟨h,hh,rfl⟩
  have hh' := sqrt_le_sqrt hu
  rw [sqrt_div (sq_nonneg _),sqrt_sq_eq_abs,sqrt_mul (sq_nonneg _),sqrt_sq hd.le] at hh'
  have hf := mul_le_mul_of_nonneg_left hh' (mul_nonneg (cubic_nn hs hp m) hd.le)
  refine le_trans (le_of_eq ?_) hf
  field_simp

end Sato
