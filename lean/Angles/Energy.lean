import Angles.Pairing

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

variable {m : ℕ} {X h B : ℝ} {w : ℕ → ℝ} {M : ℕ → ℝ → ℝ}

theorem weak_energy (hx : 0 ≤ X)
    (hw : WeakZero X (fun n y => raw w m X h y + M n y))
    (hi : ∀ n, IntegrableOn (M n) (Icc X (4*X)))
    (hb : ∀ n, Budget X (4*X) (fun y => M n y ^ 2) B) :
    Budget X (4*X) (fun y => raw w m X h y ^ 2) B := by
  let F := fun n y => raw w m X h y + M n y
  have hr := raw_int w m X h X (4*X)
  have hF (n : ℕ) : IntegrableOn (F n) (Icc X (4*X)) := hr.add (hi n)
  have hsq : IntegrableOn (fun y => raw w m X h y ^ 2) (Icc X (4*X)) := by
    simpa only [sq] using raw_mul_int w m hr h
  refine ⟨hsq,?_⟩
  have ht := ((hw.pair w m hx hF h).const_mul 2).const_add (X*B)
  simp only [mul_zero,add_zero] at ht
  apply ge_of_tendsto ht
  refine Eventually.of_forall fun n => ?_
  have hp := (raw_mul_int w m (hF n) h).const_mul (2:ℝ)
  have hh : (∫ y in Icc X (4*X), raw w m X h y ^ 2) ≤
      ∫ y in Icc X (4*X), M n y ^ 2 + 2*(raw w m X h y * F n y) := by
    refine setIntegral_mono_on hsq ((hb n).int.add hp) measurableSet_Icc ?_
    intro y _
    unfold F
    linarith only [sq_nonneg (raw w m X h y + M n y)]
  rw [integral_add (hb n).int hp,integral_const_mul] at hh
  exact hh.trans (add_le_add_right (hb n).bound _)

theorem Budget.const_four (hx : 0 ≤ X) (a : ℝ) :
    Budget X (4*X) (fun _ => a) (3*a) := by
  refine ⟨integrableOn_const measure_Icc_lt_top.ne,?_⟩
  rw [setIntegral_const,volume_real_Icc,max_eq_left (by linarith),smul_eq_mul]
  exact le_of_eq (by ring)

def rawC (K : ℝ) := 208000000*K^2 + 24

variable {E : Curve} {K : ℝ} {D : Expansion m}

theorem model_budget (he : E.Valid) (hx : 3 ≤ X) (hk : 0 ≤ K) (hh : 1 ≤ h)
    (hu : h ≤ X) (hd : D.Valid E K) (n : ℕ) :
    Budget X (4*X) (fun y => model D.b (D.trunc n) D.γ h y ^ 2)
      (rawC K * deg m^2*h*(heightLog E m X)^2) := by
  have hp : 0 ≤ X := by linarith
  have hh' : 0 ≤ h := by linarith
  have hz := zero_budget he hx hk hh hu (hd.count n)
  have hr := Budget.const_four hp ((2*deg m)^2)
  have ha := (hz.add hr).scale (by norm_num : (0:ℝ) ≤ 2)
  refine (ha.relax hp ?_).continuous_mono (fun y hy => ((model_cont _ _ _ hh'
    (by linarith [hy.1] : 1 < y)).pow 2).continuousWithinAt) ?_
  · have ht := (T_one hx).trans (T_height he hx m)
    have hlo := one_le_mul_of_one_le_of_one_le hh (one_le_pow₀ ht (n := 2))
    unfold rawC
    linarith only [mul_le_mul_of_nonneg_left hlo (sq_nonneg (deg m))]
  · intro y hy
    have hr' := res_bound D.b hd.shift (hx.trans hy.1) hh' (hu.trans hy.1)
    have hz' := Complex.abs_re_le_norm (Z (D.trunc n) D.γ h y)
    have hi := pow_le_pow_left₀ (abs_nonneg _) hr' 2
    have hj := pow_le_pow_left₀ (abs_nonneg _) hz' 2
    rw [sq_abs] at hi hj
    unfold model
    linarith only [hi,hj,sq_nonneg ((Z (D.trunc n) D.γ h y).re-residue D.b h y)]

theorem raw_budget (he : E.Valid) (hx : 3 ≤ X) (hk : 0 ≤ K) (hh : 1 ≤ h)
    (hu : h ≤ X) (hd : D.Valid E K) :
    Budget X (4*X) (fun y => raw D.w m X h y ^ 2)
      (rawC K * deg m^2*h*(heightLog E m X)^2) := by
  exact weak_energy (M := fun n => model D.b (D.trunc n) D.γ h) (by linarith)
    (hd.weak hx hh hu) (fun _ => ContinuousOn.integrableOn_compact isCompact_Icc
      fun y hy => (model_cont _ _ _ (by linarith : 0 ≤ h)
        (show 1 < y by linarith [hy.1])).continuousWithinAt)
    (model_budget he hx hk hh hu hd)

end Sato
