import Angles.Sandwich
import Angles.Prefix

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def levelCost (E : Curve) (X : ℝ) (j : ℕ) (y : ℝ) : ℝ :=
  cost (sixth (width j)) (T X) (cutoff X) (fun m => peak E X m j y)

def charge (z : ℝ) : ℝ := 32768 + 32 * angularC * z

def total (E : Curve) (X y : ℝ) : ℝ := ∑ j ∈ levels X, levelCost E X j y

theorem levelCost_nn (E : Curve) {X : ℝ} (hx : 3 ≤ X) (j : ℕ) (y : ℝ) :
    0 ≤ levelCost E X j y :=
  cost_nn _ (T_one hx) _ (fun _ => peak_nn E X _ j y)

theorem total_nn (E : Curve) {X : ℝ} (hx : 3 ≤ X) (y : ℝ) : 0 ≤ total E X y :=
  Finset.sum_nonneg fun _ _ => levelCost_nn _ hx _ _

theorem charge_nn {z : ℝ} (hz : 0 ≤ z) : 0 ≤ charge z :=
  add_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) angularC_pos.le) hz)

theorem pointwise_level {E : Curve} {X y h u v : ℝ} {I : Set ℝ} {j : ℕ}
    (hx : 3 ≤ X) (he : E.Valid) (hj : j ∈ levels X)
    (hh : width j ≤ h) (hh' : h < 2 * width j) (hi : Window u v I) :
    err E X y h u v I ^ 2 ≤
      charge (levelCost E X j y) * normal (T X) (width j) (edge u v) ^ 2 := by
  let s := edge u v
  let U := sixth (width j)
  let l := sixth (T X)
  let a := √(U*s)
  let R := price l a
  let M := scale U l a
  let F := fun m => peak E X m j y
  have hs : s ∈ Icc 0 2 := edge_mem hi.left hi.order hi.right
  have hu : 1 ≤ U := sixth_one (width_one j)
  have hup := zero_lt_one.trans_le hu
  have hl : 1 ≤ l := sixth_one (T_one hx)
  have ha : 0 ≤ a := sqrt_nonneg _
  have har : a^2 = U*s := sq_sqrt (mul_nonneg hup.le hs.1)
  have hu' : U^6 = width j := sixth_power (width_pos j).le
  have hX := (width_mem (show 1 ≤ X by linarith)).mp hj
  have hM : 1 ≤ M := scale_one _ _ _
  have hMX : M ≤ 32 * X := scale_bound hu hl (hu'.trans_le hX) har hs.2
  have hF : ∀ i, 0 ≤ F i := fun _ => peak_nn _ _ _ _ _
  have hh₀ := (width_pos j).le.trans hh
  apply (sandwich_variance hx he hi hh₀ hM hMX (width_one j) hF
    (fun m _ => prefix_point hx he m j y hh₀ hh')).trans
  have h₁ : (1+s*M)^2 * variance M (cutoff X) F ≤ 16 * R^2 * levelCost E X j y :=
    cost_point (T_one hx) hu ha har hs _ hF
  have hc := angularC_pos
  have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hc.le (width_pos j).le)
  have h₃ := scale_charge (width_one j) (T_one hx) hh'.le ha har
  have hm := zero_lt_one.trans_le hM
  have h₄ := pow_le_pow_left₀ (by positivity :
    0 ≤ h*(64*(s^2*M⁻¹+(M⁻¹)^3))) h₃ 2
  rw [normal_identity (T_pos hx) (width_pos j) hs.1, charge]
  have h₅ : (U^3*R)^2 = width j * R^2 := by rw [mul_pow,← pow_mul,hu']
  change 2 * (angularC * width j * (1+s*M)^2 * variance M (cutoff X) F +
    (h*(64*(s^2*M⁻¹+(M⁻¹)^3)))^2) ≤
    (32768+32*angularC*levelCost E X j y)*(U^3*R)^2
  rw [h₅]
  change _ ≤ (128*(U^3*R))^2 at h₄
  rw [mul_pow (128:ℝ),h₅] at h₄
  linarith only [h₂,h₄]

theorem pointwise_all {X y h u v : ℝ} {E : Curve} {I : Set ℝ}
    (hx : 3 ≤ X) (he : E.Valid) (hh : h ∈ Icc 1 X) (hi : Window u v I) :
    err E X y h u v I ^ 2 ≤ charge (total E X y) * normal (T X) h (edge u v) ^ 2 := by
  obtain ⟨j,hj,hl,hu⟩ := choose_level hh.1 hh.2
  have hs := (edge_mem hi.left hi.order hi.right).1
  have ha : levelCost E X j y ≤ total E X y :=
    Finset.single_le_sum (f := fun k => levelCost E X k y)
      (fun k _ => levelCost_nn E hx k y) hj
  have hb : charge (levelCost E X j y) ≤ charge (total E X y) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left ha
      (mul_nonneg (by norm_num) angularC_pos.le))
  exact (pointwise_level hx he hj hl hu hi).trans
    (mul_le_mul hb (pow_le_pow_left₀ (normal_pos (T_pos hx) (width_pos j) hs).le
      (normal_mono (T_pos hx) (width_pos j) hl hs) 2) (sq_nonneg _) (charge_nn (total_nn _ hx _)))

end Sato
