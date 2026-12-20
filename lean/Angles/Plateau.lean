import Angles.CapTests

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

variable {X r : ℝ}

theorem plateau_sine (hr : Radius X r) {b : Bool} {t : ℝ}
    (ht : t ∈ Icc (front b (8*r)+2*r) (back b (8*r)-2*r)) : r ≤ sin t := by
  have hl : 2*r ≤ distance b t ∧ distance b t ≤ 6*r := by
    cases b <;> simp [front,back,distance] at ht ⊢ <;>
      constructor <;> linarith [ht.1,ht.2]
  have hs : sin (distance b t) = sin t := by cases b <;> simp [distance,sin_pi_sub]
  have ha := sin_half (x := distance b t) (by linarith [hl.1,hr.pos]) (by linarith [hl.2,hr.small])
  linarith [hl.1]

theorem lower_mass (hr : Radius X r) (b : Bool) :
    2*r^3 ≤ coef (lowerCap b r) 0 := by
  let l := front b (8*r)+2*r
  let u := back b (8*r)-2*r
  let f := fun t => lowerCap b r t * sin t ^ 2
  have he : u-l = 4*r := by unfold u l; linarith [cap_length b (8*r)]
  have h₀ := hr.pos
  obtain ⟨hl,_,hu⟩ := cap_bounds b (show 0 ≤ 8*r by positivity) (by linarith [hr.small,pi_gt_three])
  have hi : Icc l u ⊆ Icc 0 π :=
    Icc_subset_Icc (by unfold l; linarith) (by unfold u; linarith)
  have hint : IntegrableOn f (Icc (0:ℝ) π) :=
    ((hr.lower b).smooth.con.mul (continuous_sin.pow 2)).integrableOn_Icc
  have hp : (∫ _ in Icc l u, r^2) ≤ ∫ t in Icc l u, f t := by
    refine setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne) (hint.mono_set hi)
      measurableSet_Icc fun t ht => ?_
    dsimp only [f]
    rw [cap_plateau h₀ ht,one_mul]
    exact pow_le_pow_left₀ h₀.le (plateau_sine hr ht) _
  rw [setIntegral_const,volume_real_Icc,he,max_eq_left (by positivity),smul_eq_mul] at hp
  have ha : ∀ t, 0 ≤ f t := fun t => mul_nonneg ((hr.lower b).range t).1 (sq_nonneg _)
  have hb := hp.trans (setIntegral_mono_set hint (Eventually.of_forall ha)
    (Eventually.of_forall fun _ => @hi _))
  rw [coef_mass]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul normal_range.1 hb (by positivity) (by positivity))

theorem cap_upper_cubic (b : Bool) {δ : ℝ} (h : 0 ≤ δ) (h' : δ ≤ π) :
    mass (front b δ) (back b δ) ≤ δ^3 := by
  rw [cap_mass, mass]
  have hu := intervalIntegral.integral_mono_on (μ := volume) h
    ((continuous_sin.pow 2).intervalIntegrable _ _)
    ((continuous_id'.pow 2).intervalIntegrable _ _)
    (fun x hx => pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi hx.1
      (hx.2.trans h')) (sin_le hx.1) 2)
  have hi : (∫ t in (0:ℝ)..δ, t^2) = δ^3/3 := by rw [integral_pow]; norm_num
  rw [hi] at hu
  exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2/π)).trans
    ((mul_le_of_le_one_left (by positivity) normal_range.2).trans (by linarith [pow_nonneg h 3]))

theorem upper_mass (hr : Radius X r) (b : Bool) :
    coef (upperCap b r) 0 ≤ 22000*r^3 := by
  have hp := hr.pos
  have h : 0 ≤ 16*r := by positivity
  have h' : 16*r ≤ π := by linarith [pi_gt_three,hr.small]
  obtain ⟨a,c,d⟩ := cap_bounds b h h'
  have hm := (abs_le.mp (mass_error (hr.upper b) a c d hr.pos)).2
  rw [cap_edge] at hm
  have he := pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi h h') (sin_le h) 2
  linarith only [hm,cap_upper_cubic b h h',mul_le_mul_of_nonneg_right he hp.le,
    show 0 ≤ r^3 by positivity]

end Sato
