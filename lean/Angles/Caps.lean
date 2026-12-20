import Angles.Mass

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

/-- True is the positive sign, false the negative sign. -/
def orient (b : Bool) (x : ℝ) : ℝ := if b then x else -x
def distance (b : Bool) (x : ℝ) : ℝ := if b then x else π-x
def front (b : Bool) (δ : ℝ) : ℝ := if b then 0 else π-δ
def back (b : Bool) (δ : ℝ) : ℝ := if b then δ else π
def cap (b : Bool) (δ : ℝ) := Icc (front b δ) (back b δ)

theorem cap_bounds (b : Bool) {δ : ℝ} (hδ : 0 ≤ δ) (hd : δ ≤ π) :
    0 ≤ front b δ ∧ front b δ ≤ back b δ ∧ back b δ ≤ π := by
  cases b <;> simp only [front,back,Bool.false_eq_true,↓reduceIte] <;> exact ⟨by linarith, by linarith, by linarith⟩

theorem cap_window (b : Bool) {δ : ℝ} (hδ : 0 ≤ δ) (hd : δ ≤ π) :
    Window (front b δ) (back b δ) (cap b δ) := by
  obtain ⟨a,c,e⟩ := cap_bounds b hδ hd
  exact ⟨a,c,e,Ioo_subset_Icc_self,Subset.rfl⟩

theorem cap_length (b : Bool) (δ : ℝ) : back b δ - front b δ = δ := by
  cases b <;> simp [front,back]

theorem cap_edge (b : Bool) (δ : ℝ) : edge (front b δ) (back b δ) = sin δ := by
  cases b <;> simp [front,back,edge,sin_pi_sub]

theorem cap_mass (b : Bool) (δ : ℝ) : mass (front b δ) (back b δ) = mass 0 δ := by
  cases b
  · simp only [mass,front,back,Bool.false_eq_true,↓reduceIte,integral_sin_sq,
      sin_pi,sin_pi_sub,cos_pi_sub,sin_zero]
    ring
  · rfl

theorem cap_self {t : ℝ} (b : Bool) (ht : t ∈ Ioo 0 π) :
    distance b t ∈ Ioo 0 π := by
  cases b <;> simp [distance] <;> constructor <;> linarith [ht.1,ht.2]

theorem cap_angle {b : Bool} {t δ : ℝ} (ht : t ∈ cap b δ) :
    distance b t ≤ δ := by
  cases b <;> simp [distance,cap,front,back] at ht ⊢ <;> linarith [ht.1,ht.2]

theorem cap_inclusion (b : Bool) {d e : ℝ} (h : d ≤ e) :
    cap b d ⊆ cap b e := by
  apply Icc_subset_Icc <;> cases b <;> simp [front, back, h]
  linarith

theorem sign_cos (b : Bool) (x y : ℝ) :
    orient b (y * cos x) = y * cos (distance b x) := by
  cases b <;> simp [distance,orient,cos_pi_sub]

theorem sin_half {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x/2 ≤ sin x :=
  le_trans (by linarith [mul_le_mul_of_nonneg_right normal_range.1 h0])
    (mul_le_sin h0 (by linarith [pi_gt_three]))

theorem sharp_cos {x : ℝ} (h0 : 0 ≤ x) : 1-cos x ≤ x^2/2 := by
  have ha := Real.abs_sin_le_abs (x := x/2)
  rw [abs_of_nonneg (by positivity : 0 ≤ x/2)] at ha
  have h := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at h
  have hh := Real.cos_two_mul' (x/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
  nlinarith only [h,hh,sin_sq_add_cos_sq (x/2)]

theorem cubic_mass (b : Bool) {δ : ℝ} (hδ : 0 ≤ δ) (hd : δ ≤ 1) :
    δ ^ 3 / (6*π) ≤ mass (front b δ) (back b δ) ∧
    mass (front b δ) (back b δ) ≤ 2 * δ ^ 3 / (3*π) := by
  rw [cap_mass, mass]
  have hi : IntervalIntegrable (fun t : ℝ => t^2) volume 0 δ :=
    (continuous_id'.pow 2).intervalIntegrable _ _
  have hs : IntervalIntegrable (fun t => sin t ^ 2) volume 0 δ :=
    (continuous_sin.pow 2).intervalIntegrable _ _
  have hh : (∫ t in (0:ℝ)..δ, t^2) = δ^3/3 := by rw [integral_pow]; norm_num
  constructor
  · have hl := intervalIntegral.integral_mono_on hδ (hi.const_mul (1/4:ℝ)) hs
      (fun t ht => by
        nlinarith only [pow_le_pow_left₀ (div_nonneg ht.1 (by norm_num)) (sin_half ht.1 (ht.2.trans hd)) 2])
    rw [intervalIntegral.integral_const_mul, hh] at hl
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hl (by positivity))
  · have hu := intervalIntegral.integral_mono_on hδ hs hi
      (fun t ht => pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi ht.1
        (by linarith [ht.2,pi_gt_three])) (sin_le ht.1) 2)
    rw [hh] at hu
    exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans (le_of_eq (by ring))

end Sato
