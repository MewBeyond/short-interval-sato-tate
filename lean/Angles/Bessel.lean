import Angles.Orthogonal

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def projection (c : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, c i * tone i x

theorem projection_reg (c : ℕ → ℝ) (n : ℕ) : Regular (projection c n) := by
  have h : Continuous (projection c n) := by
    exact continuous_finset_sum _ fun i _ => continuous_const.mul (tone_ct i)
  exact h.continuousOn

theorem projection_pair {f : ℝ → ℝ} (hf : Regular f) (c : ℕ → ℝ) (n : ℕ) :
    pairing f (projection c n) = ∑ i ∈ Finset.range n, c i * pairing f (tone i) := by
  have hg (i : ℕ) : Regular (fun x => c i * tone i x) :=
    (continuous_const.mul (tone_ct i)).continuousOn
  unfold projection
  rw [pairing_sum _ hf hg]
  exact Finset.sum_congr rfl fun _ _ => pairing_scale _ _ _

theorem pairing_projection_tone (c : ℕ → ℝ) {i n : ℕ} (hi : i ∈ Finset.range n) :
    pairing (projection c n) (tone i) = c i := by
  rw [pairing_symm, projection_pair (tone_reg i)]
  simp only [pairing_tones, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, if_pos hi]

theorem pairing_sub_left {f g h : ℝ → ℝ} (hf : Regular f) (hg : Regular g) (hh : Regular h) :
    pairing (f-g) h = pairing f h - pairing g h := by
  rw [pairing_symm, pairing_sub hh hf hg, pairing_symm h, pairing_symm h]

theorem finite_bessel {f : ℝ → ℝ} (hf : Regular f) (n : ℕ) :
    ∑ i ∈ Finset.range n, (pairing f (tone i)) ^ 2 ≤ pairing f f := by
  let c := fun i => pairing f (tone i)
  let g := projection c n
  have hg : Regular g := projection_reg _ _
  have hh : Regular (f-g) := ContinuousOn.sub hf hg
  have he : pairing f g = ∑ i ∈ Finset.range n, pairing f (tone i)^2 := by
    rw [projection_pair hf c n]
    simp only [c,pow_two]
  have he' : pairing g g = pairing f g := by
    rw [projection_pair hg c n,projection_pair hf c n]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [show pairing g (tone i) = c i from pairing_projection_tone _ hi]
  have h := pairing_nonneg (f-g)
  rw [pairing_sub hh hf hg, pairing_sub_left hf hg hf, pairing_sub_left hf hg hg,
    pairing_symm g f, he',he] at h
  linarith

theorem sine_vanish {f : ℝ → ℝ} (hf : Regular f) :
    Tendsto (fun i => pairing f (tone i)) atTop (𝓝 0) := by
  have h := (summable_of_sum_range_le (f := fun i => pairing f (tone i) ^ 2)
    (fun _ => sq_nonneg _) (finite_bessel hf)).tendsto_atTop_zero.sqrt
  rw [tendsto_zero_iff_abs_tendsto_zero]
  simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,Real.sqrt_zero] using h

end Sato
