import Angles.Sines
import Angles.Divided

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def expansion (W : ℝ → ℝ) (n : ℕ) (x : ℝ) :=
  ∑ i ∈ Finset.range (n+1), coef W i * character i x

variable {W : ℝ → ℝ} {x : ℝ}

theorem expansion_pair (hw : Smooth W) (n : ℕ) (x : ℝ) :
    expansion W n x = pairing (fun t => W t * sin t) (sineKernel n x) / sin x := by
  have hf : Regular (fun t => W t * sin t) := (hw.con.mul continuous_sin).continuousOn
  rw [expansion, sineKernel, projection_pair hf, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coef_pairing, character, show sin (deg i * x) = tone i x by rfl]
  ring

theorem pairing_eval (hw : Smooth W) (hx : x ∈ Ioo 0 π) (n : ℕ) :
    pairing (fun t => W t * sin t) (sineKernel n x) - W x * sin x =
    tone n x * pairing (quotient W x) (tone (n+1)) -
      tone (n+1) x * pairing (quotient W x) (tone n) := by
  have hf : Regular (fun t => W t * sin t) := (hw.con.mul continuous_sin).continuousOn
  have hg : Regular (fun t => W x * sin t) := (continuous_const.mul continuous_sin).continuousOn
  have hk := kernel_reg n x
  have he : pairing (fun t => W x * sin t) (sineKernel n x) = W x * sin x := by
    rw [pairing_symm, pairing_scale, pairing_symm, kernel_identity]
  have hg' (a : ℝ) (i : ℕ) : Regular (fun t => a * tone i t) :=
    (continuous_const.mul (tone_ct i)).continuousOn
  rw [← he, ← pairing_sub_left hf hg hk, ← pairing_scale, ← pairing_scale,
    ← pairing_sub (quotient_reg hw hx) (hg' _ _) (hg' _ _)]
  apply pairing_congr
  intro t ht
  simp only [Pi.sub_apply]
  rw [← sub_mul, ← quotient_eval W hx ht,mul_assoc (quotient W x t),
    kernel_telescope]
  ring

theorem bounded_tone_limit (a : ℕ → ℕ) (x : ℝ) {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun i => tone (a i) x * b i) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero] at hb ⊢
  apply squeeze_zero (fun i => abs_nonneg _) _ hb
  intro i
  simp only [Function.comp_apply, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)

theorem expansion_limit (hw : Smooth W) (hx : x ∈ Ioo 0 π) :
    Tendsto (fun n => expansion W n x) atTop (𝓝 (W x)) := by
  have ht := sine_vanish (quotient_reg hw hx)
  have ht' : Tendsto (fun i => pairing (quotient W x) (tone (i+1))) atTop (𝓝 0) :=
    ht.comp (tendsto_add_atTop_nat 1)
  have hs := (bounded_tone_limit (fun n => n) x ht').sub
    (bounded_tone_limit (fun n => n+1) x ht)
  simp only [← pairing_eval hw hx, sub_zero] at hs
  have hp := (sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
  have hh := (hs.add_const (W x * sin x)).div_const (sin x)
  simpa only [sub_add_cancel,zero_add,mul_div_cancel_right₀ _ hp,
    expansion_pair hw] using hh

end Sato
