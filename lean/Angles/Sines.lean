import Angles.Bessel

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def sineKernel (n : ℕ) (x : ℝ) : ℝ → ℝ := projection (fun i => tone i x) (n+1)

theorem kernel_reg (n : ℕ) (x : ℝ) : Regular (sineKernel n x) := projection_reg _ _

theorem kernel_identity (n : ℕ) (x : ℝ) :
    pairing sin (sineKernel n x) = sin x := by
  rw [pairing_symm]
  have h := pairing_projection_tone (fun i => tone i x)
    (Finset.mem_range.mpr (Nat.zero_lt_succ n))
  simpa only [tone_zero,sineKernel] using h

theorem tone_two (x : ℝ) : tone 1 x = 2 * cos x * tone 0 x := by
  rw [tone_zero, tone, deg]
  push_cast
  rw [add_mul, one_mul, sin_add]
  ring

theorem recurrence (n : ℕ) (x : ℝ) :
    tone (n+2) x = 2 * cos x * tone (n+1) x - tone n x := by
  have h₁ : deg (n+2) * x = deg (n+1) * x + x := by unfold deg; push_cast; ring
  have h₂ : deg n * x = deg (n+1) * x - x := by unfold deg; push_cast; ring
  unfold tone
  rw [h₁,h₂,sin_add,sin_sub]
  ring

theorem kernel_telescope (n : ℕ) (x t : ℝ) :
    2 * (cos t - cos x) * sineKernel n x t =
    tone (n+1) t * tone n x - tone n t * tone (n+1) x := by
  induction n with
  | zero =>
    rw [tone_two t, tone_two x]
    simp [sineKernel, projection]
    ring
  | succ n ih =>
    have he : sineKernel (n+1) x t = sineKernel n x t + tone (n+1) x * tone (n+1) t :=
      Finset.sum_range_succ _ _
    rw [he, mul_add, ih, recurrence n t, recurrence n x]
    ring

end Sato
