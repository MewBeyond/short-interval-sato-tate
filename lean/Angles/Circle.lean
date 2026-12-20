import Angles.Tests
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def reflect (W : ℝ → ℝ) (x : ℝ) : ℝ := W (arccos (cos x))
def oddWave (W : ℝ → ℝ) (x : ℝ) : ℝ := reflect W x * sin x

variable {u v r x : ℝ} {W : ℝ → ℝ}

theorem reflected (W : ℝ → ℝ) (hx : x ∈ Icc (0 : ℝ) π) : reflect W x = W x := by
  rw [reflect, arccos_cos hx.1 hx.2]

theorem wave_periodic (W : ℝ → ℝ) : Function.Periodic (oddWave W) (2*π) := by
  intro t
  rw [oddWave, sin_add_two_pi, reflect, cos_add_two_pi]
  rfl

theorem wave_odd (W : ℝ → ℝ) (x : ℝ) : oddWave W (-x) = -oddWave W x := by
  simp [oddWave, reflect]

theorem reflection_flat (h : Flat W (arccos (cos x))) : Flat (reflect W) x :=
  Filter.EventuallyEq.comp_tendsto h
    ((continuous_arccos.comp continuous_cos).tendsto x)

theorem reflect_smooth (hw : Test W u v r) : Smooth (reflect W) := by
  intro n
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases h₁ : cos t = -1
  · have hl : Flat W (arccos (cos t)) := by rw [h₁, arccos_neg_one]; exact hw.last
    exact contDiffAt_const.congr_of_eventuallyEq (reflection_flat hl)
  by_cases h₂ : cos t = 1
  · have hl : Flat W (arccos (cos t)) := by rw [h₂, arccos_one]; exact hw.first
    exact contDiffAt_const.congr_of_eventuallyEq (reflection_flat hl)
  exact (hw.smooth n).contDiffAt.comp t
    ((contDiffAt_arccos h₁ h₂).comp t contDiff_cos.contDiffAt)

theorem wave_smooth (hw : Test W u v r) : Smooth (oddWave W) :=
  fun n => (reflect_smooth hw n).mul contDiff_sin

theorem wave_jets (hw : Test W u v r) (hx : x = 0 ∨ x = π) (n : ℕ) :
    iteratedDeriv n (oddWave W) x = W x * iteratedDeriv n sin x := by
  have he : arccos (cos x) = x := by rcases hx with rfl | rfl <;> simp
  have hf : Flat W (arccos (cos x)) := by
    rw [he]
    rcases hx with rfl | rfl
    · exact hw.first
    · exact hw.last
  have hl : oddWave W =ᶠ[𝓝 x] fun z => W x * sin z := by
    filter_upwards [show ∀ᶠ z in 𝓝 x, reflect W z = reflect W x from reflection_flat hf] with z hz
    rw [oddWave,hz,reflect,he]
  rw [hl.iteratedDeriv_eq n, iteratedDeriv_const_mul contDiff_sin.contDiffAt]

end Sato
