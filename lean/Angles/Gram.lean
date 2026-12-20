import Angles.Phase

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

open scoped ComplexConjugate

def packet (s : Finset ℕ) (γ : ℕ → ℝ) (c : ℕ → ℂ) (t : ℝ) :=
  ∑ i ∈ s, c i * phase (γ i) t

variable (s : Finset ℕ) (γ : ℕ → ℝ) (c : ℕ → ℂ)

theorem packet_cont : Continuous (packet s γ c) :=
  continuous_finset_sum _ (fun _ _ => continuous_const.mul (phase_cont _))

theorem packet_sq (t : ℝ) :
    (↑(‖packet s γ c t‖ ^ 2) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, (c i * conj (c j)) * phase (γ i - γ j) t := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,packet,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul,← phase_pair]
  ring

theorem packet_shift (u : ℝ) :
    (↑(∫ t in (0:ℝ)..3, ‖packet s γ c (u+t)‖ ^ 2) : ℂ) =
    ∑ i ∈ s, ∑ j ∈ s, (c i * conj (c j) * phInt (γ i-γ j) 0 3) *
      phase (γ i-γ j) u := by
  have hc (i j : ℕ) : Continuous (fun t => c i * conj (c j) * phase (γ i-γ j) (u+t)) :=
    continuous_const.mul ((phase_cont _).comp (continuous_const.add continuous_id'))
  rw [← intervalIntegral.integral_ofReal]
  simp only [packet_sq]
  rw [intervalIntegral.integral_finset_sum (s := s)
    (fun i _ => (continuous_finset_sum s (fun j _ => hc i j)).intervalIntegrable 0 3)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finset_sum (fun j _ => (hc i j).intervalIntegrable 0 3)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [phase_add,intervalIntegral.integral_const_mul, phInt]
  ring

def innerGram (u : ℝ) := ∫ t in (0:ℝ)..3, ‖packet s γ c (u+t)‖^2

def entry (i j : ℕ) := c i * conj (c j) * phInt (γ i-γ j) 0 3

theorem innerGram_cont : Continuous (innerGram s γ c) := by
  have he : innerGram s γ c = fun u =>
      (∑ i ∈ s, ∑ j ∈ s, entry γ c i j * phase (γ i-γ j) u).re := by
    ext u
    unfold innerGram entry
    rw [← packet_shift,Complex.ofReal_re]
  rw [he]
  exact Complex.continuous_re.comp (continuous_finset_sum s fun _ _ =>
    continuous_finset_sum s fun _ _ => continuous_const.mul (phase_cont _))

theorem doubleGram :
    (↑(∫ u in (-1:ℝ)..0, innerGram s γ c u) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, entry γ c i j * phInt (γ i-γ j) (-1) 0 := by
  have hc (i j : ℕ) : Continuous (fun t => entry γ c i j * phase (γ i-γ j) t) :=
    continuous_const.mul (phase_cont _)
  rw [← intervalIntegral.integral_ofReal]
  simp only [innerGram,packet_shift]
  unfold entry at hc ⊢
  rw [intervalIntegral.integral_finset_sum (s := s)
    (fun i _ => (continuous_finset_sum s (fun j _ => hc i j)).intervalIntegrable (-1) 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finset_sum (fun j _ => (hc i j).intervalIntegrable (-1) 0)]
  simp only [intervalIntegral.integral_const_mul,phInt]

end Sato
