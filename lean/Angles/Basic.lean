import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Basic

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology

namespace Sato

/-- Data used from a curve over the rationals. -/
structure Curve where
  nonCM : Prop
  conductor : ℕ
  trace : ℕ → ℤ
  angle : ℕ → ℝ

def Curve.good (E : Curve) (p : ℕ) : Prop := p.Prime ∧ ¬ p ∣ E.conductor

structure Curve.Valid (E : Curve) : Prop where
  positive : 0 < E.conductor
  interior : ∀ {p}, E.good p → E.angle p ∈ Ioo 0 π
  hasse : ∀ {p}, E.good p → (E.trace p : ℝ) = 2 * √(p : ℝ) * cos (E.angle p)

structure Region (A X : ℝ) (E : Curve) : Prop where
  power : 0 < A
  large : 3 ≤ X
  valid : E.Valid
  ordinary : E.nonCM
  size : (E.conductor : ℝ) ≤ X ^ A

structure Window (u v : ℝ) (I : Set ℝ) : Prop where
  left : 0 ≤ u
  order : u ≤ v
  right : v ≤ π
  inner : Ioo u v ⊆ I
  outer : I ⊆ Icc u v

def edge (u v : ℝ) : ℝ := sin u + sin v

def mass (u v : ℝ) : ℝ := (2 / π) * ∫ x in u..v, sin x ^ 2

def hit (I : Set ℝ) : ℝ → ℝ := I.indicator (fun _ => 1)

def deg (m : ℕ) : ℝ := (m : ℝ) + 1

def character (m : ℕ) (x : ℝ) : ℝ := sin (deg m * x) / sin x

def coef (W : ℝ → ℝ) (m : ℕ) : ℝ :=
  (2 / π) * ∫ x in (0 : ℝ)..π, W x * (sin x * sin (deg m * x))

def T (X : ℝ) : ℝ := log (2 * X)
def cutoff (X : ℝ) : ℕ := ⌈(32 * X) ^ 3⌉₊
def pool (E : Curve) (X : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (⌊5 * X⌋₊ + 1)).filter E.good

def primes (E : Curve) (X y h : ℝ) : Finset ℕ :=
  (pool E X).filter (fun p => y < (p : ℝ) ∧ (p : ℝ) ≤ y + h)

def P (E : Curve) (X y h : ℝ) (W : ℝ → ℝ) : ℝ :=
  ∑ p ∈ primes E X y h, log (p : ℝ) * W (E.angle p)

def S (E : Curve) (X y h : ℝ) (m : ℕ) : ℝ :=
  P E X y h (character m) - (if m = 0 then h else 0)

def err (E : Curve) (X y h : ℝ) (u v : ℝ) (I : Set ℝ) : ℝ :=
  P E X y h (hit I) - h * mass u v

theorem T_one {X : ℝ} (hx : 3 ≤ X) : 1 ≤ T X := by
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^2) (show (2:ℝ)^2 ≤ 2*X by linarith)
  rw [log_pow] at h
  norm_num at h
  unfold T
  linarith [Real.log_two_gt_d9]

theorem T_pos {X : ℝ} (hx : 3 ≤ X) : 0 < T X := lt_of_lt_of_le zero_lt_one (T_one hx)

theorem deg_one (m : ℕ) : 1 ≤ deg m := by
  unfold deg
  simp

theorem deg_pos (m : ℕ) : 0 < deg m := lt_of_lt_of_le zero_lt_one (deg_one m)

theorem edge_mem {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) (hp : v ≤ π) :
    edge u v ∈ Icc (0 : ℝ) 2 := by
  exact ⟨add_nonneg (sin_nonneg_of_nonneg_of_le_pi hu (hv.trans hp))
    (sin_nonneg_of_nonneg_of_le_pi (hu.trans hv) hp),
    by unfold edge; linarith [sin_le_one u, sin_le_one v]⟩

theorem hit_one {I : Set ℝ} {x : ℝ} (h : x ∈ I) : hit I x = 1 := by
  simp [hit, h]

theorem hit_zero {I : Set ℝ} {x : ℝ} (h : x ∉ I) : hit I x = 0 := by
  simp [hit, h]

theorem hit_mem (I : Set ℝ) (x : ℝ) : hit I x ∈ Icc (0 : ℝ) 1 := by
  by_cases h : x ∈ I
  · simp [hit_one h]
  · simp [hit_zero h]

end Sato
