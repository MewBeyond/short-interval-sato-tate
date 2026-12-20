import Angles.Primary
import Angles.Maximum
import Angles.Near
import Angles.Gaps

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

/-- Common absolute count constant. The shift list and the explicit formula are
    degree specific. The degree-zero instance represents the zeta function. -/
def DegreeInput (E : Curve) (K : ℝ) (m : ℕ) : Prop := ∃ D : Expansion m, D.Valid E K

variable {E : Curve} {A X K : ℝ}

theorem all_degrees (hz : DegreeInput E K 0) (hp : ∀ m : ℕ, 1 ≤ m → DegreeInput E K m) :
    Analytic E K := by
  intro m
  cases m with
  | zero => exact hz
  | succ m => exact hp _ (Nat.succ_pos m)

theorem theorem1 (hr : Region A X E) (hk : 0 ≤ K) (hd : Analytic E K) :
    Maximum E X (normal (T X)) (maxC (selbergC A K)) ∧
    Maximum E X plain (maxC (selbergC A K) * T X^(5/2:ℝ)) ∧
    Maximum E X plain (maxC (selbergC A K) * T X^10) := by
  have hs := analytic_fixed hr hk hd
  have hc := selbergC_one hr.power K
  exact ⟨maximal_discrepancy hr.large hr.valid hc hs,
    common_discrepancy hr.large hr.valid hc hs,original_maximum hr.large hr.valid hc hs⟩

theorem theorem2 (hr : Region A X E) (hk : 0 ≤ K) (hd : Analytic E K) :
    near E X (exceptionalC (selbergC A K)) ∧
    initialNear E X (exceptionalC (selbergC A K)) := by
  have hs := analytic_fixed hr hk hd
  have hu := simultaneous_near hr.large hr.valid (selbergC_one hr.power K) hs
  exact ⟨hu,near_original hr.large hu⟩

theorem theorem3 (hr : Region A X E) (hk : 0 ≤ K) (hd : Analytic E K) (b : Bool) :
    gapSum E X b ≤ gapC (selbergC A K) * X * T X^3 ∧
    gapSum E X b ≤ gapC (selbergC A K) * X * T X^5 := by
  have hs := analytic_fixed hr hk hd
  have hc := selbergC_one hr.power K
  exact ⟨squared_gaps hr.large hr.valid hc hs b,
    original_gaps hr.large hr.valid hc hs b⟩

end Sato
