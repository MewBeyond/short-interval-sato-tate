import Angles.Integrated

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

/-- The two local facts needed from the Euler factors. -/
structure Coefficients (E : Curve) (m : ℕ) (w : ℕ → ℝ) : Prop where
  good : ∀ p, E.good p → w p = log (p:ℝ) * character m (E.angle p)
  support : ∀ n, w n ≠ 0 → ∃ p j : ℕ, p.Prime ∧ 0 < j ∧ n = p^j ∧ |w n| ≤ deg m * log (p:ℝ)

/-- A pointwise primitive of the explicit formula. No length or window occurs here.
    A zero with multiplicity is indexed as many times as its multiplicity.
    For the zeta factor the shift starts at two. -/
structure Expansion (m : ℕ) where
  w : ℕ → ℝ
  b : Fin (m+1) → ℝ
  γ : ℕ → ℝ
  trunc : ℕ → Finset ℕ
  intercept : ℝ
  slope : ℝ

structure Expansion.Valid {m : ℕ} (D : Expansion m) (E : Curve) (K : ℝ) : Prop where
  localData : Coefficients E m D.w
  shift : ∀ i, 0 ≤ D.b i
  count : ∀ n, Density E m K (D.trunc n) D.γ
  formula : ∀ x : ℝ, 2 ≤ x →
    Tendsto (fun n => riesz D.w m x + rest D.b (D.trunc n) D.γ x) atTop
      (𝓝 (D.intercept + D.slope*x))

def Analytic (E : Curve) (K : ℝ) : Prop :=
  ∀ m : ℕ, ∃ D : Expansion m, D.Valid E K

def WeakZero (X : ℝ) (F : ℕ → ℝ → ℝ) : Prop :=
  ∀ a d, X ≤ a → a ≤ d → d ≤ 4*X →
    Tendsto (fun n => ∫ y in Icc a d, F n y) atTop (𝓝 0)

def zeroDefect {m : ℕ} (D : Expansion m) (X h : ℝ) (n : ℕ) (y : ℝ) :=
  raw D.w m X h y + model D.b (D.trunc n) D.γ h y

variable {m : ℕ} {D : Expansion m} {E : Curve} {X h K : ℝ}

theorem Expansion.Valid.weak (hd : D.Valid E K) (hx : 3 ≤ X) (hh : 1 ≤ h) (hu : h ≤ X) :
    WeakZero X (zeroDefect D X h) := by
  intro a d ha had hd'
  have he (n : ℕ) : (∫ y in Icc a d, zeroDefect D X h n y) =
      jump (fun x => riesz D.w m x + rest D.b (D.trunc n) D.γ x) h a d := by
    have hi : IntegrableOn (model D.b (D.trunc n) D.γ h) (Icc a d) :=
      ContinuousOn.integrableOn_compact isCompact_Icc fun t ht =>
        (model_cont _ _ _ (by linarith : 0 ≤ h) (show 1 < t by linarith [ht.1])).continuousWithinAt
    unfold zeroDefect
    rw [integral_add (raw_int _ _ _ _ _ _) hi,raw_jump _ _ (by linarith) had (by linarith),
      model_jump _ _ _ (by linarith) had (by linarith)]
    unfold jump
    ring
  simp only [he, jump]
  have ht := ((hd.formula (d+h) (by linarith)).sub (hd.formula d (by linarith))).sub
    ((hd.formula (a+h) (by linarith)).sub (hd.formula a (by linarith)))
  convert ht using 2
  ring

end Sato
