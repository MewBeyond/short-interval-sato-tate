import Angles.Parts

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

theorem product_jet1 {f g : ℝ → ℝ} (hf : Smooth f) (hg : Smooth g) :
    iteratedDeriv 1 (fun t => f t * g t) = fun x =>
      iteratedDeriv 0 f x * iteratedDeriv 1 g x +
      iteratedDeriv 1 f x * iteratedDeriv 0 g x := by
  rw [iteratedDeriv_succ, iteratedDeriv_zero]
  funext x
  have h := (jet_deriv hf 0 x).mul (jet_deriv hg 0 x)
  exact h.deriv.trans (by ring)

theorem product_jet2 {f g : ℝ → ℝ} (hf : Smooth f) (hg : Smooth g) :
    iteratedDeriv 2 (fun t => f t * g t) = fun x =>
      iteratedDeriv 0 f x * iteratedDeriv 2 g x +
      2 * iteratedDeriv 1 f x * iteratedDeriv 1 g x +
      iteratedDeriv 2 f x * iteratedDeriv 0 g x := by
  rw [iteratedDeriv_succ, product_jet1 hf hg]
  funext x
  have h := ((jet_deriv hf 0 x).mul (jet_deriv hg 1 x)).add
    ((jet_deriv hf 1 x).mul (jet_deriv hg 0 x))
  exact h.deriv.trans (by ring)

theorem product_jet3 {f g : ℝ → ℝ} (hf : Smooth f) (hg : Smooth g) :
    iteratedDeriv 3 (fun t => f t * g t) = fun x =>
      iteratedDeriv 0 f x * iteratedDeriv 3 g x +
      3 * iteratedDeriv 1 f x * iteratedDeriv 2 g x +
      3 * iteratedDeriv 2 f x * iteratedDeriv 1 g x +
      iteratedDeriv 3 f x * iteratedDeriv 0 g x := by
  rw [iteratedDeriv_succ, product_jet2 hf hg]
  funext x
  have h := (((jet_deriv hf 0 x).mul (jet_deriv hg 2 x)).add
    (((jet_deriv hf 1 x).const_mul (2:ℝ)).mul (jet_deriv hg 1 x))).add
    ((jet_deriv hf 2 x).mul (jet_deriv hg 0 x))
  exact h.deriv.trans (by ring)

theorem product_jet4 {f g : ℝ → ℝ} (hf : Smooth f) (hg : Smooth g) :
    iteratedDeriv 4 (fun t => f t * g t) = fun x =>
      iteratedDeriv 0 f x * iteratedDeriv 4 g x +
      4 * iteratedDeriv 1 f x * iteratedDeriv 3 g x +
      6 * iteratedDeriv 2 f x * iteratedDeriv 2 g x +
      4 * iteratedDeriv 3 f x * iteratedDeriv 1 g x +
      iteratedDeriv 4 f x * iteratedDeriv 0 g x := by
  rw [iteratedDeriv_succ, product_jet3 hf hg]
  funext x
  have h := ((((jet_deriv hf 0 x).mul (jet_deriv hg 3 x)).add
    (((jet_deriv hf 1 x).const_mul (3:ℝ)).mul (jet_deriv hg 2 x))).add
    (((jet_deriv hf 2 x).const_mul (3:ℝ)).mul (jet_deriv hg 1 x))).add
    ((jet_deriv hf 3 x).mul (jet_deriv hg 0 x))
  exact h.deriv.trans (by ring)

theorem product_jet5 {f g : ℝ → ℝ} (hf : Smooth f) (hg : Smooth g) :
    iteratedDeriv 5 (fun t => f t * g t) = fun x =>
      iteratedDeriv 0 f x * iteratedDeriv 5 g x +
      5 * iteratedDeriv 1 f x * iteratedDeriv 4 g x +
      10 * iteratedDeriv 2 f x * iteratedDeriv 3 g x +
      10 * iteratedDeriv 3 f x * iteratedDeriv 2 g x +
      5 * iteratedDeriv 4 f x * iteratedDeriv 1 g x +
      iteratedDeriv 5 f x * iteratedDeriv 0 g x := by
  rw [iteratedDeriv_succ, product_jet4 hf hg]
  funext x
  have h := (((((jet_deriv hf 0 x).mul (jet_deriv hg 4 x)).add
    (((jet_deriv hf 1 x).const_mul (4:ℝ)).mul (jet_deriv hg 3 x))).add
    (((jet_deriv hf 2 x).const_mul (6:ℝ)).mul (jet_deriv hg 2 x))).add
    (((jet_deriv hf 3 x).const_mul (4:ℝ)).mul (jet_deriv hg 1 x))).add
    ((jet_deriv hf 4 x).mul (jet_deriv hg 0 x))
  exact h.deriv.trans (by ring)

theorem fifth_formula {W : ℝ → ℝ} (hw : Smooth W) (t : ℝ) :
    iteratedDeriv 5 (fun t => W t * sin t) t =
    ∑ i ∈ Finset.range 6, (Nat.choose 5 i : ℝ) *
      iteratedDeriv i W t * iteratedDeriv (5-i) sin t := by
  rw [product_jet5 hw (fun _ => contDiff_sin)]
  norm_num [Finset.sum_range_succ, Nat.choose]

end Sato
