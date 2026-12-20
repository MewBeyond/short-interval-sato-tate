import Angles.Pointwise
import Angles.Right

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

/-- The family whose pointwise supremum is integrated. -/
def values (E : Curve) (X : ℝ) (D : ℝ → ℝ → ℝ) (y : ℝ) : Set ℝ :=
  {z | ∃ h ∈ Icc 1 X, ∃ u v I, Window u v I ∧
    z = |err E X y h u v I| ^ 2 / (D h (edge u v)) ^ 2}

def worst (E : Curve) (X : ℝ) (D : ℝ → ℝ → ℝ) (y : ℝ) :=
  sSup (values E X D y)

def rms (X : ℝ) (g : ℝ → ℝ) := √((1 / X) * ∫ y in Icc X (2*X), g y)

structure Maximum (E : Curve) (X : ℝ) (D : ℝ → ℝ → ℝ) (C : ℝ) : Prop where
  measurable : Measurable (worst E X D)
  bounded : ∀ y, BddAbove (values E X D y)
  integrable : IntegrableOn (worst E X D) (Icc X (2*X))
  estimate : rms X (worst E X D) ≤ C

variable {E : Curve} {X : ℝ} {D : ℝ → ℝ → ℝ}

theorem budget_rms {f : ℝ → ℝ} {L : ℝ} (hx : 0 < X) (hb : Budget X (2*X) f L) :
    rms X f ≤ √L := by
  apply Real.sqrt_le_sqrt
  rw [one_div, inv_mul_le_iff₀ hx]
  exact hb.bound

theorem values_inhabited (hx : 3 ≤ X) (E : Curve) (D : ℝ → ℝ → ℝ) (y : ℝ) :
    (values E X D y).Nonempty :=
  ⟨_,1,⟨le_rfl,by linarith⟩,0,π,Icc (0:ℝ) π,
    ⟨le_rfl,pi_pos.le,le_rfl,Ioo_subset_Icc_self,Subset.rfl⟩,rfl⟩

theorem values_measurable (hx : 3 ≤ X) (hb : ∀ y, BddAbove (values E X D y)) :
    Measurable (worst E X D) := by
  apply moving_sup_measurable hb (values_inhabited hx E D)
  rintro y _ ⟨h,hh,u,v,I,hi,rfl⟩
  filter_upwards [P_right E X y h (hit I)] with x hp
  exact ⟨h,hh,u,v,I,hi,by simp only [err,hp]⟩

theorem maximum_of_bound {g : ℝ → ℝ} {L C : ℝ} (hx : 3 ≤ X)
    (hg : Budget X (2*X) g L) (hc : √L ≤ C)
    (hu : ∀ y h, h ∈ Icc 1 X → ∀ u v I, Window u v I →
      err E X y h u v I ^ 2 / (D h (edge u v)) ^ 2 ≤ g y) :
    Maximum E X D C := by
  have ht (y : ℝ) : ∀ z ∈ values E X D y, z ≤ g y := by
    rintro _ ⟨h,hh,u,v,I,hi,rfl⟩
    rw [sq_abs]
    exact hu y h hh u v I hi
  have hb : ∀ y, BddAbove (values E X D y) := fun y => ⟨_,ht y⟩
  have hm := values_measurable hx hb
  have hf : Budget X (2*X) (worst E X D) L := by
    refine hg.mono hm fun y _ => ⟨?_, csSup_le (values_inhabited hx E D y) (ht y)⟩
    obtain ⟨z,hz⟩ := values_inhabited hx E D y
    apply le_trans _ (le_csSup (hb y) hz)
    obtain ⟨_,_,_,_,_,_,rfl⟩ := hz
    exact div_nonneg (sq_nonneg _) (sq_nonneg _)
  exact ⟨hm,hb,hf.int,(budget_rms (by linarith) hf).trans hc⟩

end Sato
