import Angles.Basic

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology

namespace Sato

/-- An integral estimate normalized by the base length, also used on enlarged domains. -/
structure Budget (X Y : ℝ) (f : ℝ → ℝ) (b : ℝ) : Prop where
  int : IntegrableOn f (Icc X Y)
  bound : (∫ x in Icc X Y, f x) ≤ X * b

namespace Budget

variable {X Y a b c : ℝ} {f g : ℝ → ℝ}

theorem relax (hf : Budget X Y f a) (hx : 0 ≤ X) (h : a ≤ b) :
    Budget X Y f b :=
  ⟨hf.int, hf.bound.trans (mul_le_mul_of_nonneg_left h hx)⟩

theorem const (hx : 0 ≤ X) (a : ℝ) : Budget X (2*X) (fun _ => a) a := by
  refine ⟨integrableOn_const (measure_Icc_lt_top.ne), ?_⟩
  rw [setIntegral_const, volume_real_Icc, max_eq_left (by linarith), smul_eq_mul]
  ring_nf
  exact le_rfl

theorem add (hf : Budget X Y f a) (hg : Budget X Y g b) :
    Budget X Y (fun x => f x + g x) (a + b) := by
  refine ⟨hf.int.add hg.int, ?_⟩
  rw [integral_add hf.int hg.int, mul_add]
  exact add_le_add hf.bound hg.bound

theorem scale (hf : Budget X Y f a) (hc : 0 ≤ c) :
    Budget X Y (fun x => c * f x) (c * a) := by
  refine ⟨hf.int.const_mul c, ?_⟩
  rw [integral_const_mul, mul_left_comm X c]
  exact mul_le_mul_of_nonneg_left hf.bound hc

theorem div (hf : Budget X Y f a) (hc : 0 ≤ c) :
    Budget X Y (fun x => f x / c) (a / c) := by
  simpa only [div_eq_mul_inv, mul_comm c⁻¹] using hf.scale (inv_nonneg.mpr hc)

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} {B : ι → ℝ}
    (h : ∀ i ∈ s, Budget X Y (F i) (B i)) :
    Budget X Y (fun x => ∑ i ∈ s, F i x) (∑ i ∈ s, B i) := by
  have hI : ∀ i ∈ s, Integrable (F i) (volume.restrict (Icc X Y)) :=
    fun i hi => (h i hi).int
  refine ⟨integrable_finset_sum s hI, ?_⟩
  rw [integral_finset_sum s hI, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => (h i hi).bound

theorem mono (hg : Budget X Y g b) (hf : Measurable f)
    (h : ∀ x ∈ Icc X Y, 0 ≤ f x ∧ f x ≤ g x) : Budget X Y f b := by
  have hI : IntegrableOn f (Icc X Y) := by
    apply Integrable.mono hg.int hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (h x hx).1]
    exact (h x hx).2.trans (le_abs_self _)
  exact ⟨hI, (setIntegral_mono_on hI hg.int measurableSet_Icc fun x hx =>
    (h x hx).2).trans hg.bound⟩

theorem shift (hf : Budget X (4*X) f b) (hn : ∀ x, 0 ≤ f x)
    (hx : 0 ≤ X) (h0 : 0 ≤ a) (h1 : a ≤ 2*X) :
    Budget X (2*X) (fun x => f (x+a)) b := by
  have ha : X ≤ 2*X := by linarith
  have hsub : Icc (X+a) (2*X+a) ⊆ Icc X (4*X) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le
    (show X+a ≤ 2*X+a by linarith)).mpr (hf.int.mono_set hsub)
  constructor
  · rw [← intervalIntegrable_iff_integrableOn_Icc_of_le ha]
    simpa only [add_sub_cancel_right] using hint.comp_add_right a
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha,
      intervalIntegral.integral_comp_add_right, intervalIntegral.integral_of_le
        (show X+a ≤ 2*X+a by linarith), ← integral_Icc_eq_integral_Ioc]
    exact (setIntegral_mono_set hf.int
      (Eventually.of_forall hn) (Eventually.of_forall fun _ => @hsub _)).trans hf.bound

end Budget

/-- The fixed-degree, fixed-length estimate, with its full range of parameters. -/
def Fixed (E : Curve) (X K : ℝ) : Prop :=
  ∀ m : ℕ, m ≤ cutoff X → ∀ h : ℝ, 1 ≤ h → h ≤ X →
    Budget X (4 * X) (fun y => S E X y h m ^ 2) (K * deg m ^ 2 * h * T X ^ 2)

end Sato
