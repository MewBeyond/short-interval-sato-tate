import Angles.Witness

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def near (E : Curve) (X C : ℝ) : Prop :=
  ∃ B : Set ℝ, Small X B (C * X / T X^2) ∧
    ∀ y ∈ Icc X (2*X), y ∉ B → ∀ h ∈ Icc (T X^5) X,
      (∀ b : Bool, atEnd E b y h (target X h)) ∧
      ∀ δ ∈ Icc (critical X h) 1, ∀ (b : Bool) (I : Set ℝ),
        Window (front b δ) (back b δ) I → twoSided E X y h δ I

def initialNear (E : Curve) (X C : ℝ) : Prop :=
  ∃ B : Set ℝ, Small X B (C * X / T X^2) ∧
    ∀ y ∈ Icc X (2*X), y ∉ B → ∀ h ∈ Icc (T X^60) X,
      ∀ b : Bool, atEnd E b y h (2 * √X * h^(-(1/3):ℝ) * T X^16)

variable {X K : ℝ} {E : Curve}

theorem simultaneous_near (hx : 3 ≤ X) (he : E.Valid) (hk : 1 ≤ K) (hs : Fixed E X K) :
    near E X (exceptionalC K) := by
  refine ⟨exceptional E X, exceptional_size hx he hk hs, ?_⟩
  intro y hy hy' h hh
  exact ⟨witnesses hx he hy hy' hh, fun _ hd => all_counts hx he hy hy' hh hd⟩

theorem near_original {C : ℝ} (hx : 3 ≤ X) (h : near E X C) : initialNear E X C := by
  obtain ⟨B,hb,hf⟩ := h
  refine ⟨B,hb,?_⟩
  intro y hy hy' h hh b
  have ha : T X^5 ≤ h := (pow_le_pow_right₀ (T_one hx) (by decide : 5 ≤ 60)).trans hh.1
  obtain ⟨p,h₁,h₂,h₃,h₄,h₅,h₆⟩ := (hf y hy hy' h ⟨ha,hh.2⟩).1 b
  have hp : 0 < h := (pow_pos (T_pos hx) 5).trans_le ha
  refine ⟨p,h₁,h₂,h₃,h₄,h₅,h₆.trans ?_⟩
  unfold target
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_natCast (T X) 16]
  exact Real.rpow_le_rpow_of_exponent_le (T_one hx) (by norm_num)

theorem eventually_lengths (n : ℕ) : ∀ᶠ X : ℝ in atTop, 3 ≤ X ∧ T X ^ n ≤ X := by
  have ht : Tendsto (fun x : ℝ => 2*x) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop b,eventually_ge_atTop 0] with x h k
    linarith
  have hh := (Real.tendsto_pow_log_div_mul_add_atTop (1/2) 0 n (by norm_num)).comp ht
  filter_upwards [eventually_ge_atTop (3:ℝ),hh.eventually (gt_mem_nhds zero_lt_one)] with x hx hy
  change log (2*x)^n / (1/2*(2*x) + 0) < 1 at hy
  rw [div_lt_iff₀ (by linarith)] at hy
  exact ⟨hx, by unfold T; linarith⟩

theorem nonempty_threshold : ∃ X₀ : ℝ, 3 ≤ X₀ ∧
    ∀ X ≥ X₀, T X ^ 5 ≤ X ∧ T X ^ 60 ≤ X := by
  obtain ⟨x,h⟩ := eventually_atTop.mp (eventually_lengths 60)
  refine ⟨x,(h x le_rfl).1,fun X hX => ?_⟩
  have h₁ := h X hX
  exact ⟨(pow_le_pow_right₀ (T_one h₁.1) (show 5 ≤ 60 by decide)).trans h₁.2,h₁.2⟩

end Sato
