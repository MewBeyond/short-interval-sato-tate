import Angles.Basic

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

def Smooth (W : ℝ → ℝ) : Prop := ∀ n : ℕ, ContDiff ℝ n W

def Flat (W : ℝ → ℝ) (x : ℝ) : Prop := W =ᶠ[𝓝 x] fun _ => W x

def band (e r : ℝ) : Set ℝ := Icc (e-2*r) (e+2*r)

def curtain (u v r t : ℝ) : ℝ := hit (band u r) t + hit (band v r) t

theorem curtain_nn (u v r t : ℝ) : 0 ≤ curtain u v r t :=
  add_nonneg (hit_mem _ _).1 (hit_mem _ _).1

variable {W V : ℝ → ℝ} {x : ℝ}

theorem Smooth.ct (h : Smooth W) (n : ℕ) : Continuous (iteratedDeriv n W) :=
  (h n).continuous_iteratedDeriv n le_rfl

theorem Smooth.df (h : Smooth W) (n : ℕ) : Differentiable ℝ (iteratedDeriv n W) :=
  (h (n+1)).differentiable_iteratedDeriv n (by exact_mod_cast Nat.lt_succ_self n)

theorem Smooth.sub (h : Smooth W) (k : Smooth V) : Smooth (W - V) :=
  fun n => (h n).sub (k n)

theorem Smooth.con (h : Smooth W) : Continuous W := (h 0).continuous

theorem flat_const (a x : ℝ) : Flat (fun _ => a) x :=
  EventuallyEq.rfl

theorem flat_of_local {a : ℝ} (h : W =ᶠ[𝓝 x] fun _ => a) : Flat W x := by
  unfold Flat
  have he : W x = a := h.eq_of_nhds
  rw [he]
  exact h

theorem Flat.sub (h : Flat W x) (k : Flat V x) : Flat (W - V) x :=
  Filter.EventuallyEq.sub h k

theorem iter_const (a x : ℝ) {n : ℕ} (hn : 0 < n) :
    iteratedDeriv n (fun _ => a) x = 0 := by
  induction n generalizing a x with
  | zero => omega
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have he : deriv (fun _ : ℝ => a) = (fun _ => 0) := by funext z; simp
    rw [he]
    by_cases h : n = 0
    · simp [h]
    · exact ih 0 x (Nat.pos_of_ne_zero h)

theorem Flat.zero (h : Flat W x) {n : ℕ} (hn : 0 < n) :
    iteratedDeriv n W x = 0 :=
  (Filter.EventuallyEq.iteratedDeriv_eq n h).trans (iter_const _ _ hn)

theorem step_smooth : Smooth smoothTransition :=
  fun n => smoothTransition.contDiff (n := n)

theorem exists_jet_bound (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ Icc (0:ℝ) 1, |iteratedDeriv n smoothTransition t| ≤ C := by
  obtain ⟨C,h⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) 1) (step_smooth.ct n).continuousOn
  exact ⟨max 1 C, le_max_left _ _, fun x hx => by
    simpa [Real.norm_eq_abs] using (h x hx).trans (le_max_right (1:ℝ) C)⟩

def jetBound (n : ℕ) : ℝ := Classical.choose (exists_jet_bound n)

theorem jetBound_one (n : ℕ) : 1 ≤ jetBound n :=
  (Classical.choose_spec (exists_jet_bound n)).1

theorem jetBound_pos (n : ℕ) : 0 < jetBound n := zero_lt_one.trans_le (jetBound_one n)

theorem jet_bound (n : ℕ) (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) :
    |iteratedDeriv n smoothTransition t| ≤ jetBound n :=
  (Classical.choose_spec (exists_jet_bound n)).2 t h

end Sato
