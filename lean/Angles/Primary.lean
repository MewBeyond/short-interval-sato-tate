import Angles.Removed

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato

theorem absorb_pair {a b c d : ℝ} (h : |a-b| ≤ c+d) :
    b^2 ≤ 2*a^2 + 4*c^2 + 4*d^2 := by
  have hi := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hi
  linarith only [hi,sq_nonneg (a+(a-b)),sq_nonneg (c-d)]

variable {E : Curve} {X y h K A : ℝ} {m : ℕ} {w : ℕ → ℝ} {D : Expansion m}

theorem deduction (he : E.Valid) (hx : 3 ≤ X) (hy : X ≤ y) (hh : 1 ≤ h) (hu : h ≤ X)
    (hw : Coefficients E m w) :
    |raw w m X h y - S E X y h m| ≤ 7 * (deg m * heightLog E m X * √h) +
      3 * deg m * heightLog E m X * highCount X h y := by
  have hd := deg_pos m
  have ht := T_pos hx
  have hl := T_height he hx m
  have hp := ht.trans_le hl
  have h1 : 1 ≤ √h := by simpa using Real.sqrt_le_sqrt hh
  have h2 := (powerCount_cap (by linarith) hy (le_refl 2) (by linarith : 0 ≤ h)).trans
    (grid_sqrt hx hh hu)
  refine (removed_bound he hx hw y h).trans ?_
  have hc := cond_height he hx m
  calc
    _ ≤ deg m * (heightLog E m X * √h) + 3*deg m*heightLog E m X *
        (2*√h + highCount X h y) := by
      have h3 := hc.trans (le_mul_of_one_le_right hp.le h1)
      have h4 := highCount_nn X h y
      gcongr
      exact add_nonneg (powerCount_nn _ _ _ _) h4
    _ = _ := by ring

def primaryC (K : ℝ) := 2*rawC K + 2520588

theorem primaryC_one (K : ℝ) : 1 ≤ primaryC K := by
  unfold primaryC rawC
  linarith [sq_nonneg K]

theorem selberg (he : E.Valid) (hx : 3 ≤ X) (hk : 0 ≤ K) (hh : 1 ≤ h)
    (hu : h ≤ X) (hd : D.Valid E K) :
    Budget X (4*X) (fun y => S E X y h m ^ 2)
      (primaryC K * deg m^2 * h * heightLog E m X^2) := by
  have hp : 0 ≤ X := by linarith
  have hh' : 0 ≤ h := by linarith
  let L := heightLog E m X
  have hr := (raw_budget he hx hk hh hu hd).scale (by norm_num : (0:ℝ) ≤ 2)
  have hc := Budget.const_four hp (4*(7*(deg m*L*√h))^2)
  have hf := (high_energy hx hh hu).scale (show 0 ≤ 4*(3*deg m*L)^2 by positivity)
  refine (((hr.add hc).add hf).relax hp ?_).mono ((meas_S E X h m).pow_const 2) ?_
  · refine le_of_eq ?_
    simp only [L,primaryC,mul_pow,Real.sq_sqrt hh']
    ring
  · intro y hy
    refine ⟨sq_nonneg _,?_⟩
    have ha := absorb_pair (deduction he hx hy.1 hh hu hd.localData)
    rw [mul_pow (3*deg m*heightLog E m X) (highCount X h y)] at ha
    simpa only [L,mul_assoc] using ha

def selbergC (A K : ℝ) := primaryC K * (A+22)^2

theorem selbergC_one (ha : 0 < A) (K : ℝ) : 1 ≤ selbergC A K :=
  one_le_mul_of_one_le_of_one_le (primaryC_one _) (one_le_pow₀ (by linarith))

theorem through_cutoff (hr : Region A X E) (hk : 0 ≤ K)
    (hd : ∀ m ≤ cutoff X, ∃ D : Expansion m, D.Valid E K) :
    Fixed E X (selbergC A K) := by
  intro m hm h hh hu
  obtain ⟨D,hD⟩ := hd m hm
  have hx := hr.large
  have hc := primaryC_one K
  have hp := (T_pos hx).trans_le (T_height hr.valid hx m)
  refine (selberg hr.valid hx hk hh hu hD).relax (by linarith) ?_
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hp.le (height_uniform hr hm) 2)
    (show 0 ≤ primaryC K*deg m^2*h by
      have : 0 ≤ h := by linarith
      have : 0 ≤ primaryC K := by linarith
      positivity)).trans ?_
  exact le_of_eq (by unfold selbergC; ring)

theorem analytic_fixed (hr : Region A X E) (hk : 0 ≤ K) (hd : Analytic E K) :
    Fixed E X (selbergC A K) := through_cutoff hr hk (fun m _ => hd m)

end Sato
