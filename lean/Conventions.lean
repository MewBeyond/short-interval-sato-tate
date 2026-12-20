import Angles.Results
import Angles.Fifth
import Angles.EnvelopeSum

/-!
Article conventions for a non-CM elliptic curve over the rationals.
The curve and its Frobenius traces are presented by data. Degree zero
uses the zeta input. The same count constant works for every positive
degree of the symmetric-power input. The analytic translation from RH
is given in the article.
-/

noncomputable section
open Real MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace Sato.Article

/-- A prime list constructed directly at the upper endpoint of the window. -/
def selected (E : Curve) (y h : ℝ) (I : Set ℝ) : Finset ℕ :=
  (Finset.range (⌊y+h⌋₊+1)).filter fun p : ℕ =>
    p.Prime ∧ ¬ p ∣ E.conductor ∧ y < (p:ℝ) ∧ (p:ℝ) ≤ y+h ∧ E.angle p ∈ I

def weighted (E : Curve) (y h : ℝ) (I : Set ℝ) :=
  ∑ p ∈ selected E y h I, log (p:ℝ)

def ratios (E : Curve) (X : ℝ) (D : ℝ → ℝ → ℝ) (y : ℝ) : Set ℝ :=
  {z | ∃ h : ℝ, 1 ≤ h ∧ h ≤ X ∧ ∃ u v : ℝ, 0 ≤ u ∧ u ≤ v ∧ v ≤ π ∧
    ∃ I : Set ℝ, Ioo u v ⊆ I ∧ I ⊆ Icc u v ∧
    z = |weighted E y h I - h * ((2 / π) * ∫ t in u..v, sin t ^ 2)|^2 /
      (D h (sin u + sin v))^2}

def strong (X h s : ℝ) := √h * log (2*X)^(5/2:ℝ) +
  h^(3/4:ℝ) * s^(3/2:ℝ) * log (2*X)^(3/2:ℝ)

def common (h s : ℝ) := √h + h^(3/4:ℝ) * s^(3/2:ℝ)

def estimate (E : Curve) (X : ℝ) (D : ℝ → ℝ → ℝ) (C : ℝ) : Prop :=
  (∀ y ∈ Icc X (2*X), (ratios E X D y).Nonempty ∧ BddAbove (ratios E X D y)) ∧
  Measurable ((Icc X (2*X)).indicator (fun y => sSup (ratios E X D y))) ∧
  IntegrableOn (fun y => sSup (ratios E X D y)) (Icc X (2*X)) ∧
  √((1 / X) * ∫ y in Icc X (2*X), sSup (ratios E X D y)) ≤ C

variable {E : Curve} {X h y C : ℝ} {I : Set ℝ} {D : ℝ → ℝ → ℝ}

theorem selected_spec (E : Curve) (y h : ℝ) (I : Set ℝ) (p : ℕ) :
    p ∈ selected E y h I ↔ p.Prime ∧ ¬ p ∣ E.conductor ∧
      y < (p:ℝ) ∧ (p:ℝ) ≤ y+h ∧ E.angle p ∈ I := by
  rw [selected, Finset.mem_filter]
  exact and_iff_right_of_imp (fun ht =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ht.2.2.2.1)))

theorem selected_eq (hx : 3 ≤ X) (hy : y ∈ Icc X (2*X)) (hh : h ≤ X) :
    selected E y h I = capPrimes E X y h I := by
  ext p
  rw [selected_spec,capPrimes_iff hx hy hh,Curve.good,and_assoc]

theorem weighted_eq (hx : 3 ≤ X) (hy : y ∈ Icc X (2*X)) (hh : h ≤ X) :
    weighted E y h I = P E X y h (hit I) := by
  rw [weighted,selected_eq hx hy hh,sum_cap]

theorem ratios_eq (hx : 3 ≤ X) (hy : y ∈ Icc X (2*X)) :
    ratios E X D y = values E X D y := by
  ext z
  constructor
  · rintro ⟨h,h1,h2,u,v,hu,huv,hv,I,hi,ho,rfl⟩
    exact ⟨h,⟨h1,h2⟩,u,v,I,⟨hu,huv,hv,hi,ho⟩,by rw [weighted_eq hx hy h2]; rfl⟩
  · rintro ⟨h,hh,u,v,I,hi,rfl⟩
    exact ⟨h,hh.1,hh.2,u,v,hi.left,hi.order,hi.right,I,hi.inner,hi.outer,
      by rw [weighted_eq hx hy hh.2]; rfl⟩

theorem read_maximum (hx : 3 ≤ X) (hm : Maximum E X D C) :
    estimate E X D C := by
  have hd : EqOn (fun y => sSup (ratios E X D y)) (worst E X D) (Icc X (2*X)) :=
    fun _ hy => congrArg sSup (ratios_eq hx hy)
  refine ⟨?_,?_,?_,?_⟩
  · intro y hy
    rw [ratios_eq hx hy]
    exact ⟨values_inhabited hx E D y,hm.bounded y⟩
  · have hi : (Icc X (2*X)).indicator (fun y => sSup (ratios E X D y)) =
        (Icc X (2*X)).indicator (worst E X D) :=
      Set.indicator_congr hd
    rw [hi]
    exact hm.measurable.indicator measurableSet_Icc
  · exact hm.integrable.congr_fun hd.symm measurableSet_Icc
  · rw [setIntegral_congr_fun measurableSet_Icc hd]
    exact hm.estimate

/-- Theorem 1. Both denominators and the original weaker exponent.
    Constants are chosen before the curve, the conductor and the scale. -/
theorem discrepancy (A K : ℝ) (ha : 0 < A) (hk : 0 ≤ K) :
    ∃ L : ℝ, 0 < L ∧ ∀ X : ℝ, 3 ≤ X → ∀ E : Curve, E.Valid → E.nonCM →
    (E.conductor:ℝ) ≤ X^A → DegreeInput E K 0 → (∀ m : ℕ, 1 ≤ m → DegreeInput E K m) →
    estimate E X (strong X) L ∧ estimate E X common (L*log (2*X)^(5/2:ℝ)) ∧
    estimate E X common (L*log (2*X)^10) := by
  let c := maxC (selbergC A K)
  refine ⟨max 1 c,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro X hx E he hn hc hz hs
  have hr : Region A X E := ⟨ha,hx,he,hn,hc⟩
  obtain ⟨h1,h2,h3⟩ := theorem1 hr hk (all_degrees hz hs)
  have ht := T_pos hx
  have ho (D : ℝ → ℝ → ℝ) (b : ℝ) (hb : Maximum E X D b) (b' : ℝ) (hbb : b ≤ b') :
      estimate E X D b' :=
    read_maximum hx ⟨hb.measurable,hb.bounded,hb.integrable,hb.estimate.trans hbb⟩
  exact ⟨ho _ _ h1 _ (le_max_right _ _),
    ho _ _ h2 _ (mul_le_mul_of_nonneg_right (le_max_right 1 c)
      (show 0 ≤ T X^(5/2:ℝ) by positivity)),
    ho _ _ h3 _ (mul_le_mul_of_nonneg_right (le_max_right 1 c)
      (show 0 ≤ T X^10 by positivity))⟩

def bothTraces (E : Curve) (y h d : ℝ) : Prop :=
  ∃ p q : ℕ, p ≠ q ∧ p.Prime ∧ ¬ p ∣ E.conductor ∧ q.Prime ∧ ¬ q ∣ E.conductor ∧
    y < (p:ℝ) ∧ (p:ℝ) ≤ y+h ∧ y < (q:ℝ) ∧ (q:ℝ) ≤ y+h ∧
    0 < (E.trace p : ℝ) ∧ (E.trace q : ℝ) < 0 ∧
    0 < 2*√(p:ℝ)-(E.trace p:ℝ) ∧ 2*√(p:ℝ)-(E.trace p:ℝ) ≤ d ∧
    0 < 2*√(q:ℝ)+(E.trace q:ℝ) ∧ 2*√(q:ℝ)+(E.trace q:ℝ) ≤ d

theorem read_traces {d : ℝ} (hp : ∀ b, atEnd E b y h d) : bothTraces E y h d := by
  obtain ⟨p,⟨hpp,hpg⟩,pl,pr,ps,p0,pd⟩ := hp true
  obtain ⟨q,⟨hqp,hqg⟩,ql,qr,qs,q0,qd⟩ := hp false
  simp only [defect,signed,orient,if_true,Bool.false_eq_true,if_false,neg_pos,sub_neg_eq_add]
    at ps p0 pd qs q0 qd
  refine ⟨p,q,?_,hpp,hpg,hqp,hqg,pl,pr,ql,qr,ps,qs,p0,pd,q0,qd⟩
  intro ha
  subst q
  linarith

def counts (E : Curve) (X y h : ℝ) : Prop :=
  ∀ δ : ℝ, (log (2*X)^5/h)^(1/6:ℝ) ≤ δ → δ ≤ 1 → ∀ I : Set ℝ,
    (Ioo 0 δ ⊆ I ∧ I ⊆ Icc 0 δ ∨ Ioo (π-δ) π ⊆ I ∧ I ⊆ Icc (π-δ) π) →
    h*δ^3/(24576*log (2*X)) ≤ ((selected E y h I).card : ℝ) ∧
      ((selected E y h I).card : ℝ) ≤ 88004*h*δ^3/log (2*X)

theorem read_counts (hx : 3 ≤ X) (hy : y ∈ Icc X (2*X)) (hh : h ∈ Icc (T X^5) X)
    (hc : ∀ δ ∈ Icc (critical X h) 1, ∀ (b : Bool) (I : Set ℝ),
      Window (front b δ) (back b δ) I → twoSided E X y h δ I) :
    counts E X y h := by
  intro δ hδ h1 I hI
  have hh' : 0 < h := (pow_pos (T_pos hx) 5).trans_le hh.1
  have ht : 0 < log (2*X) := T_pos hx
  have h0 : 0 ≤ δ := le_trans (by positivity) hδ
  rw [selected_eq hx hy hh.2]
  rcases hI with ⟨hi,ho⟩|⟨hi,ho⟩
  · exact hc δ ⟨hδ,h1⟩ true I ⟨le_refl _,h0,by change δ ≤ π; linarith [pi_gt_three],hi,ho⟩
  · exact hc δ ⟨hδ,h1⟩ false I ⟨by change 0 ≤ π-δ; linarith [pi_gt_three],
      sub_le_self _ h0,le_refl _,hi,ho⟩

/-- Theorem 2. One set of exceptions for all lengths, signs and radii.
    The threshold ensures the two ranges are nonempty and the exceptional
    set occupies at most half of the interval. -/
theorem near_hasse (A K : ℝ) (ha : 0 < A) (hk : 0 ≤ K) :
    ∃ L X₀ : ℝ, 0 < L ∧ 3 ≤ X₀ ∧ ∀ X ≥ X₀, 3 ≤ X ∧ log (2*X)^5 ≤ X ∧ log (2*X)^60 ≤ X ∧
    ∀ E : Curve, E.Valid → E.nonCM → (E.conductor:ℝ) ≤ X^A →
    DegreeInput E K 0 → (∀ m : ℕ, 1 ≤ m → DegreeInput E K m) →
    ∃ B : Set ℝ, MeasurableSet B ∧ B ⊆ Icc X (2*X) ∧
      volume.real B ≤ L*X/log (2*X)^2 ∧ volume.real B ≤ X/2 ∧
      ∀ y ∈ Icc X (2*X), y ∉ B → ∀ h : ℝ, log (2*X)^5 ≤ h → h ≤ X →
        bothTraces E y h (2*√X*h^(-(1/3):ℝ)*log (2*X)^(5/3:ℝ)) ∧
        counts E X y h ∧
        (log (2*X)^60 ≤ h → bothTraces E y h (2*√X*h^(-(1/3):ℝ)*log (2*X)^16)) := by
  obtain ⟨x,hx0,hx1⟩ := nonempty_threshold
  let L := exceptionalC (selbergC A K)
  have hl : 0 < L := mul_pos (by norm_num) (scaleC_pos (selbergC_one ha K))
  refine ⟨L,max x (exp (2*L)),hl,hx0.trans (le_max_left _ _),?_⟩
  intro X hX
  obtain ⟨h1,h2⟩ := max_le_iff.mp hX
  have hx := hx0.trans h1
  have hp : 0 < X := by linarith
  have ht := T_pos hx
  have he' := (Real.le_log_iff_exp_le hp).mpr h2
  have hs : L*X/T X^2 ≤ X/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hh : 2*L ≤ T X^2 :=
      (he'.trans (log_lower hx)).trans (le_self_pow₀ (T_one hx) (by decide))
    linarith [mul_le_mul_of_nonneg_left hh hp.le]
  refine ⟨hx,(hx1 X h1).1,(hx1 X h1).2,?_⟩
  intro E he hn hc hz hm
  have hr : Region A X E := ⟨ha,hx,he,hn,hc⟩
  obtain ⟨B,hB,hf⟩ := (theorem2 hr hk (all_degrees hz hm)).1
  refine ⟨B,hB.measurable,hB.inside,hB.bound,hB.bound.trans hs,?_⟩
  intro y hy hyv h h₀ h₁
  obtain ⟨hw,hd⟩ := hf y hy hyv h ⟨h₀,h₁⟩
  refine ⟨read_traces hw,read_counts hx hy ⟨h₀,h₁⟩ hd,fun _ => ?_⟩
  have h' : 0 < h := (pow_pos ht 5).trans_le h₀
  apply read_traces
  intro b
  obtain ⟨p,pg,pl,pr,ps,p0,pd⟩ := hw b
  refine ⟨p,pg,pl,pr,ps,p0,pd.trans ?_⟩
  unfold target T
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_natCast (log (2*X)) 16]
  exact Real.rpow_le_rpow_of_exponent_le (T_one hx) (by norm_num)

def ofSign (E : Curve) (X ε : ℝ) : Finset ℕ :=
  (Finset.range (⌊2*X⌋₊+1)).filter fun p : ℕ =>
    p.Prime ∧ ¬ p ∣ E.conductor ∧ X ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*X ∧ 0 < ε*(E.trace p:ℝ)

theorem sign_spec (E : Curve) (X ε : ℝ) (p : ℕ) :
    p ∈ ofSign E X ε ↔ p.Prime ∧ ¬ p ∣ E.conductor ∧ X ≤ (p:ℝ) ∧
      (p:ℝ) ≤ 2*X ∧ 0 < ε*(E.trace p:ℝ) := by
  rw [ofSign,Finset.mem_filter]
  exact and_iff_right_of_imp (fun ht =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ht.2.2.2.1)))

theorem sign_eq (hx : 3 ≤ X) (E : Curve) (b : Bool) :
    ofSign E X (if b then 1 else -1) = signPrimes E X b := by
  ext p
  rw [sign_spec,signs_iff hx]
  cases b <;> simp [hasSign,Curve.good,signed,orient,and_assoc,and_left_comm,and_comm]

/-- Evaluate the sorted list, adjoining X and 2X even when a prime is an endpoint. -/
def withEnds (s : Finset ℕ) (X : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then X else if hi : i-1 < s.card then
    ((s.orderEmbOfFin rfl ⟨i-1,hi⟩ : ℕ) : ℝ) else 2*X

theorem ends_eq (s : Finset ℕ) (X : ℝ) : withEnds s X = nodes s X := by
  ext i
  cases i <;> simp [withEnds,nodes]

def squares (E : Curve) (X ε : ℝ) :=
  let s := ofSign E X ε
  ∑ i ∈ Finset.range (s.card+1), (withEnds s X (i+1)-withEnds s X i)^2

theorem squares_eq (hx : 3 ≤ X) (E : Curve) (b : Bool) :
    squares E X (if b then 1 else -1) = gapSum E X b := by
  unfold squares
  rw [sign_eq hx E b]
  simp only [ends_eq,gapSum,gap,line]

def internalSquares (E : Curve) (X ε : ℝ) :=
  let s := ofSign E X ε
  ∑ i ∈ Finset.Ico 1 s.card, (withEnds s X (i+1)-withEnds s X i)^2

theorem sublist (E : Curve) (X ε : ℝ) : internalSquares E X ε ≤ squares E X ε := by
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
  exact fun i hi => Finset.mem_range.mpr ((Finset.mem_Ico.mp hi).2.trans (Nat.lt_succ_self _))

/-- Theorem 3. Both signs, with the endpoints. The original internal sum
    is included with its weaker logarithmic exponent. -/
theorem sign_gaps (A K : ℝ) (ha : 0 < A) (hk : 0 ≤ K) :
    ∃ L : ℝ, 0 < L ∧ ∀ X : ℝ, 3 ≤ X → ∀ E : Curve, E.Valid → E.nonCM →
    (E.conductor:ℝ) ≤ X^A → DegreeInput E K 0 → (∀ m : ℕ, 1 ≤ m → DegreeInput E K m) →
    ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
      squares E X ε ≤ L * X * log (2*X)^3 ∧
      internalSquares E X ε ≤ L * X * log (2*X)^5 := by
  refine ⟨gapC (selbergC A K),gapC_pos (selbergC_one ha K),?_⟩
  intro X hx E he hn hc hz hs ε hε
  have hr : Region A X E := ⟨ha,hx,he,hn,hc⟩
  obtain ⟨b,rfl⟩ : ∃ b : Bool, ε = if b then 1 else -1 := by
    rcases hε with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  have ht := theorem3 hr hk (all_degrees hz hs) b
  refine ⟨?_, (sublist _ _ _).trans ?_⟩
  · rw [squares_eq hx]
    exact ht.1
  · rw [squares_eq hx]
    exact ht.2

end Sato.Article
