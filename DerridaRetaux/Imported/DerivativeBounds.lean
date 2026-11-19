module

public import DerridaRetaux.Imported.CoarseBounds
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Sym

/-!
# Critical derivative bounds uniform in the order

This file proves the critical Chen--Shi derivative estimate directly from the
PGF recursion, following §2 of Chen--Shi.  The counting argument uses the full
ordered weight sum, which differs from the argument in the proof of Chen--Shi's
Lemma 2.7.
-/

@[expose] public section

open scoped ENNReal NNReal Topology BigOperators ContDiff
open Filter Set Function

namespace DerridaRetaux

/-- The iterates of the DR recursion from an arbitrary initial law. -/
noncomputable def iterLaw (m : ℕ) (μ : PMF ℕ) : ℕ → PMF ℕ := fun n => (step m)^[n] μ

@[simp] lemma iterLaw_zero (m : ℕ) (μ : PMF ℕ) : iterLaw m μ 0 = μ := rfl

@[simp] lemma iterLaw_succ (m : ℕ) (μ : PMF ℕ) (n : ℕ) :
    iterLaw m μ (n + 1) = step m (iterLaw m μ n) := by
  rw [iterLaw, Function.iterate_succ_apply']
  rfl

/-- The factorial moments at the tilt of the iterates. -/
noncomputable def iterF (m : ℕ) (μ : PMF ℕ) (n j : ℕ) : ℝ :=
  factorialMoment (iterLaw m μ n) j (m : ℝ)

/-- The product of the first `n` critical normalizing factors. -/
noncomputable def iterPi (m : ℕ) (μ : PMF ℕ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, iterF m μ i 0 ^ (m - 1)

@[simp] lemma iterPi_zero (m : ℕ) (μ : PMF ℕ) : iterPi m μ 0 = 1 := by
  simp [iterPi]

@[simp] lemma iterPi_succ (m : ℕ) (μ : PMF ℕ) (n : ℕ) :
    iterPi m μ (n + 1) = iterPi m μ n * iterF m μ n 0 ^ (m - 1) := by
  simp [iterPi, Finset.prod_range_succ]

/-- A finite exponential moment propagates through all DR steps. -/
lemma summable_iter_realPGF {m : ℕ} (hm : 1 ≤ m) (μ : PMF ℕ) {s : ℝ}
    (hs : 1 ≤ s) (h : Summable fun k : ℕ => s ^ k * (μ k).toReal) (n : ℕ) :
    Summable fun k : ℕ => s ^ k * ((iterLaw m μ n) k).toReal := by
  induction n with
  | zero => exact h
  | succ n ih =>
      rw [iterLaw_succ]
      rw [summable_realPGF_iff _ (zero_le_one.trans hs)] at ih ⊢
      have hz : (1 : ℝ≥0∞) ≤ ENNReal.ofReal s := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hs
      apply ne_top_of_le_ne_top (b := extPGF (iterLaw m μ n) (ENNReal.ofReal s) ^ m)
        (ENNReal.pow_ne_top ih)
      calc
        extPGF (step m (iterLaw m μ n)) (ENNReal.ofReal s) ≤
            extPGF (sumLaw (iterLaw m μ n) m) (ENNReal.ofReal s) := by
          rw [step, extPGF_map]
          apply ENNReal.tsum_le_tsum
          intro a
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right' hz (Nat.sub_le a 1)) bot_le
        _ = _ := extPGF_sumLaw _ _ _

/-- The binomial term of order `j` is dominated by the full binomial sum. -/
lemma descFactorial_mul_pow_mul_pow_le {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t)
    {k j : ℕ} (hjk : j ≤ k) :
    (k.descFactorial j : ℝ) * x ^ (k - j) * t ^ j ≤
      (j.factorial : ℝ) * (x + t) ^ k := by
  have hadd := add_pow x t k
  have hmem : k - j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  have hterm := Finset.single_le_sum
    (f := fun i : ℕ => x ^ i * t ^ (k - i) * (k.choose i : ℝ))
    (fun i _ => by positivity) hmem
  rw [← hadd] at hterm
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have heq : k - (k - j) = j := Nat.sub_sub_self hjk
  rw [heq, Nat.choose_symm hjk] at hterm
  calc
    (j.factorial : ℝ) * (k.choose j : ℝ) * x ^ (k - j) * t ^ j =
        (j.factorial : ℝ) *
          (x ^ (k - j) * t ^ j * (k.choose j : ℝ)) := by ring
    _ ≤ (j.factorial : ℝ) * (x + t) ^ k :=
      mul_le_mul_of_nonneg_left hterm (by positivity)

/-- Every factorial moment is controlled by one finite exponential moment. -/
lemma summable_factorialMoment_of_realPGF (μ : PMF ℕ) (j : ℕ) {x s : ℝ}
    (hx : 0 ≤ x) (hxs : x < s)
    (hs : Summable fun k : ℕ => s ^ k * (μ k).toReal) :
    Summable fun k : ℕ => (k.descFactorial j : ℝ) * x ^ (k - j) * (μ k).toReal := by
  have ht : 0 < s - x := sub_pos.mpr hxs
  have hs0 : 0 < s := hx.trans_lt hxs
  have hbound (k : ℕ) :
      (k.descFactorial j : ℝ) * x ^ (k - j) * (μ k).toReal ≤
        ((j.factorial : ℝ) / (s - x) ^ j) * (s ^ k * (μ k).toReal) := by
    by_cases hjk : j ≤ k
    · have H := descFactorial_mul_pow_mul_pow_le hx ht.le hjk
      have hmass := ENNReal.toReal_nonneg (a := μ k)
      have Hm := mul_le_mul_of_nonneg_right H hmass
      rw [show (j.factorial : ℝ) / (s - x) ^ j * (s ^ k * (μ k).toReal) =
        ((j.factorial : ℝ) * (s ^ k * (μ k).toReal)) / (s - x) ^ j by ring]
      apply (le_div_iff₀ (pow_pos ht j)).2
      calc
        ((k.descFactorial j : ℝ) * x ^ (k - j) * (μ k).toReal) * (s - x) ^ j =
            ((k.descFactorial j : ℝ) * x ^ (k - j) * (s - x) ^ j) *
              (μ k).toReal := by ring
        _ ≤ (j.factorial : ℝ) * (s ^ k * (μ k).toReal) := by
              convert Hm using 1 <;> ring
    · have hk : k < j := Nat.lt_of_not_ge hjk
      simp [Nat.descFactorial_eq_zero_iff_lt.mpr hk]
      positivity
  apply Summable.of_nonneg_of_le (fun k => by positivity) hbound
  exact hs.mul_left _

/-- The corresponding quantitative factorial-moment bound. -/
lemma factorialMoment_le_of_realPGF (μ : PMF ℕ) (j : ℕ) {x s : ℝ}
    (hx : 0 ≤ x) (hxs : x < s)
    (hs : Summable fun k : ℕ => s ^ k * (μ k).toReal) :
    factorialMoment μ j x ≤
      (j.factorial : ℝ) * realPGF μ s / (s - x) ^ j := by
  have ht : 0 < s - x := sub_pos.mpr hxs
  have hs0 : 0 < s := hx.trans_lt hxs
  have hf := summable_factorialMoment_of_realPGF μ j hx hxs hs
  rw [factorialMoment]
  calc
    (∑' k : ℕ, (k.descFactorial j : ℝ) * x ^ (k - j) * (μ k).toReal) ≤
        ∑' k : ℕ, ((j.factorial : ℝ) / (s - x) ^ j) *
          (s ^ k * (μ k).toReal) := by
      apply hf.tsum_le_tsum _ (hs.mul_left ((j.factorial : ℝ) / (s - x) ^ j))
      intro k
      by_cases hjk : j ≤ k
      · have H := descFactorial_mul_pow_mul_pow_le hx ht.le hjk
        have Hm := mul_le_mul_of_nonneg_right H (ENNReal.toReal_nonneg (a := μ k))
        rw [show (j.factorial : ℝ) / (s - x) ^ j * (s ^ k * (μ k).toReal) =
          ((j.factorial : ℝ) * (s ^ k * (μ k).toReal)) / (s - x) ^ j by ring]
        apply (le_div_iff₀ (pow_pos ht j)).2
        calc
          (k.descFactorial j : ℝ) * x ^ (k - j) * (μ k).toReal * (s - x) ^ j =
              ((k.descFactorial j : ℝ) * x ^ (k - j) * (s - x) ^ j) *
                (μ k).toReal := by ring
          _ ≤ (j.factorial : ℝ) * (s ^ k * (μ k).toReal) := by
                convert Hm using 1 <;> ring
      · have hk : k < j := Nat.lt_of_not_ge hjk
        simp [Nat.descFactorial_eq_zero_iff_lt.mpr hk]
        positivity
    _ = (j.factorial : ℝ) * realPGF μ s / (s - x) ^ j := by
      rw [hs.tsum_mul_left, realPGF]
      ring

/-- All factorial moments are summable at any fixed point below a finite PGF radius. -/
lemma summable_iter_factorialMoment {m : ℕ} (hm : 1 ≤ m) (μ : PMF ℕ) {b s : ℝ}
    (hs : 1 ≤ s) (hb : 0 ≤ b) (hbs : b < s)
    (h : Summable fun k : ℕ => s ^ k * (μ k).toReal) (n j : ℕ) :
    Summable fun k : ℕ => (k.descFactorial j : ℝ) * b ^ (k - j) *
      ((iterLaw m μ n) k).toReal := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  exact summable_factorialMoment_of_realPGF _ j hb hbs
    (summable_iter_realPGF hm μ hs h n)

/-- Iterated derivatives of a factorial-moment series inside its interval of summability. -/
lemma iteratedDeriv_factorialMoment_series (μ : PMF ℕ) {b x : ℝ}
    (hb : 0 < b) (hx : |x| < b)
    (hsum : ∀ j : ℕ, Summable fun k : ℕ =>
      (k.descFactorial j : ℝ) * b ^ (k - j) * (μ k).toReal) :
    ∀ n j : ℕ, iteratedDeriv n (factorialMoment μ j) x = factorialMoment μ (n + j) x := by
  intro n
  induction n with
  | zero => intro j; simp
  | succ n ih =>
      intro j
      rw [iteratedDeriv_succ']
      have heq : deriv (factorialMoment μ j) =ᶠ[𝓝 x] factorialMoment μ (j + 1) := by
        filter_upwards [mem_nhds_iff.mpr ⟨Set.Ioo (-b) b,
          fun y hy => hy, isOpen_Ioo, (abs_lt.mp hx)⟩] with y hy
        exact (hasDerivAt_factorialMoment_of_lt μ j (abs_lt.mpr hy) hb
          (hsum j) (hsum (j + 1))).deriv
      rw [heq.iteratedDeriv_eq n]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (j + 1)

/-- Every factorial-moment series is smooth on the symmetric interval controlled by `b`. -/
lemma contDiffOn_factorialMoment_series (μ : PMF ℕ) {b : ℝ} (hb : 0 < b)
    (hsum : ∀ j : ℕ, Summable fun k : ℕ =>
      (k.descFactorial j : ℝ) * b ^ (k - j) * (μ k).toReal) :
    ∀ n j : ℕ, ContDiffOn ℝ n (factorialMoment μ j) (Set.Ioo (-b) b) := by
  intro n
  induction n with
  | zero =>
      intro j
      apply (contDiffOn_zero (𝕜 := ℝ)).mpr
      have hdiff : DifferentiableOn ℝ (factorialMoment μ j) (Set.Ioo (-b) b) := by
        intro x hx
        exact (hasDerivAt_factorialMoment_of_lt μ j (abs_lt.mpr hx) hb
          (hsum j) (hsum (j + 1))).differentiableAt.differentiableWithinAt
      exact hdiff.continuousOn
  | succ n ih =>
      intro j
      have hdiff : DifferentiableOn ℝ (factorialMoment μ j) (Set.Ioo (-b) b) := by
        intro x hx
        exact (hasDerivAt_factorialMoment_of_lt μ j (abs_lt.mpr hx) hb
          (hsum j) (hsum (j + 1))).differentiableAt.differentiableWithinAt
      refine (contDiffOn_succ_iff_deriv_of_isOpen (n := (n : ℕ∞ω)) isOpen_Ioo).2 ⟨hdiff, by
        intro hn
        exact (WithTop.coe_ne_top hn).elim, ?_⟩
      exact (ih (j + 1)).congr fun x hx =>
        (hasDerivAt_factorialMoment_of_lt μ j (abs_lt.mpr hx) hb
          (hsum j) (hsum (j + 1))).deriv

/-- The real PGF and its derivatives are the factorial moments throughout the interval. -/
lemma contDiffOn_realPGF_series (μ : PMF ℕ) {b : ℝ} (hb : 0 < b)
    (hsum : ∀ j : ℕ, Summable fun k : ℕ =>
      (k.descFactorial j : ℝ) * b ^ (k - j) * (μ k).toReal) (n : ℕ) :
    ContDiffOn ℝ n (realPGF μ) (Set.Ioo (-b) b) := by
  have h0 : factorialMoment μ 0 = realPGF μ := by
    funext x
    simp [factorialMoment, realPGF]
  rw [← h0]
  exact contDiffOn_factorialMoment_series μ hb hsum n 0

/-- Ordinary derivatives at the tilt are the factorial moments. -/
lemma iteratedDeriv_iterLaw {m : ℕ} (hm : 1 ≤ m) (μ : PMF ℕ) {b s : ℝ}
    (hms : (m : ℝ) < b) (hbs : b < s) (hs : 1 ≤ s)
    (h : Summable fun k : ℕ => s ^ k * (μ k).toReal) (n j : ℕ) :
    iteratedDeriv j (realPGF (iterLaw m μ n)) (m : ℝ) = iterF m μ n j := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := zero_lt_one.trans_le hm1
  have hb : 0 < b := hm0.trans hms
  have hsum (r : ℕ) := summable_iter_factorialMoment hm μ hs (le_trans hm0.le hms.le) hbs h n r
  have h0 : factorialMoment (iterLaw m μ n) 0 = realPGF (iterLaw m μ n) := by
    funext x
    simp [factorialMoment, realPGF]
  rw [← h0, iterF]
  convert iteratedDeriv_factorialMoment_series (iterLaw m μ n) hb
    (by rwa [abs_of_pos hm0]) (fun r => hsum r) j 0 using 1 <;> simp

lemma factorialMoment_nonneg (μ : PMF ℕ) (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ factorialMoment μ j x :=
  tsum_nonneg fun k => mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hx _))
    ENNReal.toReal_nonneg

lemma iterF_nonneg {m : ℕ} (μ : PMF ℕ) (n j : ℕ) :
    0 ≤ iterF m μ n j := factorialMoment_nonneg _ _ (Nat.cast_nonneg m)

lemma realTiltedMoment_nonneg (μ : PMF ℕ) (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ realTiltedMoment μ j x :=
  tsum_nonneg fun k => mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hx _))
    ENNReal.toReal_nonneg

private lemma tsum_sq_le_mul_of_nonneg {f g r : ℕ → ℝ}
    (hf0 : ∀ k, 0 ≤ f k) (hg0 : ∀ k, 0 ≤ g k)
    (hf : Summable f) (hg : Summable g) (hr : Summable r)
    (h : ∀ k, r k ^ 2 ≤ f k * g k) :
    (∑' k, r k) ^ 2 ≤ (∑' k, f k) * (∑' k, g k) := by
  have hlim := hr.hasSum.tendsto_sum_nat.pow 2
  apply le_of_tendsto hlim
  filter_upwards [] with N
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range N)
    (fun i _ => hf0 i) (fun i _ => hg0 i) (fun i _ => h i)
  have hfN : (∑ i ∈ Finset.range N, f i) ≤ ∑' i, f i :=
    hf.sum_le_tsum _ (fun i _ => hf0 i)
  have hgN : (∑ i ∈ Finset.range N, g i) ≤ ∑' i, g i :=
    hg.sum_le_tsum _ (fun i _ => hg0 i)
  exact hcs.trans (mul_le_mul hfN hgN (Finset.sum_nonneg (fun i _ => hg0 i))
    (tsum_nonneg hf0))

/-- The critical low-order data needed by the uniform-order induction. -/
lemma critical_iter_low_bounds {m : ℕ} {μ : PMF ℕ} (hm : 2 ≤ m)
    (hc : CriticalLaw m μ) (hnc : ∀ a : ℕ, μ ≠ PMF.pure a)
    (hthird : Summable fun k : ℕ => (k : ℝ) ^ 3 * (m : ℝ) ^ k * (μ k).toReal) :
    ∃ A L1 L2 L3 : ℝ, 1 ≤ A ∧ 1 ≤ L1 ∧ 1 ≤ L2 ∧ 1 ≤ L3 ∧
      ∀ n : ℕ, 1 ≤ iterF m μ n 0 ∧ 1 ≤ iterPi m μ n ∧
        iterPi m μ n ≤ A * (n + 1 : ℝ) ^ 2 ∧
        iterF m μ n 0 ≤ L1 ∧ iterF m μ n 1 ≤ L1 ∧
        iterF m μ n 2 ≤ L2 * Real.sqrt (iterPi m μ n) ∧
        iterF m μ n 3 ≤ L3 * iterPi m μ n := by
  obtain ⟨Y, hY, hμ, hpc, hY0, hmass⟩ := criticalLaw_representation hm hc hnc hthird
  subst μ
  have hp0 := (criticalParameter_pos hY).le
  have hp1 := hY.criticalParameter_lt_one.le
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hb1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by linarith
  obtain ⟨a, B, b, b', ha, hB, hb, hb', hcoarse⟩ := critical_coarse_bounds hY
  let A : ℝ := max 1 b'
  let L1 : ℝ := 1 + B
  have hA : 1 ≤ A := le_max_left _ _
  have hL1 : 1 ≤ L1 := by dsimp [L1]; linarith
  have hF0 (n : ℕ) : iterF m (initLaw Y (criticalParameter m Y)) n 0 =
      g m Y (criticalParameter m Y) n := by
    simp [iterF, iterLaw, law, g, factorialMoment, realPGF]
  have hPi (n : ℕ) : iterPi m (initLaw Y (criticalParameter m Y)) n =
      tiltedPi m Y (criticalParameter m Y) n := by
    simp [iterPi, iterF, iterLaw, law, tiltedPi, g, factorialMoment, realPGF]
  have hg_lower (n : ℕ) := (critical_moment_data hY n).2.2.2.1
  have hPi_lower (n : ℕ) := (critical_moment_data hY n).2.2.2.2.1
  have hg_upper (n : ℕ) : g m Y (criticalParameter m Y) n ≤ L1 := by
    have H := (hcoarse n).2.1
    have hdiv : B / (n + 1 : ℝ) ≤ B := by
      have hn : (1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_pos n
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)).2 (by nlinarith)
    dsimp [L1]
    linarith
  have hPi_upper (n : ℕ) : tiltedPi m Y (criticalParameter m Y) n ≤
      A * (n + 1 : ℝ) ^ 2 := by
    exact (hcoarse n).2.2.2.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  have hF1 (n : ℕ) : iterF m (initLaw Y (criticalParameter m Y)) n 1 ≤ L1 := by
    have hfirst := (critical_moment_data hY n).2.2.1
    have hrel : ((m : ℝ) - 1) * (m : ℝ) *
        iterF m (initLaw Y (criticalParameter m Y)) n 1 =
          g m Y (criticalParameter m Y) n := by
      rw [← hfirst]
      simp only [GM, realTiltedMoment, iterF, iterLaw, law, factorialMoment, pow_one]
      rw [← tsum_mul_left, ← tsum_mul_left]
      apply tsum_congr
      intro k
      cases k with
      | zero => simp
      | succ k =>
          simp only [Nat.descFactorial_one, Nat.cast_id, Nat.add_sub_cancel,
            Nat.cast_add, Nat.cast_one, pow_succ]
          ring
    have hFnonneg := iterF_nonneg (m := m) (initLaw Y (criticalParameter m Y)) n 1
    have hcoef : (1 : ℝ) ≤ ((m : ℝ) - 1) * (m : ℝ) := by nlinarith
    have hextra : 0 ≤ (((m : ℝ) - 1) * (m : ℝ) - 1) *
        iterF m (initLaw Y (criticalParameter m Y)) n 1 :=
      mul_nonneg (by linarith) hFnonneg
    nlinarith [hg_upper n]
  let C3 : ℝ := ((m : ℝ) * ((m : ℝ) - 1) + 4) * GM m Y 0 3 (m : ℝ)
  have hGM0 : 0 ≤ GM m Y 0 3 (m : ℝ) := realTiltedMoment_nonneg _ _ (Nat.cast_nonneg m)
  have hC3 : 0 ≤ C3 := mul_nonneg (by positivity) hGM0
  let L2 : ℝ := max 1 (Real.sqrt (L1 * C3) / (m : ℝ) ^ 2)
  let L3 : ℝ := max 1 (cubicConstant m Y / (((m : ℝ) - 1) * (m : ℝ) ^ 3))
  have hF2 (n : ℕ) : iterF m (initLaw Y (criticalParameter m Y)) n 2 ≤
      L2 * Real.sqrt (iterPi m (initLaw Y (criticalParameter m Y)) n) := by
    have hsum (j : ℕ) (hj : j ≤ 3) := summable_tilted_law_of_le_three hY hp0 hp1
      (j := j) hj n
    have hcs : realTiltedMoment (law m Y (criticalParameter m Y) n) 2 (m : ℝ) ^ 2 ≤
        realTiltedMoment (law m Y (criticalParameter m Y) n) 1 (m : ℝ) *
          realTiltedMoment (law m Y (criticalParameter m Y) n) 3 (m : ℝ) := by
      unfold realTiltedMoment
      simp only [pow_one]
      apply tsum_sq_le_mul_of_nonneg
        (f := fun k => (k : ℝ) * (m : ℝ) ^ k * (law m Y (criticalParameter m Y) n k).toReal)
        (g := fun k => (k : ℝ) ^ 3 * (m : ℝ) ^ k * (law m Y (criticalParameter m Y) n k).toReal)
        (r := fun k => (k : ℝ) ^ 2 * (m : ℝ) ^ k * (law m Y (criticalParameter m Y) n k).toReal)
      · intro k; positivity
      · intro k; positivity
      · simpa only [realTiltedMoment, prob, pow_one] using hsum 1 (by omega)
      · exact hsum 3 (by omega)
      · exact hsum 2 (by omega)
      · intro k
        apply le_of_eq
        ring
    have hF2sum : (m : ℝ) ^ 2 * iterF m (initLaw Y (criticalParameter m Y)) n 2 =
        ∑' k : ℕ, (k.descFactorial 2 : ℝ) * (m : ℝ) ^ k *
          (law m Y (criticalParameter m Y) n k).toReal := by
      rw [iterF, factorialMoment, ← tsum_mul_left]
      apply tsum_congr
      intro k
      by_cases hk : 2 ≤ k
      · calc
          (m : ℝ) ^ 2 * ((k.descFactorial 2 : ℝ) * (m : ℝ) ^ (k - 2) *
              (law m Y (criticalParameter m Y) n k).toReal) =
              (k.descFactorial 2 : ℝ) * ((m : ℝ) ^ (k - 2) * (m : ℝ) ^ 2) *
                (law m Y (criticalParameter m Y) n k).toReal := by ring
          _ = _ := by rw [← pow_add, Nat.sub_add_cancel hk]
      · have hdesc : k.descFactorial 2 = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        rw [hdesc]
        simp
    have hdescSummable : Summable (fun k : ℕ => (k.descFactorial 2 : ℝ) *
        (m : ℝ) ^ k * (law m Y (criticalParameter m Y) n k).toReal) := by
      have hfac := summable_factorialMoment_of_tilted
        (law m Y (criticalParameter m Y) n) (j := 2) (r := 3) (by omega)
        (by exact_mod_cast (by omega : 1 ≤ m)) (hsum 3 le_rfl)
      apply (hfac.mul_left ((m : ℝ) ^ 2)).congr
      intro k
      by_cases hk : 2 ≤ k
      · calc
          (m : ℝ) ^ 2 * ((k.descFactorial 2 : ℝ) * (m : ℝ) ^ (k - 2) *
              (law m Y (criticalParameter m Y) n k).toReal) =
              (k.descFactorial 2 : ℝ) * ((m : ℝ) ^ (k - 2) * (m : ℝ) ^ 2) *
                (law m Y (criticalParameter m Y) n k).toReal := by ring
          _ = _ := by rw [← pow_add, Nat.sub_add_cancel hk]
      · have hdesc : k.descFactorial 2 = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        rw [hdesc]
        simp
    have hF2S2 : (m : ℝ) ^ 2 * iterF m (initLaw Y (criticalParameter m Y)) n 2 ≤
        realTiltedMoment (law m Y (criticalParameter m Y) n) 2 (m : ℝ) := by
      rw [hF2sum, realTiltedMoment]
      apply hdescSummable.tsum_le_tsum _ (hsum 2 (by omega))
      intro k
      have hd : (k.descFactorial 2 : ℝ) ≤ (k : ℝ) ^ 2 := by
        exact_mod_cast Nat.descFactorial_le_pow k 2
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hd (pow_nonneg (Nat.cast_nonneg m) _))
        ENNReal.toReal_nonneg
    have hF20 : 0 ≤ (m : ℝ) ^ 2 * iterF m (initLaw Y (criticalParameter m Y)) n 2 :=
      mul_nonneg (sq_nonneg _) (iterF_nonneg _ _ _)
    have hsq : ((m : ℝ) ^ 2 * iterF m (initLaw Y (criticalParameter m Y)) n 2) ^ 2 ≤
        realTiltedMoment (law m Y (criticalParameter m Y) n) 1 (m : ℝ) *
          realTiltedMoment (law m Y (criticalParameter m Y) n) 3 (m : ℝ) :=
      (pow_le_pow_left₀ hF20 hF2S2 2).trans hcs
    have hfirst := (critical_moment_data hY n).2.2.1
    have hS1 : realTiltedMoment (law m Y (criticalParameter m Y) n) 1 (m : ℝ) ≤ L1 := by
      have hs0 := realTiltedMoment_nonneg (law m Y (criticalParameter m Y) n) 1
        (Nat.cast_nonneg m)
      calc
        realTiltedMoment (law m Y (criticalParameter m Y) n) 1 (m : ℝ) =
            1 * realTiltedMoment (law m Y (criticalParameter m Y) n) 1 (m : ℝ) := by ring
        _ ≤ ((m : ℝ) - 1) * realTiltedMoment (law m Y (criticalParameter m Y) n) 1 (m : ℝ) :=
          mul_le_mul_of_nonneg_right hb1 hs0
        _ = g m Y (criticalParameter m Y) n := hfirst
        _ ≤ L1 := hg_upper n
    have hS3 : realTiltedMoment (law m Y (criticalParameter m Y) n) 3 (m : ℝ) ≤
        C3 * tiltedPi m Y (criticalParameter m Y) n := by
      exact critical_third_moment_le_product hY n
    have hS10 : 0 ≤ realTiltedMoment (law m Y (criticalParameter m Y) n) 1 (m : ℝ) :=
      realTiltedMoment_nonneg _ _ (Nat.cast_nonneg m)
    have hright : realTiltedMoment (law m Y (criticalParameter m Y) n) 1 (m : ℝ) *
          realTiltedMoment (law m Y (criticalParameter m Y) n) 3 (m : ℝ) ≤
        (L1 * C3) * tiltedPi m Y (criticalParameter m Y) n := by
      calc
        _ ≤ L1 * (C3 * tiltedPi m Y (criticalParameter m Y) n) :=
          mul_le_mul hS1 hS3 (realTiltedMoment_nonneg _ _ (Nat.cast_nonneg m)) (zero_le_one.trans hL1)
        _ = _ := by ring
    have hsquare := hsq.trans hright
    have hsqrt := Real.sqrt_le_sqrt hsquare
    rw [Real.sqrt_sq hF20, Real.sqrt_mul (mul_nonneg (zero_le_one.trans hL1) hC3)] at hsqrt
    rw [hPi]
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hm0)).mp
    calc
      (m : ℝ) ^ 2 * iterF m (initLaw Y (criticalParameter m Y)) n 2 ≤
          Real.sqrt (L1 * C3) * Real.sqrt (tiltedPi m Y (criticalParameter m Y) n) := hsqrt
      _ ≤ (L2 * (m : ℝ) ^ 2) * Real.sqrt (tiltedPi m Y (criticalParameter m Y) n) := by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        have hmax : Real.sqrt (L1 * C3) / (m : ℝ) ^ 2 ≤ L2 := le_max_right _ _
        exact (div_le_iff₀ (sq_pos_of_pos hm0)).mp hmax
      _ = (m : ℝ) ^ 2 * (L2 * Real.sqrt (tiltedPi m Y (criticalParameter m Y) n)) := by ring
  have hF3 (n : ℕ) : iterF m (initLaw Y (criticalParameter m Y)) n 3 ≤
      L3 * iterPi m (initLaw Y (criticalParameter m Y)) n := by
    have hP := P_eq_factorial_moments hY hp0 hp1 n
    have hInv := P_critical_eq_cubicConstant_mul_tiltedPi hY n
    have hF0' := iterF_nonneg (m := m) (initLaw Y (criticalParameter m Y)) n 1
    have hF2' := iterF_nonneg (m := m) (initLaw Y (criticalParameter m Y)) n 2
    have hF3' := iterF_nonneg (m := m) (initLaw Y (criticalParameter m Y)) n 3
    have hbound : ((m : ℝ) - 1) * (m : ℝ) ^ 3 *
        iterF m (initLaw Y (criticalParameter m Y)) n 3 ≤
          cubicConstant m Y * tiltedPi m Y (criticalParameter m Y) n := by
      rw [← hInv, hP]
      change ((m : ℝ) - 1) * (m : ℝ) ^ 3 * factorialMoment
        (law m Y (criticalParameter m Y) n) 3 (m : ℝ) ≤ _
      have htwo : 0 ≤ (4 * (m : ℝ) - 5) * (m : ℝ) ^ 2 *
          factorialMoment (law m Y (criticalParameter m Y) n) 2 (m : ℝ) :=
        mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hF2'
      have hone : 0 ≤ 2 * ((m : ℝ) - 2) * (m : ℝ) *
          factorialMoment (law m Y (criticalParameter m Y) n) 1 (m : ℝ) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hm0.le) hF0' 
      linarith
    have hden : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hratio : iterF m (initLaw Y (criticalParameter m Y)) n 3 ≤
        (cubicConstant m Y / (((m : ℝ) - 1) * (m : ℝ) ^ 3)) *
          tiltedPi m Y (criticalParameter m Y) n := by
      rw [show cubicConstant m Y / (((m : ℝ) - 1) * (m : ℝ) ^ 3) *
          tiltedPi m Y (criticalParameter m Y) n =
        (cubicConstant m Y * tiltedPi m Y (criticalParameter m Y) n) /
          (((m : ℝ) - 1) * (m : ℝ) ^ 3) by ring]
      apply (le_div_iff₀ (mul_pos hden (pow_pos hm0 3))).2
      convert hbound using 1 <;> ring
    rw [hPi]
    exact hratio.trans (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (zero_le_one.trans (hPi_lower n)))
  refine ⟨A, L1, L2, L3, hA, hL1, le_max_left _ _, le_max_left _ _, ?_⟩
  intro n
  have hF2' := hF2 n
  have hF3' := hF3 n
  rw [hPi n] at hF2' hF3'
  rw [hF0, hPi]
  exact ⟨hg_lower n, hPi_lower n, hPi_upper n, hg_upper n, hF1 n, hF2', hF3'⟩

private lemma nat_mul_pred_le_four_pow_pred {j : ℕ} (hj : 1 ≤ j) :
    j * (j - 1) ≤ 4 ^ (j - 1) := by
  by_cases hj1 : j = 1
  · subst j
    norm_num
  have hj2 : 2 ≤ j := by omega
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj2
  have heq : 2 + r - 1 = r + 1 := by omega
  rw [heq]
  clear hj hj1 hj2 heq
  induction r with
  | zero => norm_num
  | succ r ih =>
      calc
        (2 + (r + 1)) * (r + 1 + 1) = (r + 3) * (r + 2) := by ring
        _ ≤ 4 * ((r + 2) * (r + 1)) := by
          have H : ((r : ℝ) + 3) * ((r : ℝ) + 2) ≤
              4 * (((r : ℝ) + 2) * ((r : ℝ) + 1)) := by
            have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
            nlinarith
          exact_mod_cast H
        _ ≤ 4 * 4 ^ (r + 1) := Nat.mul_le_mul_left _ (by
          simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using ih)
        _ = 4 ^ (r + 1 + 1) := by ring

/-- A single all-order seed for the initial factorial moments. -/
lemma initial_factorial_seed {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ) {s : ℝ}
    (hms : (m : ℝ) < s) (h : Summable fun k : ℕ => s ^ k * (μ k).toReal) :
    ∃ I : ℝ, 1 ≤ I ∧ ∀ j : ℕ, 3 ≤ j →
      factorialMoment μ j (m : ℝ) ≤ (j - 2).factorial * I ^ (j - 1) := by
  let L : ℝ := max 1 (max (realPGF μ s) ((s - (m : ℝ))⁻¹))
  let I : ℝ := 4 * L ^ 2
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hG : realPGF μ s ≤ L := le_trans (le_max_left _ _) (le_max_right _ _)
  have hG0 : 0 ≤ realPGF μ s := by
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hs0 : 0 ≤ s := (Nat.cast_nonneg m).trans hms.le
    simpa [factorialMoment, realPGF] using factorialMoment_nonneg μ 0 hs0
  have hd : (s - (m : ℝ))⁻¹ ≤ L := le_trans (le_max_right _ _) (le_max_right _ _)
  have hd0 : 0 < s - (m : ℝ) := sub_pos.mpr hms
  have hI : 1 ≤ I := by
    dsimp [I]
    nlinarith [sq_nonneg (L - 1)]
  refine ⟨I, hI, ?_⟩
  intro j hj
  have hpowinv : ((s - (m : ℝ))⁻¹) ^ j ≤ L ^ j :=
    pow_le_pow_left₀ (inv_nonneg.mpr hd0.le) hd j
  have hraw : factorialMoment μ j (m : ℝ) ≤ (j.factorial : ℝ) * L ^ (j + 1) := by
    calc
      factorialMoment μ j (m : ℝ) ≤
          (j.factorial : ℝ) * realPGF μ s / (s - (m : ℝ)) ^ j :=
        factorialMoment_le_of_realPGF μ j (Nat.cast_nonneg m) hms h
      _ = (j.factorial : ℝ) * (realPGF μ s * ((s - (m : ℝ))⁻¹) ^ j) := by
        rw [div_eq_mul_inv, inv_pow]
        ring
      _ ≤ (j.factorial : ℝ) * (L * L ^ j) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact mul_le_mul hG hpowinv (pow_nonneg (inv_nonneg.mpr hd0.le) _)
          (zero_le_one.trans hL1)
      _ = (j.factorial : ℝ) * L ^ (j + 1) := by rw [pow_succ]; ring
  apply hraw.trans
  have hfac : (j - 2).factorial * (j * (j - 1)) = j.factorial := by
    simpa [Nat.descFactorial, Nat.mul_comm] using Nat.factorial_mul_descFactorial (n := j) (k := 2) (by omega)
  have hjj : j * (j - 1) ≤ 4 ^ (j - 1) := nat_mul_pred_le_four_pow_pred (by omega)
  have hjjR : (j : ℝ) * ((j : ℝ) - 1) ≤ (4 : ℝ) ^ (j - 1) := by
    have hsub : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
    rw [← hsub, ← Nat.cast_mul]
    exact_mod_cast hjj
  have hLpow : L ^ (j + 1) ≤ (L ^ 2) ^ (j - 1) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hL1 (by omega)
  calc
    (j.factorial : ℝ) * L ^ (j + 1) =
        ((j - 2).factorial : ℝ) * ((j : ℝ) * ((j : ℝ) - 1)) * L ^ (j + 1) := by
      rw [← hfac]
      simp only [Nat.cast_mul]
      rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
    _ ≤ ((j - 2).factorial : ℝ) * (4 : ℝ) ^ (j - 1) * (L ^ 2) ^ (j - 1) := by
      have hfac0 : (0 : ℝ) ≤ ((j - 2).factorial : ℝ) := by positivity
      calc
        ((j - 2).factorial : ℝ) * ((j : ℝ) * ((j : ℝ) - 1)) * L ^ (j + 1) ≤
            ((j - 2).factorial : ℝ) * (4 : ℝ) ^ (j - 1) * L ^ (j + 1) := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hL0.le _)
          exact mul_le_mul_of_nonneg_left hjjR hfac0
        _ ≤ ((j - 2).factorial : ℝ) * (4 : ℝ) ^ (j - 1) * (L ^ 2) ^ (j - 1) :=
          mul_le_mul_of_nonneg_left hLpow (by positivity)
    _ = ((j - 2).factorial : ℝ) * I ^ (j - 1) := by
      dsimp [I]
      rw [mul_pow]
      ring

/-- Summability of a real PGF at a dominating positive argument gives it at every smaller
absolute argument. -/
lemma summable_realPGF_of_abs_lt (μ : PMF ℕ) {x b : ℝ} (hxb : |x| < b)
    (hb : 0 < b) (h : Summable fun k : ℕ => b ^ k * (μ k).toReal) :
    Summable fun k : ℕ => x ^ k * (μ k).toReal := by
  apply Summable.of_norm_bounded h
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg x) hxb.le k) ENNReal.toReal_nonneg

/-- The derivative of `z ↦ z * f z` at order at least two. -/
lemma iteratedDeriv_id_mul {f : ℝ → ℝ} {x : ℝ} {j : ℕ} (hj : 2 ≤ j)
    (hf : ContDiffAt ℝ j f x) :
    iteratedDeriv j (fun z : ℝ => z * f z) x =
      x * iteratedDeriv j f x + j * iteratedDeriv (j - 1) f x := by
  change iteratedDeriv j (id * f) x = _
  rw [iteratedDeriv_mul (by fun_prop) hf]
  have hid (i : ℕ) : iteratedDeriv i id x =
      if i = 0 then x else if i = 1 then 1 else 0 := iteratedDeriv_id
  have hsum : (∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * iteratedDeriv i id x * iteratedDeriv (j - i) f x) =
      (∑ i ∈ Finset.range 2,
      (j.choose i : ℝ) * iteratedDeriv i id x * iteratedDeriv (j - i) f x) := by
    symm
    apply Finset.sum_subset (show Finset.range 2 ⊆ Finset.range (j + 1) from Finset.range_subset_range.mpr (by omega))
    intro i hi hni
    have hi2 : 2 ≤ i := by
      have hni' : ¬ i < 2 := by simpa [Finset.mem_range] using hni
      omega
    have hi0 : i ≠ 0 := by omega
    have hi1 : i ≠ 1 := by omega
    have h0 : iteratedDeriv i id x = 0 := by simp [hid, hi0, hi1]
    rw [h0]
    ring
  rw [hsum, Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.choose_zero_right,
    Nat.cast_one, Nat.choose_one_right, hid, Nat.sub_zero, ↓reduceIte, one_mul,
    Nat.cast_ofNat, Nat.sub_add_cancel (by omega : 1 ≤ j), zero_add]
  simp only [one_ne_zero, ↓reduceIte]
  ring

/-- The derivative of a product of identical PGF factors is bounded by the labelled
multinomial sum. -/
lemma iteratedDeriv_pgf_pow_le (μ : PMF ℕ) {b x : ℝ} (hb : 0 < b) (hx : |x| < b)
    (hcont : ∀ j : ℕ, ContDiffOn ℝ j (realPGF μ) (Set.Ioo (-b) b)) (m j : ℕ) :
    |iteratedDeriv j (fun z : ℝ => realPGF μ z ^ m) x| ≤
      ∑ p ∈ (Finset.univ : Finset (Fin m)).sym j,
        (p : Multiset (Fin m)).countPerms *
          (∏ i, |iteratedDeriv ((p : Multiset (Fin m)).count i) (realPGF μ) x|) := by
  let S : Set ℝ := Set.Ioo (-b) b
  have hxS : x ∈ S := abs_lt.mp hx
  have H := norm_iteratedFDerivWithin_prod_le
    (𝕜 := ℝ) (A' := ℝ) (u := (Finset.univ : Finset (Fin m)))
    (f := fun _ : Fin m => realPGF μ) (N := (j : ℕ∞ω))
    (fun i _ => hcont j) isOpen_Ioo.uniqueDiffOn hxS le_rfl
  simp only [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    iteratedDerivWithin_of_isOpen isOpen_Ioo hxS, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Real.norm_eq_abs] at H
  exact H

/-- A helper for the eventual PGF recursion on a neighborhood of the tilt. -/
lemma realPGF_step_recurrence_eventually (m : ℕ) (μ : PMF ℕ) {b x : ℝ}
    (hb : 0 < b) (hx0 : 0 < x) (hxb : x < b)
    (h : Summable fun k : ℕ => b ^ k * (μ k).toReal) :
    (fun z : ℝ => z * realPGF (step m μ) z) =ᶠ[𝓝 x]
      (fun z : ℝ => realPGF μ z ^ m + (z - 1) * (μ 0).toReal ^ m) := by
  filter_upwards [mem_nhds_iff.mpr ⟨Set.Ioo 0 b, fun z hz => hz, isOpen_Ioo,
    ⟨hx0, hxb⟩⟩] with z hz
  exact realPGF_step_recurrence m μ hz.1 (by
    rw [← summable_realPGF_iff μ hz.1.le]
    exact summable_realPGF_of_abs_lt μ (by rw [abs_of_pos hz.1]; exact hz.2) hb h)

/-- The multinomial weight attached to a symmetric labelled product. -/
noncomputable def multiWeight {m j : ℕ} (F : ℕ → ℝ) (p : Sym (Fin m) j) : ℝ :=
  (p : Multiset (Fin m)).countPerms * ∏ i, F ((p : Multiset (Fin m)).count i)

/-- Split-order indices: every slot has order strictly below `j`. -/
noncomputable def splitSym (m j : ℕ) : Finset (Sym (Fin m) j) :=
  (Finset.univ : Finset (Fin m)).sym j |>.filter fun p =>
    ∀ i, (p : Multiset (Fin m)).count i < j

lemma multiWeight_nonneg {m j : ℕ} {F : ℕ → ℝ} (hF : ∀ a, 0 ≤ F a)
    (p : Sym (Fin m) j) : 0 ≤ multiWeight F p := by
  dsimp [multiWeight]
  exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => hF _)

/-- Removing the top-order slots from the PGF power estimate. -/
lemma iteratedDeriv_pgf_pow_step_le (μ : PMF ℕ) {b x : ℝ} (hb : 0 < b) (hx : |x| < b)
    (hcont : ∀ j : ℕ, ContDiffOn ℝ j (realPGF μ) (Set.Ioo (-b) b))
    (F : ℕ → ℝ) (hF : ∀ a, 0 ≤ F a)
    (hderiv : ∀ r, iteratedDeriv r (realPGF μ) x = F r) (m j : ℕ) :
    |iteratedDeriv j (fun z : ℝ => realPGF μ z ^ m) x| ≤
      (m : ℝ) * F 0 ^ (m - 1) * F j + ∑ p ∈ splitSym m j, multiWeight F p := by
  classical
  have H := iteratedDeriv_pgf_pow_le μ hb hx hcont m j
  simp_rw [hderiv, abs_of_nonneg (hF _)] at H
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.sym j)
    (fun p => ∀ i, (p : Multiset (Fin m)).count i < j)] at H
  let T : Finset (Sym (Fin m) j) := (Finset.univ : Finset (Fin m)).sym j |>.filter fun p =>
    ¬ ∀ i, (p : Multiset (Fin m)).count i < j
  simp only [multiWeight, splitSym] at H ⊢
  change |iteratedDeriv j (fun z => realPGF μ z ^ m) x| ≤
    (∑ p ∈ splitSym m j, multiWeight F p) + ∑ p ∈ T, multiWeight F p at H
  let slot : {p // p ∈ T} → Fin m := fun p => Classical.choose (not_forall.mp
    (Finset.mem_filter.mp p.property).2)
  have hslot (p : {p // p ∈ T}) :
      (p : Multiset (Fin m)).count (slot p) = j := by
    have hc := Classical.choose_spec (not_forall.mp (Finset.mem_filter.mp p.property).2)
    apply le_antisymm _ (le_of_not_gt hc)
    calc
      (p : Multiset (Fin m)).count (slot p) ≤ (p : Multiset (Fin m)).card :=
        Multiset.count_le_card (slot p) (p : Multiset (Fin m))
      _ = j := (p : Sym (Fin m) j).prop
  have hreplicate (p : {p // p ∈ T}) : (p : Sym (Fin m) j) = Sym.replicate j (slot p) := by
    apply Sym.eq_replicate.mpr
    intro b hb
    have hcount : (p : Multiset (Fin m)).count (slot p) = (p : Multiset (Fin m)).card :=
      (hslot p).trans (p : Sym (Fin m) j).prop.symm
    have H := Multiset.count_eq_card.mp hcount
    exact (H b hb).symm
  have hinj : Function.Injective slot := by
    intro p q hpq
    apply Subtype.ext
    rw [hreplicate p, hreplicate q, hpq]
  have hcard : T.card ≤ m := by
    let slotU : {p // p ∈ T} → (Finset.univ : Finset (Fin m)) := fun p =>
      ⟨slot p, Finset.mem_univ _⟩
    have hinjU : Function.Injective slotU := by
      intro p q hpq
      exact hinj (congrArg Subtype.val hpq)
    have hc : T.card ≤ (Finset.univ : Finset (Fin m)).card :=
      Finset.card_le_card_of_injective (s := T) (t := Finset.univ) (f := slotU) hinjU
    simpa using hc
  have htop : (∑ p ∈ T, multiWeight F p) = T.card * (F 0 ^ (m - 1) * F j) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro p hp
    let q : {p // p ∈ T} := ⟨p, hp⟩
    have hr := hreplicate q
    change multiWeight F (q : Sym (Fin m) j) = _
    rw [hr]
    dsimp [multiWeight]
    simp only [Sym.coe_replicate, Multiset.count_replicate_self, Multiset.count_replicate,
      Multiset.card_replicate]
    rw [show (Multiset.replicate j (slot q) : Multiset (Fin m)).countPerms = 1 by
      rw [Multiset.countPerms_filter_ne (slot q)]
      have hz : Multiset.filter (fun x => ¬slot q = x) (Multiset.replicate j (slot q)) = 0 := by
        apply Multiset.filter_eq_nil.mpr
        intro a ha
        simp only [Multiset.mem_replicate] at ha
        exact fun h => h ha.2.symm
      rw [hz, Multiset.countPerms_zero]
      simp [Multiset.card_replicate, Multiset.count_replicate_self]]
    simp only [Nat.cast_one, one_mul]
    have heq : (fun i : Fin m => F (if slot q = i then j else 0)) =
        (fun i : Fin m => if i = slot q then F j else F 0) := by
      funext i
      by_cases hi : i = slot q
      · subst i
        simp
      · have hi' : slot q ≠ i := Ne.symm hi
        simp [hi, hi']
    rw [heq]
    have Hprod := Finset.prod_erase_mul (Finset.univ : Finset (Fin m))
        (fun i => if (i : Fin m) = slot q then F j else F 0) (Finset.mem_univ (slot q))
    rw [if_pos rfl] at Hprod
    rw [← Hprod]
    have hlow : (∏ i ∈ Finset.univ.erase (slot q),
        if (i : Fin m) = slot q then F j else F 0) = F 0 ^ (m - 1) := by
      have he : (∏ i ∈ Finset.univ.erase (slot q),
          if (i : Fin m) = slot q then F j else F 0) = ∏ _i ∈ Finset.univ.erase (slot q), F 0 := by
        apply Finset.prod_congr rfl
        intro i hi
        exact if_neg (Finset.ne_of_mem_erase hi)
      rw [he, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    rw [hlow, mul_comm]
  have hTnonneg : 0 ≤ F 0 ^ (m - 1) * F j :=
    mul_nonneg (pow_nonneg (hF 0) _) (hF j)
  calc
    |iteratedDeriv j (fun z => realPGF μ z ^ m) x| ≤
        (∑ p ∈ splitSym m j, multiWeight F p) + ∑ p ∈ T, multiWeight F p := H
    _ = (∑ p ∈ splitSym m j, multiWeight F p) + T.card * (F 0 ^ (m - 1) * F j) := by
      rw [htop]
    _ ≤ (∑ p ∈ splitSym m j, multiWeight F p) + m * (F 0 ^ (m - 1) * F j) := by
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        (show (T.card : ℝ) ≤ (m : ℝ) by exact_mod_cast hcard) hTnonneg) _
    _ = (m : ℝ) * F 0 ^ (m - 1) * F j + ∑ p ∈ splitSym m j, multiWeight F p := by ring

/-- The combinatorial weight used in the split-order recursion. -/
noncomputable def orderWeight (a : ℕ) : ℝ :=
  if a ≤ 2 then 1 else ((a : ℝ) * ((a : ℝ) - 1))⁻¹

lemma orderWeight_nonneg (a : ℕ) : 0 ≤ orderWeight a := by
  dsimp [orderWeight]
  split_ifs with h
  · exact zero_le_one
  · have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
    exact inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg a) (sub_nonneg.mpr ha1))

lemma sum_range_orderWeight_eq {j : ℕ} (hj : 2 ≤ j) :
    (∑ a ∈ Finset.range (j + 1), orderWeight a) = (7 : ℝ) / 2 - (j : ℝ)⁻¹ := by
  induction j, hj using Nat.le_induction with
  | base =>
      norm_num [orderWeight, Finset.sum_range_succ]
  | succ j hj ih =>
      rw [Finset.sum_range_succ, ih]
      have hj0 : j ≠ 0 := by omega
      have hnext : orderWeight (j + 1) = (j : ℝ)⁻¹ - ((j + 1 : ℕ) : ℝ)⁻¹ := by
        simp only [orderWeight, not_le.mpr (by omega : 2 < j + 1), ↓reduceIte]
        push_cast
        field_simp [show (j : ℝ) ≠ 0 by exact_mod_cast hj0,
          show ((j + 1 : ℕ) : ℝ) ≠ 0 by exact_mod_cast (Nat.succ_ne_zero j)]
        ring
      rw [hnext]
      push_cast
      field_simp [show (j : ℝ) ≠ 0 by exact_mod_cast hj0]
      ring

lemma sum_range_orderWeight_le (j : ℕ) :
    (∑ a ∈ Finset.range (j + 1), orderWeight a) ≤ (7 : ℝ) / 2 := by
  by_cases hj : 2 ≤ j
  · rw [sum_range_orderWeight_eq hj]
    have hinv : 0 ≤ ((j : ℝ)⁻¹) := inv_nonneg.mpr (Nat.cast_nonneg j)
    linarith
  · interval_cases j <;> norm_num [orderWeight, Finset.sum_range_succ]

/-- The full coefficient estimate, by induction on the finite slot set. -/
lemma sum_weight_sym_insert {α : Type*} [Fintype α] [DecidableEq α] {u : Finset α} {a : α}
    (ha : a ∉ u) (j : ℕ) :
    (∑ p ∈ (insert a u).sym j, ∏ i ∈ insert a u, orderWeight ((p : Multiset α).count i)) =
      ∑ r ∈ Finset.range (j + 1), orderWeight r *
        (∑ q ∈ u.sym (j - r), ∏ i ∈ u, orderWeight ((q : Multiset α).count i)) := by
  classical
  rw [← Finset.sum_coe_sort ((insert a u).sym j)]
  rw [Finset.sum_equiv (Finset.symInsertEquiv ha) (t := Finset.univ)
    (g := fun z : (r : Fin (j + 1)) × (u.sym (j - r)) =>
      orderWeight z.1 * ∏ i ∈ u, orderWeight ((z.2 : Multiset α).count i))
    (by simp) (by
      intro p hp
      rw [Finset.prod_insert ha]
      let r := (Finset.symInsertEquiv ha) p
      have hr : r.2.1.fill a r.1 = p.1 := p.1.fill_filterNe a
      change orderWeight (Multiset.count a p.1) *
          (∏ x ∈ u, orderWeight (Multiset.count x p.1)) =
        orderWeight r.1 * ∏ x ∈ u, orderWeight (Multiset.count x r.2.1)
      rw [← hr]
      · rw [Sym.count_coe_fill_self_of_notMem (by
          intro hmem
          exact (Multiset.mem_filter.mp hmem).2 rfl)]
        simp only [Fin.val_eq_val, Sym.count_coe_fill_of_ne, Sym.coe_fill]
        congr 1
        apply Finset.prod_congr rfl
        intro x hx
        rw [← Sym.coe_fill, Sym.count_coe_fill_of_ne (by
          intro heq
          subst x
          exact ha hx)]
)]
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_range]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mul_sum]
  conv_rhs => rw [← Finset.sum_coe_sort]


lemma sum_weight_sym_le {α : Type*} [Fintype α] [DecidableEq α] (u : Finset α) (j : ℕ) :
    (∑ p ∈ u.sym j, ∏ i ∈ u, orderWeight ((p : Multiset α).count i)) ≤
      ((7 : ℝ) / 2) ^ u.card := by
  classical
  induction u using Finset.induction generalizing j with
  | empty =>
      cases j with
      | zero => simp
      | succ j => simp
  | insert a u ha ih =>
      rw [sum_weight_sym_insert ha, Finset.card_insert_of_notMem ha]
      calc
        (∑ r ∈ Finset.range (j + 1), orderWeight r *
            (∑ q ∈ u.sym (j - r), ∏ i ∈ u, orderWeight ((q : Multiset α).count i))) ≤
            ∑ r ∈ Finset.range (j + 1), orderWeight r * ((7 : ℝ) / 2) ^ u.card := by
          apply Finset.sum_le_sum
          intro r hr
          exact mul_le_mul_of_nonneg_left (ih (j - r)) (orderWeight_nonneg r)
        _ = (∑ r ∈ Finset.range (j + 1), orderWeight r) * ((7 : ℝ) / 2) ^ u.card := by
          rw [Finset.sum_mul]
        _ ≤ (7 : ℝ) / 2 * ((7 : ℝ) / 2) ^ u.card :=
          mul_le_mul_of_nonneg_right (sum_range_orderWeight_le j) (by positivity)
        _ = ((7 : ℝ) / 2) ^ (u.card + 1) := by rw [pow_succ']
        _ = ((7 : ℝ) / 2) ^ (u.card + 1) := rfl


lemma sum_le_sum_of_injOn_real {α β : Type*} (s : Finset α) (t : Finset β)
    (f : α → ℝ) (g : β → ℝ) (i : α → β)
    (hi : ∀ a ∈ s, i a ∈ t) (hinj : Set.InjOn i s)
    (hfg : ∀ a ∈ s, f a = g (i a)) (hg : ∀ b ∈ t, 0 ≤ g b) :
    (∑ a ∈ s, f a) ≤ ∑ b ∈ t, g b := by
  classical
  calc
    (∑ a ∈ s, f a) = ∑ b ∈ s.image i, g b := by
      apply Finset.sum_bij (fun a _ => i a)
      · intro a ha
        exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
      · intro a₁ ha₁ a₂ ha₂ h
        exact hinj ha₁ ha₂ h
      · intro b hb
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
        exact ⟨a, ha, rfl⟩
      · intro a ha
        exact hfg a ha
    _ ≤ ∑ b ∈ t, g b := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.image_subset_iff.mpr hi
      · intro b hb _
        exact hg b hb

/-- The truncated generating function of the order weights, summed over all
cardinalities, is bounded by the product of the one-coordinate sums. -/
lemma sum_range_weight_sym_le {α : Type*} [DecidableEq α] (u : Finset α) (j : ℕ) :
    (∑ k ∈ Finset.range (j + 1),
      ∑ p ∈ u.sym k, ∏ i ∈ u, orderWeight ((p : Multiset α).count i)) ≤
      ((7 : ℝ) / 2) ^ u.card := by
  classical
  let D := (Finset.range (j + 1)).sigma fun k => u.sym k
  let E := u.pi fun _ => Finset.range (j + 1)
  let encode : (Σ k : ℕ, Sym α k) → (∀ a, a ∈ u → ℕ) := fun z a _ =>
    (z.2 : Multiset α).count a
  have hmaps : ∀ z ∈ D, encode z ∈ E := by
    intro z hz
    obtain ⟨hk, hq⟩ := Finset.mem_sigma.mp hz
    apply Finset.mem_pi.mpr
    intro a ha
    apply Finset.mem_range.mpr
    calc
      (z.2 : Multiset α).count a ≤ (z.2 : Multiset α).card := Multiset.count_le_card _ _
      _ = z.1 := z.2.prop
      _ < j + 1 := Finset.mem_range.mp hk
  have hinj : Set.InjOn encode D := by
    rintro ⟨k, q⟩ hz ⟨l, r⟩ hr heq
    have hqmem := (Finset.mem_sigma.mp hz).2
    have hrmem := (Finset.mem_sigma.mp hr).2
    have hcount (a : α) (ha : a ∈ u) :
        (q : Multiset α).count a = (r : Multiset α).count a := by
      exact congrFun (congrFun heq a) ha
    have hkl : k = l := by
      calc
        k = ∑ a ∈ u, (q : Multiset α).count a :=
          (Finset.sum_count_of_mem_sym hqmem).symm
        _ = ∑ a ∈ u, (r : Multiset α).count a := by
          apply Finset.sum_congr rfl
          intro a ha
          exact hcount a ha
        _ = l := Finset.sum_count_of_mem_sym hrmem
    subst l
    have hqr : q = r := by
      apply Sym.ext
      apply Multiset.ext.mpr
      intro a
      by_cases ha : a ∈ u
      · exact hcount a ha
      · have hq0 : (q : Multiset α).count a = 0 := Multiset.count_eq_zero.mpr (by
          intro hmem
          exact ha (Finset.mem_sym_iff.mp hqmem a hmem))
        have hr0 : (r : Multiset α).count a = 0 := Multiset.count_eq_zero.mpr (by
          intro hmem
          exact ha (Finset.mem_sym_iff.mp hrmem a hmem))
        rw [hq0, hr0]
    cases hqr
    rfl
  have hnonneg : ∀ f ∈ E, 0 ≤ ∏ a ∈ u.attach, orderWeight (f a.1 a.2) := by
    intro f hf
    exact Finset.prod_nonneg fun a _ => orderWeight_nonneg _
  calc
    (∑ k ∈ Finset.range (j + 1),
      ∑ p ∈ u.sym k, ∏ i ∈ u, orderWeight ((p : Multiset α).count i)) =
        ∑ z ∈ D, ∏ i ∈ u, orderWeight ((z.2 : Multiset α).count i) := by
      exact Finset.sum_sigma' (Finset.range (j + 1)) (fun k => u.sym k)
        (fun k p => ∏ i ∈ u, orderWeight ((p : Multiset α).count i))
    _ ≤
        ∑ f ∈ E, ∏ a ∈ u.attach, orderWeight (f a.1 a.2) := by
      apply sum_le_sum_of_injOn_real D E _ _ encode hmaps hinj _ hnonneg
      intro z hz
      exact (Finset.prod_attach u
        (fun a => orderWeight ((z.2 : Multiset α).count a))).symm
    _ = ∏ a ∈ u, ∑ b ∈ Finset.range (j + 1), orderWeight b := by
      symm
      exact Finset.prod_sum u (fun _ => Finset.range (j + 1)) (fun _ b => orderWeight b)
    _ ≤ ∏ _a ∈ u, (7 : ℝ) / 2 := by
      apply Finset.prod_le_prod₀
      · intro a ha
        exact Finset.sum_nonneg fun b _ => orderWeight_nonneg b
      · intro a ha
        exact sum_range_orderWeight_le j
    _ = ((7 : ℝ) / 2) ^ u.card := by simp [div_pow]


/-- A slot having the largest order in a finite labelled tuple. -/
noncomputable def maxOrderSlot {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {j : ℕ} (p : Sym α j) : α :=
  Classical.choose (Finset.exists_max_image Finset.univ
    (fun i => (p : Multiset α).count i) Finset.univ_nonempty)

lemma count_le_maxOrderSlot {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {j : ℕ} (p : Sym α j) (i : α) :
    (p : Multiset α).count i ≤ (p : Multiset α).count (maxOrderSlot p) := by
  exact (Classical.choose_spec (Finset.exists_max_image Finset.univ
    (fun i => (p : Multiset α).count i) Finset.univ_nonempty)).2 i (Finset.mem_univ i)

lemma orderWeight_le_of_mul_le {m j v : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j) (hv : 3 ≤ v)
    (hjv : j ≤ m * v) :
    orderWeight v ≤ 2 * (m : ℝ) ^ 2 / (j : ℝ) ^ 2 := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hvR : (3 : ℝ) ≤ v := by exact_mod_cast hv
  have hjvR : (j : ℝ) ≤ (m : ℝ) * v := by exact_mod_cast hjv
  have hj0 : 0 < j := by omega
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj0
  have hden : (0 : ℝ) < (v : ℝ) * ((v : ℝ) - 1) := by nlinarith
  simp only [orderWeight, not_le.mpr (by omega : 2 < v), ↓reduceIte, inv_eq_one_div]
  apply (div_le_div_iff₀ hden (sq_pos_of_pos hjR)).2
  have hsq : (j : ℝ) ^ 2 ≤ ((m : ℝ) * v) ^ 2 := by
    simpa only [pow_two] using mul_self_le_mul_self (Nat.cast_nonneg j) hjvR
  have hvsq : (v : ℝ) ^ 2 ≤ 2 * ((v : ℝ) * ((v : ℝ) - 1)) := by nlinarith
  have hm0 : (0 : ℝ) ≤ (m : ℝ) ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hvsq hm0]

/-- Marking a largest high-order slot and summing all choices of the remaining
slots gives the quadratic reverse factor in `j`. -/
lemma sum_high_orderWeight_le {m j : ℕ} (hm : 1 ≤ m) (hj : 4 ≤ j) :
    (∑ p ∈ ((Finset.univ : Finset (Fin m)).sym j).filter
        (fun p : Sym (Fin m) j => ¬ ∀ i, (p : Multiset (Fin m)).count i ≤ 2),
      ∏ i, orderWeight ((p : Multiset (Fin m)).count i)) ≤
      (2 * (m : ℝ) ^ 3 / (j : ℝ) ^ 2) * ((7 : ℝ) / 2) ^ (m - 1) := by
  classical
  letI : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let S := ((Finset.univ : Finset (Fin m)).sym j).filter
    (fun p : Sym (Fin m) j => ¬ ∀ i, (p : Multiset (Fin m)).count i ≤ 2)
  let V := (Finset.range (j + 1)).filter fun v => 3 ≤ v ∧ j ≤ m * v
  let R := Finset.univ.sigma fun r : Fin m => V.sigma fun v =>
    (Finset.univ.erase r).sym (j - v)
  let decode : Sym (Fin m) j → (Σ _r : Fin m, Σ v : ℕ, Sym (Fin m) (j - v)) := fun p =>
    let r := maxOrderSlot p
    ⟨r, ⟨(p.filterNe r).1, (p.filterNe r).2⟩⟩
  have hmaps : ∀ p ∈ S, decode p ∈ R := by
    intro p hp
    have hpS := (Finset.mem_filter.mp hp).1
    have hhigh := (Finset.mem_filter.mp hp).2
    push_neg at hhigh
    obtain ⟨i, hi⟩ := hhigh
    let r := maxOrderSlot p
    have hmax := count_le_maxOrderSlot p i
    have hvr : 3 ≤ (p : Multiset (Fin m)).count r := by dsimp [r]; omega
    have hsum : (∑ i : Fin m, (p : Multiset (Fin m)).count i) ≤
        ∑ _i : Fin m, (p : Multiset (Fin m)).count r := by
      apply Finset.sum_le_sum
      intro i hi
      exact count_le_maxOrderSlot p i
    rw [Finset.sum_count_of_mem_sym hpS] at hsum
    have hjr : j ≤ m * (p : Multiset (Fin m)).count r := by
      simpa [nsmul_eq_mul] using hsum
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_univ r, ?_⟩
    apply Finset.mem_sigma.mpr
    refine ⟨?_, ?_⟩
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_range.mpr (p.filterNe r).1.is_lt, hvr, hjr⟩
    · exact Finset.sym_filterNe_mem r hpS
  have hinj : Set.InjOn decode S := by
    intro p hp q hq heq
    obtain ⟨hr, hz⟩ := Sigma.ext_iff.mp heq
    dsimp [decode] at hr hz
    let r := maxOrderSlot p
    change r = maxOrderSlot q at hr
    rw [← hr] at hz
    have hz' := eq_of_heq hz
    have hqm : ((p.filterNe r).2 : Multiset (Fin m)) =
        ((q.filterNe r).2 : Multiset (Fin m)) := by
      exact congrArg (fun z : Σ v : ℕ, Sym (Fin m) (j - v) =>
        (z.2 : Multiset (Fin m))) hz'
    have hfilter : p.filterNe r = q.filterNe r := Sym.sigma_sub_ext hqm
    calc
      p = (p.filterNe r).2.fill r (p.filterNe r).1 := (p.fill_filterNe r).symm
      _ = (q.filterNe r).2.fill r (q.filterNe r).1 := congrArg
        (fun z : Σ _i : Fin (j + 1), Sym (Fin m) (j - _i) => z.2.fill r z.1) hfilter
      _ = q := q.fill_filterNe r
  have hfactor : ∀ p ∈ S,
      (∏ i, orderWeight ((p : Multiset (Fin m)).count i)) =
        orderWeight (p.filterNe (maxOrderSlot p)).1 *
          ∏ i ∈ Finset.univ.erase (maxOrderSlot p),
            orderWeight (((p.filterNe (maxOrderSlot p)).2 : Multiset (Fin m)).count i) := by
    intro p hp
    let r := maxOrderSlot p
    have hr : (p.filterNe r).2.fill r (p.filterNe r).1 = p := p.fill_filterNe r
    have hrmem : r ∉ (p.filterNe r).2 := by
      intro hmem
      exact (Multiset.mem_filter.mp hmem).2 rfl
    calc
      (∏ i, orderWeight ((p : Multiset (Fin m)).count i)) =
          orderWeight ((p : Multiset (Fin m)).count r) *
            ∏ i ∈ Finset.univ.erase r, orderWeight ((p : Multiset (Fin m)).count i) := by
        rw [mul_comm]
        exact (Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ r)).symm
      _ = orderWeight (p.filterNe r).1 *
            ∏ i ∈ Finset.univ.erase r,
              orderWeight (((p.filterNe r).2 : Multiset (Fin m)).count i) := by
        have hself : (p : Multiset (Fin m)).count r = (p.filterNe r).1 := by
          conv_lhs => rw [← hr]
          exact Sym.count_coe_fill_self_of_notMem hrmem
        rw [hself]
        congr 1
        apply Finset.prod_congr rfl
        intro i hi
        conv_lhs => rw [← hr]
        exact congrArg orderWeight (Sym.count_coe_fill_of_ne (Finset.ne_of_mem_erase hi))
  have hnonneg : ∀ z ∈ R, 0 ≤ orderWeight z.2.1 *
      ∏ i ∈ Finset.univ.erase z.1,
        orderWeight ((z.2.2 : Multiset (Fin m)).count i) := by
    intro z hz
    exact mul_nonneg (orderWeight_nonneg _) (Finset.prod_nonneg fun i _ => orderWeight_nonneg _)
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hjR : (4 : ℝ) ≤ j := by exact_mod_cast hj
  have hD : 0 ≤ 2 * (m : ℝ) ^ 2 / (j : ℝ) ^ 2 := by positivity
  calc
    (∑ p ∈ S, ∏ i, orderWeight ((p : Multiset (Fin m)).count i)) ≤
        ∑ z ∈ R, orderWeight z.2.1 *
          ∏ i ∈ Finset.univ.erase z.1,
            orderWeight ((z.2.2 : Multiset (Fin m)).count i) := by
      apply sum_le_sum_of_injOn_real S R _ _ decode hmaps hinj _ hnonneg
      intro p hp
      exact hfactor p hp
    _ ≤ ∑ z ∈ R, (2 * (m : ℝ) ^ 2 / (j : ℝ) ^ 2) *
          ∏ i ∈ Finset.univ.erase z.1,
            orderWeight ((z.2.2 : Multiset (Fin m)).count i) := by
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨hr, hz⟩ := Finset.mem_sigma.mp hz
      obtain ⟨hv, hq⟩ := Finset.mem_sigma.mp hz
      have hv' := (Finset.mem_filter.mp hv).2
      exact mul_le_mul_of_nonneg_right
        (orderWeight_le_of_mul_le hm (by omega) hv'.1 hv'.2)
        (Finset.prod_nonneg fun i _ => orderWeight_nonneg _)
    _ = (2 * (m : ℝ) ^ 2 / (j : ℝ) ^ 2) *
          ∑ z ∈ R, ∏ i ∈ Finset.univ.erase z.1,
            orderWeight ((z.2.2 : Multiset (Fin m)).count i) := by rw [Finset.mul_sum]
    _ ≤ (2 * (m : ℝ) ^ 2 / (j : ℝ) ^ 2) *
          ∑ r : Fin m, ∑ v ∈ Finset.range (j + 1),
            ∑ q ∈ (Finset.univ.erase r).sym (j - v),
              ∏ i ∈ Finset.univ.erase r, orderWeight ((q : Multiset (Fin m)).count i) := by
      apply mul_le_mul_of_nonneg_left _ hD
      simp only [R, Finset.sum_sigma]
      apply Finset.sum_le_sum
      intro r hr
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset _ _
      · intro v hv hnot
        exact Finset.sum_nonneg fun q _ => Finset.prod_nonneg fun i _ => orderWeight_nonneg _
    _ ≤ (2 * (m : ℝ) ^ 2 / (j : ℝ) ^ 2) *
          ∑ _r : Fin m, ((7 : ℝ) / 2) ^ ((Finset.univ : Finset (Fin m)).card - 1) := by
      apply mul_le_mul_of_nonneg_left _ hD
      apply Finset.sum_le_sum
      intro r hr
      conv_lhs => rw [← Finset.sum_range_reflect]
      have heq : (∑ v ∈ Finset.range (j + 1),
          ∑ q ∈ (Finset.univ.erase r).sym (j - (j + 1 - 1 - v)),
            ∏ i ∈ Finset.univ.erase r, orderWeight ((q : Multiset (Fin m)).count i)) =
          ∑ v ∈ Finset.range (j + 1),
            ∑ q ∈ (Finset.univ.erase r).sym v,
              ∏ i ∈ Finset.univ.erase r, orderWeight ((q : Multiset (Fin m)).count i) := by
        apply Finset.sum_congr rfl
        intro v hv
        have hsub : j - (j + 1 - 1 - v) = v := by
          have := Finset.mem_range.mp hv
          omega
        rw [hsub]
      rw [heq]
      simpa only [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin] using sum_range_weight_sym_le (Finset.univ.erase r) j
    _ = (2 * (m : ℝ) ^ 3 / (j : ℝ) ^ 2) * ((7 : ℝ) / 2) ^ (m - 1) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      ring


/-- Number of slots having positive order. -/
noncomputable def splitEta {m j : ℕ} (p : Sym (Fin m) j) : ℕ :=
  (Finset.univ.filter fun i => (p : Multiset (Fin m)).count i ≠ 0).card

lemma two_le_splitEta {m j : ℕ} (hj : 2 ≤ j) {p : Sym (Fin m) j}
    (hp : p ∈ splitSym m j) : 2 ≤ splitEta p := by
  classical
  have hpS : p ∈ (Finset.univ : Finset (Fin m)).sym j := by
    exact (Finset.mem_filter.mp hp).1
  have hsplit : ∀ i, (p : Multiset (Fin m)).count i < j := by
    exact (Finset.mem_filter.mp hp).2
  let U := Finset.univ.filter fun i : Fin m => (p : Multiset (Fin m)).count i ≠ 0
  have hzero : (∑ i ∈ Finset.univ.filter
      (fun i => ¬ (p : Multiset (Fin m)).count i ≠ 0),
      (p : Multiset (Fin m)).count i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_filter, ne_eq, not_not] at hi
    exact hi.2
  have hdecomp := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin m => (p : Multiset (Fin m)).count i ≠ 0)
    (fun i => (p : Multiset (Fin m)).count i)
  have hsum := Finset.sum_count_of_mem_sym hpS
  have hfull : (∑ i ∈ U, (p : Multiset (Fin m)).count i) = j := by
    calc
      (∑ i ∈ U, (p : Multiset (Fin m)).count i) =
          (∑ i ∈ U, (p : Multiset (Fin m)).count i) +
            ∑ i ∈ Finset.univ.filter
              (fun i => ¬ (p : Multiset (Fin m)).count i ≠ 0),
              (p : Multiset (Fin m)).count i := by rw [hzero, add_zero]
      _ = ∑ i : Fin m, (p : Multiset (Fin m)).count i := hdecomp
      _ = j := hsum
  by_contra h
  have hU : U.card ≤ 1 := by dsimp [splitEta, U] at h ⊢; omega
  have hle : (∑ i ∈ U, (p : Multiset (Fin m)).count i) ≤ U.card * (j - 1) := by
    calc
      (∑ i ∈ U, (p : Multiset (Fin m)).count i) ≤ ∑ _i ∈ U, (j - 1) := by
        exact Finset.sum_le_sum (fun i hi => by specialize hsplit i; omega)
      _ = U.card * (j - 1) := by simp
  have hjle : j ≤ j - 1 := by
    calc
      j = ∑ i ∈ U, (p : Multiset (Fin m)).count i := hfull.symm
      _ ≤ U.card * (j - 1) := hle
      _ ≤ 1 * (j - 1) := Nat.mul_le_mul_right _ hU
      _ = j - 1 := one_mul _
  omega

/-- The low-order contribution, with its quadratic factor retained on the left. -/
lemma sum_low_orderWeight_sq_le {m j : ℕ} (hm : 1 ≤ m) (hj : 4 ≤ j) :
    (j : ℝ) ^ 2 *
      (∑ p ∈ (splitSym m j).filter
        (fun p : Sym (Fin m) j => ∀ i, (p : Multiset (Fin m)).count i ≤ 2),
        ∏ i, orderWeight ((p : Multiset (Fin m)).count i)) ≤
      (((2 * m + 1 : ℕ) : ℝ) ^ m) * (2 * (m : ℝ)) ^ 2 := by
  classical
  let L := (splitSym m j).filter
    (fun p : Sym (Fin m) j => ∀ i, (p : Multiset (Fin m)).count i ≤ 2)
  let encode : Sym (Fin m) j → (Fin m → Fin (j + 1)) := fun p i =>
    ⟨(p : Multiset (Fin m)).count i,
      (by
        have hc := Multiset.count_le_card i (p : Multiset (Fin m))
        have hp : Multiset.card (p : Multiset (Fin m)) = j := p.2
        rw [hp] at hc
        exact Nat.lt_succ_of_le hc)⟩
  have hcard : L.card ≤ (j + 1) ^ m := by
    let encL : L → (Fin m → Fin (j + 1)) := fun p => encode p.1
    have hinj : Function.Injective encL := by
      intro p q heq
      apply Subtype.ext
      apply Sym.ext
      apply Multiset.ext.mpr
      intro i
      exact Fin.ext_iff.mp (congrFun heq i)
    calc
      L.card ≤ Fintype.card (Fin m → Fin (j + 1)) := by
        simpa only [Fintype.card_coe] using Fintype.card_le_of_injective encL hinj
      _ = (j + 1) ^ m := by simp
  have hsum : (∑ p ∈ L, ∏ i, orderWeight ((p : Multiset (Fin m)).count i)) =
      (L.card : ℝ) := by
    calc
      (∑ p ∈ L, ∏ i, orderWeight ((p : Multiset (Fin m)).count i)) =
          ∑ _p ∈ L, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.prod_eq_one
        intro i hi
        simp only [orderWeight, if_pos ((Finset.mem_filter.mp hp).2 i)]
      _ = (L.card : ℝ) := by simp
  change (j : ℝ) ^ 2 * (∑ p ∈ L, _) ≤ _
  by_cases hL : L.Nonempty
  · obtain ⟨p, hp⟩ := hL
    have hpS : p ∈ (Finset.univ : Finset (Fin m)).sym j := by
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    have hsumj : j = ∑ i : Fin m, (p : Multiset (Fin m)).count i :=
      (Finset.sum_count_of_mem_sym hpS).symm
    have hjm : j ≤ 2 * m := by
      calc
        j = ∑ i : Fin m, (p : Multiset (Fin m)).count i := hsumj
        _ ≤ ∑ _i : Fin m, 2 := by
          apply Finset.sum_le_sum
          intro i hi
          exact (Finset.mem_filter.mp hp).2 i
        _ = 2 * m := by simp [nsmul_eq_mul, mul_comm]
    have hjmR : (j : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hjm
    have hcardR : (L.card : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ m := by exact_mod_cast hcard
    rw [hsum]
    calc
      (j : ℝ) ^ 2 * (L.card : ℝ) ≤
          (2 * (m : ℝ)) ^ 2 * ((j + 1 : ℕ) : ℝ) ^ m := by
        exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg j) hjmR 2)
          hcardR (Nat.cast_nonneg _) (sq_nonneg _)
      _ ≤ (2 * (m : ℝ)) ^ 2 * (((2 * m + 1 : ℕ) : ℝ) ^ m) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        apply pow_le_pow_left₀ (by positivity) _ m
        exact_mod_cast Nat.add_le_add_right (by omega : j ≤ 2 * m) 1
      _ = (((2 * m + 1 : ℕ) : ℝ) ^ m) * (2 * (m : ℝ)) ^ 2 := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hL]
    simp only [Finset.sum_empty, mul_zero]
    positivity


/-- Finite combinatorial constant in the split-order estimate. -/
noncomputable def splitOrderConst (m : ℕ) : ℝ :=
  (((2 * m + 1 : ℕ) : ℝ) ^ m) * (2 * (m : ℝ)) ^ 2 +
    2 * (m : ℝ) ^ 3 * ((7 : ℝ) / 2) ^ (m - 1)

lemma split_orderWeight_sq_le {m j : ℕ} (hm : 1 ≤ m) (hj : 4 ≤ j) :
    (j : ℝ) ^ 2 *
      (∑ p ∈ splitSym m j, ∏ i, orderWeight ((p : Multiset (Fin m)).count i)) ≤
      splitOrderConst m := by
  classical
  let L := (splitSym m j).filter
    (fun p : Sym (Fin m) j => ∀ i, (p : Multiset (Fin m)).count i ≤ 2)
  let H := (splitSym m j).filter
    (fun p : Sym (Fin m) j => ¬ ∀ i, (p : Multiset (Fin m)).count i ≤ 2)
  let H' := ((Finset.univ : Finset (Fin m)).sym j).filter
    (fun p : Sym (Fin m) j => ¬ ∀ i, (p : Multiset (Fin m)).count i ≤ 2)
  have hHH' : (∑ p ∈ H, ∏ i, orderWeight ((p : Multiset (Fin m)).count i)) ≤
      ∑ p ∈ H', ∏ i, orderWeight ((p : Multiset (Fin m)).count i) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      apply Finset.mem_filter.mpr
      refine ⟨?_, (Finset.mem_filter.mp hp).2⟩
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    · intro p hp hnot
      exact Finset.prod_nonneg fun i _ => orderWeight_nonneg _
  have hhigh := hHH'.trans (sum_high_orderWeight_le hm hj)
  have hdecomp := Finset.sum_filter_add_sum_filter_not (splitSym m j)
    (fun p : Sym (Fin m) j => ∀ i, (p : Multiset (Fin m)).count i ≤ 2)
    (fun p => ∏ i, orderWeight ((p : Multiset (Fin m)).count i))
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  rw [← hdecomp]
  change (j : ℝ) ^ 2 * ((∑ p ∈ L, _) + ∑ p ∈ H, _) ≤ splitOrderConst m
  calc
    (j : ℝ) ^ 2 * ((∑ p ∈ L, _) + ∑ p ∈ H, _) =
        (j : ℝ) ^ 2 * (∑ p ∈ L, ∏ i, orderWeight ((p : Multiset (Fin m)).count i)) +
          (j : ℝ) ^ 2 * (∑ p ∈ H, ∏ i, orderWeight ((p : Multiset (Fin m)).count i)) := by
      rw [mul_add]
    _ ≤ (((2 * m + 1 : ℕ) : ℝ) ^ m) * (2 * (m : ℝ)) ^ 2 +
          (j : ℝ) ^ 2 * (∑ p ∈ H, ∏ i, orderWeight ((p : Multiset (Fin m)).count i)) := by
      exact add_le_add (show (j : ℝ) ^ 2 *
        (∑ p ∈ L, ∏ i, orderWeight ((p : Multiset (Fin m)).count i)) ≤ _
        from sum_low_orderWeight_sq_le hm hj) le_rfl
    _ ≤ (((2 * m + 1 : ℕ) : ℝ) ^ m) * (2 * (m : ℝ)) ^ 2 +
          (j : ℝ) ^ 2 * ((2 * (m : ℝ) ^ 3 / (j : ℝ) ^ 2) *
            ((7 : ℝ) / 2) ^ (m - 1)) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hhigh (sq_nonneg _))
    _ = splitOrderConst m := by
      dsimp [splitOrderConst]
      field_simp [ne_of_gt hj0]
      <;> ring

/-- The residual split-order counting estimate. -/
lemma split_order_weight_sum {m j : ℕ} (hm : 1 ≤ m) (hj : 4 ≤ j)
    {y : ℝ} (hy : 1 ≤ y) :
    (∑ p ∈ splitSym m j, y ^ (j - splitEta p - 2) *
      ∏ i, orderWeight ((p : Multiset (Fin m)).count i)) ≤
      splitOrderConst m * y ^ (j - 4) / (j : ℝ) ^ 2 := by
  classical
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hsq := split_orderWeight_sq_le (m := m) (j := j) hm hj
  have hweight : (∑ p ∈ splitSym m j,
      ∏ i, orderWeight ((p : Multiset (Fin m)).count i)) ≤
      splitOrderConst m / (j : ℝ) ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hj0)).2
    convert hsq using 1 <;> ring
  calc
    (∑ p ∈ splitSym m j, y ^ (j - splitEta p - 2) *
      ∏ i, orderWeight ((p : Multiset (Fin m)).count i)) ≤
        ∑ p ∈ splitSym m j, y ^ (j - 4) *
          ∏ i, orderWeight ((p : Multiset (Fin m)).count i) := by
      apply Finset.sum_le_sum
      intro p hp
      apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun i _ => orderWeight_nonneg _)
      apply pow_le_pow_right₀ hy
      have := two_le_splitEta (by omega : 2 ≤ j) hp
      omega
    _ = y ^ (j - 4) * ∑ p ∈ splitSym m j,
          ∏ i, orderWeight ((p : Multiset (Fin m)).count i) := by rw [Finset.mul_sum]
    _ ≤ y ^ (j - 4) * (splitOrderConst m / (j : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hweight (pow_nonneg (by linarith) _)
    _ = splitOrderConst m * y ^ (j - 4) / (j : ℝ) ^ 2 := by ring


/-- Powers of `y` and the normalization left after removing the low-order constants. -/
lemma split_residual_bound {m : ℕ} (hm : 1 ≤ m) {A Q y : ℝ}
    (hA : 1 ≤ A) (hQ : 1 ≤ Q) (hQy : 1 ≤ y) (hQupper : Q ≤ A * y ^ 2)
    {j eta a b e : ℕ} (hab : a + b ≤ m) (he : e + 2 * b + a = j - eta)
    (he0 : b = 0 → e = 0) :
    y ^ e * Q ^ b * (Real.sqrt Q) ^ a ≤ A ^ m * Q * y ^ (j - eta - 2) := by
  have hA0 : (0 : ℝ) ≤ A := by linarith
  have hQ0 : (0 : ℝ) ≤ Q := by linarith
  have hy0 : (0 : ℝ) ≤ y := by linarith
  have hsqrt0 : 0 ≤ Real.sqrt Q := Real.sqrt_nonneg Q
  have hsqrtQ : Real.sqrt Q ≤ A * y := by
    apply (Real.sqrt_le_left (by positivity)).2
    calc
      Q ≤ A * y ^ 2 := hQupper
      _ ≤ A ^ 2 * y ^ 2 := by
        exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg y)
      _ = (A * y) ^ 2 := by ring
  have hAy : 0 ≤ A * y := mul_nonneg hA0 hy0
  have hpowA {r : ℕ} (hr : r ≤ m) : A ^ r ≤ A ^ m :=
    pow_le_pow_right₀ hA hr
  have hpowY {r s : ℕ} (hrs : r ≤ s) : y ^ r ≤ y ^ s :=
    pow_le_pow_right₀ hQy hrs
  have hAmQ : 1 ≤ A ^ m * Q := by
    have hAm : 1 ≤ A ^ m := one_le_pow₀ hA
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ A ^ m * Q := mul_le_mul hAm hQ zero_le_one (by positivity)
  by_cases hb0 : b = 0
  · subst b
    by_cases ha2 : 2 ≤ a
    · have hs : (Real.sqrt Q) ^ a = Q * (Real.sqrt Q) ^ (a - 2) := by
        calc
          (Real.sqrt Q) ^ a = (Real.sqrt Q) ^ 2 * (Real.sqrt Q) ^ (a - 2) := by
            rw [← pow_add]
            congr
            omega
          _ = Q * (Real.sqrt Q) ^ (a - 2) := by rw [Real.sq_sqrt hQ0]
      have hpows : (Real.sqrt Q) ^ (a - 2) ≤ (A * y) ^ (a - 2) :=
        pow_le_pow_left₀ hsqrt0 hsqrtQ _
      calc
        y ^ e * Q ^ 0 * (Real.sqrt Q) ^ a = y ^ e * Q * (Real.sqrt Q) ^ (a - 2) := by
          rw [hs]
          simp only [pow_zero, one_mul]
          ring
        _ ≤ y ^ e * Q * (A * y) ^ (a - 2) := by
          exact mul_le_mul_of_nonneg_left hpows (mul_nonneg (pow_nonneg hy0 _) hQ0)
        _ = Q * A ^ (a - 2) * y ^ (e + (a - 2)) := by
          rw [mul_pow, pow_add]
          ring
        _ = Q * A ^ (a - 2) * y ^ (j - eta - 2) := by
          congr 2
          have := he
          omega
        _ ≤ A ^ m * Q * y ^ (j - eta - 2) := by
          have hAbsorb := hpowA (show a - 2 ≤ m by omega)
          calc
            Q * A ^ (a - 2) * y ^ (j - eta - 2) =
                (Q * y ^ (j - eta - 2)) * A ^ (a - 2) := by ring
            _ ≤ (Q * y ^ (j - eta - 2)) * A ^ m := by
              exact mul_le_mul_of_nonneg_left hAbsorb
                (mul_nonneg hQ0 (pow_nonneg hy0 _))
            _ = A ^ m * Q * y ^ (j - eta - 2) := by ring
    · have ha : a = 0 ∨ a = 1 := by omega
      have he' := he0 rfl
      subst e
      rcases ha with rfl | rfl
      · simp only [pow_zero, mul_one, Nat.add_zero] at he ⊢
        have heta : j - eta - 2 = 0 := by omega
        simp [heta, hAmQ]
      · have hself : Real.sqrt Q ≤ Q := by
          exact Real.sqrt_le_self_iff.mpr (Or.inr hQ)
        simp only [pow_zero, pow_one, mul_one, zero_add, Nat.reduceAdd] at he ⊢
        have heta : j - eta - 2 = 0 := by omega
        simp only [heta, pow_zero, mul_one]
        simpa only [one_mul] using hself.trans
          (le_mul_of_one_le_left hQ0 (one_le_pow₀ (n := m) hA))
  · have hb : 1 ≤ b := by omega
    have hqb : Q ^ b = Q * Q ^ (b - 1) := by
      conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
    have hQres : Q ^ (b - 1) ≤ (A * y ^ 2) ^ (b - 1) :=
      pow_le_pow_left₀ hQ0 hQupper _
    have hsres : (Real.sqrt Q) ^ a ≤ (A * y) ^ a :=
      pow_le_pow_left₀ hsqrt0 hsqrtQ _
    calc
      y ^ e * Q ^ b * (Real.sqrt Q) ^ a = Q * y ^ e * (Q ^ (b - 1) * (Real.sqrt Q) ^ a) := by
        rw [hqb]
        ring
      _ ≤ Q * y ^ e * ((A * y ^ 2) ^ (b - 1) * (A * y) ^ a) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hQ0 (pow_nonneg hy0 _))
        exact mul_le_mul hQres hsres (pow_nonneg hsqrt0 _)
          (pow_nonneg (mul_nonneg hA0 (sq_nonneg y)) _)
      _ = Q * A ^ (b - 1 + a) * y ^ (e + (2 * (b - 1) + a)) := by
        simp only [mul_pow, pow_mul]
        rw [show b - 1 + a = (b - 1) + a by rfl]
        rw [pow_add]
        ring
      _ = Q * A ^ (b - 1 + a) * y ^ (j - eta - 2) := by
        congr 2
        omega
      _ ≤ A ^ m * Q * y ^ (j - eta - 2) := by
        have hAbsorb := hpowA (show b - 1 + a ≤ m by omega)
        calc
          Q * A ^ (b - 1 + a) * y ^ (j - eta - 2) =
              (Q * y ^ (j - eta - 2)) * A ^ (b - 1 + a) := by ring
          _ ≤ (Q * y ^ (j - eta - 2)) * A ^ m := by
            exact mul_le_mul_of_nonneg_left hAbsorb
              (mul_nonneg hQ0 (pow_nonneg hy0 _))
          _ = A ^ m * Q * y ^ (j - eta - 2) := by ring


lemma split_count_prod_decompose {m j : ℕ} (p : Sym (Fin m) j) (F : Fin m → ℝ) :
    (∏ i ∈ Finset.univ.filter (fun i => (p : Multiset (Fin m)).count i ≤ 1), F i) *
      (∏ i ∈ Finset.univ.filter (fun i => (p : Multiset (Fin m)).count i = 2), F i) *
      (∏ i ∈ Finset.univ.filter (fun i => 3 ≤ (p : Multiset (Fin m)).count i), F i) =
      ∏ i, F i := by
  classical
  let Z := Finset.univ.filter fun i : Fin m => (p : Multiset (Fin m)).count i ≤ 1
  let T := Finset.univ.filter fun i : Fin m => (p : Multiset (Fin m)).count i = 2
  let H := Finset.univ.filter fun i : Fin m => 3 ≤ (p : Multiset (Fin m)).count i
  have hZT : Disjoint Z T := by
    rw [Finset.disjoint_left]
    intro i hiZ hiT
    simp only [Z, T, Finset.mem_filter] at hiZ hiT
    omega
  have hZH : Disjoint (Z ∪ T) H := by
    rw [Finset.disjoint_left]
    intro i hiZT hiH
    simp only [Z, T, H, Finset.mem_union, Finset.mem_filter] at hiZT hiH
    rcases hiZT with hi | hi <;> omega
  have hunion : (Z ∪ T) ∪ H = Finset.univ := by
    ext i
    simp only [Z, T, H, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    omega
  change (∏ i ∈ Z, F i) * (∏ i ∈ T, F i) * (∏ i ∈ H, F i) = _
  rw [← Finset.prod_union hZT, ← Finset.prod_union hZH, hunion]

lemma split_count_sum_decompose {m j : ℕ} (p : Sym (Fin m) j) (f : Fin m → ℕ) :
    (∑ i ∈ Finset.univ.filter (fun i => (p : Multiset (Fin m)).count i ≤ 1), f i) +
      (∑ i ∈ Finset.univ.filter (fun i => (p : Multiset (Fin m)).count i = 2), f i) +
      (∑ i ∈ Finset.univ.filter (fun i => 3 ≤ (p : Multiset (Fin m)).count i), f i) =
      ∑ i, f i := by
  classical
  let Z := Finset.univ.filter fun i : Fin m => (p : Multiset (Fin m)).count i ≤ 1
  let T := Finset.univ.filter fun i : Fin m => (p : Multiset (Fin m)).count i = 2
  let H := Finset.univ.filter fun i : Fin m => 3 ≤ (p : Multiset (Fin m)).count i
  have hZT : Disjoint Z T := by
    rw [Finset.disjoint_left]
    intro i hiZ hiT
    simp only [Z, T, Finset.mem_filter] at hiZ hiT
    omega
  have hZH : Disjoint (Z ∪ T) H := by
    rw [Finset.disjoint_left]
    intro i hiZT hiH
    simp only [Z, T, H, Finset.mem_union, Finset.mem_filter] at hiZT hiH
    rcases hiZT with hi | hi <;> omega
  have hunion : (Z ∪ T) ∪ H = Finset.univ := by
    ext i
    simp only [Z, T, H, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    omega
  change (∑ i ∈ Z, f i) + (∑ i ∈ T, f i) + (∑ i ∈ H, f i) = _
  rw [← Finset.sum_union hZT, ← Finset.sum_union hZH, hunion]

lemma splitEta_decompose {m j : ℕ} (p : Sym (Fin m) j) :
    splitEta p =
      (∑ i ∈ Finset.univ.filter (fun i => (p : Multiset (Fin m)).count i ≤ 1),
        (p : Multiset (Fin m)).count i) +
      (Finset.univ.filter (fun i => (p : Multiset (Fin m)).count i = 2)).card +
      (Finset.univ.filter (fun i => 3 ≤ (p : Multiset (Fin m)).count i)).card := by
  classical
  let c := fun i : Fin m => (p : Multiset (Fin m)).count i
  let ind := fun i : Fin m => if c i = 0 then 0 else 1
  have hdecomp := split_count_sum_decompose p ind
  have hZ : (∑ i ∈ Finset.univ.filter (fun i => c i ≤ 1), ind i) =
      ∑ i ∈ Finset.univ.filter (fun i => c i ≤ 1), c i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hc := (Finset.mem_filter.mp hi).2
    dsimp [ind]
    split_ifs <;> omega
  have hT : (∑ i ∈ Finset.univ.filter (fun i => c i = 2), ind i) =
      (Finset.univ.filter (fun i => c i = 2)).card := by
    calc
      (∑ i ∈ Finset.univ.filter (fun i => c i = 2), ind i) =
          ∑ _i ∈ Finset.univ.filter (fun i => c i = 2), 1 := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [ind, (Finset.mem_filter.mp hi).2]
      _ = _ := by simp
  have hH : (∑ i ∈ Finset.univ.filter (fun i => 3 ≤ c i), ind i) =
      (Finset.univ.filter (fun i => 3 ≤ c i)).card := by
    calc
      (∑ i ∈ Finset.univ.filter (fun i => 3 ≤ c i), ind i) =
          ∑ _i ∈ Finset.univ.filter (fun i => 3 ≤ c i), 1 := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [ind, show c i ≠ 0 by have := (Finset.mem_filter.mp hi).2; omega]
      _ = _ := by simp
  have heta : (∑ i, ind i) = splitEta p := by
    have hite : (fun i => ind i) = (fun i => if c i ≠ 0 then 1 else 0) := by
      funext i
      dsimp [ind]
      split_ifs <;> simp_all
    rw [hite, ← Finset.sum_filter]
    simp [splitEta, c]
  calc
    splitEta p = ∑ i, ind i := heta.symm
    _ = (∑ i ∈ Finset.univ.filter (fun i => c i ≤ 1), ind i) +
        (∑ i ∈ Finset.univ.filter (fun i => c i = 2), ind i) +
        (∑ i ∈ Finset.univ.filter (fun i => 3 ≤ c i), ind i) := hdecomp.symm
    _ = _ := by rw [hZ, hT, hH]


/-- The induction hypothesis controls every split-order product in one generation. -/
lemma split_order_product_bound {m j n : ℕ} (hm : 1 ≤ m) (hj : 4 ≤ j)
    {μ : PMF ℕ} {A L1 L2 B : ℝ}
    (hA : 1 ≤ A) (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2) (hB : 1 ≤ B)
    (hPi : 1 ≤ iterPi m μ n)
    (hPiupper : iterPi m μ n ≤ A * (n + 1 : ℝ) ^ 2)
    (hF0 : iterF m μ n 0 ≤ L1) (hF1 : iterF m μ n 1 ≤ L1)
    (hF2 : iterF m μ n 2 ≤ L2 * Real.sqrt (iterPi m μ n))
    (hmaj : ∀ i : ℕ, 3 ≤ i → i < j → iterF m μ n i ≤
      B ^ (i - 1) * ((i - 2).factorial : ℝ) * (n + 1 : ℝ) ^ (i - 3) * iterPi m μ n)
    (p : Sym (Fin m) j) (hp : p ∈ splitSym m j) :
    (∏ i, iterF m μ n ((p : Multiset (Fin m)).count i)) ≤
      ((L1 + L2) ^ m * A ^ m) * B ^ (j - 2) * iterPi m μ n *
        (n + 1 : ℝ) ^ (j - splitEta p - 2) *
          ∏ i, (((p : Multiset (Fin m)).count i - 2).factorial : ℝ) := by
  classical
  let F := iterF m μ n
  let Q := iterPi m μ n
  let y := (n + 1 : ℝ)
  let L := L1 + L2
  let c := fun i : Fin m => (p : Multiset (Fin m)).count i
  let Z := Finset.univ.filter fun i : Fin m => c i ≤ 1
  let T := Finset.univ.filter fun i : Fin m => c i = 2
  let H := Finset.univ.filter fun i : Fin m => 3 ≤ c i
  let E := ∑ i ∈ H, (c i - 1)
  let V := ∑ i ∈ H, (c i - 3)
  let D := fun i : Fin m => ((c i - 2).factorial : ℝ)
  have hFnonneg (i : Fin m) : 0 ≤ F (c i) := iterF_nonneg _ _ _
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hL0 : 0 ≤ L := by linarith
  have hQ0 : 0 ≤ Q := by dsimp [Q]; linarith
  have hy : 1 ≤ y := by dsimp [y]; exact_mod_cast Nat.succ_pos n
  have hy0 : 0 ≤ y := by linarith
  have hsqrt0 : 0 ≤ Real.sqrt Q := Real.sqrt_nonneg Q
  have hpS : p ∈ (Finset.univ : Finset (Fin m)).sym j := (Finset.mem_filter.mp hp).1
  have hcard : Z.card + T.card + H.card = m := by
    have hc := split_count_sum_decompose p (fun _ => 1)
    simpa [Z, T, H] using hc
  have htotal : (∑ i ∈ Z, c i) + (∑ i ∈ T, c i) + (∑ i ∈ H, c i) = j := by
    have hc := split_count_sum_decompose p c
    rw [hc]
    exact Finset.sum_count_of_mem_sym hpS
  have htwo : (∑ i ∈ T, c i) = 2 * T.card := by
    calc
      (∑ i ∈ T, c i) = ∑ _i ∈ T, 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (Finset.mem_filter.mp hi).2
      _ = 2 * T.card := by simp [mul_comm]
  have hE : E + H.card = ∑ i ∈ H, c i := by
    calc
      E + H.card = ∑ i ∈ H, (c i - 1 + 1) := by simp [E, Finset.sum_add_distrib]
      _ = ∑ i ∈ H, c i := by
        apply Finset.sum_congr rfl
        intro i hi
        have hc := (Finset.mem_filter.mp hi).2
        omega
  have hV : V + 3 * H.card = ∑ i ∈ H, c i := by
    calc
      V + 3 * H.card = ∑ i ∈ H, (c i - 3 + 3) := by
        simp [V, Finset.sum_add_distrib, mul_comm]
      _ = ∑ i ∈ H, c i := by
        apply Finset.sum_congr rfl
        intro i hi
        exact Nat.sub_add_cancel (Finset.mem_filter.mp hi).2
  have heta : splitEta p = (∑ i ∈ Z, c i) + T.card + H.card := by
    simpa [Z, T, H, c] using splitEta_decompose p
  have he : V + 2 * H.card + T.card = j - splitEta p := by omega
  have hEj : E ≤ j - 2 := by
    have := two_le_splitEta (by omega : 2 ≤ j) hp
    omega
  have hTB : T.card + H.card ≤ m := by omega
  have hV0 : H.card = 0 → V = 0 := by
    intro hb
    have hHempty : H = ∅ := Finset.card_eq_zero.mp hb
    simp [V, hHempty]
  have hZprod : (∏ i ∈ Z, F (c i)) ≤ L ^ Z.card := by
    calc
      (∏ i ∈ Z, F (c i)) ≤ ∏ _i ∈ Z, L := by
        apply Finset.prod_le_prod₀
        · intro i hi
          exact hFnonneg i
        · intro i hi
          have hc := (Finset.mem_filter.mp hi).2
          have hcase : c i = 0 ∨ c i = 1 := by omega
          rcases hcase with hzero | hone
          · rw [hzero]
            exact hF0.trans (by dsimp [L]; linarith)
          · rw [hone]
            exact hF1.trans (by dsimp [L]; linarith)
      _ = L ^ Z.card := by simp
  have hTprod : (∏ i ∈ T, F (c i)) ≤ L ^ T.card * (Real.sqrt Q) ^ T.card := by
    calc
      (∏ i ∈ T, F (c i)) ≤ ∏ _i ∈ T, L * Real.sqrt Q := by
        apply Finset.prod_le_prod₀
        · intro i hi
          exact hFnonneg i
        · intro i hi
          have hc := (Finset.mem_filter.mp hi).2
          rw [hc]
          exact hF2.trans (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) hsqrt0)
      _ = L ^ T.card * (Real.sqrt Q) ^ T.card := by rw [Finset.prod_const, mul_pow]
  have hHform : (∏ i ∈ H, B ^ (c i - 1) * D i * y ^ (c i - 3) * Q) =
      B ^ E * y ^ V * Q ^ H.card * ∏ i ∈ H, D i := by
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
    dsimp [E, V]
    ring
  have hHprod : (∏ i ∈ H, F (c i)) ≤
      B ^ E * y ^ V * Q ^ H.card * ∏ i ∈ H, D i := by
    calc
      (∏ i ∈ H, F (c i)) ≤
          ∏ i ∈ H, B ^ (c i - 1) * D i * y ^ (c i - 3) * Q := by
        apply Finset.prod_le_prod₀
        · intro i hi
          exact hFnonneg i
        · intro i hi
          apply hmaj
          · exact (Finset.mem_filter.mp hi).2
          · exact (Finset.mem_filter.mp hp).2 i
      _ = _ := hHform
  have hprod := split_count_prod_decompose p (fun i => F (c i))
  change (∏ i, F (c i)) ≤ _
  have hres := split_residual_bound (m := m) (A := A) (Q := Q) (y := y)
    (j := j) (eta := splitEta p) (a := T.card) (b := H.card) (e := V)
    hm hA hPi hy hPiupper hTB he hV0
  have hBpow : B ^ E ≤ B ^ (j - 2) := pow_le_pow_right₀ hB hEj
  have hLpow : L ^ (Z.card + T.card) ≤ L ^ m :=
    pow_le_pow_right₀ hL (by omega)
  have hfac : (∏ i ∈ H, D i) = ∏ i, D i := by
    apply Finset.prod_subset (Finset.filter_subset _ _)
    intro i hi hnot
    have hc : c i ≤ 2 := by
      have hnot' : ¬ 3 ≤ c i := by
        intro hc3
        exact hnot (Finset.mem_filter.mpr ⟨hi, hc3⟩)
      omega
    have hsub : c i - 2 = 0 := by omega
    simp [D, hsub]
  change (∏ i, F (c i)) ≤ (L ^ m * A ^ m) * B ^ (j - 2) * Q * y ^ (j - splitEta p - 2) *
    ∏ i, D i
  rw [← hfac]
  calc
    (∏ i, F (c i)) = (∏ i ∈ Z, F (c i)) * (∏ i ∈ T, F (c i)) * ∏ i ∈ H, F (c i) :=
      hprod.symm
    _ ≤ L ^ Z.card * (L ^ T.card * (Real.sqrt Q) ^ T.card) *
        (B ^ E * y ^ V * Q ^ H.card * ∏ i ∈ H, D i) := by
      apply mul_le_mul _ hHprod (Finset.prod_nonneg fun i _ => hFnonneg i) (by positivity)
      apply mul_le_mul hZprod hTprod (Finset.prod_nonneg fun i _ => hFnonneg i)
        (pow_nonneg hL0 _)
    _ = (L ^ (Z.card + T.card) * B ^ E * ∏ i ∈ H, D i) *
        (y ^ V * Q ^ H.card * (Real.sqrt Q) ^ T.card) := by
      rw [pow_add]
      ring
    _ ≤ (L ^ (Z.card + T.card) * B ^ E * ∏ i ∈ H, D i) *
        (A ^ m * Q * y ^ (j - splitEta p - 2)) := by
      exact mul_le_mul_of_nonneg_left hres (by positivity)
    _ ≤ (L ^ m * B ^ (j - 2) * ∏ i ∈ H, D i) *
        (A ^ m * Q * y ^ (j - splitEta p - 2)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun i _ => by positivity)
      exact mul_le_mul hLpow hBpow (pow_nonneg (by linarith : (0 : ℝ) ≤ B) _)
        (pow_nonneg hL0 _)
    _ = (L ^ m * A ^ m) * B ^ (j - 2) * Q * y ^ (j - splitEta p - 2) *
        ∏ i ∈ H, D i := by ring


lemma factorial_sub_two_le_orderWeight_mul (a : ℕ) :
    ((a - 2).factorial : ℝ) ≤ orderWeight a * (a.factorial : ℝ) := by
  by_cases ha : 3 ≤ a
  · have hfac : (a - 2).factorial * (a * (a - 1)) = a.factorial := by
      simpa [Nat.descFactorial, Nat.mul_comm] using
        Nat.factorial_mul_descFactorial (n := a) (k := 2) (by omega)
    have hsub : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one]
    simp only [orderWeight, not_le.mpr (by omega : 2 < a), ↓reduceIte]
    have hfacR : (a.factorial : ℝ) = ((a - 2).factorial : ℝ) *
        ((a : ℝ) * ((a - 1 : ℕ) : ℝ)) := by exact_mod_cast hfac.symm
    rw [hsub] at hfacR
    rw [hfacR]
    have hpos : 0 < (a : ℝ) * ((a : ℝ) - 1) := by
      have haR : (3 : ℝ) ≤ a := by exact_mod_cast ha
      nlinarith
    have hne : (a : ℝ) - 1 ≠ 0 := by
      have haR : (3 : ℝ) ≤ a := by exact_mod_cast ha
      nlinarith
    field_simp [ne_of_gt hpos]
    exact le_rfl
  · interval_cases a <;> norm_num [orderWeight]

lemma countPerms_spec {m j : ℕ} (p : Sym (Fin m) j)
    (hp : p ∈ (Finset.univ : Finset (Fin m)).sym j) :
    (∏ i : Fin m, ((p : Multiset (Fin m)).count i).factorial) *
        (p : Multiset (Fin m)).countPerms = j.factorial := by
  classical
  let M := (p : Multiset (Fin m))
  have hspec := Nat.multinomial_spec M.toFinsupp.support M.toFinsupp
  have hprod : (∏ a ∈ M.toFinsupp.support, (M.toFinsupp a).factorial) =
      ∏ i : Fin m, (M.count i).factorial := by
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i hi hnot
    simp only [Multiset.toFinsupp_apply, Finsupp.notMem_support_iff] at hnot
    simp [hnot]
  have hsum : (∑ a ∈ M.toFinsupp.support, M.toFinsupp a) = j := by
    calc
      (∑ a ∈ M.toFinsupp.support, M.toFinsupp a) = ∑ i : Fin m, M.count i := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i hi hnot
        simp only [Multiset.toFinsupp_apply, Finsupp.notMem_support_iff] at hnot
        exact hnot
      _ = j := Finset.sum_count_of_mem_sym hp
  change (∏ a ∈ M.toFinsupp.support, (M.toFinsupp a).factorial) * M.countPerms =
    (∑ a ∈ M.toFinsupp.support, M.toFinsupp a).factorial at hspec
  rw [hprod, hsum] at hspec
  exact hspec

lemma countPerms_highFactorial_le {m j : ℕ} (p : Sym (Fin m) j)
    (hp : p ∈ (Finset.univ : Finset (Fin m)).sym j) :
    (p : Multiset (Fin m)).countPerms *
        ∏ i, (((p : Multiset (Fin m)).count i - 2).factorial : ℝ) ≤
      (j.factorial : ℝ) * ∏ i, orderWeight ((p : Multiset (Fin m)).count i) := by
  classical
  let c := fun i : Fin m => (p : Multiset (Fin m)).count i
  have hfac : (∏ i, ((c i - 2).factorial : ℝ)) ≤
      ∏ i, orderWeight (c i) * (c i).factorial := by
    apply Finset.prod_le_prod₀
    · intro i hi
      positivity
    · intro i hi
      exact factorial_sub_two_le_orderWeight_mul (c i)
  have hspec : (∏ i, ((c i).factorial : ℝ)) *
      (p : Multiset (Fin m)).countPerms = (j.factorial : ℝ) := by
    exact_mod_cast countPerms_spec p hp
  calc
    (p : Multiset (Fin m)).countPerms * ∏ i, ((c i - 2).factorial : ℝ) ≤
        (p : Multiset (Fin m)).countPerms *
          ∏ i, orderWeight (c i) * (c i).factorial := by
      exact mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg _)
    _ = (j.factorial : ℝ) * ∏ i, orderWeight (c i) := by
      rw [Finset.prod_mul_distrib]
      rw [show (p : Multiset (Fin m)).countPerms *
          ((∏ i, orderWeight (c i)) * ∏ i, ((c i).factorial : ℝ)) =
          ((∏ i, ((c i).factorial : ℝ)) *
            (p : Multiset (Fin m)).countPerms) * ∏ i, orderWeight (c i) by ring]
      rw [hspec]


lemma split_multiWeight_sum_le {m j n : ℕ} (hm : 1 ≤ m) (hj : 4 ≤ j)
    {μ : PMF ℕ} {A L1 L2 B : ℝ}
    (hA : 1 ≤ A) (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2) (hB : 1 ≤ B)
    (hPi : 1 ≤ iterPi m μ n)
    (hPiupper : iterPi m μ n ≤ A * (n + 1 : ℝ) ^ 2)
    (hF0 : iterF m μ n 0 ≤ L1) (hF1 : iterF m μ n 1 ≤ L1)
    (hF2 : iterF m μ n 2 ≤ L2 * Real.sqrt (iterPi m μ n))
    (hmaj : ∀ i : ℕ, 3 ≤ i → i < j → iterF m μ n i ≤
      B ^ (i - 1) * ((i - 2).factorial : ℝ) * (n + 1 : ℝ) ^ (i - 3) * iterPi m μ n) :
    (∑ p ∈ splitSym m j, multiWeight (iterF m μ n) p) ≤
      ((L1 + L2) ^ m * A ^ m) * splitOrderConst m * B ^ (j - 2) * iterPi m μ n *
        ((j - 2).factorial : ℝ) * (n + 1 : ℝ) ^ (j - 4) := by
  classical
  let F := iterF m μ n
  let Q := iterPi m μ n
  let y := (n + 1 : ℝ)
  let D := ((L1 + L2) ^ m * A ^ m) * B ^ (j - 2) * Q
  have hy : 1 ≤ y := by dsimp [y]; exact_mod_cast Nat.succ_pos n
  have hy0 : 0 ≤ y := by linarith
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC : 0 ≤ splitOrderConst m := by dsimp [splitOrderConst]; positivity
  have hcount := split_order_weight_sum (m := m) (j := j) hm hj hy
  have hpoint : ∀ p ∈ splitSym m j, multiWeight F p ≤
      D * y ^ (j - splitEta p - 2) *
        ((j.factorial : ℝ) * ∏ i, orderWeight ((p : Multiset (Fin m)).count i)) := by
    intro p hp
    have hpS : p ∈ (Finset.univ : Finset (Fin m)).sym j := (Finset.mem_filter.mp hp).1
    have hprod := split_order_product_bound hm hj hA hL1 hL2 hB hPi hPiupper hF0 hF1 hF2 hmaj p hp
    have hcomb := countPerms_highFactorial_le p hpS
    calc
      multiWeight F p = (p : Multiset (Fin m)).countPerms * ∏ i, F ((p : Multiset (Fin m)).count i) := rfl
      _ ≤ (p : Multiset (Fin m)).countPerms *
          (D * y ^ (j - splitEta p - 2) *
            ∏ i, (((p : Multiset (Fin m)).count i - 2).factorial : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
      _ = (D * y ^ (j - splitEta p - 2)) *
          ((p : Multiset (Fin m)).countPerms *
            ∏ i, (((p : Multiset (Fin m)).count i - 2).factorial : ℝ)) := by ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left hcomb
          (mul_nonneg hD (pow_nonneg hy0 _))
  have hfac : (j.factorial : ℝ) / (j : ℝ) ^ 2 ≤ ((j - 2).factorial : ℝ) := by
    have hfacNat : (j - 2).factorial * (j * (j - 1)) = j.factorial := by
      simpa [Nat.descFactorial, Nat.mul_comm] using
        Nat.factorial_mul_descFactorial (n := j) (k := 2) (by omega)
    have hfacR : (j.factorial : ℝ) = ((j - 2).factorial : ℝ) *
        ((j : ℝ) * ((j - 1 : ℕ) : ℝ)) := by exact_mod_cast hfacNat.symm
    apply (div_le_iff₀ (sq_pos_of_pos hj0)).2
    rw [hfacR]
    have hsub : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
    rw [hsub]
    have hle : (j : ℝ) * ((j : ℝ) - 1) ≤ (j : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  calc
    (∑ p ∈ splitSym m j, multiWeight F p) ≤
        ∑ p ∈ splitSym m j, D * y ^ (j - splitEta p - 2) *
          ((j.factorial : ℝ) * ∏ i, orderWeight ((p : Multiset (Fin m)).count i)) := by
      exact Finset.sum_le_sum hpoint
    _ = ∑ p ∈ splitSym m j, (D * (j.factorial : ℝ)) *
          (y ^ (j - splitEta p - 2) *
            ∏ i, orderWeight ((p : Multiset (Fin m)).count i)) := by
      apply Finset.sum_congr rfl
      intro p hp
      ring
    _ = D * (j.factorial : ℝ) *
        ∑ p ∈ splitSym m j, y ^ (j - splitEta p - 2) *
          ∏ i, orderWeight ((p : Multiset (Fin m)).count i) := by
      rw [Finset.mul_sum]
    _ ≤ D * (j.factorial : ℝ) *
        (splitOrderConst m * y ^ (j - 4) / (j : ℝ) ^ 2) := by
      exact mul_le_mul_of_nonneg_left hcount (mul_nonneg hD (by positivity))
    _ = (D * ((j.factorial : ℝ) / (j : ℝ) ^ 2)) *
        (splitOrderConst m * y ^ (j - 4)) := by ring
    _ ≤ (D * ((j - 2).factorial : ℝ)) * (splitOrderConst m * y ^ (j - 4)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hfac hD
    _ = ((L1 + L2) ^ m * A ^ m) * splitOrderConst m * B ^ (j - 2) *
        iterPi m μ n * ((j - 2).factorial : ℝ) * (n + 1 : ℝ) ^ (j - 4) := by
      dsimp [D, y]
      ring


lemma iteratedDeriv_sub_one_mul_const {c x : ℝ} {j : ℕ} (hj : 2 ≤ j) :
    iteratedDeriv j (fun z : ℝ => (z - 1) * c) x = 0 := by
  have hfun : (fun z : ℝ => (z - 1) * c) = (fun z : ℝ => z * c) - (fun _ : ℝ => c) := by
    funext z
    dsimp
    ring
  rw [hfun, iteratedDeriv_sub (by fun_prop) (by fun_prop),
    iteratedDeriv_id_mul hj (by fun_prop)]
  simp [iteratedDeriv_const, show j ≠ 0 by omega, show j - 1 ≠ 0 by omega]

lemma iterF_step_le {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ) {b s : ℝ}
    (hms : (m : ℝ) < b) (hbs : b < s) (hs : 1 ≤ s)
    (hsum : Summable fun k : ℕ => s ^ k * (μ k).toReal) (n j : ℕ) (hj : 2 ≤ j) :
    (m : ℝ) * iterF m μ (n + 1) j ≤
      (m : ℝ) * iterF m μ n 0 ^ (m - 1) * iterF m μ n j +
        ∑ p ∈ splitSym m j, multiWeight (iterF m μ n) p := by
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hb : 0 < b := hm0.trans hms
  have hmb : |((m : ℝ))| < b := by rwa [abs_of_pos hm0]
  have hsumB (r : ℕ) := summable_iter_realPGF (by omega : 1 ≤ m) μ hs hsum r
  have hsumF (r q : ℕ) := summable_iter_factorialMoment (by omega : 1 ≤ m) μ hs
    (le_trans hm0.le hms.le) hbs hsum r q
  have hcont (r : ℕ) : ∀ q : ℕ, ContDiffOn ℝ q
      (realPGF (iterLaw m μ r)) (Set.Ioo (-b) b) := by
    intro q
    exact contDiffOn_realPGF_series _ hb (fun a => hsumF r a) q
  have hcontAt (r q : ℕ) : ContDiffAt ℝ q (realPGF (iterLaw m μ r)) (m : ℝ) := by
    exact (hcont r q).contDiffAt (isOpen_Ioo.mem_nhds (abs_lt.mp hmb))
  have hderiv (r q : ℕ) : iteratedDeriv q (realPGF (iterLaw m μ r)) (m : ℝ) =
      iterF m μ r q := iteratedDeriv_iterLaw (by omega : 1 ≤ m) μ hms hbs hs hsum r q
  have hleft := iteratedDeriv_id_mul (f := realPGF (step m (iterLaw m μ n)))
    (x := (m : ℝ)) hj (by simpa only [iterLaw_succ] using hcontAt (n + 1) j)
  have haff := iteratedDeriv_sub_one_mul_const
    (c := ((iterLaw m μ n) 0).toReal ^ m) (x := (m : ℝ)) hj
  have hright : iteratedDeriv j (fun z : ℝ => realPGF (iterLaw m μ n) z ^ m +
      (z - 1) * ((iterLaw m μ n) 0).toReal ^ m) (m : ℝ) =
      iteratedDeriv j (fun z : ℝ => realPGF (iterLaw m μ n) z ^ m) (m : ℝ) := by
    change iteratedDeriv j ((fun z : ℝ => realPGF (iterLaw m μ n) z ^ m) +
      (fun z : ℝ => (z - 1) * ((iterLaw m μ n) 0).toReal ^ m)) (m : ℝ) = _
    rw [iteratedDeriv_add (by
      apply ContDiffAt.pow
      exact hcontAt n j) (by fun_prop), haff, add_zero]
  have hsumBn : Summable fun k : ℕ => b ^ k * ((iterLaw m μ n) k).toReal := by
    simpa using hsumF n 0
  have hrec := realPGF_step_recurrence_eventually m (iterLaw m μ n) hb hm0 hms hsumBn
  have hrecder := hrec.iteratedDeriv_eq j (x := (m : ℝ))
  have hpow := iteratedDeriv_pgf_pow_step_le (iterLaw m μ n) hb hmb (hcont n)
    (iterF m μ n) (fun a => iterF_nonneg _ _ _) (hderiv n) m j
  calc
    (m : ℝ) * iterF m μ (n + 1) j ≤ (m : ℝ) * iterF m μ (n + 1) j +
        (j : ℝ) * iterF m μ (n + 1) (j - 1) := by
      have hnonneg : 0 ≤ (j : ℝ) * iterF m μ (n + 1) (j - 1) :=
        mul_nonneg (Nat.cast_nonneg _) (iterF_nonneg _ _ _)
      linarith
    _ = iteratedDeriv j (fun z : ℝ => z * realPGF (step m (iterLaw m μ n)) z) (m : ℝ) := by
      rw [hleft]
      simp only [← iterLaw_succ, hderiv]
    _ = iteratedDeriv j (fun z : ℝ => realPGF (iterLaw m μ n) z ^ m +
        (z - 1) * ((iterLaw m μ n) 0).toReal ^ m) (m : ℝ) := hrecder
    _ = iteratedDeriv j (fun z : ℝ => realPGF (iterLaw m μ n) z ^ m) (m : ℝ) := hright
    _ ≤ |iteratedDeriv j (fun z : ℝ => realPGF (iterLaw m μ n) z ^ m) (m : ℝ)| := le_abs_self _
    _ ≤ _ := hpow


/-- The normalized one-generation derivative increment. -/
lemma normalized_derivative_increment_le {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ) {b s : ℝ}
    (hms : (m : ℝ) < b) (hbs : b < s) (hs : 1 ≤ s)
    (hsum : Summable fun k : ℕ => s ^ k * (μ k).toReal)
    {A L1 L2 B : ℝ} (hA : 1 ≤ A) (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2) (hB : 1 ≤ B)
    {n j : ℕ} (hj : 4 ≤ j)
    (hg : 1 ≤ iterF m μ n 0) (hPi : 1 ≤ iterPi m μ n)
    (hPiSucc : 1 ≤ iterPi m μ (n + 1))
    (hPiupper : iterPi m μ n ≤ A * (n + 1 : ℝ) ^ 2)
    (hF0 : iterF m μ n 0 ≤ L1) (hF1 : iterF m μ n 1 ≤ L1)
    (hF2 : iterF m μ n 2 ≤ L2 * Real.sqrt (iterPi m μ n))
    (hmaj : ∀ i : ℕ, 3 ≤ i → i < j → iterF m μ n i ≤
      B ^ (i - 1) * ((i - 2).factorial : ℝ) * (n + 1 : ℝ) ^ (i - 3) * iterPi m μ n) :
    iterF m μ (n + 1) j / iterPi m μ (n + 1) - iterF m μ n j / iterPi m μ n ≤
      (((L1 + L2) ^ m * A ^ m) * splitOrderConst m / (m : ℝ)) * B ^ (j - 2) *
        ((j - 2).factorial : ℝ) * (n + 1 : ℝ) ^ (j - 4) := by
  classical
  let F := iterF m μ n
  let Q := iterPi m μ n
  let R := iterPi m μ (n + 1)
  let S := ∑ p ∈ splitSym m j, multiWeight F p
  let D := ((L1 + L2) ^ m * A ^ m) * splitOrderConst m * B ^ (j - 2) * Q *
    ((j - 2).factorial : ℝ) * (n + 1 : ℝ) ^ (j - 4)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hQ : 0 < Q := by dsimp [Q]; linarith
  have hR : 0 < R := by dsimp [R]; linarith
  have hstep := iterF_step_le hm μ hms hbs hs hsum n j (by omega : 2 ≤ j)
  have hsumle := split_multiWeight_sum_le (m := m) (j := j) (n := n) (by omega : 1 ≤ m) hj
    hA hL1 hL2 hB hPi hPiupper hF0 hF1 hF2 hmaj
  change iterF m μ (n + 1) j / R - F j / Q ≤ _
  have hSnonneg : 0 ≤ S := by
    exact Finset.sum_nonneg fun p hp => multiWeight_nonneg (fun a => iterF_nonneg _ _ _) p
  have hnum : (m : ℝ) * iterF m μ (n + 1) j - (m : ℝ) * F 0 ^ (m - 1) * F j ≤ S := by
    dsimp [S, F]
    linarith
  have hdiffid : iterF m μ (n + 1) j / R - F j / Q =
      ((m : ℝ) * iterF m μ (n + 1) j - (m : ℝ) * F 0 ^ (m - 1) * F j) /
        ((m : ℝ) * R) := by
    dsimp [R, F]
    rw [iterPi_succ]
    field_simp [ne_of_gt hm0, ne_of_gt hQ, ne_of_gt hR]
    <;> ring
  have hpow : 1 ≤ F 0 ^ (m - 1) := one_le_pow₀ hg
  have hRQ : Q ≤ R := by
    dsimp [R, Q]
    rw [iterPi_succ]
    have := mul_le_mul_of_nonneg_left hpow (show 0 ≤ iterPi m μ n by linarith)
    linarith
  have hden : (m : ℝ) * Q ≤ (m : ℝ) * R := mul_le_mul_of_nonneg_left hRQ hm0.le
  change iterF m μ (n + 1) j / R - F j / Q ≤
    (((L1 + L2) ^ m * A ^ m) * splitOrderConst m / (m : ℝ)) * B ^ (j - 2) *
      ((j - 2).factorial : ℝ) * (n + 1 : ℝ) ^ (j - 4)
  calc
    iterF m μ (n + 1) j / R - F j / Q =
        ((m : ℝ) * iterF m μ (n + 1) j - (m : ℝ) * F 0 ^ (m - 1) * F j) /
          ((m : ℝ) * R) := hdiffid
    _ ≤ S / ((m : ℝ) * R) := div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ S / ((m : ℝ) * Q) := div_le_div_of_nonneg_left hSnonneg (by positivity) hden
    _ ≤ D / ((m : ℝ) * Q) := div_le_div_of_nonneg_right hsumle (by positivity)
    _ = (((L1 + L2) ^ m * A ^ m) * splitOrderConst m / (m : ℝ)) * B ^ (j - 2) *
        ((j - 2).factorial : ℝ) * (n + 1 : ℝ) ^ (j - 4) := by
      dsimp [D, Q]
      field_simp [ne_of_gt hm0, ne_of_gt hQ]
      <;> ring


/-- The strong all-generation, all-order factorial-moment majorant. -/
lemma critical_derivative_majorant {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ) {b s : ℝ}
    (hms : (m : ℝ) < b) (hbs : b < s) (hs : 1 ≤ s)
    (hsum : Summable fun k : ℕ => s ^ k * (μ k).toReal)
    {A L1 L2 L3 I B : ℝ}
    (hA : 1 ≤ A) (hL1 : 1 ≤ L1) (hL2 : 1 ≤ L2) (hI : 1 ≤ I) (hB : 1 ≤ B)
    (hg : ∀ n, 1 ≤ iterF m μ n 0) (hPi : ∀ n, 1 ≤ iterPi m μ n)
    (hPiupper : ∀ n, iterPi m μ n ≤ A * (n + 1 : ℝ) ^ 2)
    (hF0 : ∀ n, iterF m μ n 0 ≤ L1) (hF1 : ∀ n, iterF m μ n 1 ≤ L1)
    (hF2 : ∀ n, iterF m μ n 2 ≤ L2 * Real.sqrt (iterPi m μ n))
    (hF3 : ∀ n, iterF m μ n 3 ≤ L3 * iterPi m μ n)
    (hseed : ∀ j : ℕ, 3 ≤ j → iterF m μ 0 j ≤ (j - 2).factorial * I ^ (j - 1))
    (hI2 : 2 * I ≤ B)
    (hH2 : 2 * (((L1 + L2) ^ m * A ^ m) * splitOrderConst m / (m : ℝ)) ≤ B)
    (hL3 : L3 ≤ B ^ 2) :
    ∀ j : ℕ, 3 ≤ j → ∀ n : ℕ, iterF m μ n j ≤
      B ^ (j - 1) * ((j - 2).factorial : ℝ) * (n + 1 : ℝ) ^ (j - 3) * iterPi m μ n := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
      intro hj n
      by_cases hj3 : j = 3
      · subst j
        have hthird := hF3 n
        have hmul := mul_le_mul_of_nonneg_right hL3
          (show 0 ≤ iterPi m μ n by linarith [hPi n])
        simpa using hthird.trans hmul
      · have hj4 : 4 ≤ j := by omega
        let H := ((L1 + L2) ^ m * A ^ m) * splitOrderConst m / (m : ℝ)
        let y := (n + 1 : ℝ)
        let c := B / 2
        have hy : 1 ≤ y := by dsimp [y]; exact_mod_cast Nat.succ_pos n
        have hy0 : 0 ≤ y := by linarith
        have hH : 0 ≤ H := by dsimp [H, splitOrderConst]; positivity
        have hcI : I ≤ c := by dsimp [c]; linarith
        have hcH : H ≤ c := by dsimp [c, H]; linarith
        have hc1 : 1 ≤ c := le_trans hI hcI
        have hc0 : 0 ≤ c := by linarith
        have hinc (r : ℕ) : iterF m μ (r + 1) j / iterPi m μ (r + 1) -
            iterF m μ r j / iterPi m μ r ≤
            H * B ^ (j - 2) * ((j - 2).factorial : ℝ) * (r + 1 : ℝ) ^ (j - 4) := by
          dsimp [H]
          apply normalized_derivative_increment_le hm μ hms hbs hs hsum
            hA hL1 hL2 hB hj4 (hg r) (hPi r) (hPi (r + 1)) (hPiupper r)
            (hF0 r) (hF1 r) (hF2 r)
          intro i hi3 hij
          exact ih i hij hi3 r
        have hsuminc : iterF m μ n j / iterPi m μ n - iterF m μ 0 j / iterPi m μ 0 ≤
            H * B ^ (j - 2) * ((j - 2).factorial : ℝ) * y ^ (j - 3) := by
          rw [← Finset.sum_range_sub (fun r => iterF m μ r j / iterPi m μ r) n]
          calc
            (∑ r ∈ Finset.range n, (iterF m μ (r + 1) j / iterPi m μ (r + 1) -
              iterF m μ r j / iterPi m μ r)) ≤
                ∑ _r ∈ Finset.range n,
                  H * B ^ (j - 2) * ((j - 2).factorial : ℝ) * y ^ (j - 4) := by
              apply Finset.sum_le_sum
              intro r hr
              exact (hinc r).trans (by
                apply mul_le_mul_of_nonneg_left _
                  (mul_nonneg (mul_nonneg hH (pow_nonneg (by linarith) _)) (by positivity))
                apply pow_le_pow_left₀ (by positivity) _ _
                have hr' := Finset.mem_range.mp hr
                dsimp [y]
                exact_mod_cast (show r + 1 ≤ n + 1 by omega))
            _ = (n : ℝ) * (H * B ^ (j - 2) * ((j - 2).factorial : ℝ) * y ^ (j - 4)) := by
              simp
            _ ≤ y * (H * B ^ (j - 2) * ((j - 2).factorial : ℝ) * y ^ (j - 4)) := by
              apply mul_le_mul_of_nonneg_right _
                (mul_nonneg (mul_nonneg (mul_nonneg hH (pow_nonneg (by linarith) _))
                  (by positivity)) (pow_nonneg hy0 _))
              dsimp [y]
              exact_mod_cast Nat.le_add_right n 1
            _ = H * B ^ (j - 2) * ((j - 2).factorial : ℝ) * y ^ (j - 3) := by
              rw [show j - 3 = (j - 4) + 1 by omega, pow_succ']
              ring
        simp only [iterPi_zero, div_one] at hsuminc
        have hseedj := hseed j (by omega)
        have hdiv : iterF m μ n j / iterPi m μ n ≤
            ((j - 2).factorial : ℝ) * I ^ (j - 1) +
              H * B ^ (j - 2) * ((j - 2).factorial : ℝ) * y ^ (j - 3) := by
          linarith
        have hIpow : I ^ (j - 1) ≤ c * B ^ (j - 2) := by
          calc
            I ^ (j - 1) ≤ c ^ (j - 1) := pow_le_pow_left₀ (by linarith) hcI _
            _ = c * c ^ (j - 2) := by
              rw [show j - 1 = (j - 2) + 1 by omega, pow_succ']
            _ ≤ c * B ^ (j - 2) := by
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc0 (by dsimp [c]; linarith) _)
                hc0
        have htermI : ((j - 2).factorial : ℝ) * I ^ (j - 1) ≤
            c * B ^ (j - 2) * ((j - 2).factorial : ℝ) * y ^ (j - 3) := by
          have hnon := mul_le_mul_of_nonneg_left hIpow (by positivity :
            (0 : ℝ) ≤ (j - 2).factorial)
          have hy3 : 1 ≤ y ^ (j - 3) := one_le_pow₀ hy
          calc
            ((j - 2).factorial : ℝ) * I ^ (j - 1) ≤
                ((j - 2).factorial : ℝ) * (c * B ^ (j - 2)) := hnon
            _ ≤ ((j - 2).factorial : ℝ) * (c * B ^ (j - 2)) * y ^ (j - 3) := by
              have := mul_le_mul_of_nonneg_left hy3
                (show 0 ≤ ((j - 2).factorial : ℝ) * (c * B ^ (j - 2)) by positivity)
              linarith
            _ = c * B ^ (j - 2) * ((j - 2).factorial : ℝ) * y ^ (j - 3) := by ring
        have htermH : H * B ^ (j - 2) * ((j - 2).factorial : ℝ) * y ^ (j - 3) ≤
            c * B ^ (j - 2) * ((j - 2).factorial : ℝ) * y ^ (j - 3) := by
          have hfirst : H * B ^ (j - 2) * ((j - 2).factorial : ℝ) ≤
              c * B ^ (j - 2) * ((j - 2).factorial : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right hcH (pow_nonneg (by linarith) _)
          exact mul_le_mul_of_nonneg_right hfirst (pow_nonneg hy0 _)
        have htarget : ((j - 2).factorial : ℝ) * I ^ (j - 1) +
            H * B ^ (j - 2) * ((j - 2).factorial : ℝ) * y ^ (j - 3) ≤
            B ^ (j - 1) * ((j - 2).factorial : ℝ) * y ^ (j - 3) := by
          calc
            _ ≤ c * B ^ (j - 2) * ((j - 2).factorial : ℝ) * y ^ (j - 3) +
                c * B ^ (j - 2) * ((j - 2).factorial : ℝ) * y ^ (j - 3) :=
              add_le_add htermI htermH
            _ = B ^ (j - 1) * ((j - 2).factorial : ℝ) * y ^ (j - 3) := by
              rw [show j - 1 = (j - 2) + 1 by omega, pow_succ']
              dsimp [c]
              ring
        have hfinal := (div_le_iff₀ (show 0 < iterPi m μ n by linarith [hPi n])).mp
          (hdiv.trans htarget)
        convert hfinal using 1 <;> ring


/-- A finite exponential moment beyond the tilt implies a finite tilted third moment. -/
lemma summable_tilted_third_of_realPGF {m : ℕ} (μ : PMF ℕ) {s : ℝ}
    (hms : (m : ℝ) < s) (hsum : Summable fun k : ℕ => s ^ k * (μ k).toReal) :
    Summable (tiltedThirdWeight m μ) := by
  have hs : 0 < s := (Nat.cast_nonneg m).trans_lt hms
  have hr : 0 ≤ (m : ℝ) / s := div_nonneg (Nat.cast_nonneg m) hs.le
  have hnorm : ‖(m : ℝ) / s‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hr]
    exact (div_lt_iff₀ hs).2 (by simpa using hms)
  apply ((summable_pow_mul_geometric_of_norm_lt_one 3 hnorm).mul_right
    (realPGF μ s)).of_nonneg_of_le
  · intro k
    unfold tiltedThirdWeight
    positivity
  · intro k
    have hterm : s ^ k * (μ k).toReal ≤ realPGF μ s :=
      hsum.le_tsum k (fun i _ => mul_nonneg (pow_nonneg hs.le i) ENNReal.toReal_nonneg)
    change tiltedThirdWeight m μ k ≤ (k : ℝ) ^ 3 * ((m : ℝ) / s) ^ k * realPGF μ s
    calc
      tiltedThirdWeight m μ k =
          (k : ℝ) ^ 3 * ((m : ℝ) / s) ^ k * (s ^ k * (μ k).toReal) := by
        rw [tiltedThirdWeight, div_pow]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hterm (by positivity)

/-- One exponential-in-order bound for the real PGF derivatives of a critical law
with positive mass at some integer at least two. -/
theorem critical_derivatives_all_orders {m : ℕ} (hm : 2 ≤ m) {μ : PMF ℕ}
    (hc : CriticalLaw m μ) (hmass : ∃ a : ℕ, 2 ≤ a ∧ 0 < μ a) {s : ℝ}
    (hms : (m : ℝ) < s) (hsum : Summable fun k : ℕ => s ^ k * (μ k).toReal) :
    ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, 1 ≤ k →
      0 ≤ iteratedDeriv k (realPGF (iterLaw m μ n)) (m : ℝ) ∧
      iteratedDeriv k (realPGF (iterLaw m μ n)) (m : ℝ) ≤
        (k.factorial : ℝ) * C ^ k * (n + 1 : ℝ) ^ (k - 1) := by
  have hnc (a : ℕ) : μ ≠ PMF.pure a := by
    intro heq
    have ha := (criticalLaw_pure_eq_two_one hm (heq ▸ hc)).2
    obtain ⟨r, hr, hpos⟩ := hmass
    rw [heq, ha, PMF.pure_apply_of_ne _ _ (by omega : r ≠ 1)] at hpos
    exact (lt_irrefl _ hpos)
  obtain ⟨A, L1, L2, L3, hA, hL1, hL2, hL3, hlow⟩ :=
    critical_iter_low_bounds hm hc hnc (summable_tilted_third_of_realPGF μ hms hsum)
  obtain ⟨I, hI, hseed⟩ := initial_factorial_seed hm μ hms hsum
  let H := ((L1 + L2) ^ m * A ^ m) * splitOrderConst m / (m : ℝ)
  have hH : 0 ≤ H := by dsimp [H, splitOrderConst]; positivity
  let B := 1 + 2 * I + 2 * H + L3
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hL3B : L3 ≤ B ^ 2 := by
    have hle : L3 ≤ B := by dsimp [B]; linarith
    exact hle.trans (by simpa using pow_le_pow_right₀ hB (show 1 ≤ (2 : ℕ) by omega))
  obtain ⟨b, hmb, hbs⟩ := exists_between hms
  have hs : 1 ≤ s := (show (1 : ℝ) ≤ m by exact_mod_cast (by omega : 1 ≤ m)).trans hms.le
  have hmajor := critical_derivative_majorant hm μ hmb hbs hs hsum hA hL1 hL2 hI hB
    (fun n => (hlow n).1) (fun n => (hlow n).2.1) (fun n => (hlow n).2.2.1)
    (fun n => (hlow n).2.2.2.1) (fun n => (hlow n).2.2.2.2.1)
    (fun n => (hlow n).2.2.2.2.2.1) (fun n => (hlow n).2.2.2.2.2.2)
    (by simpa only [iterF, iterLaw_zero] using hseed)
    (by dsimp [B]; linarith) (by change 2 * H ≤ B; dsimp [B]; linarith) hL3B
  let C := max A (max B (max L1 (L2 * Real.sqrt A)))
  have hAC : A ≤ C := le_max_left _ _
  have hBC : B ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hL1C : L1 ≤ C := (le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hL2C : L2 * Real.sqrt A ≤ C := (le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hC : 1 ≤ C := hA.trans hAC
  refine ⟨C, zero_lt_one.trans_le hC, ?_⟩
  intro n k hk
  rw [iteratedDeriv_iterLaw (by omega : 1 ≤ m) μ hmb hbs hs hsum n k]
  refine ⟨iterF_nonneg μ n k, ?_⟩
  obtain ⟨_, _, hPi, _, hF1, hF2, _⟩ := hlow n
  have hy : 0 ≤ (n + 1 : ℝ) := by positivity
  rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hk3
  · simpa using hF1.trans hL1C
  · have hsqrt : Real.sqrt (iterPi m μ n) ≤ Real.sqrt A * (n + 1 : ℝ) := by
      simpa only [Real.sqrt_mul (zero_le_one.trans hA), Real.sqrt_sq hy] using
        Real.sqrt_le_sqrt hPi
    have hcoef : C ≤ 2 * C ^ 2 := by nlinarith [sq_nonneg (C - 1)]
    calc
      iterF m μ n 2 ≤ L2 * Real.sqrt (iterPi m μ n) := hF2
      _ ≤ L2 * (Real.sqrt A * (n + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt (zero_le_one.trans hL2)
      _ = (L2 * Real.sqrt A) * (n + 1 : ℝ) := by ring
      _ ≤ (2 * C ^ 2) * (n + 1 : ℝ) :=
        mul_le_mul_of_nonneg_right (hL2C.trans hcoef) hy
      _ = _ := by norm_num
  · have hpow : B ^ (k - 1) * A ≤ C ^ k := by
      calc
        B ^ (k - 1) * A ≤ C ^ (k - 1) * C :=
          mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans hB) hBC _) hAC
            (zero_le_one.trans hA) (by positivity)
        _ = C ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk]
    have hfac : ((k - 2).factorial : ℝ) ≤ k.factorial := by
      exact_mod_cast Nat.factorial_le (Nat.sub_le k 2)
    calc
      iterF m μ n k ≤ B ^ (k - 1) * ((k - 2).factorial : ℝ) *
          (n + 1 : ℝ) ^ (k - 3) * iterPi m μ n := hmajor k hk3 n
      _ ≤ B ^ (k - 1) * ((k - 2).factorial : ℝ) *
          (n + 1 : ℝ) ^ (k - 3) * (A * (n + 1 : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hPi (by positivity)
      _ = ((k - 2).factorial : ℝ) * (B ^ (k - 1) * A) * (n + 1 : ℝ) ^ (k - 1) := by
        have htime : (n + 1 : ℝ) ^ (k - 1) = (n + 1 : ℝ) ^ (k - 3) * (n + 1 : ℝ) ^ 2 := by
          rw [← pow_add, show k - 3 + 2 = k - 1 by omega]
        rw [htime]
        ring
      _ ≤ (k.factorial : ℝ) * C ^ k * (n + 1 : ℝ) ^ (k - 1) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hfac hpow (by positivity) (by positivity)) (pow_nonneg hy _)

private lemma criticalLaw_of_standing_at {m : ℕ} {Y : PMF ℕ}
    (h : StandingHyp m Y) (n : ℕ) : CriticalLaw m (criticalLawAt m Y n) := by
  have hp₀ := (criticalParameter_pos h).le
  have hp₁ := h.criticalParameter_lt_one.le
  have hzero := summable_tilted_law_of_le_three h hp₀ hp₁ (j := 0) (by omega) n
  have hone := summable_tilted_law_of_le_three h hp₀ hp₁ (j := 1) (by omega) n
  simp only [pow_zero, one_mul, pow_one] at hzero hone
  have hsum := (hone.hasSum.mul_left ((m : ℝ) - 1)).sub hzero.hasSum
  have hweight : criticalWeight m (criticalLawAt m Y n) = fun k : ℕ =>
      ((m : ℝ) - 1) * ((k : ℝ) * (m : ℝ) ^ k * prob m Y (criticalParameter m Y) n k) -
        (m : ℝ) ^ k * prob m Y (criticalParameter m Y) n k := by
    funext k
    simp only [criticalWeight, prob]
    ring
  have hcrit : HasSum (criticalWeight m (criticalLawAt m Y n))
      (((m : ℝ) - 1) * GM m Y n 1 (m : ℝ) - g m Y (criticalParameter m Y) n) := by
    rw [hweight]
    simpa only [GM, realTiltedMoment, g, realPGF, pow_one, prob, criticalLawAt] using hsum
  have heq := (critical_moment_data h n).2.2.1
  rw [heq, sub_self] at hcrit
  exact ⟨hcrit.summable, hcrit.tsum_eq⟩

private lemma sumLaw_bernoulli_top (μ : PMF ℕ) (hμ : ∀ k, 1 < k → μ k = 0)
    (r : ℕ) :
    sumLaw μ r r = μ 1 ^ r ∧ ∀ a, r < a → sumLaw μ r a = 0 := by
  induction r with
  | zero =>
    refine ⟨by simp, ?_⟩
    intro a ha
    simp [PMF.pure_apply_of_ne _ _ (Nat.ne_of_gt ha)]
  | succ r ih =>
    constructor
    · rw [sumLaw_succ_apply_antidiagonal, Finset.sum_eq_single (r, 1)]
      · rw [ih.1, pow_succ]
      · intro ij hij hne
        have hsum := Finset.mem_antidiagonal.mp hij
        by_cases hi : r < ij.1
        · rw [ih.2 _ hi, zero_mul]
        · have hj : 1 < ij.2 := by
            by_contra! hj
            apply hne
            exact Prod.ext (by omega) (by omega)
          rw [hμ _ hj, mul_zero]
      · intro hnotmem
        exact (hnotmem (Finset.mem_antidiagonal.mpr rfl)).elim
    · intro a ha
      rw [sumLaw_succ_apply_antidiagonal]
      apply Finset.sum_eq_zero
      intro ij hij
      have hsum := Finset.mem_antidiagonal.mp hij
      by_cases hi : r < ij.1
      · rw [ih.2 _ hi, zero_mul]
      · rw [hμ _ (by omega : 1 < ij.2), mul_zero]

/-- For a deterministic positive component, generation one is a critical law
with an atom of mass `p_c ^ m` at `m - 1 ≥ 2` and a finite exponential moment. -/
theorem critical_bernoulli_restart {m : ℕ} (h : StandingHyp m (PMF.pure 1)) {s : ℝ}
    (hms : (m : ℝ) < s) :
    3 ≤ m ∧ CriticalLaw m (criticalLawAt m (PMF.pure 1) 1) ∧
    (criticalLawAt m (PMF.pure 1) 1) (m - 1) =
      (Real.toNNReal (criticalParameter m (PMF.pure 1)) : ℝ≥0∞) ^ m ∧
    0 < (criticalLawAt m (PMF.pure 1) 1) (m - 1) ∧
    0 < (criticalLawAt m (PMF.pure 1) 1) 0 ∧
    Summable fun k : ℕ => s ^ k * ((criticalLawAt m (PMF.pure 1) 1) k).toReal := by
  have hm2 := h.two_le
  have hm3 : 3 ≤ m := by
    by_contra! hlt
    have heq : m = 2 := by omega
    subst m
    exact not_standingHyp_two_pure_one h
  let p := criticalParameter m (PMF.pure 1)
  let μ := initLaw (PMF.pure 1) p
  have hp : 0 < p := criticalParameter_pos h
  have hp₁ : p < 1 := h.criticalParameter_lt_one
  have hμ1 : μ 1 = (Real.toNNReal p : ℝ≥0∞) := by
    simp [μ, initLaw_apply_succ _ hp.le hp₁.le 0]
  have hμ (k : ℕ) (hk : 1 < k) : μ k = 0 := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    change initLaw (PMF.pure 1) p (i + 1) = 0
    rw [initLaw_apply_succ _ hp.le hp₁.le,
      PMF.pure_apply_of_ne _ _ (by omega : i + 1 ≠ 1), mul_zero]
  have hstep : (criticalLawAt m (PMF.pure 1) 1) (m - 1) =
      (Real.toNNReal p : ℝ≥0∞) ^ m := by
    change step m μ (m - 1) = _
    rw [show m - 1 = (m - 2) + 1 by omega, step_apply_succ,
      show m - 2 + 2 = m by omega, (sumLaw_bernoulli_top μ hμ m).1, hμ1]
  have hpENN : (0 : ℝ≥0∞) < Real.toNNReal p := by
    simpa only [ENNReal.coe_pos, Real.toNNReal_pos] using hp
  have hzero := (critical_moment_data h 1).2.2.2.2.2.2.1
  have hμsum : Summable fun k : ℕ => s ^ k * (μ k).toReal := by
    have hpure : Summable fun k : ℕ => s ^ k * ((PMF.pure 1 : PMF ℕ) k).toReal :=
      (hasSum_single 1 (fun k hk => by simp [PMF.pure_apply_of_ne _ _ hk])).summable
    simpa only [pow_zero, one_mul] using
      summable_realTiltedMoment_initLaw (PMF.pure 1) hp.le hp₁.le 0 s (by simpa using hpure)
  have hs : 1 ≤ s := (show (1 : ℝ) ≤ m by exact_mod_cast (by omega : 1 ≤ m)).trans hms.le
  refine ⟨hm3, criticalLaw_of_standing_at h 1, hstep, ?_, ?_,
    summable_iter_realPGF (by omega : 1 ≤ m) μ hs hμsum 1⟩
  · rw [hstep]
    exact ENNReal.pow_pos hpENN _
  · exact (ENNReal.toReal_pos_iff.mp hzero).1

private lemma initial_derivatives_all_orders {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ) {s : ℝ}
    (hms : (m : ℝ) < s) (hsum : Summable fun k : ℕ => s ^ k * (μ k).toReal) :
    ∃ J : ℝ, 1 ≤ J ∧ ∀ k : ℕ, 1 ≤ k →
      0 ≤ iteratedDeriv k (realPGF μ) (m : ℝ) ∧
      iteratedDeriv k (realPGF μ) (m : ℝ) ≤ (k.factorial : ℝ) * J ^ k := by
  obtain ⟨b, hmb, hbs⟩ := exists_between hms
  have hm₁ : 1 ≤ m := by omega
  have hs : 1 ≤ s := (show (1 : ℝ) ≤ m by exact_mod_cast hm₁).trans hms.le
  let D := max 1 (max (realPGF μ s) ((s - (m : ℝ))⁻¹))
  have hD : 1 ≤ D := le_max_left _ _
  have hG : realPGF μ s ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hinv : (s - (m : ℝ))⁻¹ ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨D * D, one_le_mul_of_one_le_of_one_le hD hD, ?_⟩
  intro k hk
  have hderiv : iteratedDeriv k (realPGF μ) (m : ℝ) = factorialMoment μ k (m : ℝ) := by
    simpa only [iterLaw_zero, iterF] using iteratedDeriv_iterLaw hm₁ μ hmb hbs hs hsum 0 k
  rw [hderiv]
  refine ⟨factorialMoment_nonneg μ k (Nat.cast_nonneg m), ?_⟩
  have hGpow : realPGF μ s ≤ D ^ k :=
    hG.trans (by simpa only [pow_one] using pow_le_pow_right₀ hD hk)
  have hinvpow : ((s - (m : ℝ))⁻¹) ^ k ≤ D ^ k :=
    pow_le_pow_left₀ (inv_nonneg.mpr (sub_nonneg.mpr hms.le)) hinv k
  calc
    factorialMoment μ k (m : ℝ) ≤ (k.factorial : ℝ) * realPGF μ s / (s - (m : ℝ)) ^ k :=
      factorialMoment_le_of_realPGF μ k (Nat.cast_nonneg m) hms hsum
    _ = (k.factorial : ℝ) * (realPGF μ s * ((s - (m : ℝ))⁻¹) ^ k) := by
      rw [div_eq_mul_inv, inv_pow, mul_assoc]
    _ ≤ (k.factorial : ℝ) * (D * D) ^ k := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hGpow hinvpow (by positivity) (pow_nonneg (zero_le_one.trans hD) _))
        (Nat.cast_nonneg _)

/-- The derivative estimate in Lemma 6.2 of the manuscript, including the
generation-one restart when the positive component is deterministic. -/
theorem critical_mixture_derivatives {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) {s : ℝ}
    (hms : (m : ℝ) < s) (hsum : Summable fun k : ℕ => s ^ k * (Y k).toReal) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ n k : ℕ, 1 ≤ k →
      0 ≤ iteratedDeriv k (criticalG m Y n) (m : ℝ) ∧
      iteratedDeriv k (criticalG m Y n) (m : ℝ) ≤
        (k.factorial : ℝ) * C₀ ^ k * (n + 1 : ℝ) ^ (k - 1) := by
  have hp := criticalParameter_pos h
  have hp₁ := h.criticalParameter_lt_one.le
  have hsum₀ : Summable fun k : ℕ => s ^ k * ((criticalLawAt m Y 0) k).toReal := by
    simpa only [law_zero, pow_zero, one_mul] using
      summable_realTiltedMoment_initLaw Y hp.le hp₁ 0 s (by simpa using hsum)
  by_cases hmass : ∃ a : ℕ, 2 ≤ a ∧ 0 < Y a
  · obtain ⟨a, ha, hpos⟩ := hmass
    have hmass₀ : ∃ a : ℕ, 2 ≤ a ∧ 0 < criticalLawAt m Y 0 a := by
      refine ⟨a, ha, ?_⟩
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
      change 0 < initLaw Y (criticalParameter m Y) (i + 1)
      rw [initLaw_apply_succ Y hp.le hp₁]
      exact ENNReal.mul_pos_iff.mpr ⟨by simpa only [ENNReal.coe_pos, Real.toNNReal_pos] using hp,
        hpos⟩
    exact critical_derivatives_all_orders h.two_le (criticalLaw_of_standing_at h 0)
      hmass₀ hms hsum₀
  · have hY : Y = PMF.pure 1 := by
      have hvanish (a : ℕ) (ha : a ≠ 1) : Y a = 0 := by
        by_cases hzero : a = 0
        · simpa only [hzero] using h.apply_zero
        · exact nonpos_iff_eq_zero.mp
            (le_of_not_gt fun hpos => hmass ⟨a, by omega, hpos⟩)
      have hone : Y 1 = 1 := by
        have htotal := Y.tsum_coe
        rwa [tsum_eq_single 1 hvanish] at htotal
      ext a
      by_cases ha : a = 1
      · subst a
        simp [hone]
      · rw [PMF.pure_apply_of_ne _ _ ha, hvanish _ ha]
    subst Y
    obtain ⟨hm3, hc, _, hpos, _, hsum₁⟩ := critical_bernoulli_restart h hms
    obtain ⟨C, hC, hbound⟩ := critical_derivatives_all_orders h.two_le hc
      ⟨m - 1, by omega, hpos⟩ hms hsum₁
    obtain ⟨J, hJ, hinit⟩ :=
      initial_derivatives_all_orders h.two_le (criticalLawAt m (PMF.pure 1) 0) hms hsum₀
    have hJmax : J ≤ max J C := le_max_left _ _
    have hCmax : C ≤ max J C := le_max_right _ _
    refine ⟨max J C, hC.trans_le hCmax, ?_⟩
    intro n k hk
    cases n with
    | zero =>
      have ⟨hnonneg, hle⟩ := hinit k hk
      refine ⟨hnonneg, hle.trans ?_⟩
      simp only [Nat.cast_zero, zero_add, one_pow, mul_one]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans hJ) hJmax _) (Nat.cast_nonneg _)
    | succ n =>
      have hshift : criticalLawAt m (PMF.pure 1) (n + 1) =
          iterLaw m (criticalLawAt m (PMF.pure 1) 1) n := by
        exact Function.iterate_add_apply (step m) n 1 _
      change (0 ≤ iteratedDeriv k (realPGF (criticalLawAt m (PMF.pure 1) (n + 1))) (m : ℝ)) ∧
        _
      simp only [hshift]
      have ⟨hnonneg, hle⟩ := hbound n k hk
      refine ⟨hnonneg, hle.trans ?_⟩
      have hy : (n + 1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC.le hCmax _) (Nat.cast_nonneg _))
        (pow_le_pow_left₀ (by positivity) hy _) (by positivity)
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hC.le.trans hCmax) _))

end DerridaRetaux
