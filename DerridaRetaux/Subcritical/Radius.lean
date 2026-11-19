module

public import DerridaRetaux.Model.Iterated
public import DerridaRetaux.Model.Moments
public import DerridaRetaux.Model.FiniteTree
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Asymptotics.ExpGrowth
public import Mathlib.Probability.Moments.Tilted
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Probability.Independence.Integration

/-!
# The uniform exponential-moment radius

This file develops the generating-function and defect estimates for an arbitrary initial
law.  All generating functions are extended nonnegative until finiteness has been proved.
-/

@[expose] public section

open scoped ENNReal NNReal Topology BigOperators

namespace DerridaRetaux

open Filter Set MeasureTheory ProbabilityTheory

/-- The extended probability of survival at generation `n`. -/
noncomputable def extSurvival (m : ℕ) (μ : PMF ℕ) (n : ℕ) : ℝ≥0∞ :=
  1 - iteratedLaw m μ n 0

/-- The real survival probability, without any convention at zero. -/
noncomputable def realSurvival (μ : PMF ℕ) : ℝ :=
  ∑' k : ℕ, if k = 0 then 0 else (μ k).toReal

/-- The real PGF at the branching number. -/
noncomputable def iteratedPGF (m : ℕ) (μ : PMF ℕ) (n : ℕ) : ℝ :=
  realPGF (iteratedLaw m μ n) (m : ℝ)

/-- The defect `β E[X m^X] - E[m^X]` at generation `n`. -/
noncomputable def iteratedDefect (m : ℕ) (μ : PMF ℕ) (n : ℕ) : ℝ :=
  ((m : ℝ) - 1) * realTiltedMoment (iteratedLaw m μ n) 1 (m : ℝ) - iteratedPGF m μ n

/-- The arguments for which all extended generating functions have a common finite bound. -/
def boundedMomentArguments (m : ℕ) (μ : PMF ℕ) : Set ℝ≥0∞ :=
  {s | 1 ≤ s ∧ ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ n, extPGF (iteratedLaw m μ n) s ≤ B}

/-- The uniform radius of exponential moments, as an extended nonnegative real. -/
noncomputable def momentRadius (m : ℕ) (μ : PMF ℕ) : ℝ≥0∞ :=
  sSup (boundedMomentArguments m μ)

@[simp] theorem extSurvival_pure_zero (m : ℕ) :
    extSurvival m (PMF.pure 0) 0 = 0 := by simp [extSurvival]

theorem extPGF_mono {μ : PMF ℕ} {s t : ℝ≥0∞} (hst : s ≤ t) :
    extPGF μ s ≤ extPGF μ t := by
  apply ENNReal.tsum_le_tsum
  intro k
  gcongr

theorem one_le_extPGF {μ : PMF ℕ} {s : ℝ≥0∞} (hs : 1 ≤ s) : 1 ≤ extPGF μ s := by
  calc
    1 = extPGF μ 1 := (extPGF_one μ).symm
    _ ≤ extPGF μ s := extPGF_mono hs

theorem extPGF_step_le (m : ℕ) (μ : PMF ℕ) {s : ℝ≥0∞} (hs : 1 ≤ s) :
    extPGF (step m μ) s ≤ extPGF μ s ^ m := by
  rw [← extPGF_sumLaw]
  simp only [step, extPGF_map]
  apply ENNReal.tsum_le_tsum
  intro a
  gcongr
  exact Nat.sub_le a 1

theorem extPGF_step_lower (m : ℕ) (μ : PMF ℕ) {s : ℝ≥0∞}
    (hs₀ : s ≠ 0) (hs : 1 ≤ s) (hstop : s ≠ ∞) :
    extPGF μ s ^ m / s ≤ extPGF (step m μ) s := by
  have h := extPGF_step_recurrence m μ hs₀
  have hpow : extPGF μ s ^ m ≤ s * extPGF (step m μ) s := by
    apply (ENNReal.add_le_add_iff_right (ENNReal.pow_ne_top (PMF.apply_ne_top μ 0))).mp
    calc
      extPGF μ s ^ m + μ 0 ^ m ≤ extPGF μ s ^ m + s * μ 0 ^ m := by
        gcongr
        nth_rewrite 1 [← one_mul (μ 0 ^ m)]
        gcongr
      _ = s * extPGF (step m μ) s + μ 0 ^ m := h.symm
  rw [ENNReal.div_le_iff_le_mul (Or.inl hs₀) (Or.inl hstop)]
  simpa [mul_comm] using hpow

theorem extPGF_iterated_le (m : ℕ) (μ : PMF ℕ) {s : ℝ≥0∞} (hs : 1 ≤ s) (n : ℕ) :
    extPGF (iteratedLaw m μ (n + 1)) s ≤ extPGF (iteratedLaw m μ n) s ^ m := by
  rw [iteratedLaw_succ]
  exact extPGF_step_le m (iteratedLaw m μ n) hs

theorem extPGF_iterated_lower (m : ℕ) (μ : PMF ℕ) {s : ℝ≥0∞} (hs₀ : s ≠ 0) (hs : 1 ≤ s) (hstop : s ≠ ∞) (n : ℕ) :
    extPGF (iteratedLaw m μ n) s ^ m / s ≤ extPGF (iteratedLaw m μ (n + 1)) s := by
  rw [iteratedLaw_succ]
  exact extPGF_step_lower m (iteratedLaw m μ n) hs₀ hs hstop

theorem one_mem_boundedMomentArguments (m : ℕ) (μ : PMF ℕ) :
    1 ∈ boundedMomentArguments m μ := by
  exact ⟨le_rfl, 1, ENNReal.one_ne_top, by simp⟩

theorem boundedMomentArguments_downward {m : ℕ} {μ : PMF ℕ} {s t : ℝ≥0∞}
    (hs : 1 ≤ s) (hst : s ≤ t) (ht : t ∈ boundedMomentArguments m μ) :
    s ∈ boundedMomentArguments m μ := by
  rcases ht with ⟨-, B, hB, hbound⟩
  exact ⟨hs, B, hB, fun n => (extPGF_mono hst).trans (hbound n)⟩

theorem momentRadius_ge_one (m : ℕ) (μ : PMF ℕ) : 1 ≤ momentRadius m μ := by
  exact le_sSup (one_mem_boundedMomentArguments m μ)

theorem exists_bounded_argument_above {m : ℕ} {μ : PMF ℕ} {s : ℝ≥0∞}
    (hs : 1 ≤ s) (hsR : s < momentRadius m μ) :
    ∃ t ∈ boundedMomentArguments m μ, s < t := by
  by_contra! h
  have hle : momentRadius m μ ≤ s := by
    apply sSup_le
    intro t ht
    exact h t ht
  exact (not_le_of_gt hsR) hle

theorem bounded_argument_below_momentRadius {m : ℕ} {μ : PMF ℕ} {s : ℝ≥0∞}
    (hs : 1 ≤ s) (hsR : s < momentRadius m μ) : s ∈ boundedMomentArguments m μ := by
  obtain ⟨t, ht, hst⟩ := exists_bounded_argument_above hs hsR
  exact boundedMomentArguments_downward hs hst.le ht

/-- A finite first tilted moment gives the summability needed for the left derivative. -/
theorem summable_leftPGFDeriv {μ : PMF ℕ} {z : ℝ} (hz : 1 ≤ z)
    (h : Summable fun k : ℕ => (k : ℝ) * z ^ k * (μ k).toReal) :
    Summable fun k : ℕ => (k : ℝ) * z ^ (k - 1) * (μ k).toReal := by
  apply Summable.of_nonneg_of_le (fun k => by positivity) _ h
  intro k
  cases k with
  | zero => simp
  | succ k =>
      simp only [Nat.add_sub_cancel]
      gcongr
      exact Nat.le_succ k

/-- A finite first tilted moment propagates to every generation. -/
theorem summable_tilted_iteratedLaw {m : ℕ} (hm : 1 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal) (n : ℕ) :
    Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (iteratedLaw m μ n k).toReal := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
      rw [iteratedLaw_succ]
      simpa [pow_one] using summable_realTiltedMoment_step hm (iteratedLaw m μ n)
        (r := 1) le_rfl (by simpa [pow_one] using ih)

/-- A finite generating function at the branching tilt propagates to every generation. -/
theorem summable_pgf_iteratedLaw {m : ℕ} (hm : 1 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal) (n : ℕ) :
    Summable fun k : ℕ => (m : ℝ) ^ k * (iteratedLaw m μ n k).toReal := by
  simpa [realPGF] using summable_realTiltedMoment_of_le (iteratedLaw m μ n)
    (j := 0) (r := 1) (by omega) (Nat.cast_nonneg m)
    (by simpa [pow_one] using summable_tilted_iteratedLaw hm μ h n)

/-- The derivative sum at `z` multiplies by `z` to give the first tilted moment. -/
theorem realTiltedMoment_eq_mul_leftSum (μ : PMF ℕ) {z : ℝ} (hz : z ≠ 0) :
    realTiltedMoment μ 1 z =
      z * ∑' k : ℕ, (k : ℝ) * z ^ (k - 1) * (μ k).toReal := by
  rw [realTiltedMoment, ← tsum_mul_left]
  apply tsum_congr
  intro k
  cases k with
  | zero => simp
  | succ k =>
      simp only [Nat.add_sub_cancel, pow_one]
      rw [pow_succ]
      ring

/-- Finite generating functions descend to smaller nonnegative tilts. -/
theorem summable_realPGF_of_le {μ : PMF ℕ} {z t : ℝ} (hz : 0 ≤ z) (hzt : z ≤ t)
    (h : Summable fun k : ℕ => t ^ k * (μ k).toReal) :
    Summable fun k : ℕ => z ^ k * (μ k).toReal := by
  apply Summable.of_nonneg_of_le (fun k => by positivity) _ h
  intro k
  gcongr

/-- Differentiating the one-step generating-function identity at the endpoint `m`. -/
theorem iteratedDefect_succ {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal) (n : ℕ) :
    iteratedDefect m μ (n + 1) =
      iteratedPGF m μ n ^ (m - 1) * iteratedDefect m μ n := by
  let ν := iteratedLaw m μ n
  let z : ℝ := m
  have hz : 0 < z := by
    dsimp [z]
    exact_mod_cast (show 0 < m by omega)
  have hzm : (1 : ℝ) ≤ z := by
    dsimp [z]
    exact_mod_cast (show 1 ≤ m by omega)
  have hν : Summable fun k : ℕ => (k : ℝ) * z ^ k * (ν k).toReal :=
    summable_tilted_iteratedLaw (by omega) μ h n
  have hstep : Summable fun k : ℕ => (k : ℝ) * z ^ k * (step m ν k).toReal := by
    simpa [pow_one] using summable_realTiltedMoment_step (by omega) ν
      (r := 1) le_rfl (by simpa [pow_one] using hν)
  have h0ν : Summable fun k : ℕ => z ^ k * (ν k).toReal := by
    simpa [realPGF] using summable_realTiltedMoment_of_le ν (j := 0) (r := 1)
      (by omega) hz.le (by simpa [pow_one] using hν)
  have h0step : Summable fun k : ℕ => z ^ k * (step m ν k).toReal := by
    simpa [realPGF] using summable_realTiltedMoment_of_le (step m ν) (j := 0) (r := 1)
      (by omega) hz.le (by simpa [pow_one] using hstep)
  have hdν := hasDerivWithinAt_realPGF ν hz h0ν (summable_leftPGFDeriv hzm hν)
  have hdstep := hasDerivWithinAt_realPGF (step m ν) hz h0step
    (summable_leftPGFDeriv hzm hstep)
  have heq : (fun x : ℝ => x * realPGF (step m ν) x) =ᶠ[𝓝[Iic z] z]
      (fun x => realPGF ν x ^ m + (x - 1) * (ν 0).toReal ^ m) := by
    filter_upwards [self_mem_nhdsWithin,
      Ioo_mem_nhdsLE_of_mem ⟨hz, lt_add_one z⟩] with x hxIic hx
    apply realPGF_step_recurrence m ν hx.1
    rw [← summable_realPGF_iff _ hx.1.le]
    exact summable_realPGF_of_le hx.1.le hxIic h0ν
  have hleft := (hasDerivWithinAt_id z (Iic z)).mul hdstep
  have hright := (hdν.pow m).add
    (((hasDerivWithinAt_id z (Iic z)).sub_const 1).mul_const ((ν 0).toReal ^ m))
  have heqder := (uniqueDiffOn_Iic z z le_rfl).eq_deriv _ hleft
    (hright.congr_of_eventuallyEq_of_mem heq le_rfl)
  have hm_ne : (m : ℝ) ≠ 0 := hz.ne'
  have htiltν := realTiltedMoment_eq_mul_leftSum ν hm_ne
  have htiltstep := realTiltedMoment_eq_mul_leftSum (step m ν) hm_ne
  simp only [one_mul, zero_add, mul_sub, mul_one] at heqder
  rw [iteratedDefect, iteratedDefect, iteratedPGF, iteratedPGF, iteratedLaw_succ]
  change ((m : ℝ) - 1) * realTiltedMoment (step m ν) 1 (m : ℝ) - realPGF (step m ν) (m : ℝ) =
    realPGF ν (m : ℝ) ^ (m - 1) *
      (((m : ℝ) - 1) * realTiltedMoment ν 1 (m : ℝ) - realPGF ν (m : ℝ))
  rw [htiltν, htiltstep]
  have hrec := realPGF_step_recurrence m ν hz
    ((summable_realPGF_iff ν hz.le).mp h0ν)
  dsimp [z, ν] at heqder hrec ⊢
  have hpow : realPGF (iteratedLaw m μ n) (m : ℝ) ^ m =
      realPGF (iteratedLaw m μ n) (m : ℝ) *
        realPGF (iteratedLaw m μ n) (m : ℝ) ^ (m - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hpow] at hrec
  linear_combination ((m : ℝ) - 1) * heqder - hrec

/-- The product of the raised generating functions appearing in the defect recursion. -/
noncomputable def iteratedTiltedPi (m : ℕ) (μ : PMF ℕ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, iteratedPGF m μ j ^ (m - 1)

@[simp] theorem iteratedTiltedPi_zero (m : ℕ) (μ : PMF ℕ) :
    iteratedTiltedPi m μ 0 = 1 := by simp [iteratedTiltedPi]

@[simp] theorem iteratedTiltedPi_succ (m : ℕ) (μ : PMF ℕ) (n : ℕ) :
    iteratedTiltedPi m μ (n + 1) =
      iteratedTiltedPi m μ n * iteratedPGF m μ n ^ (m - 1) := by
  simp [iteratedTiltedPi, Finset.prod_range_succ]

/-- The real masses of a probability mass function sum to one. -/
theorem tsum_pmf_toReal (μ : PMF ℕ) : ∑' k, (μ k).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun k => PMF.apply_ne_top μ k), μ.tsum_coe]
  simp

/-- The generating function at `m` is at least one. -/
theorem one_le_realPGF_tilt {m : ℕ} (hm : 1 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (m : ℝ) ^ k * (μ k).toReal) : 1 ≤ realPGF μ (m : ℝ) := by
  rw [← tsum_pmf_toReal μ]
  apply (summable_pmf_toReal μ).tsum_le_tsum _ h
  intro k
  simpa using mul_le_mul_of_nonneg_right
    (one_le_pow₀ (show (1 : ℝ) ≤ m by exact_mod_cast hm) (n := k)) ENNReal.toReal_nonneg

/-- Every generating function at the branching tilt is at least one. -/
theorem one_le_iteratedPGF {m : ℕ} (hm : 1 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal) (n : ℕ) :
    1 ≤ iteratedPGF m μ n :=
  one_le_realPGF_tilt hm (iteratedLaw m μ n) (summable_pgf_iteratedLaw hm μ h n)

/-- Closed form of the defect recursion. -/
theorem iteratedDefect_eq_product {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal) (n : ℕ) :
    iteratedDefect m μ n = iteratedTiltedPi m μ n * iteratedDefect m μ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [iteratedDefect_succ hm μ h n, ih, iteratedTiltedPi_succ]
      ring

/-- The defect is a sum whose nonpositive contribution comes only from mass zero. -/
theorem iteratedDefect_eq_tsum {m : ℕ} (hm : 1 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal) (n : ℕ) :
    iteratedDefect m μ n = ∑' k : ℕ,
      (((m : ℝ) - 1) * k - 1) * (m : ℝ) ^ k * (iteratedLaw m μ n k).toReal := by
  have hT := summable_tilted_iteratedLaw hm μ h n
  have hG := summable_pgf_iteratedLaw hm μ h n
  have hT' : Summable fun k : ℕ => ((m : ℝ) - 1) *
      ((k : ℝ) * (m : ℝ) ^ k * (iteratedLaw m μ n k).toReal) := hT.mul_left _
  rw [iteratedDefect, realTiltedMoment, iteratedPGF, realPGF]
  simp only [pow_one]
  rw [← tsum_mul_left, ← hT'.tsum_sub hG]
  apply tsum_congr
  intro k
  ring

/-- The defect is bounded below by minus the extinction mass, hence by `-1`. -/
theorem neg_one_le_iteratedDefect {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal) (n : ℕ) :
    -1 ≤ iteratedDefect m μ n := by
  rw [iteratedDefect_eq_tsum (by omega) μ h n]
  have hs : Summable fun k : ℕ => (((m : ℝ) - 1) * k - 1) * (m : ℝ) ^ k *
      (iteratedLaw m μ n k).toReal := by
    have hT := (summable_tilted_iteratedLaw (by omega) μ h n).mul_left ((m : ℝ) - 1)
    have hG := summable_pgf_iteratedLaw (by omega) μ h n
    exact hT.sub hG |>.congr (fun k => by ring)
  rw [hs.tsum_eq_zero_add]
  have htail : 0 ≤ ∑' k : ℕ, (((m : ℝ) - 1) * (k + 1 : ℕ) - 1) *
      (m : ℝ) ^ (k + 1) * (iteratedLaw m μ n (k + 1)).toReal := by
    apply tsum_nonneg
    intro k
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hb : (1 : ℝ) ≤ (m : ℝ) - 1 := by linarith
    have hkn : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hc : 0 ≤ ((m : ℝ) - 1) * ((k + 1 : ℕ) : ℝ) - 1 := by nlinarith
    positivity
  have hmass : (iteratedLaw m μ n 0).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((iteratedLaw m μ n).coe_le_one 0)
  simp only [Nat.cast_zero, mul_zero, zero_sub, pow_zero, one_mul, neg_mul]
  linarith

/-- The product of raised generating functions is at least one. -/
theorem one_le_iteratedTiltedPi {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal) (n : ℕ) :
    1 ≤ iteratedTiltedPi m μ n := by
  apply Finset.one_le_prod₀
  intro j hj
  exact one_le_pow₀ (one_le_iteratedPGF (by omega) μ h j)

/-- A negative initial defect gives a uniform upper bound for the product. -/
theorem iteratedTiltedPi_le {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal)
    (hd : iteratedDefect m μ 0 < 0) (n : ℕ) :
    iteratedTiltedPi m μ n ≤ -(iteratedDefect m μ 0)⁻¹ := by
  have hdrec := iteratedDefect_eq_product hm μ h n
  have hlow := neg_one_le_iteratedDefect hm μ h n
  rw [hdrec] at hlow
  have hpi0 : 0 < iteratedTiltedPi m μ n := (zero_lt_one.trans_le (one_le_iteratedTiltedPi hm μ h n))
  have hbound : iteratedTiltedPi m μ n * (-iteratedDefect m μ 0) ≤ 1 := by nlinarith
  calc
    iteratedTiltedPi m μ n = iteratedTiltedPi m μ n * (-iteratedDefect m μ 0) *
        (-(iteratedDefect m μ 0))⁻¹ := by
      field_simp [hd.ne]
    _ ≤ 1 * (-(iteratedDefect m μ 0))⁻¹ := by
      exact mul_le_mul_of_nonneg_right hbound (inv_nonneg.mpr (neg_pos.mpr hd).le)
    _ = -(iteratedDefect m μ 0)⁻¹ := by ring

/-- The product is nondecreasing in the number of generations. -/
theorem monotone_iteratedTiltedPi {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal) :
    Monotone (iteratedTiltedPi m μ) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [iteratedTiltedPi_succ]
  nth_rewrite 1 [← mul_one (iteratedTiltedPi m μ n)]
  exact mul_le_mul_of_nonneg_left (one_le_pow₀ (one_le_iteratedPGF (by omega) μ h n))
    (zero_le_one.trans (one_le_iteratedTiltedPi hm μ h n))

/-- The raised generating functions tend to one when the initial defect is negative. -/
theorem tendsto_iteratedPGF_pow {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal)
    (hd : iteratedDefect m μ 0 < 0) :
    Tendsto (fun n => iteratedPGF m μ n ^ (m - 1)) atTop (𝓝 1) := by
  have hmono := monotone_iteratedTiltedPi hm μ h
  have hbdd : BddAbove (range (iteratedTiltedPi m μ)) := by
    refine ⟨-(iteratedDefect m μ 0)⁻¹, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact iteratedTiltedPi_le hm μ h hd n
  let L := ⨆ n, iteratedTiltedPi m μ n
  have hlim : Tendsto (iteratedTiltedPi m μ) atTop (𝓝 L) := tendsto_atTop_ciSup hmono hbdd
  have hcone : 1 ≤ L := by
    rw [← iteratedTiltedPi_zero m μ]
    exact le_ciSup hbdd 0
  have hdiv := (hlim.comp (tendsto_add_atTop_nat 1)).div hlim (by linarith : L ≠ 0)
  have hdiv' : Tendsto (fun n => iteratedTiltedPi m μ (n + 1) / iteratedTiltedPi m μ n)
      atTop (𝓝 (L / L)) := hdiv
  rw [div_self (by linarith : L ≠ 0)] at hdiv' 
  apply hdiv'.congr'
  filter_upwards with n
  rw [iteratedTiltedPi_succ]
  field_simp [(zero_lt_one.trans_le (one_le_iteratedTiltedPi hm μ h n)).ne']

/-- The generating functions at `m` tend to one when the initial defect is negative. -/
theorem tendsto_iteratedPGF {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal)
    (hd : iteratedDefect m μ 0 < 0) : Tendsto (iteratedPGF m μ) atTop (𝓝 1) := by
  have hp := tendsto_iteratedPGF_pow hm μ h hd
  have hc := (Real.continuousAt_rpow_const (1 : ℝ) (((m - 1 : ℕ) : ℝ)⁻¹)
    (.inl one_ne_zero)).tendsto.comp hp
  convert hc using 1
  · ext n
    exact (Real.pow_rpow_inv_natCast (zero_le_one.trans (one_le_iteratedPGF (by omega) μ h n))
      (show m - 1 ≠ 0 by omega)).symm
  · simp

/-- `m` belongs to the uniform boundedness set when the initial defect is negative. -/
theorem m_mem_boundedMomentArguments {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal)
    (hd : iteratedDefect m μ 0 < 0) : (m : ℝ≥0∞) ∈ boundedMomentArguments m μ := by
  have hm1 : (1 : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by exact_mod_cast (show 1 ≤ m by omega)
  refine ⟨hm1, ENNReal.ofReal (-(iteratedDefect m μ 0)⁻¹), ENNReal.ofReal_ne_top, ?_⟩
  intro n
  have hfin : extPGF (iteratedLaw m μ n) (m : ℝ≥0∞) ≠ ∞ := by
    have h0 := summable_pgf_iteratedLaw (by omega) μ h n
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
    have he := (summable_realPGF_iff (iteratedLaw m μ n) hm0).mp h0
    simpa using he
  apply (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (neg_nonneg.mpr (inv_nonpos.mpr hd.le))]
  have hx := extPGF_toReal (iteratedLaw m μ n) (show (0 : ℝ) ≤ (m : ℝ) by positivity)
    (by simpa using hfin)
  have hx' : (extPGF (iteratedLaw m μ n) (m : ℝ≥0∞)).toReal =
      realPGF (iteratedLaw m μ n) (m : ℝ) := by simpa using hx
  rw [hx']
  change iteratedPGF m μ n ≤ -(iteratedDefect m μ 0)⁻¹
  have hpow : iteratedPGF m μ n ^ (m - 1) ≤ iteratedTiltedPi m μ (n + 1) := by
    rw [iteratedTiltedPi_succ]
    nth_rewrite 1 [← one_mul (iteratedPGF m μ n ^ (m - 1))]
    exact mul_le_mul_of_nonneg_right (one_le_iteratedTiltedPi hm μ h n)
      (pow_nonneg (zero_le_one.trans (one_le_iteratedPGF (by omega) μ h n)) _)
  have hg : iteratedPGF m μ n ≤ iteratedPGF m μ n ^ (m - 1) := by
    nth_rewrite 1 [← pow_one (iteratedPGF m μ n)]
    exact pow_le_pow_right₀ (one_le_iteratedPGF (by omega) μ h n) (by omega)
  exact (hg.trans hpow).trans (iteratedTiltedPi_le hm μ h hd (n + 1))

/-- The uniform moment radius is at least the branching number. -/
theorem momentRadius_ge_m {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal)
    (hd : iteratedDefect m μ 0 < 0) : (m : ℝ≥0∞) ≤ momentRadius m μ := by
  exact le_sSup (m_mem_boundedMomentArguments hm μ h hd)

/-- The real survival probability is the mass of the positive integers. -/
theorem realSurvival_eq_one_sub (μ : PMF ℕ) : realSurvival μ = 1 - (μ 0).toReal := by
  have hs : Summable (fun k => if k = 0 then 0 else (μ k).toReal) := by
    apply Summable.of_nonneg_of_le (fun k => by positivity) _ (summable_pmf_toReal μ)
    intro k
    split_ifs <;> simp
  rw [realSurvival, hs.tsum_eq_zero_add]
  simp only [ite_true, zero_add]
  have hmass := (summable_pmf_toReal μ).tsum_eq_zero_add
  rw [tsum_pmf_toReal μ] at hmass
  have htail : ∑' k : ℕ, (if k + 1 = 0 then 0 else (μ (k + 1)).toReal) =
      ∑' k : ℕ, (μ (k + 1)).toReal := by simp
  rw [htail]
  linarith

@[simp] theorem realSurvival_nonneg (μ : PMF ℕ) : 0 ≤ realSurvival μ := by
  apply tsum_nonneg
  intro k
  positivity

/-- Bernoulli's inequality controls survival by the excess of the generating function. -/
theorem beta_mul_realSurvival_le_realPGF_sub_one {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (m : ℝ) ^ k * (μ k).toReal) :
    ((m : ℝ) - 1) * realSurvival μ ≤ realPGF μ (m : ℝ) - 1 := by
  have hmass := summable_pmf_toReal μ
  have hleft : Summable fun k : ℕ => ((m : ℝ) - 1) *
      (if k = 0 then 0 else (μ k).toReal) := by
    have hb : 0 ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    apply Summable.of_nonneg_of_le (fun k => mul_nonneg hb (by positivity)) _
      (hmass.mul_left ((m : ℝ) - 1))
    intro k
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte, mul_zero]
      exact mul_nonneg hb ENNReal.toReal_nonneg
    · simp [hk]
  rw [realSurvival, ← tsum_mul_left, realPGF]
  nth_rewrite 2 [← tsum_pmf_toReal μ]
  rw [← h.tsum_sub hmass]
  apply hleft.tsum_le_tsum _ (h.sub hmass)
  intro k
  cases k with
  | zero => simp
  | succ k =>
      simp only [Nat.add_eq_zero, one_ne_zero, and_false, ↓reduceIte]
      have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hb := one_add_mul_sub_le_pow (a := (m : ℝ)) (by linarith) (k + 1)
      have hk : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
      have hbeta : (m : ℝ) - 1 ≤ (m : ℝ) ^ (k + 1) - 1 := by nlinarith
      convert mul_le_mul_of_nonneg_right hbeta
        (ENNReal.toReal_nonneg (a := (μ (k + 1)))) using 1 <;> ring

/-- Survival tends to zero in the negative-defect subcritical regime. -/
theorem tendsto_realSurvival_iteratedLaw {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal)
    (hd : iteratedDefect m μ 0 < 0) :
    Tendsto (fun n => realSurvival (iteratedLaw m μ n)) atTop (𝓝 0) := by
  have hg := (tendsto_iteratedPGF hm μ h hd).sub_const 1
  have hprod : Tendsto (fun n => ((m : ℝ) - 1) * realSurvival (iteratedLaw m μ n))
      atTop (𝓝 0) := by
    have hb : 0 ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    apply squeeze_zero (fun n => mul_nonneg hb (realSurvival_nonneg _))
      (fun n => beta_mul_realSurvival_le_realPGF_sub_one hm (iteratedLaw m μ n)
        (summable_pgf_iteratedLaw (by omega) μ h n))
    simpa only [iteratedPGF, sub_self] using hg
  have hdiv := hprod.div_const ((m : ℝ) - 1)
  have hmne : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  convert hdiv using 1
  · ext n
    field_simp
  · simp

/-- Extended and real survival probabilities agree through `ENNReal.ofReal`. -/
theorem extSurvival_eq_ofReal (m : ℕ) (μ : PMF ℕ) (n : ℕ) :
    extSurvival m μ n = ENNReal.ofReal (realSurvival (iteratedLaw m μ n)) := by
  rw [realSurvival_eq_one_sub, extSurvival]
  have hle := (iteratedLaw m μ n).coe_le_one 0
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (iteratedLaw m μ n) 0)]
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]
  rw [ENNReal.ofReal_toReal (by exact ne_top_of_le_ne_top ENNReal.one_ne_top hle)]

/-- Hölder's inequality on the positive-mass event, in the form used below the radius. -/
theorem realPGF_excess_le_rpow {μ : PMF ℕ} {s t α : ℝ} (ht : 0 ≤ t)
    (hα : 0 < α) (hα1 : α < 1) (hst : s = t ^ α)
    (hfin : Summable fun k : ℕ => t ^ k * (μ k).toReal) :
    realPGF μ s - 1 ≤ (realPGF μ t) ^ α * realSurvival μ ^ (1 - α) := by
  let w : ℕ → ℝ := fun k => if k = 0 then 0 else (μ k).toReal
  have hw (k : ℕ) : 0 ≤ w k := by dsimp [w]; positivity
  have hws : Summable w := by
    apply Summable.of_nonneg_of_le hw _ (summable_pmf_toReal μ)
    intro k
    dsimp [w]
    split_ifs <;> simp
  have htw : Summable fun k => t ^ k * w k := by
    apply (summable_nat_add_iff 1).mp
    apply ((summable_nat_add_iff 1).mpr hfin).congr
    intro k
    simp [w]
  have hpq : (α⁻¹).HolderConjugate ((1 - α)⁻¹) :=
    Real.holderConjugate_iff.mpr ⟨one_lt_inv₀ hα |>.mpr hα1, by simp⟩
  have hf : Summable fun k => ((t ^ k * w k) ^ α) ^ α⁻¹ := by
    simpa [Real.rpow_rpow_inv (mul_nonneg (pow_nonneg ht _) (hw _)) hα.ne'] using htw
  have hg : Summable fun k => (w k ^ (1 - α)) ^ (1 - α)⁻¹ := by
    simpa [Real.rpow_rpow_inv (hw _) (sub_ne_zero.mpr hα1.ne')] using hws
  have H := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hpq
    (fun k => Real.rpow_nonneg (mul_nonneg (pow_nonneg ht _) (hw _)) _)
    (fun k => Real.rpow_nonneg (hw _) _) hf hg
  have hprod (k : ℕ) : (t ^ k * w k) ^ α * w k ^ (1 - α) = s ^ k * w k := by
    rw [Real.mul_rpow (pow_nonneg ht _) (hw _)]
    calc
      (t ^ k) ^ α * w k ^ α * w k ^ (1 - α) =
          (t ^ k) ^ α * (w k ^ α * w k ^ (1 - α)) := by ring
      _ = (t ^ k) ^ α * w k := by
        rw [← Real.rpow_add_of_nonneg (hw _) hα.le (sub_nonneg.mpr hα1.le),
          add_sub_cancel, Real.rpow_one]
      _ = s ^ k * w k := by
        congr 1
        rw [hst, ← Real.rpow_natCast, ← Real.rpow_mul ht,
          ← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht]
        congr 1
        ring
  have hsummable : Summable fun k => s ^ k * w k := H.1.congr hprod
  have hmain : realPGF μ s - 1 ≤
      (∑' k, t ^ k * w k) ^ α * realSurvival μ ^ (1 - α) := by
    have hsall : Summable fun k => s ^ k * (μ k).toReal := by
      apply (summable_nat_add_iff 1).mp
      apply ((summable_nat_add_iff 1).mpr hsummable).congr
      intro k
      simp [w]
    have hleft : realPGF μ s - 1 ≤ ∑' k, s ^ k * w k := by
      calc
        realPGF μ s - 1 = (μ 0).toReal + (∑' k, s ^ (k + 1) * (μ (k + 1)).toReal) - 1 := by
          rw [realPGF, hsall.tsum_eq_zero_add]
          simp
        _ ≤ ∑' k, s ^ (k + 1) * (μ (k + 1)).toReal := by
          have hmass : (μ 0).toReal ≤ 1 := by
            simpa using ENNReal.toReal_mono ENNReal.one_ne_top (μ.coe_le_one 0)
          linarith
        _ = ∑' k, s ^ (k + 1) * w (k + 1) := by
          apply tsum_congr
          intro k
          simp [w]
        _ = ∑' k, s ^ k * w k := by
          rw [hsummable.tsum_eq_zero_add]
          simp [w]
    apply hleft.trans
    have HH := H.2
    rw [show (∑' k, (t ^ k * w k) ^ α * w k ^ (1 - α)) = ∑' k, s ^ k * w k from
      tsum_congr hprod] at HH
    rw [show (∑' k, ((t ^ k * w k) ^ α) ^ α⁻¹) = ∑' k, t ^ k * w k from
      tsum_congr (fun k => Real.rpow_rpow_inv (mul_nonneg (pow_nonneg ht _) (hw _)) hα.ne')] at HH
    rw [show (∑' k, (w k ^ (1 - α)) ^ (1 - α)⁻¹) = realSurvival μ from
      (tsum_congr (fun k => Real.rpow_rpow_inv (hw _) (sub_ne_zero.mpr hα1.ne'))).trans rfl] at HH
    simpa only [one_div, inv_inv] using HH
  have hposle : (∑' k, t ^ k * w k) ≤ realPGF μ t := by
    rw [realPGF, hfin.tsum_eq_zero_add]
    simp only [pow_zero, one_mul]
    have hzero : (0 : ℝ) ≤ (μ 0).toReal := ENNReal.toReal_nonneg
    have hw0 : w 0 = 0 := by simp [w]
    rw [htw.tsum_eq_zero_add, hw0]
    simp only [mul_zero, zero_add]
    have htail : (∑' k, t ^ (k + 1) * w (k + 1)) =
        ∑' k, t ^ (k + 1) * (μ (k + 1)).toReal := by
      apply tsum_congr
      intro k
      simp [w]
    rw [htail]
    exact le_add_of_nonneg_left hzero
  exact hmain.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (tsum_nonneg fun k => mul_nonneg (pow_nonneg ht _) (hw _)) hposle hα.le)
    (Real.rpow_nonneg (realSurvival_nonneg μ) _))

/-- The real generating function at any tilt at least one is at least one. -/
theorem one_le_realPGF_at {μ : PMF ℕ} {z : ℝ} (hz : 1 ≤ z)
    (h : Summable fun k : ℕ => z ^ k * (μ k).toReal) : 1 ≤ realPGF μ z := by
  rw [← tsum_pmf_toReal μ]
  apply (summable_pmf_toReal μ).tsum_le_tsum _ h
  intro k
  simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ hz (n := k)) ENNReal.toReal_nonneg

/-- Below a uniformly bounded larger tilt, the excess at the smaller tilt vanishes. -/
theorem tendsto_realPGF_excess_of_bounded {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal)
    (hd : iteratedDefect m μ 0 < 0) {s t B : ℝ} (hs : 1 < s) (hst : s < t)
    (hfin : ∀ n, Summable fun k : ℕ => t ^ k * (iteratedLaw m μ n k).toReal)
    (hbound : ∀ n, realPGF (iteratedLaw m μ n) t ≤ B) :
    Tendsto (fun n => realPGF (iteratedLaw m μ n) s - 1) atTop (𝓝 0) := by
  let α := Real.log s / Real.log t
  have ht : 1 < t := hs.trans hst
  have hlog_s : 0 < Real.log s := Real.log_pos hs
  have hlog_t : 0 < Real.log t := Real.log_pos ht
  have hα : 0 < α := div_pos hlog_s hlog_t
  have hα1 : α < 1 := by
    rw [div_lt_one hlog_t]
    exact Real.log_lt_log (zero_lt_one.trans hs) hst
  have hstpow : s = t ^ α := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans ht)]
    dsimp [α]
    rw [show Real.log t * (Real.log s / Real.log t) = Real.log s by field_simp,
    Real.exp_log (zero_lt_one.trans hs)]
  have hqpow : Tendsto (fun n => realSurvival (iteratedLaw m μ n) ^ (1 - α))
      atTop (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const (0 : ℝ) (1 - α)
      (.inr (sub_nonneg.mpr hα1.le))).tendsto.comp (tendsto_realSurvival_iteratedLaw hm μ h hd)
    change Tendsto (fun n => realSurvival (iteratedLaw m μ n) ^ (1 - α))
      atTop (𝓝 ((0 : ℝ) ^ (1 - α))) at hc
    rwa [Real.zero_rpow (sub_ne_zero.mpr hα1.ne')] at hc
  have hlim : Tendsto (fun n => B ^ α * realSurvival (iteratedLaw m μ n) ^ (1 - α))
      atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul hqpow
  apply squeeze_zero _ _ hlim
  · intro n
    have hsummable := summable_realPGF_of_le (zero_le_one.trans hs.le) hst.le (hfin n)
    have hg := one_le_realPGF_at hs.le hsummable
    linarith
  · intro n
    have hsummable := summable_realPGF_of_le (zero_le_one.trans hs.le) hst.le (hfin n)
    have hineq := realPGF_excess_le_rpow (μ := iteratedLaw m μ n)
      (zero_le_one.trans ht.le) hα hα1 hstpow (hfin n)
    calc
      realPGF (iteratedLaw m μ n) s - 1 ≤
          (realPGF (iteratedLaw m μ n) t) ^ α * realSurvival (iteratedLaw m μ n) ^ (1 - α) := hineq
      _ ≤ B ^ α * realSurvival (iteratedLaw m μ n) ^ (1 - α) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (realSurvival_nonneg _) _)
        exact Real.rpow_le_rpow
          (show 0 ≤ realPGF (iteratedLaw m μ n) t by
            exact zero_le_one.trans (one_le_realPGF_at ht.le (hfin n))) (hbound n) hα.le

/-- At any real tilt strictly below the moment radius, the generating-function excess vanishes. -/
theorem tendsto_realPGF_excess_below_momentRadius {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal)
    (hd : iteratedDefect m μ 0 < 0) {s : ℝ} (hs : 1 < s)
    (hsR : ENNReal.ofReal s < momentRadius m μ) :
    Tendsto (fun n => realPGF (iteratedLaw m μ n) s - 1) atTop (𝓝 0) := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs.le
  obtain ⟨u, hu, hsu⟩ := exists_bounded_argument_above (μ := μ) (m := m)
    (ENNReal.one_le_ofReal.mpr hs.le) hsR
  obtain ⟨t, hst, htu, htmem⟩ : ∃ t : ℝ, s < t ∧ ENNReal.ofReal t ≤ u ∧
      ENNReal.ofReal t ∈ boundedMomentArguments m μ := by
    by_cases hutop : u = ∞
    · refine ⟨s + 1, by linarith, by simp [hutop], ?_⟩
      apply boundedMomentArguments_downward (t := u) _ (hutop ▸ le_top) hu
      exact ENNReal.one_le_ofReal.mpr (show 1 ≤ s + 1 by linarith)
    · have hsu' : s < u.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hs0 hutop).mp hsu
      let t := (s + u.toReal) / 2
      have hst : s < t := by dsimp [t]; linarith
      have htu : t < u.toReal := by dsimp [t]; linarith
      have ht0 : 0 ≤ t := hs0.trans hst.le
      have htuE : ENNReal.ofReal t ≤ u := by
        rw [← ENNReal.ofReal_toReal hutop]
        exact (ENNReal.ofReal_lt_ofReal_iff (hs0.trans_lt (hst.trans htu))).mpr htu |>.le
      refine ⟨t, hst, htuE, boundedMomentArguments_downward (t := u) ?_ htuE hu⟩
      exact ENNReal.one_le_ofReal.mpr (show 1 ≤ t by linarith)
  rcases htmem with ⟨-, B, hB, hbound⟩
  have ht0 : 0 ≤ t := hs0.trans hst.le
  have hextfin (n : ℕ) : extPGF (iteratedLaw m μ n) (ENNReal.ofReal t) ≠ ∞ :=
    ne_top_of_le_ne_top hB (hbound n)
  have hfin (n : ℕ) : Summable fun k : ℕ => t ^ k * (iteratedLaw m μ n k).toReal := by
    apply (summable_realPGF_iff (iteratedLaw m μ n) ht0).mpr
    simpa using hextfin n
  apply tendsto_realPGF_excess_of_bounded hm μ h hd hs hst hfin (B := B.toReal)
  intro n
  have hreal := ENNReal.toReal_mono hB (hbound n)
  have hx := extPGF_toReal (iteratedLaw m μ n) ht0 (by simpa using hextfin n)
  rw [← hx]
  exact hreal

/-- The elementary polynomial bound `(1+v)^m-1 ≤ m v (1+v)^(m-1)`. -/
theorem pow_sub_one_le_mul {m : ℕ} {v : ℝ} (hv : 0 ≤ v) :
    (1 + v) ^ m - 1 ≤ (m : ℝ) * (1 + v) ^ (m - 1) * v := by
  rw [← geom_sum_mul (1 + v) m, add_sub_cancel_left]
  apply mul_le_mul_of_nonneg_right _ hv
  have hs := (Finset.range m).sum_le_card_nsmul (fun i => (1 + v) ^ i)
    ((1 + v) ^ (m - 1)) (fun i hi => by
      apply pow_le_pow_right₀ (by linarith)
      exact Nat.le_pred_of_lt (Finset.mem_range.mp hi))
  simpa [nsmul_eq_mul] using hs

/-- The one-step excess inequality at every finite positive tilt. -/
theorem realPGF_step_excess_le {m : ℕ} (hm : 1 ≤ m) (μ : PMF ℕ) {s : ℝ} (hs : 1 ≤ s)
    (hfin : extPGF μ (ENNReal.ofReal s) ≠ ∞) :
    realPGF (step m μ) s - 1 ≤
      ((m : ℝ) / s) * realPGF μ s ^ (m - 1) * (realPGF μ s - 1) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hrec := realPGF_step_recurrence m μ hs0 hfin
  have hmass : (μ 0).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (μ.coe_le_one 0)
  have hz : 0 ≤ (μ 0).toReal := ENNReal.toReal_nonneg
  have hpow : (μ 0).toReal ^ m ≤ (μ 0).toReal := pow_le_of_le_one hz hmass (by omega)
  have hprod : 0 ≤ (s - 1) * ((μ 0).toReal - (μ 0).toReal ^ m) :=
    mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hpow)
  have hmain : s * (realPGF (step m μ) s - 1) ≤ realPGF μ s ^ m - 1 := by
    nlinarith
  calc
    realPGF (step m μ) s - 1 ≤ (realPGF μ s ^ m - 1) / s := (le_div_iff₀ hs0).mpr (by simpa [mul_comm] using hmain)
    _ = ((1 + (realPGF μ s - 1)) ^ m - 1) / s := by ring_nf
    _ ≤ ((m : ℝ) * (1 + (realPGF μ s - 1)) ^ (m - 1) * (realPGF μ s - 1)) / s := by
      gcongr
      apply pow_sub_one_le_mul
      have hsum := (summable_realPGF_iff μ hs0.le).mpr hfin
      exact sub_nonneg.mpr (one_le_realPGF_at hs hsum)
    _ = ((m : ℝ) / s) * realPGF μ s ^ (m - 1) * (realPGF μ s - 1) := by ring_nf

/-- The mean is bounded by the generating-function excess. -/
theorem mul_mean_le_realPGF_sub_one {μ : PMF ℕ} {s : ℝ} (hs : 1 ≤ s)
    (hmean : Summable (pmfMeanTerm μ))
    (hpgf : Summable fun k : ℕ => s ^ k * (μ k).toReal) :
    (s - 1) * pmfMean μ ≤ realPGF μ s - 1 := by
  have hmass := summable_pmf_toReal μ
  have hleft : Summable fun k : ℕ => (s - 1) * pmfMeanTerm μ k := hmean.mul_left _
  rw [pmfMean, ← tsum_mul_left, realPGF]
  nth_rewrite 2 [← tsum_pmf_toReal μ]
  rw [← hpgf.tsum_sub hmass]
  apply hleft.tsum_le_tsum _ (hpgf.sub hmass)
  intro k
  have hb := one_add_mul_sub_le_pow (a := s) (by linarith) k
  dsimp [pmfMeanTerm]
  calc
    (s - 1) * ((k : ℝ) * (μ k).toReal) ≤ (s ^ k - 1) * (μ k).toReal := by
      have hb' : (s - 1) * (k : ℝ) ≤ s ^ k - 1 := by
        nlinarith [mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hs)]
      convert mul_le_mul_of_nonneg_right hb' (ENNReal.toReal_nonneg (a := μ k)) using 1 <;> ring
    _ = s ^ k * (μ k).toReal - (μ k).toReal := by ring

/-- Eventual contraction below the radius, with any positive loss `ε`. -/
theorem eventually_realPGF_excess_step_le {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal)
    (hd : iteratedDefect m μ 0 < 0) {s : ℝ} (hs : 1 < s)
    (hsR : ENNReal.ofReal s < momentRadius m μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, realPGF (iteratedLaw m μ (n + 1)) s - 1 ≤
      ((m : ℝ) / s + ε) * (realPGF (iteratedLaw m μ n) s - 1) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hsR' : (ENNReal.ofReal s) ∈ boundedMomentArguments m μ :=
    bounded_argument_below_momentRadius (ENNReal.one_le_ofReal.mpr hs.le) hsR
  rcases hsR' with ⟨-, B, hB, hbound⟩
  have hfin (n : ℕ) : extPGF (iteratedLaw m μ n) (ENNReal.ofReal s) ≠ ∞ :=
    ne_top_of_le_ne_top hB (hbound n)
  have hv := tendsto_realPGF_excess_below_momentRadius hm μ h hd hs hsR
  have hc : Tendsto (fun n => ((m : ℝ) / s) * realPGF (iteratedLaw m μ n) s ^ (m - 1))
      atTop (𝓝 ((m : ℝ) / s)) := by
    have hh : Tendsto (fun n => realPGF (iteratedLaw m μ n) s) atTop (𝓝 1) := by
      have := hv.add_const 1
      simpa using this
    convert tendsto_const_nhds.mul (hh.pow (m - 1)) using 1 <;> simp
  have hev : ∀ᶠ n in atTop,
      ((m : ℝ) / s) * realPGF (iteratedLaw m μ n) s ^ (m - 1) < (m : ℝ) / s + ε :=
    hc.eventually (gt_mem_nhds (by linarith))
  filter_upwards [hev] with n hn
  have hvnonneg : 0 ≤ realPGF (iteratedLaw m μ n) s - 1 := by
    apply sub_nonneg.mpr
    apply one_le_realPGF_at hs.le
    exact (summable_realPGF_iff (iteratedLaw m μ n) hs0.le).mpr (by simpa using hfin n)
  calc
    realPGF (iteratedLaw m μ (n + 1)) s - 1 ≤
        ((m : ℝ) / s) * realPGF (iteratedLaw m μ n) s ^ (m - 1) *
          (realPGF (iteratedLaw m μ n) s - 1) := by
      rw [iteratedLaw_succ]
      exact realPGF_step_excess_le (by omega) (iteratedLaw m μ n) hs.le (by simpa using hfin n)
    _ ≤ ((m : ℝ) / s + ε) * (realPGF (iteratedLaw m μ n) s - 1) := by
      exact mul_le_mul_of_nonneg_right hn.le hvnonneg

/-- The extended first moment at generation `n`. -/
noncomputable def extMean (m : ℕ) (μ : PMF ℕ) (n : ℕ) : ℝ≥0∞ :=
  extTiltedMoment (iteratedLaw m μ n) 1 1

/-- A finite ratio bound controls extended exponential growth, including zero terms. -/
theorem expGrowthSup_le_log_of_ratio {u : ℕ → ℝ≥0∞} {a : ℝ≥0∞}
    (hu : ∀ n, u n ≠ ∞) (ha0 : a ≠ 0) (hatop : a ≠ ∞) (N : ℕ)
    (hratio : ∀ n ≥ N, u (n + 1) ≤ a * u n) :
    ExpGrowth.expGrowthSup u ≤ ENNReal.log a := by
  let C := ∑ j ∈ Finset.range (N + 1), u j / a ^ j
  have hCtop : C ≠ ∞ := by
    apply ENNReal.sum_ne_top.mpr
    intro j hj
    exact ENNReal.div_ne_top (hu j) (ENNReal.pow_ne_zero ha0 j)
  have hprefix {n : ℕ} (hn : n < N + 1) : u n ≤ C * a ^ n := by
    have hterm : u n / a ^ n ≤ C := by
      apply Finset.single_le_sum (fun j _ => bot_le) (Finset.mem_range.mpr hn)
    exact (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.pow_ne_zero ha0 n))
      (Or.inl (ENNReal.pow_ne_top hatop (n := n)))).mp hterm
  have htail (k : ℕ) : u (N + k) ≤ C * a ^ (N + k) := by
    induction k with
    | zero => simpa using hprefix (n := N) (by omega)
    | succ k ih =>
        calc
          u (N + (k + 1)) ≤ a * u (N + k) := by
            convert hratio (N + k) (by omega) using 1 <;> omega
          _ ≤ a * (C * a ^ (N + k)) := by gcongr
          _ = C * a ^ (N + (k + 1)) := by
            have he : N + (k + 1) = N + k + 1 := by omega
            rw [he, pow_succ]
            ring
  have hg := ExpGrowth.expGrowthSup_le_of_eventually_le (u := u) (v := fun n => a ^ n)
    hCtop (Eventually.of_forall fun n => by
      by_cases hn : n < N
      · exact hprefix (by omega)
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hn)
        subst n
        exact htail k)
  simpa [ExpGrowth.expGrowthSup_pow] using hg

/-- Upper exponential-growth estimate at a tilt below the radius, with loss `ε`. -/
theorem expGrowthSup_excess_le_log {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal)
    (hd : iteratedDefect m μ 0 < 0) {s : ℝ} (hs : 1 < s)
    (hsR : ENNReal.ofReal s < momentRadius m μ) {ε : ℝ} (hε : 0 < ε) :
    ExpGrowth.expGrowthSup (fun n => ENNReal.ofReal (realPGF (iteratedLaw m μ n) s - 1)) ≤
      ENNReal.log (ENNReal.ofReal ((m : ℝ) / s + ε)) := by
  let a : ℝ := (m : ℝ) / s + ε
  have ha : 0 < a := by positivity
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hsB := bounded_argument_below_momentRadius (μ := μ) (m := m)
    (ENNReal.one_le_ofReal.mpr hs.le) hsR
  rcases hsB with ⟨-, B, hB, hbound⟩
  have hfin (n : ℕ) : extPGF (iteratedLaw m μ n) (ENNReal.ofReal s) ≠ ∞ :=
    ne_top_of_le_ne_top hB (hbound n)
  have hvnonneg (n : ℕ) : 0 ≤ realPGF (iteratedLaw m μ n) s - 1 := by
    apply sub_nonneg.mpr
    apply one_le_realPGF_at hs.le
    exact (summable_realPGF_iff (iteratedLaw m μ n) hs0.le).mpr (by simpa using hfin n)
  have hh := eventually_realPGF_excess_step_le hm μ h hd hs hsR hε
  rcases eventually_atTop.1 hh with ⟨N, hN⟩
  apply expGrowthSup_le_log_of_ratio (a := ENNReal.ofReal a) (N := N)
  · intro n
    exact ENNReal.ofReal_ne_top
  · exact ENNReal.ofReal_ne_zero_iff.mpr ha
  · exact ENNReal.ofReal_ne_top
  · intro n hn
    have hstep := hN n hn
    rw [← ENNReal.ofReal_mul ha.le]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha.le (hvnonneg n))).mpr hstep

/-- Ordinary first moments propagate to every generation under the tilted-moment hypothesis. -/
theorem summable_mean_iteratedLaw {m : ℕ} (hm : 1 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal) (n : ℕ) :
    Summable (pmfMeanTerm (iteratedLaw m μ n)) := by
  have hh := summable_realMoment_of_tilted hm (iteratedLaw m μ n) 1
    (by simpa [pow_one] using summable_tilted_iteratedLaw hm μ h n)
  simpa [pmfMeanTerm, pow_one] using hh

/-- The extended mean is the `ofReal` image of the real mean. -/
theorem extMean_eq_ofReal {m : ℕ} (hm : 1 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal) (n : ℕ) :
    extMean m μ n = ENNReal.ofReal (pmfMean (iteratedLaw m μ n)) := by
  have hmean : Summable fun k : ℕ => (k : ℝ) * (iteratedLaw m μ n k).toReal := by
    simpa [pmfMeanTerm] using summable_mean_iteratedLaw hm μ h n
  have hfin : extTiltedMoment (iteratedLaw m μ n) 1 1 ≠ ∞ := by
    simpa only [ENNReal.ofReal_one] using
      (summable_realTiltedMoment_iff (iteratedLaw m μ n) 1 zero_le_one).mp
        (by simpa using hmean)
  rw [extMean, ← ENNReal.ofReal_toReal hfin]
  congr 1
  have hx : (extTiltedMoment (iteratedLaw m μ n) 1 1).toReal =
      realTiltedMoment (iteratedLaw m μ n) 1 1 := by
    simpa only [ENNReal.ofReal_one] using
      extTiltedMoment_toReal (iteratedLaw m μ n) 1 zero_le_one (by simpa using hfin)
  rw [hx]
  simp [pmfMean, realTiltedMoment, pmfMeanTerm, pow_one]

/-- The mean's exponential growth is bounded by that of the PGF excess. -/
theorem expGrowthSup_mean_le_excess {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal)
    {s : ℝ} (hs : 1 < s) (hsR : ENNReal.ofReal s < momentRadius m μ) :
    ExpGrowth.expGrowthSup (extMean m μ) ≤
      ExpGrowth.expGrowthSup (fun n => ENNReal.ofReal (realPGF (iteratedLaw m μ n) s - 1)) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hsB := bounded_argument_below_momentRadius (μ := μ) (m := m)
    (ENNReal.one_le_ofReal.mpr hs.le) hsR
  rcases hsB with ⟨-, B, hB, hbound⟩
  have hfin (n : ℕ) : extPGF (iteratedLaw m μ n) (ENNReal.ofReal s) ≠ ∞ :=
    ne_top_of_le_ne_top hB (hbound n)
  apply ExpGrowth.expGrowthSup_le_of_eventually_le
    (b := ENNReal.ofReal (s - 1)⁻¹) ENNReal.ofReal_ne_top
  apply Eventually.of_forall
  intro n
  have hpgf := (summable_realPGF_iff (iteratedLaw m μ n) hs0.le).mpr (by simpa using hfin n)
  have hle := mul_mean_le_realPGF_sub_one (μ := iteratedLaw m μ n) hs.le
    (summable_mean_iteratedLaw (by omega) μ h n) hpgf
  have hle' : pmfMean (iteratedLaw m μ n) ≤
      (s - 1)⁻¹ * (realPGF (iteratedLaw m μ n) s - 1) := by
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ (sub_pos.mpr hs)).mpr (by simpa [mul_comm] using hle)
  rw [extMean_eq_ofReal (by omega) μ h n, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_nonneg.mpr hs.le))]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hs.le))
    (sub_nonneg.mpr (one_le_realPGF_at hs.le hpgf)))).mpr hle'

/-- Upper bound for the mean logarithmic rate at every tilt below the radius. -/
theorem expGrowthSup_mean_le_log_of_mem {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal)
    (hd : iteratedDefect m μ 0 < 0) {s : ℝ} (hs : 1 < s)
    (hsR : ENNReal.ofReal s < momentRadius m μ) :
    ExpGrowth.expGrowthSup (extMean m μ) ≤
      ENNReal.log (ENNReal.ofReal ((m : ℝ) / s)) := by
  let u : ℕ → EReal := fun j => ENNReal.log (ENNReal.ofReal ((m : ℝ) / s + (j + 1 : ℝ)⁻¹))
  have hlim : Tendsto u atTop (𝓝 (ENNReal.log (ENNReal.ofReal ((m : ℝ) / s)))) := by
    have hbase : Tendsto (fun _ : ℕ => (m : ℝ) / s) atTop (𝓝 ((m : ℝ) / s)) :=
      tendsto_const_nhds
    have hr : Tendsto (fun j : ℕ => (m : ℝ) / s + (j + 1 : ℝ)⁻¹) atTop
        (𝓝 ((m : ℝ) / s)) := by
      simpa using hbase.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have he := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr
    have hl := ENNReal.logHomeomorph.continuous.continuousAt.tendsto.comp he
    exact hl
  have hle : ExpGrowth.expGrowthSup (extMean m μ) ≤ liminf u atTop := by
    apply le_liminf_of_le hlim.isCoboundedUnder_ge
    apply Eventually.of_forall
    intro j
    exact (expGrowthSup_mean_le_excess hm μ h hs hsR).trans
      (expGrowthSup_excess_le_log hm μ h hd hs hsR (by positivity))
  rwa [hlim.liminf_eq] at hle

/-- Survival is dominated by the first moment. -/
theorem realSurvival_le_pmfMean {μ : PMF ℕ} (hmean : Summable (pmfMeanTerm μ)) :
    realSurvival μ ≤ pmfMean μ := by
  have hs : Summable (fun k => if k = 0 then 0 else (μ k).toReal) := by
    apply Summable.of_nonneg_of_le (fun k => by positivity) _ (summable_pmf_toReal μ)
    intro k
    split_ifs <;> simp
  rw [realSurvival, pmfMean]
  apply hs.tsum_le_tsum _ hmean
  intro k
  cases k with
  | zero => simp [pmfMeanTerm]
  | succ k =>
      simp only [Nat.add_eq_zero, one_ne_zero, and_false, ↓reduceIte, pmfMeanTerm]
      have hk : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
      simpa using mul_le_mul_of_nonneg_right hk ENNReal.toReal_nonneg

/-- Survival has the same upper logarithmic bound as the mean below the radius. -/
theorem expGrowthSup_survival_le_log_of_mem {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal)
    (hd : iteratedDefect m μ 0 < 0) {s : ℝ} (hs : 1 < s)
    (hsR : ENNReal.ofReal s < momentRadius m μ) :
    ExpGrowth.expGrowthSup (extSurvival m μ) ≤
      ENNReal.log (ENNReal.ofReal ((m : ℝ) / s)) := by
  apply (ExpGrowth.expGrowthSup_monotone (fun n => ?_)).trans
    (expGrowthSup_mean_le_log_of_mem hm μ h hd hs hsR)
  rw [extSurvival_eq_ofReal, extMean_eq_ofReal (by omega) μ h n]
  exact (ENNReal.ofReal_le_ofReal_iff (pmfMean_nonneg _)).mpr
    (realSurvival_le_pmfMean (summable_mean_iteratedLaw (by omega) μ h n))

/-- If every sufficiently large real tilt gives an upper growth bound, the growth is `-∞`. -/
theorem expGrowthSup_eq_bot_of_forall_large_tilt {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (u : ℕ → ℝ≥0∞)
    (hbound : ∀ {s : ℝ}, 1 < s → ENNReal.ofReal s < momentRadius m μ →
      ExpGrowth.expGrowthSup u ≤ ENNReal.log (ENNReal.ofReal ((m : ℝ) / s)))
    (hR : momentRadius m μ = ∞) : ExpGrowth.expGrowthSup u = ⊥ := by
  apply le_bot_iff.mp
  apply (EReal.le_of_forall_lt_iff_le (x := ⊥)).mp
  intro b hb
  let s : ℝ := (m : ℝ) * Real.exp (|b| + 1)
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hs0 : 0 < s := mul_pos hm0 (Real.exp_pos _)
  have hs : 1 < s := by
    have he1 : 1 ≤ Real.exp (|b| + 1) := Real.one_le_exp (by positivity)
    dsimp [s]
    have hm1 : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
    exact (show (1 : ℝ) < (m : ℝ) * 1 by linarith).trans_le
      (mul_le_mul_of_nonneg_left he1 hm0.le)
  have hsR : ENNReal.ofReal s < momentRadius m μ := by simp [hR]
  have hquo : (m : ℝ) / s = Real.exp (-(|b| + 1)) := by
    dsimp [s]
    field_simp [ne_of_gt hm0, Real.exp_ne_zero]
    rw [← Real.exp_add]
    simp
  apply (hbound hs hsR).trans
  rw [hquo, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
  have hab : -(|b| + 1) ≤ b := by
    have := neg_abs_le b
    linarith
  exact_mod_cast hab

/-- In the infinite-radius case the mean logarithmic rate is `-∞`. -/
theorem expGrowthSup_mean_eq_bot_of_infinite_radius {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal)
    (hd : iteratedDefect m μ 0 < 0) (hR : momentRadius m μ = ∞) :
    ExpGrowth.expGrowthSup (extMean m μ) = ⊥ := by
  exact expGrowthSup_eq_bot_of_forall_large_tilt hm μ (extMean m μ)
    (fun hs hsR => expGrowthSup_mean_le_log_of_mem hm μ h hd hs hsR) hR

/-- In the infinite-radius case the survival logarithmic rate is `-∞`. -/
theorem expGrowthSup_survival_eq_bot_of_infinite_radius {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal)
    (hd : iteratedDefect m μ 0 < 0) (hR : momentRadius m μ = ∞) :
    ExpGrowth.expGrowthSup (extSurvival m μ) = ⊥ := by
  exact expGrowthSup_eq_bot_of_forall_large_tilt hm μ (extSurvival m μ)
    (fun hs hsR => expGrowthSup_survival_le_log_of_mem hm μ h hd hs hsR) hR

/-- Both extended logarithmic limits are `-∞` in the infinite-radius case. -/
theorem tendsto_ext_log_rates_of_infinite_radius {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal)
    (hd : iteratedDefect m μ 0 < 0) (hR : momentRadius m μ = ∞) :
    Tendsto (fun n => ENNReal.log (extSurvival m μ n) / (n : EReal)) atTop (𝓝 ⊥) ∧
      Tendsto (fun n => ENNReal.log (extMean m μ n) / (n : EReal)) atTop (𝓝 ⊥) := by
  have hs := expGrowthSup_survival_eq_bot_of_infinite_radius hm μ h hd hR
  have hμ := expGrowthSup_mean_eq_bot_of_infinite_radius hm μ h hd hR
  constructor
  · apply tendsto_of_le_liminf_of_limsup_le bot_le
    change limsup (fun n => ENNReal.log (extSurvival m μ n) / (n : EReal)) atTop ≤ ⊥
    rw [← ExpGrowth.expGrowthSup, hs]
  · apply tendsto_of_le_liminf_of_limsup_le bot_le
    change limsup (fun n => ENNReal.log (extMean m μ n) / (n : EReal)) atTop ≤ ⊥
    rw [← ExpGrowth.expGrowthSup, hμ]

/-- At a finite radius, every real tilt close enough to the radius gives the limiting upper bound. -/
theorem expGrowthSup_le_log_at_finite_radius {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (u : ℕ → ℝ≥0∞)
    (hbound : ∀ {s : ℝ}, 1 < s → ENNReal.ofReal s < momentRadius m μ →
      ExpGrowth.expGrowthSup u ≤ ENNReal.log (ENNReal.ofReal ((m : ℝ) / s)))
    (hRm : (m : ℝ≥0∞) ≤ momentRadius m μ) (hRtop : momentRadius m μ ≠ ∞) :
    ExpGrowth.expGrowthSup u ≤ ENNReal.log ((m : ℝ≥0∞) / momentRadius m μ) := by
  let R := momentRadius m μ
  let r := R.toReal
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hr0 : 0 < r := by
    have hr : (m : ℝ) ≤ r := by
      dsimp [r]
      exact_mod_cast (ENNReal.toReal_mono hRtop hRm)
    exact hm0.trans_le hr
  have hr1 : 1 < r := by
    have hr : (m : ℝ) ≤ r := by dsimp [r]; exact_mod_cast (ENNReal.toReal_mono hRtop hRm)
    have hm1 : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
    linarith
  have harg : (m : ℝ≥0∞) / R = ENNReal.ofReal ((m : ℝ) / r) := by
    rw [ENNReal.ofReal_div_of_pos hr0, ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hRtop]
  rw [harg, ENNReal.log_ofReal_of_pos (div_pos hm0 hr0)]
  apply (EReal.le_of_forall_lt_iff_le (x := (Real.log ((m : ℝ) / r) : EReal))).mp
  intro z hz
  have hlr : 0 < Real.log r := Real.log_pos hr1
  have hz' : Real.log ((m : ℝ) / r) < z := by exact_mod_cast hz
  have hgap : 0 < z - Real.log ((m : ℝ) / r) := sub_pos.mpr hz' 
  let ε := min (Real.log r / 2) ((z - Real.log ((m : ℝ) / r)) / 2)
  have hε : 0 < ε := lt_min (half_pos hlr) (half_pos hgap)
  have hεr : ε < Real.log r := by
    calc
      ε ≤ Real.log r / 2 := min_le_left _ _
      _ < Real.log r := by linarith
  have hεz : Real.log ((m : ℝ) / r) + ε < z := by
    have hh : ε ≤ (z - Real.log ((m : ℝ) / r)) / 2 := min_le_right _ _
    linarith
  let s : ℝ := r * Real.exp (-ε)
  have hs0 : 0 < s := mul_pos hr0 (Real.exp_pos _)
  have hlogs : Real.log s = Real.log r - ε := by
    dsimp [s]
    rw [Real.log_mul hr0.ne' (Real.exp_ne_zero _), Real.log_exp]
    ring
  have hs : 1 < s := by
    apply (Real.log_pos_iff hs0.le).mp
    rw [hlogs]
    linarith
  have hsr : s < r := by
    dsimp [s]
    calc
      r * Real.exp (-ε) < r * 1 :=
        mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε)) hr0
      _ = r := mul_one r
  have hsR : ENNReal.ofReal s < R := by
    change ENNReal.ofReal s < momentRadius m μ
    rw [← ENNReal.ofReal_toReal hRtop]
    exact (ENNReal.ofReal_lt_ofReal_iff hr0).mpr hsr
  have hbound' := hbound hs hsR
  have hlogs' : Real.log ((m : ℝ) / s) = Real.log ((m : ℝ) / r) + ε := by
    rw [Real.log_div hm0.ne' hs0.ne', hlogs, Real.log_div hm0.ne' hr0.ne']
    ring
  apply hbound'.trans
  rw [ENNReal.log_ofReal_of_pos (div_pos hm0 hs0)]
  change (Real.log ((m : ℝ) / s) : EReal) ≤ (z : EReal)
  rw [hlogs']
  exact_mod_cast hεz.le

/-- The mean has upper exponential-growth rate `log (m / R)` at finite radius. -/
theorem expGrowthSup_mean_le_log_at_finite_radius {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal)
    (hd : iteratedDefect m μ 0 < 0) (hRtop : momentRadius m μ ≠ ∞) :
    ExpGrowth.expGrowthSup (extMean m μ) ≤
      ENNReal.log ((m : ℝ≥0∞) / momentRadius m μ) := by
  exact expGrowthSup_le_log_at_finite_radius hm μ (extMean m μ)
    (fun hs hsR => expGrowthSup_mean_le_log_of_mem hm μ h hd hs hsR)
    (momentRadius_ge_m hm μ h hd) hRtop

/-- Survival has upper exponential-growth rate `log (m / R)` at finite radius. -/
theorem expGrowthSup_survival_le_log_at_finite_radius {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal)
    (hd : iteratedDefect m μ 0 < 0) (hRtop : momentRadius m μ ≠ ∞) :
    ExpGrowth.expGrowthSup (extSurvival m μ) ≤
      ENNReal.log ((m : ℝ≥0∞) / momentRadius m μ) := by
  exact expGrowthSup_le_log_at_finite_radius hm μ (extSurvival m μ)
    (fun hs hsR => expGrowthSup_survival_le_log_of_mem hm μ h hd hs hsR)
    (momentRadius_ge_m hm μ h hd) hRtop

/-- Above the radius, some generation crosses the critical PGF threshold. -/
theorem exists_extPGF_gt_above_momentRadius {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    {s : ℝ} (hs : 1 < s) (hsR : momentRadius m μ < ENNReal.ofReal s) :
    ∃ j, ENNReal.ofReal (s ^ (((m : ℝ) - 1)⁻¹)) < extPGF (iteratedLaw m μ j) (ENNReal.ofReal s) := by
  by_contra! hbound
  have hmem : ENNReal.ofReal s ∈ boundedMomentArguments m μ := by
    refine ⟨ENNReal.one_le_ofReal.mpr hs.le,
      ENNReal.ofReal (s ^ (((m : ℝ) - 1)⁻¹)), ENNReal.ofReal_ne_top, ?_⟩
    intro n
    exact hbound n
  exact (not_le_of_gt hsR) (le_sSup hmem)

/-- A high PGF is already attained after truncating the law at a finite cap. -/
theorem exists_map_min_extPGF_gt {μ : PMF ℕ} {s A : ℝ≥0∞}
    (hA : A < extPGF μ s) : ∃ M : ℕ, A < extPGF (μ.map (fun k => min k M)) s := by
  rw [extPGF, ENNReal.tsum_eq_iSup_sum] at hA
  obtain ⟨I, hI⟩ := lt_iSup_iff.mp hA
  let M := (∑ k ∈ I, k) + 1
  refine ⟨M, ?_⟩
  have hterm (k : ℕ) (hk : k ∈ I) : min k M = k := by
    apply min_eq_left
    have hle : k ≤ ∑ j ∈ I, j := Finset.single_le_sum (fun j _ => Nat.zero_le j) hk
    omega
  calc
    A < ∑ k ∈ I, μ k * s ^ k := hI
    _ = ∑ k ∈ I, μ k * s ^ min k M := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hterm k hk]
    _ ≤ extPGF (μ.map (fun k => min k M)) s := by
      rw [extPGF_map]
      exact ENNReal.sum_le_tsum I

/-- Real-logarithm specialization of the infinite-radius survival rate when survival stays positive. -/
theorem tendsto_real_log_survival_atBot_of_infinite_radius {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal)
    (hd : iteratedDefect m μ 0 < 0) (hR : momentRadius m μ = ∞)
    (hpos : ∀ n, 0 < realSurvival (iteratedLaw m μ n)) :
    Tendsto (fun n => Real.log (realSurvival (iteratedLaw m μ n)) / (n : ℝ)) atTop atBot := by
  apply EReal.tendsto_coe_nhds_bot_iff.mp
  have H := (tendsto_ext_log_rates_of_infinite_radius hm μ h hd hR).1
  apply H.congr'
  filter_upwards with n
  rw [extSurvival_eq_ofReal, ENNReal.log_ofReal_of_pos (hpos n)]
  exact (EReal.coe_div _ _).symm

/-- Real-logarithm specialization of the infinite-radius mean rate when means stay positive. -/
theorem tendsto_real_log_mean_atBot_of_infinite_radius {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal)
    (hd : iteratedDefect m μ 0 < 0) (hR : momentRadius m μ = ∞)
    (hpos : ∀ n, 0 < pmfMean (iteratedLaw m μ n)) :
    Tendsto (fun n => Real.log (pmfMean (iteratedLaw m μ n)) / (n : ℝ)) atTop atBot := by
  apply EReal.tendsto_coe_nhds_bot_iff.mp
  have H := (tendsto_ext_log_rates_of_infinite_radius hm μ h hd hR).2
  apply H.congr'
  filter_upwards with n
  rw [extMean_eq_ofReal (by omega) μ h n, ENNReal.log_ofReal_of_pos (hpos n)]
  exact (EReal.coe_div _ _).symm

@[simp] theorem iteratedLaw_pure_zero (m : ℕ) (n : ℕ) :
    iteratedLaw m (PMF.pure 0) n = PMF.pure 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iteratedLaw_succ, ih, step_pure]

/-- The radius is infinite for the zero law. -/
theorem momentRadius_pure_zero (m : ℕ) : momentRadius m (PMF.pure 0) = ∞ := by
  apply top_le_iff.mp
  apply le_sSup
  refine ⟨le_top, 1, ENNReal.one_ne_top, fun n => ?_⟩
  simp [iteratedLaw_pure_zero, extPGF_pure]

@[simp] theorem extSurvival_pure_zero_all (m : ℕ) (n : ℕ) :
    extSurvival m (PMF.pure 0) n = 0 := by
  simp [extSurvival, PMF.pure_apply]

@[simp] theorem extMean_pure_zero (m : ℕ) (n : ℕ) : extMean m (PMF.pure 0) n = 0 := by
  simp [extMean, extTiltedMoment_pure]

/-- The zero law has both extended logarithmic rates equal to `-∞`. -/
theorem tendsto_ext_log_rates_pure_zero (m : ℕ) :
    Tendsto (fun n => ENNReal.log (extSurvival m (PMF.pure 0) n) / (n : EReal)) atTop (𝓝 ⊥) ∧
      Tendsto (fun n => ENNReal.log (extMean m (PMF.pure 0) n) / (n : EReal)) atTop (𝓝 ⊥) := by
  have H : (fun n : ℕ => (⊥ : EReal) / (n : EReal)) =ᶠ[atTop] (fun _ => (⊥ : EReal)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [EReal.bot_div_of_pos_ne_top]
    · exact_mod_cast hn
    · exact EReal.natCast_ne_top n
  exact ⟨(by simpa using tendsto_const_nhds.congr' H.symm),
    (by simpa using tendsto_const_nhds.congr' H.symm)⟩

/-- Jensen's inequality for the mean under an exponential tilt of a bounded random variable. -/
theorem tilt_integral_mean_lower {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {X : α → ℝ} (hX : Measurable X)
    {C θ : ℝ} (hC : ∀ x, |X x| ≤ C) (hθpos : 0 < θ) :
    Real.log (∫ x, Real.exp (θ * X x) ∂μ) / θ ≤
      ∫ x, X x ∂(μ.tilted (fun x => θ * X x)) := by
  have hexp (ν : Measure α) [IsFiniteMeasure ν] (b : ℝ) :
      Integrable (fun x => Real.exp (b * X x)) ν := by
    apply memLp_one_iff_integrable.mp
    apply MemLp.of_bound (Real.measurable_exp.comp (hX.const_mul b)).aestronglyMeasurable
      (Real.exp (|b| * C))
    filter_upwards with x
    change |Real.exp (b * X x)| ≤ Real.exp (|b| * C)
    rw [Real.abs_exp]
    apply Real.exp_le_exp.mpr
    calc
      b * X x ≤ |b * X x| := le_abs_self _
      _ = |b| * |X x| := abs_mul _ _
      _ ≤ |b| * C := mul_le_mul_of_nonneg_left (hC x) (abs_nonneg b)
  have hθ := hexp μ θ
  let T := μ.tilted (fun x => θ * X x)
  let χ := Real.log (∫ x, Real.exp (θ * X x) ∂μ)
  let a := ∫ x, X x ∂T
  letI : IsProbabilityMeasure T := isProbabilityMeasure_tilted hθ
  have hXT : Integrable X T := by
    apply memLp_one_iff_integrable.mp
    apply MemLp.of_bound hX.aestronglyMeasurable C
    filter_upwards with x
    simpa [Real.norm_eq_abs] using hC x
  have hExpFormula : (∫ x, Real.exp (-θ * X x) ∂T) = Real.exp (-χ) := by
    have hf := integral_tilted_mul_eq_cgf (μ := μ) (X := X) (t := θ)
      (fun x => Real.exp (-θ * X x)) hθ
    change (∫ x, Real.exp (-θ * X x) ∂T) = Real.exp (-χ)
    rw [hf]
    calc
      (∫ ω, Real.exp (θ * X ω - cgf X μ θ) • Real.exp (-θ * X ω) ∂μ) =
          ∫ _, Real.exp (-χ) ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        simp only [smul_eq_mul, ← Real.exp_add]
        congr 1
        dsimp [χ, cgf, mgf]
        ring
      _ = Real.exp (-χ) := by simp
  have hJ := _root_.convexOn_exp.map_average_le (μ := T) (f := fun x => -θ * X x)
    Real.continuous_exp.continuousOn isClosed_univ (by simp) (hXT.const_mul (-θ)) (hexp T (-θ))
  simp only [average_eq_integral, Function.comp_apply, hExpFormula] at hJ
  have hlin : -θ * a ≤ -χ := by
    apply Real.exp_le_exp.mp
    convert hJ using 1
    congr 1
    dsimp [a]
    rw [integral_const_mul]
  rw [div_le_iff₀ hθpos]
  dsimp [a, χ] at hlin ⊢
  nlinarith

/-- Along any word, the root loses at most one unit per level. -/
theorem leaf_le_treeRoot_add_height (m H : ℕ) (x : LeafArray m H) (w : Fin H → Fin m) :
    x w ≤ treeRoot m H x + H := by
  induction H with
  | zero =>
      simp [treeRoot_zero, Subsingleton.elim w (fun i => Fin.elim0 i)]
  | succ H ih =>
      let child := fun z : Fin H → Fin m => x (Fin.cons (w 0) z)
      have hchild : treeRoot m H child ≤ treeRoot m (H + 1) x + 1 := by
        rw [treeRoot_succ]
        have hs : treeRoot m H child ≤
            ∑ j : Fin m, treeRoot m H (fun z => x (Fin.cons j z)) := by
          change treeRoot m H (fun z => x (Fin.cons (w 0) z)) ≤ _
          exact Finset.single_le_sum (fun j _ => Nat.zero_le (treeRoot m H (fun z => x (Fin.cons j z))))
            (Finset.mem_univ (w 0))
        omega
      have htail := ih child (Fin.tail w)
      have hx : x w = child (Fin.tail w) := by simp [child]
      rw [hx]
      omega

/-- A leaf of mass at least `H + 1` forces a positive root. -/
theorem treeRoot_pos_of_leaf_ge (m H : ℕ) (x : LeafArray m H) (w : Fin H → Fin m)
    (hw : H + 1 ≤ x w) : 0 < treeRoot m H x := by
  have h := leaf_le_treeRoot_add_height m H x w
  omega

/-- If a block of height `H` has mass at least `H + 1`, the root survives with the
stated finite-product probability bound. -/
theorem measure_treeRoot_pos_lower {m H : ℕ} (hm : 1 ≤ m) (μ : PMF ℕ) :
    1 - (μ.toMeasure {k | k < H + 1}) ^ (m ^ H) ≤
      ((step m)^[H] μ).toMeasure {k | 0 < k} := by
  let π := Measure.pi fun _ : Fin H → Fin m => μ.toMeasure
  let bad : Set (LeafArray m H) := Set.pi Set.univ (fun _ => {k | k < H + 1})
  have hbadmeas : MeasurableSet bad :=
    MeasurableSet.pi (to_countable _) (fun _ _ => MeasurableSet.of_discrete)
  have hbadprob : π bad = (μ.toMeasure {k | k < H + 1}) ^ (m ^ H) := by
    rw [Measure.pi_pi]
    simp [Fintype.card_fun]
  have hsub : badᶜ ⊆ treeRoot m H ⁻¹' {k | 0 < k} := by
    intro x hx
    simp only [Set.mem_compl_iff, bad, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_setOf_eq, not_forall, not_lt] at hx ⊢
    obtain ⟨w, hw⟩ := hx
    exact treeRoot_pos_of_leaf_ge m H x w hw
  have hlaw := treeRoot_law m hm μ H
  have hmap : π (treeRoot m H ⁻¹' {k | 0 < k}) = ((step m)^[H] μ).toMeasure {k | 0 < k} := by
    calc
      π (treeRoot m H ⁻¹' {k | 0 < k}) = (π.map (treeRoot m H)) {k | 0 < k} :=
        (Measure.map_apply (measurable_treeRoot m H) MeasurableSet.of_discrete).symm
      _ = ((step m)^[H] μ).toMeasure {k | 0 < k} :=
        congrArg (fun τ : MeasureTheory.Measure ℕ => τ {k | 0 < k}) hlaw
  have hmeasure : 1 - π bad ≤ π (treeRoot m H ⁻¹' {k | 0 < k}) := by
    have hc := measure_compl hbadmeas (μ := π) (measure_ne_top _ _)
    have hmono : π badᶜ ≤ π (treeRoot m H ⁻¹' {k | 0 < k}) := measure_mono hsub
    have hprob : π Set.univ = 1 := by simp [π]
    rw [hprob] at hc
    rw [hc] at hmono
    exact hmono
  rw [hbadprob] at hmeasure
  exact hmeasure.trans_eq hmap

/-- The density defining the exponential tilt of a probability measure. -/
noncomputable def tiltDensity {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (x : α) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (f x) / ∫ y, Real.exp (f y) ∂μ)

/-- Product measures intertwine with exponential tilting, with the product density. -/
theorem measure_pi_tilted {ι : Type*} [Fintype ι]
    {Ω : ι → Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)}
    (μ : (i : ι) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (i : ι) → Ω i → ℝ) (hf : ∀ i, Measurable (f i))
    (hint : ∀ i, Integrable (fun x => Real.exp (f i x)) (μ i)) :
    Measure.pi (fun i => (μ i).tilted (f i)) =
      (Measure.pi μ).withDensity
        (fun x => ∏ i : ι, tiltDensity (μ i) (f i) (x i)) := by
  let P := Measure.pi μ
  let D := fun i (x : Ω i) => tiltDensity (μ i) (f i) x
  have hD (i : ι) : Measurable (D i) := by
    exact (Real.measurable_exp.comp (hf i)).div_const _ |>.ennreal_ofReal
  apply Measure.pi_eq
  intro s hs
  symm
  simp_rw [tilted_apply' _ _ (hs _)]
  change (∏ i, (∫⁻ x in s i, D i x ∂μ i)) =
    (P.withDensity (fun x => ∏ i, D i (x i))) (Set.pi Set.univ s)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  symm
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hpoint (x : ∀ i, Ω i) :
      (Set.pi Set.univ s).indicator (fun x => ∏ i, D i (x i)) x =
        ∏ i, (s i).indicator (D i) (x i) := by
    by_cases hx : x ∈ Set.pi Set.univ s
    · simp only [Set.indicator_of_mem hx, Pi.one_apply, one_mul]
      apply Finset.prod_congr rfl
      intro i hi
      have hxi : x i ∈ s i := hx i (Set.mem_univ i)
      simp [hxi]
    · have hx' := hx
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      have hxi : x i ∉ s i := by simpa using hi
      simp only [Set.indicator_of_notMem hx']
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact Set.indicator_of_notMem hxi _
  calc
    (∫⁻ x, (Set.pi Set.univ s).indicator (fun x => ∏ i, D i (x i)) x ∂P) =
        ∫⁻ x, ∏ i, (s i).indicator (D i) (x i) ∂P := by
      exact lintegral_congr (fun x => hpoint x)
    _ = ∏ i, ∫⁻ x, (s i).indicator (D i) (x i) ∂Measure.pi μ := by
      simpa using lintegral_prod_eq_prod_lintegral_of_indepFun (s := Finset.univ)
        (X := fun (i : ι) (x : ∀ j, Ω j) => (s i).indicator (D i) (x i))
        (iIndepFun_pi (μ := μ) (fun i => ((hD i).indicator (hs i)).aemeasurable))
        (fun i => ((hD i).indicator (hs i)).comp
          (measurable_pi_apply i : Measurable (fun x : ∀ j, Ω j => x i)))
    _ = ∏ i, (∫⁻ x in s i, D i x ∂μ i) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact ((measurePreserving_eval μ i).lintegral_comp ((hD i).indicator (hs i))).trans
        (lintegral_indicator (hs i) (D i))

/-- Chebyshev's estimate for a sum of independent bounded random coordinates. -/
theorem measure_pi_good_event_lower {ι : Type*} [Fintype ι]
    {Ω : ι → Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)}
    (μ : (i : ι) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (X : (i : ι) → Ω i → ℝ) (hX : ∀ i, Measurable (X i))
    {C : (i : ι) → ℝ} (hC : ∀ i x, |X i x| ≤ C i) {c : ℝ} (hc : 0 < c) :
    1 - ENNReal.ofReal (
      variance (fun x : (i : ι) → Ω i => ∑ i, X i (x i)) (Measure.pi μ) / c ^ 2) ≤
    Measure.pi μ {x | |(∑ i, X i (x i)) -
      (∫ y, ∑ i, X i (y i) ∂Measure.pi μ)| < c} := by
  let π := Measure.pi μ
  let S : ((i : ι) → Ω i) → ℝ := fun x => ∑ i, X i (x i)
  have hX2 (i : ι) : MemLp (X i) 2 (μ i) := by
    apply MemLp.of_bound (hX i).aestronglyMeasurable (C i)
    filter_upwards with x
    simpa [Real.norm_eq_abs] using hC i x
  have hcoord (i : ι) : MemLp (fun x : (j : ι) → Ω j => X i (x i)) 2 π :=
    (hX2 i).comp_measurePreserving (measurePreserving_eval μ i)
  have hS : MemLp S 2 π := memLp_finsetSum _ (fun i _ => hcoord i)
  have hbad : π {x | c ≤ |S x - π[S]|} ≤ ENNReal.ofReal (variance S π / c ^ 2) :=
    meas_ge_le_variance_div_sq hS hc
  have hmeas : MeasurableSet {x | |S x - π[S]| < c} := by
    have hm : Measurable (fun x => S x - π[S]) := by
      apply Measurable.sub
      · apply Finset.measurable_sum
        intro i hi
        exact (hX i).comp (measurable_pi_apply i)
      · exact measurable_const
    have hset : {x | |S x - π[S]| < c} =
        {x | -c < S x - π[S]} ∩ {x | S x - π[S] < c} := by
      ext x
      simp [abs_lt]
    rw [hset]
    exact (measurableSet_lt measurable_const hm).inter (measurableSet_lt hm measurable_const)
  have hcpl := measure_compl hmeas (μ := π) (measure_ne_top _ _)
  have huniv : π Set.univ = 1 := by simp [π]
  rw [huniv] at hcpl
  have hgood : 1 - π {x | c ≤ |S x - π[S]|} = π {x | |S x - π[S]| < c} := by
    have hset : {x | c ≤ |S x - π[S]|} = {x | |S x - π[S]| < c}ᶜ := by
      ext x
      simp
    have hle : π {x | |S x - π[S]| < c} ≤ 1 := by
      rw [← huniv]
      exact measure_mono (Set.subset_univ _)
    rw [hset, hcpl, ENNReal.sub_sub_cancel ENNReal.one_ne_top hle]
  apply le_trans _ hgood.le
  exact tsub_le_tsub le_rfl hbad

/-- Lower bound for the original product probability after undoing an exponential tilt. -/
theorem measure_pi_le_of_neg_tilted_density {ι : Type*} [Fintype ι]
    {Ω : ι → Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)}
    (μ : (i : ι) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (i : ι) → Ω i → ℝ) (hf : ∀ i, Measurable (f i))
    (hint : ∀ i, Integrable (fun x => Real.exp (f i x)) (μ i))
    (hintneg : ∀ i, Integrable (fun x => Real.exp (-f i x)) ((μ i).tilted (f i)))
    (E : Set ((i : ι) → Ω i)) (hE : MeasurableSet E) (c : ℝ)
    (hc : ∀ x ∈ E, ENNReal.ofReal (Real.exp c) ≤
      ∏ i : ι, tiltDensity ((μ i).tilted (f i)) (-f i) (x i)) :
    ENNReal.ofReal (Real.exp c) * Measure.pi (fun i => (μ i).tilted (f i)) E ≤ Measure.pi μ E := by
  letI : ∀ i, IsProbabilityMeasure ((μ i).tilted (f i)) := fun i => isProbabilityMeasure_tilted (hint i)
  let T := Measure.pi (fun i => (μ i).tilted (f i))
  let D := fun x : (i : ι) → Ω i => ∏ i, tiltDensity ((μ i).tilted (f i)) (-f i) (x i)
  have hPi : Measure.pi μ = T.withDensity D := by
    rw [← measure_pi_tilted (fun i => (μ i).tilted (f i)) (fun i => -f i)
      (fun i => (hf i).neg) hintneg]
    congr 1
    funext i
    exact (tilted_neg_same (hint i)).symm
  rw [hPi, withDensity_apply _ hE, ← setLIntegral_const E (ENNReal.ofReal (Real.exp c))]
  apply setLIntegral_mono
  · exact Finset.measurable_prod _ (fun i _ =>
      ((Real.measurable_exp.comp ((hf i).neg)).div_const _).ennreal_ofReal.comp (measurable_pi_apply i))
  · intro x hx
    exact hc x hx

end DerridaRetaux
