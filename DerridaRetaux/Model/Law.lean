module

public import DerridaRetaux.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Basic API for the recursion on laws

This file proves the coefficient formulas for `initLaw`, `sumLaw` and `step`, identifies
`sumLaw` with the pushforward of a finite product measure, and derives the elementary
probability and survival estimates used by the later analytic developments.
-/

@[expose] public section

open scoped ENNReal NNReal

open MeasureTheory

namespace DerridaRetaux

/-- The mass at zero of the initial mixture. -/
theorem initLaw_apply_zero (Y : PMF ℕ) {p : ℝ} (_hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    initLaw Y p 0 = ((1 - Real.toNNReal p : ℝ≥0) : ℝ≥0∞) +
      (Real.toNNReal p : ℝ≥0∞) * Y 0 := by
  classical
  simp [initLaw, PMF.bind_apply, PMF.bernoulli_apply, min_eq_left hp₁, add_comm]

/-- The mass at a positive integer of the initial mixture. -/
theorem initLaw_apply_succ (Y : PMF ℕ) {p : ℝ} (_hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (k : ℕ) :
    initLaw Y p (k + 1) = (Real.toNNReal p : ℝ≥0∞) * Y (k + 1) := by
  classical
  simp [initLaw, PMF.bind_apply, PMF.bernoulli_apply, min_eq_left hp₁]

/-- Real-valued form of `initLaw_apply_zero`. -/
theorem initLaw_toReal_apply_zero (Y : PMF ℕ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    (initLaw Y p 0).toReal = 1 - p + p * (Y 0).toReal := by
  rw [initLaw_apply_zero Y hp₀ hp₁, ENNReal.toReal_add]
  · rw [ENNReal.toReal_mul]
    simp only [ENNReal.coe_toReal, Real.coe_toNNReal _ hp₀]
    rw [NNReal.coe_sub (Real.toNNReal_le_one.mpr hp₁), Real.coe_toNNReal _ hp₀]
    norm_num
  · simp
  · exact ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)

/-- Real-valued form of `initLaw_apply_succ`. -/
theorem initLaw_toReal_apply_succ (Y : PMF ℕ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (k : ℕ) : (initLaw Y p (k + 1)).toReal = p * (Y (k + 1)).toReal := by
  simp [initLaw_apply_succ Y hp₀ hp₁, ENNReal.toReal_mul, Real.coe_toNNReal _ hp₀]

@[simp] theorem law_zero (m : ℕ) (Y : PMF ℕ) (p : ℝ) : law m Y p 0 = initLaw Y p := by
  rfl

@[simp] theorem law_succ (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) :
    law m Y p (n + 1) = step m (law m Y p n) := by
  rw [law, Function.iterate_succ_apply']
  rfl

@[simp] theorem sumLaw_zero (μ : PMF ℕ) : sumLaw μ 0 = PMF.pure 0 := by
  rfl

@[simp] theorem sumLaw_one (μ : PMF ℕ) : sumLaw μ 1 = μ := by
  rw [sumLaw, sumLaw_zero, PMF.pure_bind]
  have hfun : (fun x : ℕ => 0 + x) = id := by funext x; simp
  rw [hfun]
  exact PMF.map_id μ

private theorem map_add_apply (μ : PMF ℕ) (a n : ℕ) :
    μ.map (a + ·) n = if a ≤ n then μ (n - a) else 0 := by
  classical
  rw [PMF.map_apply]
  by_cases h : a ≤ n
  · rw [ite_eq_left h, tsum_eq_single (n - a)]
    · simp [Nat.add_sub_of_le h]
    · intro b hb
      have hab : n ≠ a + b := by omega
      simp [hab]
  · rw [ite_eq_right h]
    have hab (b : ℕ) : n ≠ a + b := by omega
    simp [hab]

/-- One convolution step in the independent-sum recursion, as a finite sum. -/
theorem sumLaw_succ_apply (μ : PMF ℕ) (k n : ℕ) :
    sumLaw μ (k + 1) n = ∑ i ∈ Finset.range (n + 1), sumLaw μ k i * μ (n - i) := by
  classical
  simp only [sumLaw, PMF.bind_apply, map_add_apply, mul_ite, mul_zero]
  rw [tsum_eq_sum (s := Finset.range (n + 1))]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [ite_eq_left]
    simp only [Finset.mem_range, Nat.lt_succ_iff] at hi
    exact hi
  · intro i hi
    have hin : ¬i ≤ n := by
      simp only [Finset.mem_range, Nat.lt_succ_iff, not_le] at hi ⊢
      omega
    simp [hin]

/-- One convolution step in the independent-sum recursion, on the antidiagonal. -/
theorem sumLaw_succ_apply_antidiagonal (μ : PMF ℕ) (k n : ℕ) :
    sumLaw μ (k + 1) n = ∑ ij ∈ Finset.antidiagonal n, sumLaw μ k ij.1 * μ ij.2 := by
  rw [sumLaw_succ_apply]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => sumLaw μ k i * μ j) n).symm

@[simp] theorem sumLaw_pure (a k : ℕ) : sumLaw (PMF.pure a) k = PMF.pure (k * a) := by
  induction k with
  | zero => simp [sumLaw]
  | succ k ih => simp [sumLaw, ih, Nat.succ_mul, PMF.pure_map]

@[simp] theorem step_pure (m a : ℕ) : step m (PMF.pure a) = PMF.pure (m * a - 1) := by
  simp [step, PMF.pure_map]

/-- At zero, the recursion retains the atoms of total degree zero and one. -/
theorem step_apply_zero (m : ℕ) (μ : PMF ℕ) :
    step m μ 0 = sumLaw μ m 0 + sumLaw μ m 1 := by
  classical
  rw [step, PMF.map_apply]
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
  · intro a ha
    have ha' : 2 ≤ a := by
      simp only [Finset.mem_range, not_lt] at ha
      omega
    have hne : 0 ≠ a - 1 := by omega
    simp [hne]

/-- At a positive integer, the recursion shifts the independent sum down by one. -/
theorem step_apply_succ (m : ℕ) (μ : PMF ℕ) (k : ℕ) :
    step m μ (k + 1) = sumLaw μ m (k + 2) := by
  classical
  rw [step, PMF.map_apply]
  rw [tsum_eq_sum (s := Finset.range (k + 3))]
  · rw [Finset.sum_eq_single (k + 2)]
    · simp
    · intro a ha hne
      have hlt : a < k + 3 := Finset.mem_range.mp ha
      have heq : k + 1 ≠ a - 1 := by omega
      simp [heq]
    · simp
  · intro a ha
    have ha' : k + 3 ≤ a := by
      simp only [Finset.mem_range, not_lt] at ha
      omega
    have hne : k + 1 ≠ a - 1 := by omega
    simp [hne]

/-- The successor independent sum is the convolution of the corresponding measures. -/
private theorem sumLaw_succ_toMeasure (μ : PMF ℕ) (k : ℕ) :
    (sumLaw μ (k + 1)).toMeasure =
      Measure.conv (sumLaw μ k).toMeasure μ.toMeasure := by
  apply Measure.ext_of_singleton
  intro n
  rw [Measure.conv, Measure.map_apply measurable_add (measurableSet_singleton n),
    Measure.prod_apply (measurable_add (measurableSet_singleton n)), lintegral_countable']
  have hmap (a : ℕ) :
      μ.toMeasure (Prod.mk a ⁻¹' ((fun z : ℕ × ℕ => z.1 + z.2) ⁻¹' {n})) =
        μ.map (a + ·) n := by
    change μ.toMeasure ((fun b => a + b) ⁻¹' {n}) = μ.map (a + ·) n
    rw [← PMF.toMeasure_apply_singleton (μ.map (a + ·)) n (measurableSet_singleton n),
      ← PMF.toMeasure_map_apply (a + ·) μ {n} (by fun_prop) (measurableSet_singleton n)]
  simp_rw [hmap]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    sumLaw, PMF.bind_apply, mul_comm]

/-- `sumLaw μ k` is the law of the sum of `k` independent variables of law `μ`.
No finite-support hypothesis is needed. -/
theorem sumLaw_toMeasure (μ : PMF ℕ) (k : ℕ) :
    (sumLaw μ k).toMeasure =
      (Measure.pi fun _ : Fin k => μ.toMeasure).map (fun x => ∑ i, x i) := by
  induction k with
  | zero => simp [sumLaw, PMF.toMeasure_pure]
  | succ k ih =>
      rw [sumLaw_succ_toMeasure, ih, Measure.conv_comm]
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℕ) 0
      let π := Measure.pi fun _ : Fin k => μ.toMeasure
      let S : (Fin k → ℕ) → ℕ := fun x => ∑ i, x i
      have he : Measurable e := e.measurable
      have hS : Measurable S := by fun_prop
      have hadd : Measurable (fun z : ℕ × ℕ => z.1 + z.2) := by fun_prop
      have hdecomp :
          (Measure.pi fun _ : Fin (k + 1) => μ.toMeasure).map e = μ.toMeasure.prod π := by
        exact measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ.toMeasure) 0 |>.map_eq
      have hprod : Measurable (Prod.map (id : ℕ → ℕ) S) := measurable_id.prodMap hS
      calc
        Measure.conv μ.toMeasure (π.map S) = ((μ.toMeasure.map id).prod (π.map S)).map
            (fun z => z.1 + z.2) := by simp [Measure.conv]
        _ = ((μ.toMeasure.prod π).map (Prod.map id S)).map (fun z => z.1 + z.2) := by
          rw [Measure.map_prod_map _ _ measurable_id hS]
        _ = (μ.toMeasure.prod π).map (fun z => z.1 + S z.2) := by
          simpa only [Function.comp_def, Prod.map, id_eq] using
            (Measure.map_map (μ := μ.toMeasure.prod π)
              (g := fun z : ℕ × ℕ => z.1 + z.2)
              (f := Prod.map (id : ℕ → ℕ) S) hadd hprod)
        _ = ((Measure.pi fun _ : Fin (k + 1) => μ.toMeasure).map e).map
            (fun z => z.1 + S z.2) := by rw [hdecomp]
        _ = (Measure.pi fun _ : Fin (k + 1) => μ.toMeasure).map (fun x => ∑ i, x i) := by
          rw [Measure.map_map (by fun_prop) he]
          congr 1
          funext x
          simp [e, S, Fin.sum_univ_succ]
          rfl

/-- Every probability mass is nonnegative. -/
theorem prob_nonneg (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n k : ℕ) : 0 ≤ prob m Y p n k := by
  exact ENNReal.toReal_nonneg

/-- Every probability mass is at most one. -/
theorem prob_le_one (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n k : ℕ) : prob m Y p n k ≤ 1 := by
  rw [prob, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono (by simp) (PMF.coe_le_one _ _)

/-- The real masses of every generation sum to one. -/
theorem hasSum_prob (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) :
    HasSum (fun k => prob m Y p n k) 1 := by
  have htop : ∑' k, law m Y p n k ≠ ∞ := by simp
  have h := ENNReal.hasSum_toReal htop
  have hvalue : (∑' k, (law m Y p n k).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun k => PMF.apply_ne_top (law m Y p n) k),
      PMF.tsum_coe]
    simp
  rw [hvalue] at h
  exact h

/-- Survival is exactly the mass on positive integers. -/
theorem survival_eq_tsum (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) :
    survival m Y p n = ∑' k, prob m Y p n (k + 1) := by
  have h := hasSum_prob m Y p n
  have hsum := h.summable.tsum_eq_zero_add
  rw [h.tsum_eq] at hsum
  rw [survival]
  linarith

theorem survival_nonneg (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) : 0 ≤ survival m Y p n := by
  rw [survival_eq_tsum]
  exact tsum_nonneg fun k => prob_nonneg m Y p n (k + 1)

theorem survival_le_one (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) : survival m Y p n ≤ 1 := by
  rw [survival]
  linarith [prob_nonneg m Y p n 0]

/-- Positive atoms are preserved under taking an `m`-fold independent sum. -/
theorem sumLaw_mul_mem_support (μ : PMF ℕ) {k : ℕ} (hk : k ∈ μ.support) (r : ℕ) :
    r * k ∈ (sumLaw μ r).support := by
  induction r with
  | zero => simp [sumLaw]
  | succ r ih =>
      rw [sumLaw, PMF.mem_support_bind_iff]
      refine ⟨r * k, ih, ?_⟩
      rw [PMF.mem_support_map_iff]
      exact ⟨k, hk, by simp [Nat.succ_mul]⟩

/-- A positive atom produces a positive atom after one recursion step when `m ≥ 2`. -/
theorem step_exists_pos_of_apply_pos {m : ℕ} (hm : 2 ≤ m) {μ : PMF ℕ} {k : ℕ}
    (hk₀ : 0 < k) (hk : 0 < μ k) : ∃ j, 0 < j ∧ 0 < step m μ j := by
  have hsum : m * k ∈ (sumLaw μ m).support :=
    sumLaw_mul_mem_support μ ((PMF.apply_pos_iff μ k).mp hk) m
  refine ⟨m * k - 1, Nat.sub_pos_of_lt ?_, ?_⟩
  · exact lt_of_lt_of_le (by omega : 1 < 2 * 1) (Nat.mul_le_mul hm hk₀)
  · apply (PMF.apply_pos_iff (step m μ) (m * k - 1)).mpr
    rw [step, PMF.mem_support_map_iff]
    exact ⟨m * k, hsum, rfl⟩

private theorem initLaw_exists_pos (Y : PMF ℕ) {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1)
    (hY : Y 0 = 0) : ∃ k, 0 < k ∧ 0 < initLaw Y p k := by
  obtain ⟨k, hk⟩ := Y.support_nonempty
  have hk₀ : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro hzero
    subst k
    exact hk hY
  refine ⟨k, hk₀, ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₀.ne'
  rw [initLaw_apply_succ Y hp.le hp₁]
  apply ENNReal.mul_pos_iff.mpr
  exact ⟨by simpa [ENNReal.coe_pos, Real.toNNReal_pos, min_eq_left hp₁] using hp,
    (PMF.apply_pos_iff Y (j + 1)).mpr hk⟩

private theorem law_exists_pos (m : ℕ) (Y : PMF ℕ) {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1)
    (hY : Y 0 = 0) (hm : 2 ≤ m) (n : ℕ) : ∃ k, 0 < k ∧ 0 < law m Y p n k := by
  induction n with
  | zero => exact initLaw_exists_pos Y hp hp₁ hY
  | succ n ih =>
      obtain ⟨k, hk₀, hk⟩ := ih
      rw [law_succ]
      exact step_exists_pos_of_apply_pos hm hk₀ hk

/-- With positive mixing parameter and `Y` supported on positive integers, every generation
has positive survival probability. -/
theorem survival_pos (m : ℕ) (Y : PMF ℕ) {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1)
    (hY : Y 0 = 0) (hm : 2 ≤ m) (n : ℕ) : 0 < survival m Y p n := by
  obtain ⟨k, hk₀, hk⟩ := law_exists_pos m Y hp hp₁ hY hm n
  rw [survival_eq_tsum]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₀.ne'
  have hreal : 0 < prob m Y p n (j + 1) := by
    exact ENNReal.toReal_pos hk.ne' (PMF.apply_ne_top _ _)
  exact ((summable_nat_add_iff 1).mpr (hasSum_prob m Y p n).summable).tsum_pos
    (fun i => prob_nonneg m Y p n (i + 1)) j hreal

@[simp] theorem pgf_zero (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) :
    pgf m Y p n 0 = prob m Y p n 0 := by
  classical
  simp only [pgf, prob]
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow hk]

@[simp] theorem pgf_one (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) :
    pgf m Y p n 1 = 1 := by
  simp only [pgf, one_pow, one_mul]
  exact (hasSum_prob m Y p n).tsum_eq

theorem mean_nonneg (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) : 0 ≤ mean m Y p n := by
  exact tsum_nonneg fun k => mul_nonneg (Nat.cast_nonneg k) (prob_nonneg m Y p n k)


theorem coeff_nonneg {m : ℕ} (hm : 1 ≤ m) (Y : PMF ℕ) (p : ℝ) (n k : ℕ) :
    0 ≤ coeff m Y p n k := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hm') (pow_nonneg (Nat.cast_nonneg m) k))
    (prob_nonneg m Y p n k)

theorem tiltedMoment_nonneg {m : ℕ} (hm : 1 ≤ m) (Y : PMF ℕ) (p : ℝ) (n j : ℕ) :
    0 ≤ tiltedMoment m Y p n j := by
  exact tsum_nonneg fun k => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) j)
    (coeff_nonneg hm Y p n (k + 1))

private theorem initLaw_pure_one_at_one : initLaw (PMF.pure 1) 1 = PMF.pure 1 := by
  apply PMF.ext
  intro k
  cases k with
  | zero => simp [initLaw_apply_zero]
  | succ k =>
      cases k with
      | zero => simp [initLaw_apply_succ]
      | succ k => simp [initLaw_apply_succ]

/-- Binary sanity check: deterministic initial mass `1` is fixed by the recursion. -/
theorem law_two_pure_one_one : law 2 (PMF.pure 1) 1 1 = PMF.pure 1 := by
  rw [law_succ, law_zero, initLaw_pure_one_at_one]
  apply PMF.ext
  intro k
  cases k with
  | zero => rw [step_apply_zero]; simp
  | succ k => rw [step_apply_succ]; simp

/-- Ternary sanity check: deterministic initial mass `1` moves to mass `2`. -/
theorem law_three_pure_one_one : law 3 (PMF.pure 1) 1 1 = PMF.pure 2 := by
  rw [law_succ, law_zero, initLaw_pure_one_at_one]
  apply PMF.ext
  intro k
  cases k with
  | zero => rw [step_apply_zero]; simp
  | succ k => rw [step_apply_succ]; simp

end DerridaRetaux

