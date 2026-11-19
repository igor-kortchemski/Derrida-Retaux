module

public import DerridaRetaux.Model.Iterated
public import DerridaRetaux.Analysis.StoppedEuler
public import DerridaRetaux.Analysis.SignedSine
public import DerridaRetaux.Model.CriticalData
public import DerridaRetaux.Discrete.Coefficients
public import DerridaRetaux.FreeEnergy.Comparison
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Geometric laws and exponential barriers (`lem:geometric`)

This module proves Lemma 5.2 (`lem:geometric`) of the manuscript.  All coefficient
recursions are formulated for an arbitrary initial law.  The upper barrier is global;
the lower barrier is propagated only on the shrinking cone `k + n ≤ L R`.
-/

@[expose] public section

open scoped ENNReal NNReal BigOperators
open Filter Topology
open MeasureTheory

namespace DerridaRetaux

noncomputable section

/-- The positive-support tilted coefficients of the arbitrary-law trajectory. -/
noncomputable def iteratedCoeff (m : ℕ) (μ : PMF ℕ) (n : ℕ) : ℕ → ℝ :=
  tiltedCoeff m (iteratedLaw m μ n)

@[simp] lemma iteratedCoeff_zero (m : ℕ) (μ : PMF ℕ) (n : ℕ) :
    iteratedCoeff m μ n 0 = 0 := tiltedCoeff_zero _ _

lemma iteratedCoeff_nonneg {m : ℕ} (hm : 1 ≤ m) (μ : PMF ℕ) (n k : ℕ) :
    0 ≤ iteratedCoeff m μ n k := by
  have hmβ : (0 : ℝ) ≤ (m : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hm)
  simp only [iteratedCoeff, tiltedCoeff, posMass]
  split <;> positivity

/-- The real mass at zero along the trajectory. -/
noncomputable def iteratedZero (m : ℕ) (μ : PMF ℕ) (n : ℕ) : ℝ :=
  ((iteratedLaw m μ n) 0).toReal

lemma iteratedZero_nonneg (m : ℕ) (μ : PMF ℕ) (n : ℕ) : 0 ≤ iteratedZero m μ n :=
  ENNReal.toReal_nonneg

lemma iteratedZero_le_one (m : ℕ) (μ : PMF ℕ) (n : ℕ) : iteratedZero m μ n ≤ 1 := by
  rw [iteratedZero]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)

lemma iteratedCoeff_recursion {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ) (n : ℕ)
    {k : ℕ} (hk : 1 ≤ k) :
    iteratedCoeff m μ (n + 1) k =
      iteratedZero m μ n ^ (m - 1) * iteratedCoeff m μ n (k + 1) +
        ∑ a ∈ Finset.Icc 2 m, coefficientWeight m a * iteratedZero m μ n ^ (m - a) *
          convPow (iteratedCoeff m μ n) a (k + 1) := by
  simpa only [iteratedCoeff, iteratedZero, iteratedLaw_succ] using
    tiltedCoeff_step hm (iteratedLaw m μ n) hk


private lemma sum_range_choose_cast {n a : ℕ} (ha : 1 ≤ a) :
    (∑ i ∈ Finset.range n, (i.choose (a - 1) : ℝ)) = (n.choose a : ℝ) := by
  have h : (∑ i ∈ Finset.range n, i.choose (a - 1)) = n.choose a := by
    by_cases hn : n = 0
    · subst n
      simp [Nat.choose_eq_zero_of_lt ha]
    have ha' : a - 1 + 1 = a := by omega
    calc
      (∑ i ∈ Finset.range n, i.choose (a - 1)) =
          ∑ i ∈ Finset.Icc (a - 1) (n - 1), i.choose (a - 1) := by
        symm
        apply Finset.sum_subset
        · intro i hi
          simp only [Finset.mem_Icc] at hi
          simp only [Finset.mem_range]
          omega
        · intro i hi hi'
          simp only [Finset.mem_range] at hi
          simp only [Finset.mem_Icc, not_and_or, not_le] at hi'
          have hia : i < a - 1 := by omega
          exact Nat.choose_eq_zero_of_lt hia
      _ = n.choose a := by
        rw [Nat.sum_Icc_choose]
        congr 1 <;> omega
  exact_mod_cast h

private lemma sum_antidiagonal_choose_pred {n a : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) :
    (∑ ij ∈ Finset.antidiagonal n,
      (if ij.1 = 0 ∨ ij.2 = 0 then 0 else ((ij.1 - 1).choose (a - 1) : ℝ))) =
      ((n - 1).choose a : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_range_succ]
  simp only [Nat.add_sub_cancel, Nat.sub_self, or_true, ↓reduceIte, zero_add]
  rw [Finset.sum_range_succ']
  simp only [Nat.zero_add, Nat.sub_zero, true_or, ↓reduceIte, zero_add]
  have hs : (∑ i ∈ Finset.range n,
      (if i + 1 = 0 ∨ n + 1 - (i + 1) = 0 then 0
        else ((i + 1 - 1).choose (a - 1) : ℝ))) =
      ∑ i ∈ Finset.range n, (i.choose (a - 1) : ℝ) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_range] at hi
    have hpos : n - i ≠ 0 := by omega
    simp [hpos]
  rw [hs, sum_range_choose_cast ha]
  simp

private lemma convPow_geometric_le {f : ℕ → ℝ} (hf0 : f 0 = 0)
    (hf_nonneg : ∀ k, 0 ≤ f k) {α r : ℝ} (hα : 0 ≤ α) (hr : 0 ≤ r)
    (hf : ∀ k, f k ≤ α * r ^ k) {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    convPow f a n ≤ α ^ a * r ^ n * ((n - 1).choose (a - 1) : ℝ) := by
  induction a generalizing n with
  | zero => omega
  | succ a ih =>
    by_cases hn : n = 0
    · subst n
      rw [convPow_eq_zero_of_lt hf0 (by omega : 0 < a + 1)]
      positivity
    have hn1 : 1 ≤ n := by omega
    by_cases ha0 : a = 0
    · subst a
      simp only [zero_add, convPow_one, pow_one, Nat.sub_zero, Nat.sub_self, Nat.choose_zero_right,
        Nat.cast_one, mul_one]
      exact hf n
    have ha1 : 1 ≤ a := by omega
    rw [convPow_succ]
    calc
      (∑ ij ∈ Finset.antidiagonal n, convPow f a ij.1 * f ij.2) ≤
          ∑ ij ∈ Finset.antidiagonal n,
            (if ij.1 = 0 ∨ ij.2 = 0 then 0 else
              (α ^ (a + 1) * r ^ n * ((ij.1 - 1).choose (a - 1) : ℝ))) := by
        apply Finset.sum_le_sum
        rintro ⟨i, j⟩ hij
        by_cases hi : i = 0
        · subst i
          rw [convPow_eq_zero_of_lt hf0 (by omega : 0 < a)]
          simp
        by_cases hj : j = 0
        · subst j
          simp [hf0]
        simp only [hi, hj, false_or, ↓reduceIte]
        have hmul := mul_le_mul (ih ha1 i) (hf j) (hf_nonneg j)
          (by positivity : 0 ≤ α ^ a * r ^ i * ((i - 1).choose (a - 1) : ℝ))
        calc
          convPow f a i * f j ≤
              (α ^ a * r ^ i * ((i - 1).choose (a - 1) : ℝ)) * (α * r ^ j) := hmul
          _ = α ^ (a + 1) * r ^ (i + j) * ((i - 1).choose (a - 1) : ℝ) := by
            rw [pow_succ, pow_add]
            ring
          _ = α ^ (a + 1) * r ^ n * ((i - 1).choose (a - 1) : ℝ) := by
            rw [Finset.mem_antidiagonal.mp hij]
      _ = α ^ (a + 1) * r ^ n *
          (∑ ij ∈ Finset.antidiagonal n,
            (if ij.1 = 0 ∨ ij.2 = 0 then 0 else ((ij.1 - 1).choose (a - 1) : ℝ))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ij hij
        split <;> simp
      _ = α ^ (a + 1) * r ^ n * ((n - 1).choose (a + 1 - 1) : ℝ) := by
        rw [sum_antidiagonal_choose_pred hn1 ha1]
        congr 2


private lemma convPow_nonneg {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (a k : ℕ) :
    0 ≤ convPow f a k := by
  induction a generalizing k with
  | zero => simp only [convPow_zero]; split <;> positivity
  | succ a ih =>
    rw [convPow_succ]
    exact Finset.sum_nonneg fun ij _ => mul_nonneg (ih _) (hf _)

lemma coefficientWeight_nonneg {m a : ℕ} (hm : 2 ≤ m) (ha : 1 ≤ a) :
    0 ≤ coefficientWeight m a := by
  have hβ : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    linarith
  simp only [coefficientWeight]
  positivity

private lemma inv_factorial_le_half_pow {a : ℕ} (ha : 1 ≤ a) :
    (1 / (a.factorial : ℝ)) ≤ (1 / 2 : ℝ) ^ (a - 1) := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases ha0 : a = 0
    · subst a; norm_num
    have ha1 : 1 ≤ a := by omega
    have hih := ih ha1
    have hfact : ((a + 1).factorial : ℝ) = (a.factorial : ℝ) * (a + 1 : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      push_cast
      ring
    have hpow : (1 / 2 : ℝ) ^ (a + 1 - 1) =
        (1 / 2 : ℝ) ^ (a - 1) * (1 / 2 : ℝ) := by
      rw [show a + 1 - 1 = (a - 1) + 1 by omega, pow_succ]
    rw [hfact, hpow]
    have haR : (0 : ℝ) < a + 1 := by positivity
    have hinv : (1 / (a + 1 : ℝ)) ≤ 1 / 2 := by
      apply (div_le_div_iff₀ haR (by norm_num : (0 : ℝ) < 2)).mpr
      norm_num
      exact_mod_cast (show 2 ≤ a + 1 by omega)
    have hpos : (0 : ℝ) < (a.factorial : ℝ) := by exact_mod_cast a.factorial_pos
    calc
      1 / ((a.factorial : ℝ) * (a + 1 : ℝ)) =
          (1 / (a.factorial : ℝ)) * (1 / (a + 1 : ℝ)) := by field_simp
      _ ≤ (1 / 2 : ℝ) ^ (a - 1) * (1 / 2 : ℝ) :=
        mul_le_mul hih hinv (by positivity) (by positivity)

lemma coefficientWeight_le_half_pow {m a : ℕ} (hm : 2 ≤ m) (ha : 1 ≤ a) :
    coefficientWeight m a ≤ (1 / 2 : ℝ) ^ (a - 1) := by
  by_cases ham : a ≤ m
  · by_cases ha2 : 2 ≤ a
    · exact (coefficientWeight_le_inv_factorial ha2 ham).trans
        (inv_factorial_le_half_pow ha)
    · have : a = 1 := by omega
      subst a
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      simp [coefficientWeight, hm0]
  · have hlt : m < a := by omega
    simp [coefficientWeight, Nat.choose_eq_zero_of_lt hlt]

private lemma Icc_one_eq_map (m : ℕ) :
    Finset.Icc 1 m = (Finset.range m).map
      ⟨fun i ↦ i + 1, fun _ _ h ↦ Nat.add_right_cancel h⟩ := by
  ext a
  simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
  change (1 ≤ a ∧ a ≤ m) ↔ ∃ i, i < m ∧ i + 1 = a
  constructor
  · rintro ⟨h1, ham⟩
    exact ⟨a - 1, by omega, by omega⟩
  · rintro ⟨i, hi, rfl⟩
    omega

private lemma weighted_choose_le_binomial {m k : ℕ} (hm : 2 ≤ m) {α : ℝ}
    (hα : 0 ≤ α) :
    (∑ a ∈ Finset.Icc 1 m,
      coefficientWeight m a * α ^ (a - 1) * (k.choose (a - 1) : ℝ)) ≤
      (1 + α / 2) ^ k := by
  rw [Icc_one_eq_map, Finset.sum_map]
  let F : ℕ → ℝ := fun j ↦ coefficientWeight m (j + 1) * α ^ j * (k.choose j : ℝ)
  let G : ℕ → ℝ := fun j ↦ (α / 2) ^ j * (k.choose j : ℝ)
  let N := max m (k + 1)
  have hleft : (∑ j ∈ Finset.range m, F j) = ∑ j ∈ Finset.range N, F j := by
    apply Finset.sum_subset
    · intro j hj
      simp only [Finset.mem_range] at hj ⊢
      exact lt_of_lt_of_le hj (le_max_left _ _)
    · intro j hj hj'
      simp only [Finset.mem_range] at hj hj'
      have hmj : m ≤ j := by omega
      dsimp [F]
      rw [coefficientWeight, Nat.choose_eq_zero_of_lt (by omega : m < j + 1)]
      simp
  have hright : (∑ j ∈ Finset.range (k + 1), G j) = ∑ j ∈ Finset.range N, G j := by
    apply Finset.sum_subset
    · intro j hj
      simp only [Finset.mem_range] at hj ⊢
      exact lt_of_lt_of_le hj (le_max_right _ _)
    · intro j hj hj'
      simp only [Finset.mem_range] at hj hj'
      have hkj : k < j := by omega
      simp [G, Nat.choose_eq_zero_of_lt hkj]
  calc
    (∑ j ∈ Finset.range m,
        coefficientWeight m (j + 1) * α ^ (j + 1 - 1) * (k.choose (j + 1 - 1) : ℝ)) =
        ∑ j ∈ Finset.range m, F j := by simp [F]
    _ = ∑ j ∈ Finset.range N, F j := hleft
    _ ≤ ∑ j ∈ Finset.range N, G j := by
      apply Finset.sum_le_sum
      intro j hj
      have hterm := coefficientWeight_le_half_pow hm (a := j + 1) (by omega)
      have hweight : coefficientWeight m (j + 1) * α ^ j ≤ (α / 2) ^ j := by
        calc
          coefficientWeight m (j + 1) * α ^ j ≤ (1 / 2 : ℝ) ^ j * α ^ j := by
            exact mul_le_mul_of_nonneg_right hterm (pow_nonneg hα _)
          _ = (α / 2) ^ j := by
            calc
              (1 / 2 : ℝ) ^ j * α ^ j = ((1 / 2 : ℝ) * α) ^ j := (mul_pow _ _ _).symm
              _ = (α / 2) ^ j := by ring
      exact mul_le_mul_of_nonneg_right hweight (by positivity)
    _ = ∑ j ∈ Finset.range (k + 1), G j := hright.symm
    _ = (1 + α / 2) ^ k := by
      simpa [G, add_comm] using (add_pow (α / 2) 1 k).symm

/-- One-step global upper exponential bound for the arbitrary-law coefficient recursion. -/
theorem upper_exponential_one_step {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    {R α b : ℝ} (_hR : 0 < R) (hα : 0 ≤ α)
    (hf : ∀ k, tiltedCoeff m μ k ≤ α * Real.exp (b * (k / R))) {k : ℕ}
    (hk : 1 ≤ k) :
    tiltedCoeff m (step m μ) k ≤
      (α * Real.exp (b / R)) * Real.exp ((b + R * α / 2) * (k / R)) := by
  have hmβ : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    linarith
  have hcoeff0 : tiltedCoeff m μ 0 = 0 := tiltedCoeff_zero _ _
  have hcoeff_nonneg : ∀ j, 0 ≤ tiltedCoeff m μ j := by
    intro j
    simp only [tiltedCoeff, posMass]
    split <;> positivity
  have hr : (0 : ℝ) < Real.exp (b / R) := Real.exp_pos _
  have hf' : ∀ j, tiltedCoeff m μ j ≤ α * Real.exp (b / R) ^ j := by
    intro j
    convert hf j using 1
    rw [← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hz0 : 0 ≤ (μ 0).toReal := ENNReal.toReal_nonneg
  have hz1 : (μ 0).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)
  rw [tiltedCoeff_step hm μ hk]
  have hunary : (μ 0).toReal ^ (m - 1) * tiltedCoeff m μ (k + 1) ≤
      coefficientWeight m 1 * α * Real.exp (b / R) ^ (k + 1) * (k.choose 0 : ℝ) := by
    have hcw1 : coefficientWeight m 1 = 1 := by
      have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      simp [coefficientWeight, hm0]
    rw [hcw1, Nat.choose_zero_right]
    simp only [Nat.cast_one, pow_zero, mul_one, one_mul]
    calc
      (μ 0).toReal ^ (m - 1) * tiltedCoeff m μ (k + 1) ≤
          1 * tiltedCoeff m μ (k + 1) := by
        apply mul_le_mul_of_nonneg_right _ (hcoeff_nonneg _)
        exact pow_le_one₀ hz0 hz1
      _ ≤ α * Real.exp (b / R) ^ (k + 1) := by simpa using hf' (k + 1)
  have hsum : (∑ a ∈ Finset.Icc 2 m,
      coefficientWeight m a * (μ 0).toReal ^ (m - a) *
        convPow (tiltedCoeff m μ) a (k + 1)) ≤
      ∑ a ∈ Finset.Icc 2 m,
        coefficientWeight m a * (α ^ a * Real.exp (b / R) ^ (k + 1) *
          (k.choose (a - 1) : ℝ)) := by
    apply Finset.sum_le_sum
    intro a ha
    simp only [Finset.mem_Icc] at ha
    have hconv := convPow_geometric_le hcoeff0 hcoeff_nonneg hα hr.le hf'
      (a := a) (by omega) (k + 1)
    have hconv0 := convPow_nonneg hcoeff_nonneg a (k + 1)
    have hza : (μ 0).toReal ^ (m - a) ≤ 1 := pow_le_one₀ hz0 hz1
    calc
      coefficientWeight m a * (μ 0).toReal ^ (m - a) *
          convPow (tiltedCoeff m μ) a (k + 1) ≤
          coefficientWeight m a * 1 * convPow (tiltedCoeff m μ) a (k + 1) := by
        gcongr
        exact coefficientWeight_nonneg hm (by omega)
      _ ≤ coefficientWeight m a *
          (α ^ a * Real.exp (b / R) ^ (k + 1) * (k.choose (a - 1) : ℝ)) := by
        simp only [mul_one]
        apply mul_le_mul_of_nonneg_left _ (coefficientWeight_nonneg hm (by omega))
        convert hconv using 1 <;> simp
  calc
    (μ 0).toReal ^ (m - 1) * tiltedCoeff m μ (k + 1) + _ ≤
        coefficientWeight m 1 * α * Real.exp (b / R) ^ (k + 1) * (k.choose 0 : ℝ) + _ :=
      add_le_add hunary hsum
    _ = α * Real.exp (b / R) ^ (k + 1) *
        (∑ a ∈ Finset.Icc 1 m,
          coefficientWeight m a * α ^ (a - 1) * (k.choose (a - 1) : ℝ)) := by
      rw [Finset.mul_sum]
      rw [show Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      simp only [Finset.sum_insert (by simp : 1 ∉ Finset.Icc 2 m)]
      simp only [Nat.sub_zero, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      congr 1
      · rw [Nat.choose_zero_right]
        ring
      · apply Finset.sum_congr rfl
        intro a ha
        simp only [Finset.mem_Icc] at ha
        have hpow : α ^ a = α * α ^ (a - 1) := by
          calc
            α ^ a = α ^ ((a - 1) + 1) := by congr 1; omega
            _ = α * α ^ (a - 1) := by rw [pow_succ]; ring
        rw [hpow]
        ring
    _ ≤ α * Real.exp (b / R) ^ (k + 1) * (1 + α / 2) ^ k := by
      apply mul_le_mul_of_nonneg_left (weighted_choose_le_binomial hm hα)
      positivity
    _ ≤ α * Real.exp (b / R) ^ (k + 1) * Real.exp (α / 2) ^ k := by
      gcongr
      simpa [add_comm] using Real.add_one_le_exp (α / 2)
    _ = (α * Real.exp (b / R)) * Real.exp ((b + R * α / 2) * (k / R)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      rw [show ((k + 1 : ℕ) : ℝ) * (b / R) = b / R + k * (b / R) by
        push_cast; ring, Real.exp_add]
      calc
        α * (Real.exp (b / R) * Real.exp (k * (b / R))) * Real.exp (k * (α / 2)) =
            α * Real.exp (b / R) * (Real.exp (k * (b / R)) * Real.exp (k * (α / 2))) := by ring
        _ = (α * Real.exp (b / R)) * Real.exp ((b + R * α / 2) * (k / R)) := by
          rw [← Real.exp_add]
          congr 2
          push_cast
          field_simp


/-- The upper Euler map for the exponential-barrier parameters. -/
noncomputable def upperMap (R : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * Real.exp (p.2 / R), p.2 + p.1 / (2 * R))

/-- Iteration of `upperMap` from a supplied initial pair. -/
noncomputable def upperParams (R : ℝ) (p : ℝ × ℝ) : ℕ → ℝ × ℝ :=
  fun n ↦ (upperMap R)^[n] p

@[simp] lemma upperParams_zero (R : ℝ) (p : ℝ × ℝ) : upperParams R p 0 = p := rfl

lemma upperParams_succ (R : ℝ) (p : ℝ × ℝ) (n : ℕ) :
    upperParams R p (n + 1) = upperMap R (upperParams R p n) := by
  rw [upperParams, Function.iterate_succ_apply']
  rfl

lemma upperParams_amplitude_pos {R a b : ℝ} (hR : 0 < R) (ha : 0 < a) (n : ℕ) :
    0 < (upperParams R (a, b) n).1 := by
  induction n with
  | zero => simpa using ha
  | succ n ih => simp [upperParams_succ, upperMap, ih, Real.exp_pos]

/-- The global upper barrier propagated by the discrete upper parameters. -/
theorem upper_parameters_propagate {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    {R a b : ℝ} (hR : 0 < R) (ha : 0 < a)
    (hinit : ∀ k, R ^ 2 * tiltedCoeff m μ k ≤ a * Real.exp (b * (k / R))) :
    ∀ n k, R ^ 2 * iteratedCoeff m μ n k ≤
      (upperParams R (a, b) n).1 *
        Real.exp ((upperParams R (a, b) n).2 * (k / R)) := by
  intro n
  induction n with
  | zero =>
    intro k
    simpa [iteratedCoeff] using hinit k
  | succ n ih =>
    intro k
    let p := upperParams R (a, b) n
    have hp : 0 < p.1 := upperParams_amplitude_pos hR ha n
    have hf : ∀ j, tiltedCoeff m (iteratedLaw m μ n) j ≤
        (p.1 / R ^ 2) * Real.exp (p.2 * (j / R)) := by
      intro j
      have hj := ih j
      change R ^ 2 * tiltedCoeff m (iteratedLaw m μ n) j ≤
        p.1 * Real.exp (p.2 * (j / R)) at hj
      have hR2 : (0 : ℝ) < R ^ 2 := sq_pos_of_pos hR
      have hj' := div_le_div_of_nonneg_right hj hR2.le
      convert hj' using 1 <;> field_simp <;> ring
    by_cases hk : k = 0
    · subst k
      simp only [iteratedCoeff_zero, mul_zero]
      exact mul_nonneg (upperParams_amplitude_pos hR ha (n + 1)).le (Real.exp_nonneg _)
    have hk1 : 1 ≤ k := by omega
    have hstep := upper_exponential_one_step hm (iteratedLaw m μ n) hR
      (div_nonneg hp.le (sq_nonneg R)) hf hk1
    have hscaled := mul_le_mul_of_nonneg_left hstep (sq_nonneg R)
    change R ^ 2 * tiltedCoeff m (iteratedLaw m μ (n + 1)) k ≤ _
    rw [iteratedLaw_succ]
    calc
      R ^ 2 * tiltedCoeff m (step m (iteratedLaw m μ n)) k ≤
          R ^ 2 * ((p.1 / R ^ 2 * Real.exp (p.2 / R)) *
            Real.exp ((p.2 + R * (p.1 / R ^ 2) / 2) * (k / R))) := hscaled
      _ = (upperMap R p).1 * Real.exp ((upperMap R p).2 * (k / R)) := by
        simp only [upperMap]
        rw [← mul_assoc]
        have hamp : R ^ 2 * (p.1 / R ^ 2 * Real.exp (p.2 / R)) =
            p.1 * Real.exp (p.2 / R) := by field_simp
        rw [hamp]
        have hslope : p.2 + R * (p.1 / R ^ 2) / 2 = p.2 + p.1 / (2 * R) := by
          field_simp
        rw [hslope]
      _ = (upperParams R (a, b) (n + 1)).1 *
          Real.exp ((upperParams R (a, b) (n + 1)).2 * (k / R)) := by
        rw [upperParams_succ]

/-- The denominator used by the explicit parameter flow. -/
noncomputable def geometricV (a b s : ℝ) : ℝ :=
  signedCos (a - b ^ 2) (s / 2) - b * signedSine (a - b ^ 2) (s / 2)

/-- The derivative of `geometricV`. -/
noncomputable def geometricVPrime (a b s : ℝ) : ℝ :=
  -((a - b ^ 2) / 2) * signedSine (a - b ^ 2) (s / 2) -
    (b / 2) * signedCos (a - b ^ 2) (s / 2)

/-- The amplitude of the explicit pre-pole trajectory. -/
noncomputable def geometricA (a b s : ℝ) : ℝ := a / geometricV a b s ^ 2

/-- The slope of the explicit pre-pole trajectory. -/
noncomputable def geometricB (a b s : ℝ) : ℝ := -2 * geometricVPrime a b s / geometricV a b s

/-- The explicit solution of `A' = AB`, `B' = A / 2` before its pole. -/
noncomputable def geometricReference (a b s : ℝ) : ℝ × ℝ :=
  (geometricA a b s, geometricB a b s)

lemma hasDerivAt_geometricV (a b s : ℝ) :
    HasDerivAt (geometricV a b) (geometricVPrime a b s) s := by
  have hc := (hasDerivAt_signedCos (a - b ^ 2) (s / 2)).comp s
    ((hasDerivAt_id s).div_const 2)
  have hs := (hasDerivAt_signedSine (a - b ^ 2) (s / 2)).comp s
    ((hasDerivAt_id s).div_const 2)
  convert hc.sub (hs.const_mul b) using 1
  · ext x
    simp [geometricV]
  · simp only [geometricVPrime]
    ring

lemma hasDerivAt_geometricVPrime (a b s : ℝ) :
    HasDerivAt (geometricVPrime a b)
      (-(a - b ^ 2) * geometricV a b s / 4) s := by
  have hc := (hasDerivAt_signedCos (a - b ^ 2) (s / 2)).comp s
    ((hasDerivAt_id s).div_const 2)
  have hs := (hasDerivAt_signedSine (a - b ^ 2) (s / 2)).comp s
    ((hasDerivAt_id s).div_const 2)
  convert (hs.const_mul (-((a - b ^ 2) / 2))).sub (hc.const_mul (b / 2)) using 1
  · ext x
    simp [geometricVPrime]
  · simp only [geometricV]
    ring

@[simp] lemma geometricV_zero (a b : ℝ) : geometricV a b 0 = 1 := by
  simp [geometricV, signedCos_zero_at_zero, signedSine_zero_at_zero]

@[simp] lemma geometricVPrime_zero (a b : ℝ) : geometricVPrime a b 0 = -b / 2 := by
  simp [geometricVPrime, signedCos_zero_at_zero, signedSine_zero_at_zero]
  ring

lemma geometricV_invariant (a b s : ℝ) :
    4 * geometricVPrime a b s ^ 2 + (a - b ^ 2) * geometricV a b s ^ 2 = a := by
  let c := a - b ^ 2
  have h := signedCos_sq_add_mul_signedSine_sq c (s / 2)
  dsimp [c] at h
  simp only [geometricVPrime, geometricV]
  calc
    _ = a * (signedCos (a - b ^ 2) (s / 2) ^ 2 +
        (a - b ^ 2) * signedSine (a - b ^ 2) (s / 2) ^ 2) := by ring
    _ = a := by rw [h]; ring

lemma geometricReference_zero (a b : ℝ) :
    geometricReference a b 0 = (a, b) := by
  simp [geometricReference, geometricA, geometricB]
  ring

lemma geometricA_pos {a b s : ℝ} (ha : 0 < a) (hv : geometricV a b s ≠ 0) :
    0 < geometricA a b s := div_pos ha (sq_pos_of_ne_zero hv)

lemma hasDerivAt_geometricA {a b s : ℝ} (hv : geometricV a b s ≠ 0) :
    HasDerivAt (geometricA a b) (geometricA a b s * geometricB a b s) s := by
  have hvsq := (hasDerivAt_geometricV a b s).pow 2
  have h := (hasDerivAt_const s a).div hvsq (pow_ne_zero 2 hv)
  convert h using 1
  · ext x
    rfl
  · dsimp only [geometricA, geometricB]
    simp only [Pi.pow_apply]
    field_simp
    ring

lemma hasDerivAt_geometricB {a b s : ℝ} (hv : geometricV a b s ≠ 0) :
    HasDerivAt (geometricB a b) (geometricA a b s / 2) s := by
  have h := ((hasDerivAt_geometricVPrime a b s).const_mul (-2)).div
    (hasDerivAt_geometricV a b s) hv
  have hi := geometricV_invariant a b s
  convert h using 1
  · ext x
    rfl
  · dsimp only [geometricA, geometricB]
    field_simp
    nlinarith

lemma hasDerivAt_geometricReference {a b s : ℝ} (hv : geometricV a b s ≠ 0) :
    HasDerivAt (geometricReference a b)
      (geometricA a b s * geometricB a b s, geometricA a b s / 2) s :=
  (hasDerivAt_geometricA hv).prodMk (hasDerivAt_geometricB hv)


/-- The vector field of the parameter flow. -/
noncomputable def geometricDrift (_t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 * p.2, p.1 / 2)

/-- The vector field evaluated along the explicit reference. -/
noncomputable def geometricDriftAlong (a b s : ℝ) : ℝ × ℝ :=
  geometricDrift s (geometricReference a b s)

lemma hasDerivAt_geometricDriftAlong {a b s : ℝ} (hv : geometricV a b s ≠ 0) :
    HasDerivAt (geometricDriftAlong a b)
      (geometricA a b s * geometricB a b s ^ 2 + geometricA a b s ^ 2 / 2,
        geometricA a b s * geometricB a b s / 2) s := by
  have hA := hasDerivAt_geometricA hv
  have hB := hasDerivAt_geometricB hv
  have h := (hA.mul hB).prodMk (hA.div_const 2)
  unfold geometricDriftAlong geometricDrift geometricReference
  rw [show geometricA a b s * geometricB a b s ^ 2 =
      geometricA a b s * geometricB a b s * geometricB a b s by ring,
    show geometricA a b s ^ 2 / 2 = geometricA a b s * (geometricA a b s / 2) by ring]
  exact h

/-- The penalized lower Euler map. -/
noncomputable def lowerMap (R c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * Real.exp (p.2 / R - c / R ^ 2), p.2 + p.1 / (2 * R))

/-- Iteration of `lowerMap` from a supplied initial pair. -/
noncomputable def lowerParams (R c : ℝ) (p : ℝ × ℝ) : ℕ → ℝ × ℝ :=
  fun n ↦ (lowerMap R c)^[n] p

@[simp] lemma lowerParams_zero (R c : ℝ) (p : ℝ × ℝ) : lowerParams R c p 0 = p := rfl

lemma lowerParams_succ (R c : ℝ) (p : ℝ × ℝ) (n : ℕ) :
    lowerParams R c p (n + 1) = lowerMap R c (lowerParams R c p n) := by
  rw [lowerParams, Function.iterate_succ_apply']
  rfl


private lemma upperMap_defect_bound {R D s : ℝ} {x : ℝ × ℝ}
    (hR : 0 < R) (hD : 0 < D) (hDR : D / R ≤ 1)
    (hx1 : |x.1| ≤ D) (hx2 : |x.2| ≤ D) :
    ‖upperMap R x - x - (1 / R) • geometricDrift s x‖ ≤ D ^ 3 / R ^ 2 := by
  have hxDR : |x.2 / R| ≤ D / R := by
    rw [abs_div, abs_of_nonneg hR.le]
    exact div_le_div_of_nonneg_right hx2 hR.le
  have hxR : |x.2 / R| ≤ 1 := hxDR.trans hDR
  have hexp : |Real.exp (x.2 / R) - 1 - x.2 / R| ≤ (abs (x.2 / R)) ^ 2 := by
    simpa only [sq_abs] using Real.abs_exp_sub_one_sub_id_le hxR
  have hvec : upperMap R x - x - (1 / R) • geometricDrift s x =
      (x.1 * (Real.exp (x.2 / R) - 1 - x.2 / R), 0) := by
    apply Prod.ext <;> simp [upperMap, geometricDrift, smul_eq_mul] <;> ring
  rw [hvec]
  refine (norm_prod_le_iff).2 ⟨?_, by simp only [Prod.snd, norm_zero]; positivity⟩
  simp only [Prod.fst, Real.norm_eq_abs]
  have hxpow : (abs (x.2 / R)) ^ 2 ≤ (D / R) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hxDR 2
  calc
    |x.1 * (Real.exp (x.2 / R) - 1 - x.2 / R)| =
        |x.1| * |Real.exp (x.2 / R) - 1 - x.2 / R| := abs_mul _ _
    _ ≤ D * (abs (x.2 / R)) ^ 2 := mul_le_mul hx1 hexp (abs_nonneg _) hD.le
    _ ≤ D * (D / R) ^ 2 := mul_le_mul_of_nonneg_left hxpow hD.le
    _ = D ^ 3 / R ^ 2 := by field_simp

private lemma lowerMap_defect_bound {R D c s : ℝ} {x : ℝ × ℝ}
    (hR : 0 < R) (hD : 1 ≤ D) (hDR : D / R ≤ 1) (hcR : |c| / R ^ 2 ≤ 1)
    (hx1 : |x.1| ≤ D) (hx2 : |x.2| ≤ D) :
    ‖lowerMap R c x - x - (1 / R) • geometricDrift s x‖ ≤
      (D ^ 3 + 2 * D * Real.exp D * |c|) / R ^ 2 := by
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hxDR : |x.2 / R| ≤ D / R := by
    rw [abs_div, abs_of_nonneg hR.le]
    exact div_le_div_of_nonneg_right hx2 hR.le
  have hxR : |x.2 / R| ≤ 1 := hxDR.trans hDR
  have hexp : |Real.exp (x.2 / R) - 1 - x.2 / R| ≤ (abs (x.2 / R)) ^ 2 := by
    simpa only [sq_abs] using Real.abs_exp_sub_one_sub_id_le hxR
  have hcNorm : |-c / R ^ 2| ≤ 1 := by
    rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg R)]
    exact hcR
  have hcexp : |Real.exp (-c / R ^ 2) - 1| ≤ 2 * (|c| / R ^ 2) := by
    rw [← show |-c / R ^ 2| = |c| / R ^ 2 by
      rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg R)]]
    exact Real.abs_exp_sub_one_le hcNorm
  have hxexp : Real.exp (x.2 / R) ≤ Real.exp D := by
    apply Real.exp_le_exp.mpr
    have hxupper : x.2 / R ≤ D / R :=
      div_le_div_of_nonneg_right ((le_abs_self _).trans hx2) hR.le
    exact hxupper.trans (hDR.trans hD)
  have hsplit : Real.exp (x.2 / R - c / R ^ 2) - 1 - x.2 / R =
      (Real.exp (x.2 / R) - 1 - x.2 / R) +
        Real.exp (x.2 / R) * (Real.exp (-c / R ^ 2) - 1) := by
    rw [show x.2 / R - c / R ^ 2 = x.2 / R + (-c / R ^ 2) by ring, Real.exp_add]
    ring
  have hvec : lowerMap R c x - x - (1 / R) • geometricDrift s x =
      (x.1 * (Real.exp (x.2 / R - c / R ^ 2) - 1 - x.2 / R), 0) := by
    apply Prod.ext <;> simp [lowerMap, geometricDrift, smul_eq_mul] <;> ring
  rw [hvec]
  refine (norm_prod_le_iff).2 ⟨?_, by simp only [Prod.snd, norm_zero]; positivity⟩
  simp only [Prod.fst, Real.norm_eq_abs, hsplit, abs_mul]
  have hadd : |(Real.exp (x.2 / R) - 1 - x.2 / R) +
      Real.exp (x.2 / R) * (Real.exp (-c / R ^ 2) - 1)| ≤
      (abs (x.2 / R)) ^ 2 + 2 * Real.exp D * |c / R ^ 2| := by
    calc
      _ ≤ |Real.exp (x.2 / R) - 1 - x.2 / R| +
          |Real.exp (x.2 / R) * (Real.exp (-c / R ^ 2) - 1)| := abs_add_le _ _
      _ ≤ (abs (x.2 / R)) ^ 2 + 2 * Real.exp D * |c / R ^ 2| := by
        apply add_le_add hexp
        rw [abs_mul, Real.abs_exp, abs_div, abs_of_nonneg (sq_nonneg R)]
        have hmul := mul_le_mul hxexp hcexp (abs_nonneg _) (Real.exp_nonneg _)
        convert hmul using 1 <;> ring
  have hxpow : (abs (x.2 / R)) ^ 2 ≤ (D / R) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hxDR 2
  calc
    |x.1| * |(Real.exp (x.2 / R) - 1 - x.2 / R) +
        Real.exp (x.2 / R) * (Real.exp (-c / R ^ 2) - 1)| ≤
        D * ((abs (x.2 / R)) ^ 2 + 2 * Real.exp D * |c / R ^ 2|) :=
      mul_le_mul hx1 hadd (by positivity) hD0.le
    _ ≤ D * ((D / R) ^ 2 + 2 * Real.exp D * (|c| / R ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ hD0.le
      apply add_le_add hxpow
      rw [abs_div, abs_of_nonneg (sq_nonneg R)]
    _ = D ^ 3 / R ^ 2 + 2 * D * Real.exp D * |c| / R ^ 2 := by
      field_simp
    _ = (D ^ 3 + 2 * D * Real.exp D * |c|) / R ^ 2 := by ring


private theorem geometric_euler_of_bounds {a b t R M K ρ η : ℝ} {G : ℝ → ℝ × ℝ}
    {F : (ℝ × ℝ) → (ℝ × ℝ)} {y : ℕ → ℝ × ℝ} {n : ℕ}
    (ha : 0 < a) (ht : 0 ≤ t) (hR : 0 < R)
    (hv : ∀ s ∈ Set.Icc 0 t, 0 < geometricV a b s)
    (hGderiv : ∀ s ∈ Set.Icc 0 t,
      HasDerivWithinAt (geometricDriftAlong a b) (G s) (Set.Icc 0 t) s)
    (hG : ∀ s ∈ Set.Icc 0 t, ‖G s‖ ≤ M)
    (hLip : ∀ s ∈ Set.Icc 0 t, ∀ x : ℝ × ℝ, ‖x - geometricReference a b s‖ ≤ ρ →
      ‖geometricDrift s x - geometricDrift s (geometricReference a b s)‖ ≤
        K * ‖x - geometricReference a b s‖)
    (hy0 : y 0 = (a, b))
    (hySucc : ∀ i, y (i + 1) = F (y i))
    (hy : ∀ s ∈ Set.Icc 0 t, ∀ x : ℝ × ℝ, ‖x - geometricReference a b s‖ ≤ ρ →
      ‖F x - x - (1 / R) • geometricDrift s x‖ ≤ η / R ^ 2)
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hρ : 0 < ρ) (hη : 0 ≤ η)
    (hn : (n : ℝ) / R ≤ t)
    (hE : Real.exp (K * t) * (t * (η / R + M / R)) < ρ) :
    ∀ i ≤ n, ‖y i - geometricReference a b ((i : ℝ) / R)‖ ≤
      Real.exp (K * t) * (t * (η / R + M / R)) := by
  let z : ℝ → ℝ × ℝ := geometricReference a b
  let H : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := geometricDrift
  let E : ℝ := Real.exp (K * (n * (1 / R))) *
    (0 + (n : ℝ) * (1 / R) * (η / R + M / R))
  have hE_le : E ≤ Real.exp (K * t) * (t * (η / R + M / R)) := by
    dsimp [E]
    have hn0 : 0 ≤ (n : ℝ) := by positivity
    have hnR : (n : ℝ) * (1 / R) ≤ t := by convert hn using 1 <;> ring
    have hmul : (n : ℝ) * (1 / R) * (η / R + M / R) ≤
        t * (η / R + M / R) := by
      apply mul_le_mul_of_nonneg_right hnR
      positivity
    exact mul_le_mul
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnR hK)) (by simpa using hmul)
      (by positivity) (Real.exp_nonneg _)
  have hstopped : ∀ i ≤ n, ‖y i - z (0 + (i : ℝ) * (1 / R))‖ ≤ E := by
    apply stopped_euler (t₀ := 0) (h := 1 / R) (K := K) (ρ := ρ)
      (η := η / R) (ω := M / R) (e₀ := 0) (n := n) (z := z) (H := H) (y := y)
    · positivity
    · exact hK
    · positivity
    · positivity
    · intro i hi
      have hin : i + 1 ≤ n := by omega
      have hiR : ((i + 1 : ℕ) : ℝ) / R ≤ t := (div_le_div_of_nonneg_right (Nat.cast_le.mpr hin) hR.le).trans hn
      have hzderiv : ∀ s ∈ Set.Icc 0 t,
          HasDerivWithinAt z (H s (z s)) (Set.Icc 0 t) s := by
        intro s hs
        exact (hasDerivAt_geometricReference (ne_of_gt (hv s hs))).hasDerivWithinAt
      have hmod : ∀ s ∈ Set.Icc 0 t, ∀ s' ∈ Set.Icc 0 t,
          |s - s'| ≤ 1 / R → ‖H s (z s) - H s' (z s')‖ ≤ M / R := by
        intro s hs s' hs' hsR
        have hmean := (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun u hu => hGderiv u hu) (fun u hu => hG u hu) hs hs'
        calc
          ‖H s (z s) - H s' (z s')‖ ≤ M * ‖s - s'‖ := by
            simpa only [H, z, geometricDriftAlong, geometricDrift, geometricReference,
              norm_sub_rev] using hmean
          _ = M * |s - s'| := by rw [Real.norm_eq_abs]
          _ ≤ M * (1 / R) := mul_le_mul_of_nonneg_left hsR hM
          _ = M / R := by ring
      have hz := reference_step_defect (z := z) (H := H) (a := 0) (b := t)
        (δ := 1 / R) (ω := M / R) hzderiv hmod
        (t := (i : ℝ) * (1 / R)) (h := 1 / R) (by positivity) le_rfl
        (by positivity) (by
          convert hiR using 1 <;> push_cast <;> ring)
      convert hz using 1 <;> push_cast <;> ring
    · intro i hi x hx
      exact hLip (0 + (i : ℝ) * (1 / R)) ⟨by positivity, by
        have hi' : i ≤ n := by omega
        have hiR : (i : ℝ) / R ≤ t := (div_le_div_of_nonneg_right (Nat.cast_le.mpr hi') hR.le).trans hn
        convert hiR using 1 <;> ring⟩ x hx
    · intro i hi hx
      have hs : 0 + (i : ℝ) * (1 / R) ∈ Set.Icc 0 t := ⟨by positivity, by
        have hi' : i ≤ n := by omega
        have hiR : (i : ℝ) / R ≤ t := (div_le_div_of_nonneg_right (Nat.cast_le.mpr hi') hR.le).trans hn
        convert hiR using 1 <;> ring⟩
      rw [hySucc i]
      have h := hy (0 + (i : ℝ) * (1 / R)) hs (y i) hx
      convert h using 1 <;> field_simp <;> ring
    · rw [hy0, show z 0 = (a, b) by exact geometricReference_zero a b]
      simp
    · exact lt_of_le_of_lt hE_le hE
  intro i hi
  have hiR : (i : ℝ) / R ≤ t := (div_le_div_of_nonneg_right (Nat.cast_le.mpr hi) hR.le).trans hn
  have hout := hstopped i hi
  dsimp [z] at hout
  convert hout.trans hE_le using 1 <;> ring

private lemma geometricDrift_lipschitz_of_bounds {C D : ℝ} {x z : ℝ × ℝ}
    (hC : 0 ≤ C) (hD : D = C + 1) (hz : ‖z‖ ≤ C) (hx : ‖x - z‖ ≤ 1) (s : ℝ) :
    ‖geometricDrift s x - geometricDrift s z‖ ≤ 2 * D * ‖x - z‖ := by
  subst D
  have hD : 0 ≤ C + 1 := by positivity
  have hx1 : ‖x.1‖ ≤ C + 1 := by
    calc
      ‖x.1‖ = ‖(x.1 - z.1) + z.1‖ := by congr 1; ring
      _ ≤ ‖x.1 - z.1‖ + ‖z.1‖ := norm_add_le _ _
      _ ≤ 1 + C := add_le_add ((norm_fst_le (x - z)).trans hx) ((norm_fst_le z).trans hz)
      _ = C + 1 := by ring
  have hx2 : ‖x.2‖ ≤ C + 1 := by
    calc
      ‖x.2‖ = ‖(x.2 - z.2) + z.2‖ := by congr 1; ring
      _ ≤ ‖x.2 - z.2‖ + ‖z.2‖ := norm_add_le _ _
      _ ≤ 1 + C := add_le_add ((norm_snd_le (x - z)).trans hx) ((norm_snd_le z).trans hz)
      _ = C + 1 := by ring
  have hz1 : ‖z.1‖ ≤ C := (norm_fst_le z).trans hz
  have hz2 : ‖z.2‖ ≤ C := (norm_snd_le z).trans hz
  have hdx1 : ‖x.1 - z.1‖ ≤ ‖x - z‖ := by
    change ‖(x - z).1‖ ≤ ‖x - z‖
    exact norm_fst_le _
  have hdx2 : ‖x.2 - z.2‖ ≤ ‖x - z‖ := by
    change ‖(x - z).2‖ ≤ ‖x - z‖
    exact norm_snd_le _
  have hdx : ‖x.1 - z.1‖ + ‖x.2 - z.2‖ ≤ 2 * ‖x - z‖ := by
    calc
      _ ≤ ‖x - z‖ + ‖x - z‖ := add_le_add hdx1 hdx2
      _ = 2 * ‖x - z‖ := by ring
  simp only [geometricDrift, Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
  apply max_le
  · calc
      ‖x.1 * x.2 - z.1 * z.2‖ = ‖(x.1 - z.1) * x.2 + z.1 * (x.2 - z.2)‖ := by
        congr 1
        ring
      _ ≤ ‖(x.1 - z.1) * x.2‖ + ‖z.1 * (x.2 - z.2)‖ := norm_add_le _ _
      _ = ‖x.1 - z.1‖ * ‖x.2‖ + ‖z.1‖ * ‖x.2 - z.2‖ := by rw [norm_mul, norm_mul]
      _ ≤ (C + 1) * ‖x.1 - z.1‖ + (C + 1) * ‖x.2 - z.2‖ := by
        have hmul1 : ‖x.1 - z.1‖ * ‖x.2‖ ≤ (C + 1) * ‖x.1 - z.1‖ := by
          simpa [mul_comm] using
            mul_le_mul_of_nonneg_right hx2 (norm_nonneg (x.1 - z.1))
        have hmul2 : ‖z.1‖ * ‖x.2 - z.2‖ ≤ (C + 1) * ‖x.2 - z.2‖ := by
          calc
            ‖z.1‖ * ‖x.2 - z.2‖ ≤ C * ‖x.2 - z.2‖ :=
              mul_le_mul_of_nonneg_right hz1 (norm_nonneg _)
            _ ≤ (C + 1) * ‖x.2 - z.2‖ :=
              mul_le_mul_of_nonneg_right (show C ≤ C + 1 by linarith) (norm_nonneg _)
        exact add_le_add hmul1 hmul2
      _ = (C + 1) * (‖x.1 - z.1‖ + ‖x.2 - z.2‖) := by ring
      _ ≤ (C + 1) * (2 * ‖x - z‖) := mul_le_mul_of_nonneg_left hdx hD
      _ = 2 * (C + 1) * ‖x - z‖ := by ring
  · calc
      ‖x.1 / 2 - z.1 / 2‖ = ‖(x.1 - z.1) / 2‖ := by congr 1; ring
      _ = ‖x.1 - z.1‖ / 2 := by
        rw [norm_div, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      _ ≤ ‖x - z‖ := by
        apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
        nlinarith [hdx1, norm_nonneg (x - z)]
      _ ≤ 2 * (C + 1) * ‖x - z‖ := by nlinarith [norm_nonneg (x - z)]

private theorem upper_parameters_euler_with_reference_bound
    {a b t R C : ℝ} {n : ℕ}
    (ha : 0 < a) (ht : 0 ≤ t) (hC : 0 ≤ C) (hR : 0 < R)
    (hv : ∀ s ∈ Set.Icc 0 t, 0 < geometricV a b s)
    (href : ∀ s ∈ Set.Icc 0 t, ‖geometricReference a b s‖ ≤ C)
    (hn : (n : ℝ) / R ≤ t)
    (hDR : (C + 1) / R ≤ 1) (hQR : Real.exp (2 * (C + 1) * t) *
      (t * ((C + 1) ^ 3 / R + (C ^ 3 + C ^ 2) / R)) < 1) :
    ∀ i ≤ n, ‖upperParams R (a, b) i - geometricReference a b ((i : ℝ) / R)‖ ≤
      Real.exp (2 * (C + 1) * t) *
        (t * ((C + 1) ^ 3 / R + (C ^ 3 + C ^ 2) / R)) := by
  let D := C + 1
  let K := 2 * D
  let M := C ^ 3 + C ^ 2
  apply geometric_euler_of_bounds (a := a) (b := b) (t := t) (R := R)
    (M := M) (K := K) (ρ := 1) (η := D ^ 3) (n := n)
    (y := upperParams R (a, b)) (F := upperMap R)
    (G := fun s => (geometricA a b s * geometricB a b s ^ 2 + geometricA a b s ^ 2 / 2,
      geometricA a b s * geometricB a b s / 2))
  · exact ha
  · exact ht
  · exact hR
  · exact hv
  · intro s hs
    exact (hasDerivAt_geometricDriftAlong (ne_of_gt (hv s hs))).hasDerivWithinAt
  · intro s hs
    have hrefC := href s hs
    have hA : |geometricA a b s| ≤ C := (norm_fst_le _).trans hrefC
    have hB : |geometricB a b s| ≤ C := (norm_snd_le _).trans hrefC
    have hA2 : |geometricA a b s * geometricB a b s ^ 2 +
        geometricA a b s ^ 2 / 2| ≤ M := by
      calc
        _ ≤ |geometricA a b s * geometricB a b s ^ 2| +
            |geometricA a b s ^ 2 / 2| := abs_add_le _ _
        _ = |geometricA a b s| * |geometricB a b s ^ 2| +
            |geometricA a b s ^ 2| / 2 := by
          rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
        _ ≤ C * C ^ 2 + C ^ 2 / 2 := by
          apply add_le_add
          · have hBsq : |geometricB a b s| ^ 2 ≤ C ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hB 2
            simpa only [abs_pow] using mul_le_mul hA hBsq (sq_nonneg _) hC
          · simpa only [abs_pow] using
              div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hA 2) (by norm_num)
        _ ≤ M := by
          dsimp [M]
          nlinarith [sq_nonneg C, hC]
    have hB2 : |geometricA a b s * geometricB a b s / 2| ≤ M := by
      calc
        _ = |geometricA a b s * geometricB a b s| / 2 := by
          rw [abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
        _ = |geometricA a b s| * |geometricB a b s| / 2 := by rw [abs_mul]
        _ ≤ C * C / 2 := by
          exact div_le_div_of_nonneg_right (mul_le_mul hA hB (abs_nonneg _) hC) (by norm_num)
        _ ≤ M := by
          dsimp [M]
          nlinarith [sq_nonneg C, hC]
    exact max_le (by simpa only [Real.norm_eq_abs] using hA2)
      (by simpa only [Real.norm_eq_abs] using hB2)
  · intro s hs x hx
    have hrefC := href s hs
    have hx1 := geometricDrift_lipschitz_of_bounds hC (D := C + 1) rfl hrefC hx s
    dsimp [K]
    apply hx1
  · rfl
  · exact fun i => upperParams_succ R (a, b) i
  · intro s hs x hx
    have hrefC := href s hs
    have hx1 : |x.1| ≤ D := by
      have h := norm_fst_le (x - geometricReference a b s)
      have hzC := norm_fst_le (geometricReference a b s)
      have hxc : |x.1 - geometricA a b s| ≤ 1 := h.trans hx
      have hzle : |geometricA a b s| ≤ C := (norm_fst_le _).trans hrefC
      calc
        |x.1| = |(x.1 - geometricA a b s) + geometricA a b s| := by congr 1; ring
        _ ≤ |x.1 - geometricA a b s| + |geometricA a b s| := abs_add_le _ _
        _ ≤ 1 + C := add_le_add hxc hzle
        _ = D := by dsimp [D]; ring
    have hx2 : |x.2| ≤ D := by
      have h := norm_snd_le (x - geometricReference a b s)
      have hzC := norm_snd_le (geometricReference a b s)
      have hxc : |x.2 - geometricB a b s| ≤ 1 := h.trans hx
      have hzle : |geometricB a b s| ≤ C := (norm_snd_le _).trans hrefC
      calc
        |x.2| = |(x.2 - geometricB a b s) + geometricB a b s| := by congr 1; ring
        _ ≤ |x.2 - geometricB a b s| + |geometricB a b s| := abs_add_le _ _
        _ ≤ 1 + C := add_le_add hxc hzle
        _ = D := by dsimp [D]; ring
    exact upperMap_defect_bound hR (by dsimp [D]; positivity) hDR hx1 hx2
  · positivity
  · dsimp [K]; positivity
  · norm_num
  · positivity
  · exact hn
  · exact hQR

theorem upper_parameters_euler {a b t : ℝ} (ha : 0 < a) (ht : 0 ≤ t)
    (hv : ∀ s ∈ Set.Icc 0 t, 0 < geometricV a b s) :
    ∃ C R0 Q : ℝ, 0 ≤ Q ∧ 0 < R0 ∧ ∀ R ≥ R0, ∀ n : ℕ, (n : ℝ) / R ≤ t →
      ‖upperParams R (a, b) n - geometricReference a b ((n : ℝ) / R)‖ ≤ Q / R := by
  have hcont : ContinuousOn (geometricReference a b) (Set.Icc 0 t) := by
    intro s hs
    exact (hasDerivAt_geometricReference (ne_of_gt (hv s hs))).continuousAt.continuousWithinAt
  have hb := (isCompact_Icc.image_of_continuousOn hcont).isBounded
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
  have href : ∀ s ∈ Set.Icc 0 t, ‖geometricReference a b s‖ ≤ C := by
    intro s hs
    exact hC (geometricReference a b s) ⟨s, hs, rfl⟩
  have hs0 : (0 : ℝ) ∈ Set.Icc 0 t := ⟨le_rfl, ht⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (href 0 hs0)
  let D := C + 1
  let Q0 := Real.exp (2 * D * t) * (t * (D ^ 3 + C ^ 3 + C ^ 2))
  let R0 := D + Q0 + 1
  refine ⟨C, R0, Q0 + 1, by dsimp [Q0]; positivity, ?_, ?_⟩
  · dsimp [R0, Q0, D]
    positivity
  intro R hR0 n hn
  have hD : 0 < D := by dsimp [D]; positivity
  have hQ0 : 0 ≤ Q0 := by dsimp [Q0]; positivity
  have hR : 0 < R := lt_of_lt_of_le (by dsimp [R0, Q0, D] at hR0; positivity) hR0
  have hQR : Q0 < R := by
    dsimp [R0] at hR0
    linarith
  have hDR : D / R ≤ 1 := by
    apply (div_le_one hR).mpr
    dsimp [R0] at hR0
    linarith
  have heq : Real.exp (2 * (C + 1) * t) *
      (t * ((C + 1) ^ 3 / R + (C ^ 3 + C ^ 2) / R)) = Q0 / R := by
    dsimp [Q0, D]
    ring
  have hEuler := upper_parameters_euler_with_reference_bound ha ht hC0 hR hv href hn hDR (by
    rw [heq]
    exact (div_lt_one hR).mpr hQR)
  have hbound := hEuler n le_rfl
  have hle : Q0 / R ≤ (Q0 + 1) / R := by
    apply div_le_div_of_nonneg_right _ hR.le
    linarith
  rw [heq] at hbound
  exact hbound.trans hle

private theorem lower_parameters_euler_with_reference_bound
    {a b t R c C : ℝ} {n : ℕ}
    (ha : 0 < a) (ht : 0 ≤ t) (hC : 0 ≤ C) (hR : 0 < R)
    (hv : ∀ s ∈ Set.Icc 0 t, 0 < geometricV a b s)
    (href : ∀ s ∈ Set.Icc 0 t, ‖geometricReference a b s‖ ≤ C)
    (hn : (n : ℝ) / R ≤ t) (hDR : (C + 1) / R ≤ 1)
    (hcR : |c| / R ^ 2 ≤ 1)
    (hQR : Real.exp (2 * (C + 1) * t) *
      (t * (((C + 1) ^ 3 + 2 * (C + 1) * Real.exp (C + 1) * |c|) / R +
        (C ^ 3 + C ^ 2) / R)) < 1) :
    ∀ i ≤ n, ‖lowerParams R c (a, b) i - geometricReference a b ((i : ℝ) / R)‖ ≤
      Real.exp (2 * (C + 1) * t) *
        (t * (((C + 1) ^ 3 + 2 * (C + 1) * Real.exp (C + 1) * |c|) / R +
          (C ^ 3 + C ^ 2) / R)) := by
  let D := C + 1
  let K := 2 * D
  let M := C ^ 3 + C ^ 2
  apply geometric_euler_of_bounds (a := a) (b := b) (t := t) (R := R)
    (M := M) (K := K) (ρ := 1)
    (η := D ^ 3 + 2 * D * Real.exp D * |c|) (n := n)
    (y := lowerParams R c (a, b)) (F := lowerMap R c)
    (G := fun s => (geometricA a b s * geometricB a b s ^ 2 + geometricA a b s ^ 2 / 2,
      geometricA a b s * geometricB a b s / 2))
  · exact ha
  · exact ht
  · exact hR
  · exact hv
  · intro s hs
    exact (hasDerivAt_geometricDriftAlong (ne_of_gt (hv s hs))).hasDerivWithinAt
  · intro s hs
    have hrefC := href s hs
    have hA : |geometricA a b s| ≤ C := (norm_fst_le _).trans hrefC
    have hB : |geometricB a b s| ≤ C := (norm_snd_le _).trans hrefC
    have hA2 : |geometricA a b s * geometricB a b s ^ 2 +
        geometricA a b s ^ 2 / 2| ≤ M := by
      calc
        _ ≤ |geometricA a b s * geometricB a b s ^ 2| +
            |geometricA a b s ^ 2 / 2| := abs_add_le _ _
        _ = |geometricA a b s| * |geometricB a b s ^ 2| +
            |geometricA a b s ^ 2| / 2 := by
          rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
        _ ≤ C * C ^ 2 + C ^ 2 / 2 := by
          apply add_le_add
          · have hBsq : |geometricB a b s| ^ 2 ≤ C ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hB 2
            simpa only [abs_pow] using mul_le_mul hA hBsq (sq_nonneg _) hC
          · simpa only [abs_pow] using
              div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hA 2) (by norm_num)
        _ ≤ M := by
          dsimp [M]
          nlinarith [sq_nonneg C, hC]
    have hB2 : |geometricA a b s * geometricB a b s / 2| ≤ M := by
      calc
        _ = |geometricA a b s * geometricB a b s| / 2 := by
          rw [abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
        _ = |geometricA a b s| * |geometricB a b s| / 2 := by rw [abs_mul]
        _ ≤ C * C / 2 := by
          exact div_le_div_of_nonneg_right (mul_le_mul hA hB (abs_nonneg _) hC) (by norm_num)
        _ ≤ M := by
          dsimp [M]
          nlinarith [sq_nonneg C, hC]
    exact max_le (by simpa only [Real.norm_eq_abs] using hA2)
      (by simpa only [Real.norm_eq_abs] using hB2)
  · intro s hs x hx
    have hrefC := href s hs
    have hx1 := geometricDrift_lipschitz_of_bounds hC (D := C + 1) rfl hrefC hx s
    dsimp [K]
    apply hx1
  · rfl
  · exact fun i => lowerParams_succ R c (a, b) i
  · intro s hs x hx
    have hrefC := href s hs
    have hx1 : |x.1| ≤ D := by
      have h := norm_fst_le (x - geometricReference a b s)
      have hxc : |x.1 - geometricA a b s| ≤ 1 := h.trans hx
      have hzle : |geometricA a b s| ≤ C := (norm_fst_le _).trans hrefC
      calc
        |x.1| = |(x.1 - geometricA a b s) + geometricA a b s| := by congr 1; ring
        _ ≤ |x.1 - geometricA a b s| + |geometricA a b s| := abs_add_le _ _
        _ ≤ 1 + C := add_le_add hxc hzle
        _ = D := by dsimp [D]; ring
    have hx2 : |x.2| ≤ D := by
      have h := norm_snd_le (x - geometricReference a b s)
      have hxc : |x.2 - geometricB a b s| ≤ 1 := h.trans hx
      have hzle : |geometricB a b s| ≤ C := (norm_snd_le _).trans hrefC
      calc
        |x.2| = |(x.2 - geometricB a b s) + geometricB a b s| := by congr 1; ring
        _ ≤ |x.2 - geometricB a b s| + |geometricB a b s| := abs_add_le _ _
        _ ≤ 1 + C := add_le_add hxc hzle
        _ = D := by dsimp [D]; ring
    exact lowerMap_defect_bound hR (by dsimp [D]; linarith) hDR hcR hx1 hx2
  · positivity
  · dsimp [K]; positivity
  · norm_num
  · positivity
  · exact hn
  · exact hQR

/-- The penalized lower parameters are an Euler approximation of the same explicit flow. -/
theorem lower_parameters_euler {a b t : ℝ} (ha : 0 < a) (ht : 0 ≤ t)
    (hv : ∀ s ∈ Set.Icc 0 t, 0 < geometricV a b s) (c : ℝ) :
    ∃ C R0 Q : ℝ, 0 ≤ Q ∧ 0 < R0 ∧ ∀ R ≥ R0, ∀ n : ℕ, (n : ℝ) / R ≤ t →
      ‖lowerParams R c (a, b) n - geometricReference a b ((n : ℝ) / R)‖ ≤ Q / R := by
  have hcont : ContinuousOn (geometricReference a b) (Set.Icc 0 t) := by
    intro s hs
    exact (hasDerivAt_geometricReference (ne_of_gt (hv s hs))).continuousAt.continuousWithinAt
  have hb := (isCompact_Icc.image_of_continuousOn hcont).isBounded
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
  have href : ∀ s ∈ Set.Icc 0 t, ‖geometricReference a b s‖ ≤ C := by
    intro s hs
    exact hC (geometricReference a b s) ⟨s, hs, rfl⟩
  have hs0 : (0 : ℝ) ∈ Set.Icc 0 t := ⟨le_rfl, ht⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (href 0 hs0)
  let D := C + 1
  let Q0 := Real.exp (2 * D * t) *
    (t * (D ^ 3 + 2 * D * Real.exp D * |c| + C ^ 3 + C ^ 2))
  let R0 := D + Q0 + |c| + 1
  refine ⟨C, R0, Q0 + 1, by dsimp [Q0]; positivity, ?_, ?_⟩
  · dsimp [R0, Q0, D]
    positivity
  intro R hR0 n hn
  have hD : 0 < D := by dsimp [D]; positivity
  have hQ0 : 0 ≤ Q0 := by dsimp [Q0]; positivity
  have hR : 0 < R := lt_of_lt_of_le (by dsimp [R0, Q0, D] at hR0; positivity) hR0
  have hR1 : 1 ≤ R := by
    dsimp [R0] at hR0
    linarith [abs_nonneg c, hD.le, hQ0]
  have hQR : Q0 < R := by
    dsimp [R0] at hR0
    linarith [abs_nonneg c, hD]
  have hDR : D / R ≤ 1 := by
    apply (div_le_one hR).mpr
    dsimp [R0] at hR0
    linarith [abs_nonneg c, hQ0]
  have hcR : |c| / R ^ 2 ≤ 1 := by
    have hc : |c| ≤ R := by
      dsimp [R0] at hR0
      linarith [hD.le, hQ0]
    calc
      |c| / R ^ 2 ≤ R / R ^ 2 := div_le_div_of_nonneg_right hc (sq_nonneg R)
      _ = 1 / R := by field_simp
      _ ≤ 1 := (div_le_one hR).mpr hR1
  have heq : Real.exp (2 * (C + 1) * t) *
      (t * (((C + 1) ^ 3 + 2 * (C + 1) * Real.exp (C + 1) * |c|) / R +
        (C ^ 3 + C ^ 2) / R)) = Q0 / R := by
    dsimp [Q0, D]
    ring
  have hEuler := lower_parameters_euler_with_reference_bound ha ht hC0 hR hv href hn hDR hcR (by
    rw [heq]
    exact (div_lt_one hR).mpr hQR)
  have hbound := hEuler n le_rfl
  have hle : Q0 / R ≤ (Q0 + 1) / R := by
    apply div_le_div_of_nonneg_right _ hR.le
    linarith
  rw [heq] at hbound
  exact hbound.trans hle

private lemma succ_mass_le_of_upper_bound {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    {R a b : ℝ} (hR : 0 < R) (ha : 0 ≤ a) (n : ℕ)
    (hbound : ∀ k, R ^ 2 * iteratedCoeff m μ n k ≤
      a * Real.exp (b * (k / R))) {r : ℝ} (hr : 0 < r)
    (hexp : Real.exp (b / R - Real.log m) ≤ r) (k : ℕ) :
    ((iteratedLaw m μ n) (k + 1)).toReal ≤
      (a / (((m : ℝ) - 1) * R ^ 2)) * r ^ (k + 1) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hβ : (0 : ℝ) < (m : ℝ) - 1 := by
    have hm' : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    linarith
  have hb := hbound (k + 1)
  change R ^ 2 * tiltedCoeff m (iteratedLaw m μ n) (k + 1) ≤
    a * Real.exp (b * (((k + 1 : ℕ) : ℝ) / R)) at hb
  rw [tiltedCoeff_of_ne_zero _ _ (by omega : k + 1 ≠ 0)] at hb
  have hden : (0 : ℝ) < R ^ 2 * ((m : ℝ) - 1) * (m : ℝ) ^ (k + 1) := by
    positivity
  have hdiv : ((iteratedLaw m μ n) (k + 1)).toReal ≤
      (a * Real.exp (b * (((k + 1 : ℕ) : ℝ) / R))) /
        (R ^ 2 * ((m : ℝ) - 1) * (m : ℝ) ^ (k + 1)) := by
    apply (le_div_iff₀ hden).2
    convert hb using 1 <;> ring
  have hmexp : Real.exp (((k + 1 : ℕ) : ℝ) * Real.log m) = (m : ℝ) ^ (k + 1) := by
    rw [Real.exp_nat_mul, Real.exp_log hmpos]
  have hpow : Real.exp (b / R - Real.log m) ^ (k + 1) =
      Real.exp (b * (((k + 1 : ℕ) : ℝ) / R)) / (m : ℝ) ^ (k + 1) := by
    rw [← Real.exp_nat_mul, mul_sub, Real.exp_sub, hmexp]
    congr 2
    push_cast
    ring
  calc
    ((iteratedLaw m μ n) (k + 1)).toReal ≤
        (a * Real.exp (b * (((k + 1 : ℕ) : ℝ) / R))) /
          (R ^ 2 * ((m : ℝ) - 1) * (m : ℝ) ^ (k + 1)) := hdiv
    _ = (a / (((m : ℝ) - 1) * R ^ 2)) *
        Real.exp (b / R - Real.log m) ^ (k + 1) := by
      rw [hpow]
      field_simp [hR.ne', hβ.ne']
      <;> ring
    _ ≤ (a / (((m : ℝ) - 1) * R ^ 2)) * r ^ (k + 1) := by
      apply mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.exp_nonneg _) hexp (k + 1))
      positivity

private lemma upper_observables_of_exponential {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    {R a b r : ℝ} (hR : 0 < R) (ha : 0 ≤ a) (hr0 : 0 < r) (hr1 : r < 1)
    (hexp : Real.exp (b / R - Real.log m) ≤ r) (n : ℕ)
    (hbound : ∀ k, R ^ 2 * iteratedCoeff m μ n k ≤
      a * Real.exp (b * (k / R))) :
    Summable (pmfMeanTerm (iteratedLaw m μ n)) ∧
      1 - iteratedZero m μ n ≤ (a / ((m : ℝ) - 1)) * (r / (1 - r)) / R ^ 2 ∧
      pmfMean (iteratedLaw m μ n) ≤
        (a / ((m : ℝ) - 1)) * (r / (1 - r) ^ 2) / R ^ 2 := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hβ : (0 : ℝ) < (m : ℝ) - 1 := by
    have hm' : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    linarith
  let c := a / (((m : ℝ) - 1) * R ^ 2)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hsucc : ∀ k, ((iteratedLaw m μ n) (k + 1)).toReal ≤ c * r ^ (k + 1) := by
    intro k
    exact succ_mass_le_of_upper_bound hm μ hR ha n hbound hr0 hexp k
  have hgeom : Summable (fun k : ℕ => r ^ k) := summable_geometric_of_lt_one hr0.le hr1
  have hmajorSucc : Summable (fun k : ℕ => c * r ^ (k + 1)) :=
    ((summable_nat_add_iff 1).mpr hgeom).mul_left c
  have hmassSucc : Summable (fun k : ℕ => ((iteratedLaw m μ n) (k + 1)).toReal) :=
    Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) hsucc hmajorSucc
  have hmass : 1 - iteratedZero m μ n = ∑' k : ℕ, ((iteratedLaw m μ n) (k + 1)).toReal := by
    rw [iteratedZero]
    exact (tsum_mass_succ (iteratedLaw m μ n)).symm
  have hsumSucc : (∑' k : ℕ, r ^ (k + 1)) = r / (1 - r) := by
    have hg := hgeom.tsum_eq_zero_add
    rw [tsum_geometric_of_lt_one hr0.le hr1] at hg
    have hshift : (∑' k : ℕ, r ^ (k + 1)) = (1 - r)⁻¹ - 1 := by
      linarith
    rw [hshift]
    field_simp
    ring
  have hsurvival : 1 - iteratedZero m μ n ≤ c * (r / (1 - r)) := by
    rw [hmass]
    calc
      (∑' k : ℕ, ((iteratedLaw m μ n) (k + 1)).toReal) ≤
          ∑' k : ℕ, c * r ^ (k + 1) := hmassSucc.tsum_le_tsum hsucc hmajorSucc
      _ = c * ∑' k : ℕ, r ^ (k + 1) := tsum_mul_left
      _ = c * (r / (1 - r)) := by rw [hsumSucc]
  have hrnorm : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hr0]
    exact hr1
  have hweighted : Summable (fun k : ℕ => (k : ℝ) * r ^ k) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hrnorm).summable
  have hmajorMean : Summable (fun k : ℕ => c * ((k : ℝ) * r ^ k)) := hweighted.mul_left c
  have hpointMean : ∀ k : ℕ, (k : ℝ) * ((iteratedLaw m μ n) k).toReal ≤
      c * ((k : ℝ) * r ^ k) := by
    intro k
    cases k with
    | zero => simp
    | succ k =>
      have hk := hsucc k
      have hmul := mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (k + 1))
      convert hmul using 1 <;> push_cast <;> ring
  have hmeanSummable : Summable (pmfMeanTerm (iteratedLaw m μ n)) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
      hpointMean hmajorMean
  refine ⟨hmeanSummable, ?_, ?_⟩
  · convert hsurvival using 1
    dsimp [c]
    field_simp [hβ.ne']
    <;> ring
  · calc
      pmfMean (iteratedLaw m μ n) ≤ ∑' k : ℕ, c * ((k : ℝ) * r ^ k) :=
        hmeanSummable.tsum_le_tsum hpointMean hmajorMean
      _ = c * ∑' k : ℕ, (k : ℝ) * r ^ k := tsum_mul_left
      _ = c * (r / (1 - r) ^ 2) := by
        rw [tsum_coe_mul_geometric_of_norm_lt_one hrnorm]
      _ = (a / ((m : ℝ) - 1)) * (r / (1 - r) ^ 2) / R ^ 2 := by
        dsimp [c]
        field_simp [hβ.ne']
        <;> ring

private theorem upper_survival_mean_uniform {m : ℕ} (hm : 2 ≤ m)
    {a b t : ℝ} (ha : 0 < a) (ht : 0 ≤ t)
    (hv : ∀ s ∈ Set.Icc 0 t, 0 < geometricV a b s) :
    ∃ R0 Qs Qm : ℝ, 0 < R0 ∧ 0 ≤ Qs ∧ 0 ≤ Qm ∧
      ∀ R ≥ R0, ∀ μ : PMF ℕ,
        (∀ k, R ^ 2 * tiltedCoeff m μ k ≤ a * Real.exp (b * (k / R))) →
        ∀ n : ℕ, (n : ℝ) / R ≤ t →
          Summable (pmfMeanTerm (iteratedLaw m μ n)) ∧
            1 - iteratedZero m μ n ≤ Qs / R ^ 2 ∧
            pmfMean (iteratedLaw m μ n) ≤ Qm / R ^ 2 := by
  obtain ⟨Ce, Re, Q, hQ, hRe, hEuler⟩ := upper_parameters_euler ha ht hv
  have hcont : ContinuousOn (geometricReference a b) (Set.Icc 0 t) := by
    intro s hs
    exact (hasDerivAt_geometricReference (ne_of_gt (hv s hs))).continuousAt.continuousWithinAt
  have hbdd := (isCompact_Icc.image_of_continuousOn hcont).isBounded
  obtain ⟨Cr, hCr⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have href : ∀ s ∈ Set.Icc 0 t, ‖geometricReference a b s‖ ≤ Cr := by
    intro s hs
    exact hCr (geometricReference a b s) ⟨s, hs, rfl⟩
  have hs0 : (0 : ℝ) ∈ Set.Icc 0 t := ⟨le_rfl, ht⟩
  have hCr0 : 0 ≤ Cr := (norm_nonneg _).trans (href 0 hs0)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hβ : (0 : ℝ) < (m : ℝ) - 1 := by
    have hm' : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    linarith
  have hlog : 0 < Real.log m := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  let D := Cr + Q + 1
  let r := Real.exp (-Real.log m / 2)
  let R0 := Re + 1 + 2 * D / Real.log m
  let Qs := (D / ((m : ℝ) - 1)) * (r / (1 - r))
  let Qm := (D / ((m : ℝ) - 1)) * (r / (1 - r) ^ 2)
  have hD : 0 < D := by dsimp [D]; positivity
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    dsimp [r]
    apply Real.exp_lt_one_iff.mpr
    linarith
  refine ⟨R0, Qs, Qm, ?_, ?_, ?_, ?_⟩
  · dsimp [R0]
    positivity
  · dsimp [Qs]
    positivity
  · dsimp [Qm]
    positivity
  intro R hR0 μ hinit n hn
  have hReR : Re ≤ R := by
    dsimp [R0] at hR0
    have : 0 ≤ 2 * D / Real.log m := by positivity
    linarith
  have hR1 : 1 ≤ R := by
    dsimp [R0] at hR0
    have : 0 ≤ 2 * D / Real.log m := by positivity
    linarith [hRe.le]
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hscale : 2 * D / Real.log m ≤ R := by
    dsimp [R0] at hR0
    linarith [hRe.le]
  let p := upperParams R (a, b) n
  let z := geometricReference a b ((n : ℝ) / R)
  have hs : (n : ℝ) / R ∈ Set.Icc 0 t := ⟨by positivity, hn⟩
  have hzn : ‖z‖ ≤ Cr := href _ hs
  have hQR : Q / R ≤ Q := div_le_self hQ hR1
  have herr : ‖p - z‖ ≤ Q / R := hEuler R hReR n hn
  have hp1 : |p.1| ≤ D := by
    have he := (norm_fst_le (p - z)).trans herr
    have hz := (norm_fst_le z).trans hzn
    calc
      |p.1| = |(p.1 - z.1) + z.1| := by congr 1; ring
      _ ≤ |p.1 - z.1| + |z.1| := abs_add_le _ _
      _ ≤ Q / R + Cr := add_le_add he hz
      _ ≤ D := by dsimp [D]; linarith
  have hp2 : |p.2| ≤ D := by
    have he := (norm_snd_le (p - z)).trans herr
    have hz := (norm_snd_le z).trans hzn
    calc
      |p.2| = |(p.2 - z.2) + z.2| := by congr 1; ring
      _ ≤ |p.2 - z.2| + |z.2| := abs_add_le _ _
      _ ≤ Q / R + Cr := add_le_add he hz
      _ ≤ D := by dsimp [D]; linarith
  have hbhalf : p.2 / R ≤ Real.log m / 2 := by
    calc
      p.2 / R ≤ D / R := div_le_div_of_nonneg_right ((le_abs_self _).trans hp2) hR.le
      _ ≤ Real.log m / 2 := by
        apply (div_le_iff₀ hR).mpr
        have hs' := (div_le_iff₀ hlog).mp hscale
        nlinarith
  have hexp : Real.exp (p.2 / R - Real.log m) ≤ r := by
    apply Real.exp_le_exp.mpr
    linarith
  have hbound : ∀ k, R ^ 2 * iteratedCoeff m μ n k ≤
      D * Real.exp (p.2 * (k / R)) := by
    intro k
    have hk := upper_parameters_propagate hm μ hR ha hinit n k
    change R ^ 2 * iteratedCoeff m μ n k ≤
      p.1 * Real.exp (p.2 * (k / R)) at hk
    exact hk.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hp1)
      (Real.exp_nonneg _))
  have hobs := upper_observables_of_exponential hm μ hR hD.le hr0 hr1 hexp n hbound
  exact ⟨hobs.1, hobs.2.1, hobs.2.2⟩

/-- Uniform survival and first-moment bounds along the global upper barrier. -/
theorem upper_survival_mean {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    {a b t : ℝ} (ha : 0 < a) (ht : 0 ≤ t)
    (hv : ∀ s ∈ Set.Icc 0 t, 0 < geometricV a b s) :
    ∃ R0 Qs Qm : ℝ, 0 < R0 ∧ 0 ≤ Qs ∧ 0 ≤ Qm ∧
      ∀ R ≥ R0, (∀ k, R ^ 2 * tiltedCoeff m μ k ≤ a * Real.exp (b * (k / R))) →
        ∀ n : ℕ, (n : ℝ) / R ≤ t →
          Summable (pmfMeanTerm (iteratedLaw m μ n)) ∧
            1 - iteratedZero m μ n ≤ Qs / R ^ 2 ∧
            pmfMean (iteratedLaw m μ n) ≤ Qm / R ^ 2 := by
  obtain ⟨R0, Qs, Qm, hR0, hQs, hQm, h⟩ := upper_survival_mean_uniform hm ha ht hv
  exact ⟨R0, Qs, Qm, hR0, hQs, hQm, fun R hR => h R hR μ⟩

private lemma abs_exp_sub_exp_le {u v E : ℝ}
    (hmax : max u v ≤ E) (huv : |u - v| ≤ 1) :
    |Real.exp u - Real.exp v| ≤ 2 * Real.exp E * |u - v| := by
  rcases le_total v u with hvu | huv'
  · have hvE : v ≤ E := (le_max_right u v).trans hmax
    have hid : Real.exp u - Real.exp v = Real.exp v * (Real.exp (u - v) - 1) := by
      rw [Real.exp_sub]
      field_simp [Real.exp_ne_zero]
    calc
      |Real.exp u - Real.exp v| = Real.exp v * |Real.exp (u - v) - 1| := by
        rw [hid, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      _ ≤ Real.exp E * (2 * |u - v|) :=
        mul_le_mul (Real.exp_le_exp.mpr hvE) (Real.abs_exp_sub_one_le huv)
          (abs_nonneg _) (Real.exp_nonneg _)
      _ = 2 * Real.exp E * |u - v| := by ring
  · have huE : u ≤ E := (le_max_left u v).trans hmax
    have hdiff : |v - u| ≤ 1 := by simpa only [abs_sub_comm] using huv
    have hid : Real.exp v - Real.exp u = Real.exp u * (Real.exp (v - u) - 1) := by
      rw [Real.exp_sub]
      field_simp [Real.exp_ne_zero]
    rw [abs_sub_comm]
    calc
      |Real.exp v - Real.exp u| = Real.exp u * |Real.exp (v - u) - 1| := by
        rw [hid, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      _ ≤ Real.exp E * (2 * |v - u|) :=
        mul_le_mul (Real.exp_le_exp.mpr huE) (Real.abs_exp_sub_one_le hdiff)
          (abs_nonneg _) (Real.exp_nonneg _)
      _ = 2 * Real.exp E * |u - v| := by rw [abs_sub_comm]; ring

private lemma profile_approx_of_bounds {An A Bn B q D L x : ℝ}
    (hAn0 : 0 ≤ An) (hA0 : 0 ≤ A) (hq : 0 ≤ q) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hAnD : |An| ≤ D) (hAD : |A| ≤ D) (hBnD : |Bn| ≤ D) (hBD : |B| ≤ D)
    (herrA : |An - A| ≤ q) (herrB : |Bn - B| ≤ q)
    (hx0 : 0 ≤ x) (hxL : x ≤ L) (hqL : q * L ≤ 1) :
    |An * Real.exp (Bn * x) - A * Real.exp (B * x)| ≤
      q * (Real.exp (D * L) * (1 + 2 * D * L)) := by
  have hxabs : |x| ≤ L := by rwa [abs_of_nonneg hx0]
  have huBn : |Bn * x| ≤ D * L := by
    rw [abs_mul]
    exact mul_le_mul hBnD hxabs (abs_nonneg _) hD
  have huB : |B * x| ≤ D * L := by
    rw [abs_mul]
    exact mul_le_mul hBD hxabs (abs_nonneg _) hD
  have hdiff : |Bn * x - B * x| ≤ q * L := by
    calc
      |Bn * x - B * x| = |(Bn - B) * x| := by congr 1; ring
      _ = |Bn - B| * |x| := abs_mul _ _
      _ ≤ q * L := mul_le_mul herrB hxabs (abs_nonneg _) hq
  have hexp := abs_exp_sub_exp_le (u := Bn * x) (v := B * x) (E := D * L)
    (max_le ((le_abs_self _).trans huBn) ((le_abs_self _).trans huB)) (hdiff.trans hqL)
  have hexp' : |Real.exp (Bn * x) - Real.exp (B * x)| ≤
      2 * Real.exp (D * L) * (q * L) :=
    hexp.trans (mul_le_mul_of_nonneg_left hdiff (by positivity))
  have hE : Real.exp (Bn * x) ≤ Real.exp (D * L) :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans huBn)
  calc
    |An * Real.exp (Bn * x) - A * Real.exp (B * x)| =
        |(An - A) * Real.exp (Bn * x) +
          A * (Real.exp (Bn * x) - Real.exp (B * x))| := by congr 1; ring
    _ ≤ |(An - A) * Real.exp (Bn * x)| +
        |A * (Real.exp (Bn * x) - Real.exp (B * x))| := abs_add_le _ _
    _ = |An - A| * Real.exp (Bn * x) +
        |A| * |Real.exp (Bn * x) - Real.exp (B * x)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    _ ≤ q * Real.exp (D * L) + D * (2 * Real.exp (D * L) * (q * L)) := by
      apply add_le_add
      · exact mul_le_mul herrA hE (Real.exp_nonneg _) hq
      · exact mul_le_mul hAD hexp' (abs_nonneg _) hD
    _ = q * (Real.exp (D * L) * (1 + 2 * D * L)) := by ring

/-- Uniform bounds for the reference and the upper Euler parameters. -/
theorem upper_parameters_bounded {a b t : ℝ} (ha : 0 < a) (ht : 0 ≤ t)
    (hv : ∀ s ∈ Set.Icc 0 t, 0 < geometricV a b s) :
    ∃ D R0 : ℝ, 0 ≤ D ∧ 0 < R0 ∧
      (∀ s ∈ Set.Icc 0 t, ‖geometricReference a b s‖ ≤ D) ∧
      ∀ R ≥ R0, ∀ n : ℕ, (n : ℝ) / R ≤ t →
        |(upperParams R (a, b) n).1| ≤ D ∧ |(upperParams R (a, b) n).2| ≤ D := by
  obtain ⟨Ce, Re, Q, hQ, hRe, hEuler⟩ := upper_parameters_euler ha ht hv
  have hcont : ContinuousOn (geometricReference a b) (Set.Icc 0 t) := by
    intro s hs
    exact (hasDerivAt_geometricReference (ne_of_gt (hv s hs))).continuousAt.continuousWithinAt
  have hbdd := (isCompact_Icc.image_of_continuousOn hcont).isBounded
  obtain ⟨Cr, hCr⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have href : ∀ s ∈ Set.Icc 0 t, ‖geometricReference a b s‖ ≤ Cr := by
    intro s hs
    exact hCr (geometricReference a b s) ⟨s, hs, rfl⟩
  let D := Cr + Q + 1
  have hs0 : (0 : ℝ) ∈ Set.Icc 0 t := ⟨le_rfl, ht⟩
  have hCr0 : 0 ≤ Cr := (norm_nonneg _).trans (href 0 hs0)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, Re + 1, hD.le, by positivity, ?_, ?_⟩
  · intro s hs
    exact (href s hs).trans (by dsimp [D]; linarith)
  intro R hR0 n hn
  have hReR : Re ≤ R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  let p := upperParams R (a, b) n
  let z := geometricReference a b ((n : ℝ) / R)
  have hs : (n : ℝ) / R ∈ Set.Icc 0 t := ⟨by positivity, hn⟩
  have hzn : ‖z‖ ≤ Cr := href _ hs
  have hQR : Q / R ≤ Q := div_le_self hQ hR1
  have herr : ‖p - z‖ ≤ Q / R := hEuler R hReR n hn
  constructor
  · have he := (norm_fst_le (p - z)).trans herr
    have hz := (norm_fst_le z).trans hzn
    calc
      |p.1| = |(p.1 - z.1) + z.1| := by congr 1; ring
      _ ≤ |p.1 - z.1| + |z.1| := abs_add_le _ _
      _ ≤ Q / R + Cr := add_le_add he hz
      _ ≤ D := by dsimp [D]; linarith
  · have he := (norm_snd_le (p - z)).trans herr
    have hz := (norm_snd_le z).trans hzn
    calc
      |p.2| = |(p.2 - z.2) + z.2| := by congr 1; ring
      _ ≤ |p.2 - z.2| + |z.2| := abs_add_le _ _
      _ ≤ Q / R + Cr := add_le_add he hz
      _ ≤ D := by dsimp [D]; linarith

private lemma convPow_two_succ_apply {f : ℕ → ℝ} (hf0 : f 0 = 0) (k : ℕ) :
    convPow f 2 (k + 1) = ∑ i ∈ Finset.range k, f (i + 1) * f (k - i) := by
  rw [convPow_succ]
  simp only [convPow_one]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  simp [hf0]

private lemma convPow_two_ge_exponential {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    {R a b L : ℝ} (hR : 0 < R) (ha : 0 < a) (n : ℕ)
    (hbound : ∀ j : ℕ, 1 ≤ j → (j : ℝ) + n ≤ L * R →
      a * Real.exp (b * (j / R)) ≤ R ^ 2 * iteratedCoeff m μ n j)
    {k : ℕ} (hk : (k : ℝ) + (n + 1 : ℕ) ≤ L * R) :
    (k : ℝ) * (a ^ 2 / R ^ 4) * Real.exp (b * (((k + 1 : ℕ) : ℝ) / R)) ≤
      convPow (iteratedCoeff m μ n) 2 (k + 1) := by
  have hj (j : ℕ) (hjk : j ≤ k) : (j : ℝ) + n ≤ L * R := by
    have hjkR : (j : ℝ) ≤ k := by exact_mod_cast hjk
    push_cast at hk ⊢
    linarith
  rw [convPow_two_succ_apply (iteratedCoeff_zero m μ n)]
  calc
    (k : ℝ) * (a ^ 2 / R ^ 4) * Real.exp (b * (((k + 1 : ℕ) : ℝ) / R)) =
        ∑ _i ∈ Finset.range k, (a ^ 2 / R ^ 4) *
          Real.exp (b * (((k + 1 : ℕ) : ℝ) / R)) := by simp; ring
    _ ≤ ∑ i ∈ Finset.range k, iteratedCoeff m μ n (i + 1) * iteratedCoeff m μ n (k - i) := by
      apply Finset.sum_le_sum
      intro i hi
      simp only [Finset.mem_range] at hi
      have hi1 : i + 1 ≤ k := by omega
      have hki : k - i ≤ k := by omega
      have hbi := hbound (i + 1) (by omega) (hj _ hi1)
      have hbj := hbound (k - i) (by omega) (hj _ hki)
      have hleft : 0 ≤ a * Real.exp (b * (((i + 1 : ℕ) : ℝ) / R)) :=
        mul_nonneg ha.le (Real.exp_nonneg _)
      have hleft' : 0 ≤ a * Real.exp (b * (((k - i : ℕ) : ℝ) / R)) :=
        mul_nonneg ha.le (Real.exp_nonneg _)
      have hupper : 0 ≤ R ^ 2 * iteratedCoeff m μ n (i + 1) :=
        mul_nonneg (sq_nonneg R) (iteratedCoeff_nonneg (by omega) μ n _)
      have hmul := mul_le_mul hbi hbj hleft' hupper
      have hsum : i + 1 + (k - i) = k + 1 := by omega
      have hexp : a * Real.exp (b * (((i + 1 : ℕ) : ℝ) / R)) *
          (a * Real.exp (b * (((k - i : ℕ) : ℝ) / R))) =
          a ^ 2 * Real.exp (b * (((k + 1 : ℕ) : ℝ) / R)) := by
        calc
          _ = a ^ 2 * (Real.exp (b * (((i + 1 : ℕ) : ℝ) / R)) *
              Real.exp (b * (((k - i : ℕ) : ℝ) / R))) := by ring
          _ = a ^ 2 * Real.exp (b * (((i + 1 : ℕ) : ℝ) / R) +
              b * (((k - i : ℕ) : ℝ) / R)) := by rw [← Real.exp_add]
          _ = a ^ 2 * Real.exp (b * (((k + 1 : ℕ) : ℝ) / R)) := by
            congr 2
            have hsumR : ((i + 1 : ℕ) : ℝ) + ((k - i : ℕ) : ℝ) = (k + 1 : ℕ) := by
              exact_mod_cast hsum
            rw [← hsumR]
            ring
      have hmul' : a ^ 2 * Real.exp (b * (((k + 1 : ℕ) : ℝ) / R)) ≤
          R ^ 4 * (iteratedCoeff m μ n (i + 1) * iteratedCoeff m μ n (k - i)) := by
        calc
          _ = a * Real.exp (b * (((i + 1 : ℕ) : ℝ) / R)) *
              (a * Real.exp (b * (((k - i : ℕ) : ℝ) / R))) := hexp.symm
          _ ≤ (R ^ 2 * iteratedCoeff m μ n (i + 1)) *
              (R ^ 2 * iteratedCoeff m μ n (k - i)) := hmul
          _ = R ^ 4 * (iteratedCoeff m μ n (i + 1) * iteratedCoeff m μ n (k - i)) := by ring
      rw [show a ^ 2 / R ^ 4 * Real.exp (b * (((k + 1 : ℕ) : ℝ) / R)) =
        (a ^ 2 * Real.exp (b * (((k + 1 : ℕ) : ℝ) / R))) / R ^ 4 by ring]
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < R ^ 4)).mpr
      convert hmul' using 1 <;> ring

private lemma lower_exponential_one_step {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    {R a b L : ℝ} (hR : 0 < R) (ha : 0 < a) (n : ℕ)
    (hbound : ∀ j : ℕ, 1 ≤ j → (j : ℝ) + n ≤ L * R →
      a * Real.exp (b * (j / R)) ≤ R ^ 2 * iteratedCoeff m μ n j)
    {k : ℕ} (hk : 1 ≤ k) (hcone : (k : ℝ) + (n + 1 : ℕ) ≤ L * R) :
    iteratedZero m μ n ^ (m - 1) * (a / R ^ 2) *
        Real.exp (b * (((k + 1 : ℕ) : ℝ) / R)) *
        (1 + a * k / (2 * R ^ 2)) ≤ iteratedCoeff m μ (n + 1) k := by
  let z := iteratedZero m μ n
  have hz0 : 0 ≤ z := iteratedZero_nonneg m μ n
  have hz1 : z ≤ 1 := iteratedZero_le_one m μ n
  have hR2 : (0 : ℝ) < R ^ 2 := sq_pos_of_pos hR
  have hcone' : ((k + 1 : ℕ) : ℝ) + n ≤ L * R := by
    push_cast at hcone ⊢
    linarith
  have hbi := hbound (k + 1) (by omega) hcone'
  have hbi' : a / R ^ 2 * Real.exp (b * (((k + 1 : ℕ) : ℝ) / R)) ≤
      iteratedCoeff m μ n (k + 1) := by
    rw [show a / R ^ 2 * Real.exp (b * (((k + 1 : ℕ) : ℝ) / R)) =
      (a * Real.exp (b * (((k + 1 : ℕ) : ℝ) / R))) / R ^ 2 by ring]
    apply (div_le_iff₀ hR2).mpr
    convert hbi using 1 <;> ring
  have hunary : z ^ (m - 1) * (a / R ^ 2) *
      Real.exp (b * (((k + 1 : ℕ) : ℝ) / R)) ≤
      z ^ (m - 1) * iteratedCoeff m μ n (k + 1) := by
    simpa only [mul_assoc] using
      (mul_le_mul_of_nonneg_left hbi' (pow_nonneg hz0 (m - 1)))
  have hconv := convPow_two_ge_exponential hm μ hR ha n hbound hcone
  have hpow : z ^ (m - 1) ≤ z ^ (m - 2) :=
    pow_le_pow_of_le_one hz0 hz1 (by omega : m - 2 ≤ m - 1)
  have hconv' : z ^ (m - 1) *
      ((k : ℝ) * (a ^ 2 / R ^ 4) * Real.exp (b * (((k + 1 : ℕ) : ℝ) / R))) ≤
      z ^ (m - 2) * convPow (iteratedCoeff m μ n) 2 (k + 1) := by
    calc
      _ ≤ z ^ (m - 1) * convPow (iteratedCoeff m μ n) 2 (k + 1) :=
        mul_le_mul_of_nonneg_left hconv (pow_nonneg hz0 _)
      _ ≤ z ^ (m - 2) * convPow (iteratedCoeff m μ n) 2 (k + 1) :=
        mul_le_mul_of_nonneg_right hpow (convPow_nonneg
          (iteratedCoeff_nonneg (by omega) μ n) 2 _)
  have hbinary : z ^ (m - 1) * (a / R ^ 2) *
      Real.exp (b * (((k + 1 : ℕ) : ℝ) / R)) * (a * k / (2 * R ^ 2)) ≤
      (1 / 2 : ℝ) * z ^ (m - 2) * convPow (iteratedCoeff m μ n) 2 (k + 1) := by
    calc
      _ = (1 / 2 : ℝ) * z ^ (m - 1) *
          ((k : ℝ) * (a ^ 2 / R ^ 4) * Real.exp (b * (((k + 1 : ℕ) : ℝ) / R))) := by ring
      _ ≤ (1 / 2 : ℝ) * z ^ (m - 2) * convPow (iteratedCoeff m μ n) 2 (k + 1) := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hconv'
          (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hsingle : (1 / 2 : ℝ) * z ^ (m - 2) *
      convPow (iteratedCoeff m μ n) 2 (k + 1) ≤
      ∑ j ∈ Finset.Icc 2 m, coefficientWeight m j * z ^ (m - j) *
        convPow (iteratedCoeff m μ n) j (k + 1) := by
    rw [← coefficientWeight_two hm]
    refine Finset.single_le_sum (s := Finset.Icc 2 m)
      (f := fun j => coefficientWeight m j * z ^ (m - j) *
        convPow (iteratedCoeff m μ n) j (k + 1)) ?_ (a := 2) ?_
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      exact mul_nonneg (mul_nonneg (coefficientWeight_nonneg hm (by omega))
        (pow_nonneg hz0 _)) (convPow_nonneg (iteratedCoeff_nonneg (by omega) μ n) j _)
    · simp only [Finset.mem_Icc]
      exact ⟨le_rfl, hm⟩
  rw [iteratedCoeff_recursion hm μ n hk]
  change iteratedZero m μ n ^ (m - 1) * (a / R ^ 2) *
      Real.exp (b * (((k + 1 : ℕ) : ℝ) / R)) * (1 + a * k / (2 * R ^ 2)) ≤ _
  change z ^ (m - 1) * (a / R ^ 2) *
      Real.exp (b * (((k + 1 : ℕ) : ℝ) / R)) * (1 + a * k / (2 * R ^ 2)) ≤ _
  calc
    _ = z ^ (m - 1) * (a / R ^ 2) * Real.exp (b * (((k + 1 : ℕ) : ℝ) / R)) +
        z ^ (m - 1) * (a / R ^ 2) * Real.exp (b * (((k + 1 : ℕ) : ℝ) / R)) *
          (a * k / (2 * R ^ 2)) := by ring
    _ ≤ z ^ (m - 1) * iteratedCoeff m μ n (k + 1) +
        (1 / 2 : ℝ) * z ^ (m - 2) * convPow (iteratedCoeff m μ n) 2 (k + 1) :=
      add_le_add hunary hbinary
    _ ≤ z ^ (m - 1) * iteratedCoeff m μ n (k + 1) +
        ∑ j ∈ Finset.Icc 2 m, coefficientWeight m j * z ^ (m - j) *
          convPow (iteratedCoeff m μ n) j (k + 1) := add_le_add_right hsingle _
    _ = iteratedZero m μ n ^ (m - 1) * iteratedCoeff m μ n (k + 1) +
        ∑ j ∈ Finset.Icc 2 m, coefficientWeight m j * iteratedZero m μ n ^ (m - j) *
          convPow (iteratedCoeff m μ n) j (k + 1) := rfl

lemma lowerParams_amplitude_pos {R a b c : ℝ} (hR : 0 < R) (ha : 0 < a) (n : ℕ) :
    0 < (lowerParams R c (a, b) n).1 := by
  induction n with
  | zero => simpa using ha
  | succ n ih => simp [lowerParams_succ, lowerMap, ih, Real.exp_pos]

private lemma lowerParams_le_upperParams {R a b c : ℝ} (hR : 0 < R) (ha : 0 < a)
    (hc : 0 ≤ c) (n : ℕ) :
    (lowerParams R c (a, b) n).1 ≤ (upperParams R (a, b) n).1 ∧
      (lowerParams R c (a, b) n).2 ≤ (upperParams R (a, b) n).2 := by
  induction n with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ n ih =>
    have hpos := lowerParams_amplitude_pos (b := b) (c := c) hR ha n
    have hexp : Real.exp ((lowerParams R c (a, b) n).2 / R - c / R ^ 2) ≤
        Real.exp ((upperParams R (a, b) n).2 / R) := by
      apply Real.exp_le_exp.mpr
      have hc0 : 0 ≤ c / R ^ 2 := by positivity
      have hs := div_le_div_of_nonneg_right ih.2 hR.le
      linarith
    constructor
    · simp only [lowerParams_succ, upperParams_succ, lowerMap, upperMap]
      exact mul_le_mul ih.1 hexp (Real.exp_nonneg _)
        (upperParams_amplitude_pos hR ha n).le
    · simp only [lowerParams_succ, upperParams_succ, lowerMap, upperMap]
      exact add_le_add ih.2 (div_le_div_of_nonneg_right ih.1 (by positivity))

private lemma zero_pow_exp_lower {m : ℕ} (hm : 2 ≤ m) {z R Q : ℝ}
    (hR : 0 < R) (hz1 : z ≤ 1) (hzhalf : 1 / 2 ≤ z)
    (hq : 1 - z ≤ Q / R ^ 2) :
    Real.exp (-2 * ((m : ℝ) - 1) * Q / R ^ 2) ≤ z ^ (m - 1) := by
  have hzpos : 0 < z := by linarith
  have hinv : 1 / z ≤ 2 := by
    apply (div_le_iff₀ hzpos).mpr
    norm_num
    linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hzpos
  have hlog' : -2 * (1 - z) ≤ Real.log z := by
    have hinv' : z⁻¹ ≤ 2 := by simpa only [one_div] using hinv
    have hid : 1 - z⁻¹ = (z - 1) * z⁻¹ := by
      field_simp [hzpos.ne']
      <;> ring
    rw [hid] at hlog
    have hm := mul_le_mul_of_nonpos_left hinv' (sub_nonpos.mpr hz1)
    convert hm.trans hlog using 1 <;> ring
  have hβ0 : 0 ≤ (m : ℝ) - 1 := by
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    linarith
  have hq' : 2 * ((m : ℝ) - 1) * (1 - z) ≤
      2 * ((m : ℝ) - 1) * (Q / R ^ 2) :=
    mul_le_mul_of_nonneg_left hq (by positivity)
  have hq'' : -2 * ((m : ℝ) - 1) * Q / R ^ 2 ≤
      -2 * ((m : ℝ) - 1) * (1 - z) := by
    calc
      -2 * ((m : ℝ) - 1) * Q / R ^ 2 = -(2 * ((m : ℝ) - 1) * (Q / R ^ 2)) := by ring
      _ ≤ -(2 * ((m : ℝ) - 1) * (1 - z)) := neg_le_neg hq'
      _ = -2 * ((m : ℝ) - 1) * (1 - z) := by ring
  have hmul : -2 * ((m : ℝ) - 1) * (1 - z) ≤
      ((m : ℝ) - 1) * Real.log z := by
    convert mul_le_mul_of_nonneg_left hlog' hβ0 using 1 <;> ring
  rw [← Real.exp_log (pow_pos hzpos _), Real.log_pow]
  apply Real.exp_le_exp.mpr
  push_cast [Nat.cast_sub (by omega : 1 ≤ m)]
  exact hq''.trans hmul

private lemma exp_sub_sq_half_le_one_add {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (u - u ^ 2 / 2) ≤ 1 + u := by
  have hfrac : u - u ^ 2 / 2 ≤ 2 * u / (u + 2) := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < u + 2)).mpr
    nlinarith [pow_nonneg hu 3]
  calc
    Real.exp (u - u ^ 2 / 2) ≤ Real.exp (Real.log (1 + u)) := by
      apply Real.exp_le_exp.mpr
      exact hfrac.trans (Real.le_log_one_add_of_nonneg hu)
    _ = 1 + u := Real.exp_log (by positivity)

private lemma lower_exponential_penalized_step {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    {R a b L c0 c1 : ℝ} (hR : 0 < R) (ha : 0 < a) (n : ℕ)
    (hbound : ∀ j : ℕ, 1 ≤ j → (j : ℝ) + n ≤ L * R →
      a * Real.exp (b * (j / R)) ≤ R ^ 2 * iteratedCoeff m μ n j)
    {k : ℕ} (hk : 1 ≤ k) (hcone : (k : ℝ) + (n + 1 : ℕ) ≤ L * R)
    (hz : Real.exp (-c0 / R ^ 2) ≤ iteratedZero m μ n ^ (m - 1))
    (hu : Real.exp (a * k / (2 * R ^ 2) - c1 / R ^ 2) ≤ 1 + a * k / (2 * R ^ 2)) :
    (lowerMap R (c0 + c1) (a, b)).1 *
        Real.exp ((lowerMap R (c0 + c1) (a, b)).2 * (k / R)) ≤
      R ^ 2 * iteratedCoeff m μ (n + 1) k := by
  have hstep := lower_exponential_one_step hm μ hR ha n hbound hk hcone
  have hz0 := iteratedZero_nonneg m μ n
  have hmul : Real.exp (-c0 / R ^ 2) *
      Real.exp (a * k / (2 * R ^ 2) - c1 / R ^ 2) ≤
      iteratedZero m μ n ^ (m - 1) * (1 + a * k / (2 * R ^ 2)) :=
    mul_le_mul hz hu (Real.exp_nonneg _) (pow_nonneg hz0 _)
  have hexpand : (lowerMap R (c0 + c1) (a, b)).1 *
      Real.exp ((lowerMap R (c0 + c1) (a, b)).2 * (k / R)) =
      (a * Real.exp (b * (((k + 1 : ℕ) : ℝ) / R))) *
        (Real.exp (-c0 / R ^ 2) * Real.exp (a * k / (2 * R ^ 2) - c1 / R ^ 2)) := by
    have he0 : Real.exp (-c0 / R ^ 2) = (Real.exp (c0 / R ^ 2))⁻¹ := by
      rw [show -c0 / R ^ 2 = -(c0 / R ^ 2) by ring, Real.exp_neg]
    have he1 : Real.exp (a * k / (2 * R ^ 2) - c1 / R ^ 2) =
        Real.exp (a * k / (2 * R ^ 2)) / Real.exp (c1 / R ^ 2) := Real.exp_sub _ _
    simp only [lowerMap]
    rw [show b / R - (c0 + c1) / R ^ 2 = b / R - c0 / R ^ 2 - c1 / R ^ 2 by ring,
      Real.exp_sub, Real.exp_sub,
      show (b + a / (2 * R)) * (k / R) = b * (k / R) + a * k / (2 * R ^ 2) by
        field_simp,
      Real.exp_add,
      show b * (((k + 1 : ℕ) : ℝ) / R) = b / R + b * (k / R) by push_cast; ring,
      Real.exp_add, he0, he1]
    ring
  calc
    _ = (a * Real.exp (b * (((k + 1 : ℕ) : ℝ) / R))) *
        (Real.exp (-c0 / R ^ 2) * Real.exp (a * k / (2 * R ^ 2) - c1 / R ^ 2)) := hexpand
    _ ≤ (a * Real.exp (b * (((k + 1 : ℕ) : ℝ) / R))) *
        (iteratedZero m μ n ^ (m - 1) * (1 + a * k / (2 * R ^ 2))) :=
      mul_le_mul_of_nonneg_left hmul (mul_nonneg ha.le (Real.exp_nonneg _))
    _ = R ^ 2 * (iteratedZero m μ n ^ (m - 1) * (a / R ^ 2) *
        Real.exp (b * (((k + 1 : ℕ) : ℝ) / R)) * (1 + a * k / (2 * R ^ 2))) := by
      field_simp [hR.ne']
      <;> ring
    _ ≤ R ^ 2 * iteratedCoeff m μ (n + 1) k :=
      mul_le_mul_of_nonneg_left hstep (sq_nonneg R)

/-- The penalized lower exponential barrier propagates throughout the shrinking cone. -/
theorem lower_parameters_propagate {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    {R a b L t D c0 : ℝ} (hR : 0 < R) (ha : 0 < a) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hc0 : 0 ≤ c0)
    (hUpper : ∀ n : ℕ, (n : ℝ) / R ≤ t → (upperParams R (a, b) n).1 ≤ D)
    (hz : ∀ n : ℕ, (n : ℝ) / R ≤ t →
      Real.exp (-c0 / R ^ 2) ≤ iteratedZero m μ n ^ (m - 1))
    (hinit : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ L * R →
      a * Real.exp (b * (k / R)) ≤ R ^ 2 * tiltedCoeff m μ k) :
    let c1 := D ^ 2 * L ^ 2 / 8
    ∀ n : ℕ, (n : ℝ) / R ≤ t → ∀ k : ℕ, 1 ≤ k → (k : ℝ) + n ≤ L * R →
      (lowerParams R (c0 + c1) (a, b) n).1 *
        Real.exp ((lowerParams R (c0 + c1) (a, b) n).2 * (k / R)) ≤
        R ^ 2 * iteratedCoeff m μ n k := by
  dsimp only
  let c1 := D ^ 2 * L ^ 2 / 8
  have hc1 : 0 ≤ c1 := by dsimp [c1]; positivity
  intro n
  induction n with
  | zero =>
    intro _ k hk hcone
    simpa only [lowerParams_zero, Nat.cast_zero, add_zero, iteratedCoeff, iteratedLaw_zero] using
      hinit k hk (by simpa only [Nat.cast_zero, add_zero] using hcone)
  | succ n ih =>
    intro hn k hk hcone
    have hn' : (n : ℝ) / R ≤ t := by
      have hle : (n : ℝ) / R ≤ ((n + 1 : ℕ) : ℝ) / R := by
        apply div_le_div_of_nonneg_right _ hR.le
        exact_mod_cast Nat.le_succ n
      exact hle.trans hn
    have hpa := lowerParams_amplitude_pos (b := b) (c := c0 + c1) hR ha n
    have hcmp := (lowerParams_le_upperParams (b := b) (c := c0 + c1) hR ha
      (add_nonneg hc0 hc1) n).1
    have hpD : (lowerParams R (c0 + c1) (a, b) n).1 ≤ D := hcmp.trans (hUpper n hn')
    have hkR : (k : ℝ) ≤ L * R := by
      push_cast at hcone
      have hn0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      linarith
    have hu0 : 0 ≤ (lowerParams R (c0 + c1) (a, b) n).1 * k / (2 * R ^ 2) := by
      positivity
    have hmul : (lowerParams R (c0 + c1) (a, b) n).1 * k ≤ D * (L * R) :=
      mul_le_mul hpD hkR (Nat.cast_nonneg _) hD
    have huUpper : (lowerParams R (c0 + c1) (a, b) n).1 * k / (2 * R ^ 2) ≤
        D * L / (2 * R) := by
      calc
        _ ≤ D * (L * R) / (2 * R ^ 2) :=
          div_le_div_of_nonneg_right hmul (by positivity)
        _ = D * L / (2 * R) := by field_simp [hR.ne']
    have hu2 : ((lowerParams R (c0 + c1) (a, b) n).1 * k / (2 * R ^ 2)) ^ 2 / 2 ≤
        c1 / R ^ 2 := by
      calc
        _ ≤ (D * L / (2 * R)) ^ 2 / 2 :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hu0 huUpper 2) (by norm_num)
        _ = c1 / R ^ 2 := by
          dsimp [c1]
          field_simp [hR.ne']
          ring
    have hu : Real.exp ((lowerParams R (c0 + c1) (a, b) n).1 * k / (2 * R ^ 2) -
        c1 / R ^ 2) ≤ 1 + (lowerParams R (c0 + c1) (a, b) n).1 * k / (2 * R ^ 2) := by
      calc
        _ ≤ Real.exp ((lowerParams R (c0 + c1) (a, b) n).1 * k / (2 * R ^ 2) -
            ((lowerParams R (c0 + c1) (a, b) n).1 * k / (2 * R ^ 2)) ^ 2 / 2) := by
          apply Real.exp_le_exp.mpr
          linarith
        _ ≤ _ := exp_sub_sq_half_le_one_add hu0
    rw [lowerParams_succ]
    let p := lowerParams R (c0 + c1) (a, b) n
    change (lowerMap R (c0 + c1) p).1 * Real.exp ((lowerMap R (c0 + c1) p).2 * (k / R)) ≤ _
    exact lower_exponential_penalized_step hm μ hR hpa n (ih hn') hk hcone (hz n hn') hu

private lemma upper_initial_bound_at_zero {m : ℕ} {μ : PMF ℕ} {R a b : ℝ}
    (ha : 0 ≤ a)
    (h : ∀ k : ℕ, 1 ≤ k → R ^ 2 * tiltedCoeff m μ k ≤ a * Real.exp (b * (k / R))) :
    ∀ k : ℕ, R ^ 2 * tiltedCoeff m μ k ≤ a * Real.exp (b * (k / R))
  | 0 => by simpa [tiltedCoeff_zero] using ha
  | k + 1 => h (k + 1) (by omega)

/-- The upper and lower discrete barriers and the two-sided profile errors, with constants
uniform over all initial laws. -/
theorem geometric_cone_sandwich {m : ℕ} (hm : 2 ≤ m)
    {aMinus aPlus bMinus bPlus L t : ℝ}
    (haMinus : 0 < aMinus) (haPlus : 0 < aPlus) (hL : 0 ≤ L) (ht : 0 ≤ t)
    (hvMinus : ∀ s ∈ Set.Icc 0 t, 0 < geometricV aMinus bMinus s)
    (hvPlus : ∀ s ∈ Set.Icc 0 t, 0 < geometricV aPlus bPlus s) :
    ∃ R0 Ql Qu Qs Qm c : ℝ, 0 < R0 ∧ 0 ≤ Ql ∧ 0 ≤ Qu ∧ 0 ≤ Qs ∧ 0 ≤ Qm ∧ 0 ≤ c ∧
      ∀ R ≥ R0, ∀ μ : PMF ℕ,
        (∀ k : ℕ, 1 ≤ k → R ^ 2 * tiltedCoeff m μ k ≤ aPlus * Real.exp (bPlus * (k / R))) →
        (∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ L * R →
          aMinus * Real.exp (bMinus * (k / R)) ≤ R ^ 2 * tiltedCoeff m μ k) →
        ∀ n : ℕ, (n : ℝ) / R ≤ t →
          (∀ k : ℕ, R ^ 2 * iteratedCoeff m μ n k ≤
            (upperParams R (aPlus, bPlus) n).1 *
              Real.exp ((upperParams R (aPlus, bPlus) n).2 * (k / R))) ∧
          (∀ k : ℕ, 1 ≤ k → (k : ℝ) + n ≤ L * R →
            (lowerParams R c (aMinus, bMinus) n).1 *
              Real.exp ((lowerParams R c (aMinus, bMinus) n).2 * (k / R)) ≤
                R ^ 2 * iteratedCoeff m μ n k) ∧
          Summable (pmfMeanTerm (iteratedLaw m μ n)) ∧
          (∀ k : ℕ, 1 ≤ k → (k : ℝ) + n ≤ L * R →
            geometricA aMinus bMinus (n / R) * Real.exp (geometricB aMinus bMinus (n / R) * (k / R)) -
                Ql / R ≤ R ^ 2 * iteratedCoeff m μ n k ∧
              R ^ 2 * iteratedCoeff m μ n k ≤
                geometricA aPlus bPlus (n / R) * Real.exp (geometricB aPlus bPlus (n / R) * (k / R)) +
                  Qu / R) ∧
          1 - iteratedZero m μ n ≤ Qs / R ^ 2 ∧
          pmfMean (iteratedLaw m μ n) ≤ Qm / R ^ 2 := by
  obtain ⟨Ce, Re, Qu0, hQu0, hRe, hEU⟩ := upper_parameters_euler haPlus ht hvPlus
  obtain ⟨Rs, Qs, Qm, hRs, hQs, hQm, hObs⟩ := upper_survival_mean_uniform hm haPlus ht hvPlus
  obtain ⟨Dp, Rp, hDp, hRp, hrefP, hBP⟩ := upper_parameters_bounded haPlus ht hvPlus
  obtain ⟨Dm, Rm, hDm, hRm, hrefM, hBM⟩ := upper_parameters_bounded haMinus ht hvMinus
  let c0 := 2 * ((m : ℝ) - 1) * Qs
  let c1 := Dm ^ 2 * L ^ 2 / 8
  let c := c0 + c1
  have hmβ : 0 ≤ (m : ℝ) - 1 := by
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    linarith
  have hc0 : 0 ≤ c0 := by dsimp [c0]; positivity
  have hc1 : 0 ≤ c1 := by dsimp [c1]; positivity
  have hc : 0 ≤ c := add_nonneg hc0 hc1
  obtain ⟨Cl, Rl, Ql0, hQl0, hRl, hEL⟩ := lower_parameters_euler haMinus ht hvMinus c
  let Dl := Dm + Ql0 + 1
  let Qu := Qu0 * (Real.exp (Dp * L) * (1 + 2 * Dp * L))
  let Ql := Ql0 * (Real.exp (Dl * L) * (1 + 2 * Dl * L))
  let R0 := Re + Rs + Rp + Rm + Rl + 1 + 2 * Qs + 2 * (Qu0 + Ql0) * L
  have hQu : 0 ≤ Qu := by dsimp [Qu]; positivity
  have hQl : 0 ≤ Ql := by dsimp [Ql]; positivity
  have hDl : 0 ≤ Dl := by dsimp [Dl]; positivity
  refine ⟨R0, Ql, Qu, Qs, Qm, c, ?_, hQl, hQu, hQs, hQm, hc, ?_⟩
  · dsimp [R0]
    positivity
  intro R hR0 μ hUpperInitPos hLowerInit n hn
  have hUpperInit := upper_initial_bound_at_zero haPlus.le hUpperInitPos
  have hTail : 0 ≤ 2 * (Qu0 + Ql0) * L := by positivity
  have hReR : Re ≤ R := by dsimp [R0] at hR0; linarith
  have hRsR : Rs ≤ R := by dsimp [R0] at hR0; linarith
  have hRpR : Rp ≤ R := by dsimp [R0] at hR0; linarith
  have hRmR : Rm ≤ R := by dsimp [R0] at hR0; linarith
  have hRlR : Rl ≤ R := by dsimp [R0] at hR0; linarith
  have hR1 : 1 ≤ R := by dsimp [R0] at hR0; linarith
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have h2Qs : 2 * Qs ≤ R := by dsimp [R0] at hR0; linarith
  have hQuL : 2 * Qu0 * L ≤ R := by
    dsimp [R0] at hR0
    nlinarith [mul_nonneg hQl0 hL]
  have hQlL : 2 * Ql0 * L ≤ R := by
    dsimp [R0] at hR0
    nlinarith [mul_nonneg hQu0 hL]
  have hs : (n : ℝ) / R ∈ Set.Icc 0 t := ⟨by positivity, hn⟩
  have obs := hObs R hRsR μ hUpperInit n hn
  have hqs : Qs / R ^ 2 ≤ Qs / R :=
    div_le_div_of_nonneg_left hQs hR (by nlinarith)
  have hqR : Qs / R ≤ 1 / 2 := by
    apply (div_le_iff₀ hR).mpr
    nlinarith
  have hqHalf : Qs / R ^ 2 ≤ 1 / 2 := hqs.trans hqR
  have hzPow : ∀ j : ℕ, (j : ℝ) / R ≤ t →
      Real.exp (-c0 / R ^ 2) ≤ iteratedZero m μ j ^ (m - 1) := by
    intro j hj
    have obsj := hObs R hRsR μ hUpperInit j hj
    have hz1 := iteratedZero_le_one m μ j
    have hzHalf : 1 / 2 ≤ iteratedZero m μ j := by
      have hq := obsj.2.1
      linarith
    have hz := zero_pow_exp_lower hm hR hz1 hzHalf obsj.2.1
    convert hz using 1 <;> dsimp [c0] <;> ring
  have hUpperM : ∀ j : ℕ, (j : ℝ) / R ≤ t → (upperParams R (aMinus, bMinus) j).1 ≤ Dm := by
    intro j hj
    exact (le_abs_self _).trans (hBM R hRmR j hj).1
  have hCone := lower_parameters_propagate hm μ hR haMinus hL hDm hc0 hUpperM hzPow hLowerInit
  have hlow := hCone n hn
  let up := upperParams R (aPlus, bPlus) n
  let ur := geometricReference aPlus bPlus ((n : ℝ) / R)
  let lp := lowerParams R c (aMinus, bMinus) n
  let lr := geometricReference aMinus bMinus ((n : ℝ) / R)
  have hupA0 : 0 ≤ up.1 := (upperParams_amplitude_pos hR haPlus n).le
  have hlpA0 : 0 ≤ lp.1 := (lowerParams_amplitude_pos (b := bMinus) (c := c) hR haMinus n).le
  have hurA0 : 0 ≤ ur.1 := (geometricA_pos haPlus (ne_of_gt (hvPlus _ hs))).le
  have hlrA0 : 0 ≤ lr.1 := (geometricA_pos haMinus (ne_of_gt (hvMinus _ hs))).le
  have hurA : |ur.1| ≤ Dp := (norm_fst_le ur).trans (hrefP _ hs)
  have hurB : |ur.2| ≤ Dp := (norm_snd_le ur).trans (hrefP _ hs)
  have hlrA : |lr.1| ≤ Dl := (norm_fst_le lr).trans ((hrefM _ hs).trans (by
    dsimp [Dl]
    linarith [hQl0]))
  have hlrB : |lr.2| ≤ Dl := (norm_snd_le lr).trans ((hrefM _ hs).trans (by
    dsimp [Dl]
    linarith [hQl0]))
  have hupA := (hBP R hRpR n hn).1
  have hupB := (hBP R hRpR n hn).2
  have hlpA : |lp.1| ≤ Dl := by
    rw [abs_of_nonneg hlpA0]
    exact ((lowerParams_le_upperParams (b := bMinus) (c := c) hR haMinus hc n).1).trans
      ((hUpperM n hn).trans (by dsimp [Dl]; linarith [hQl0]))
  have herrU : ‖up - ur‖ ≤ Qu0 / R := hEU R hReR n hn
  have herrL : ‖lp - lr‖ ≤ Ql0 / R := hEL R hRlR n hn
  have herrUA : |up.1 - ur.1| ≤ Qu0 / R := (norm_fst_le (up - ur)).trans herrU
  have herrUB : |up.2 - ur.2| ≤ Qu0 / R := (norm_snd_le (up - ur)).trans herrU
  have herrLA : |lp.1 - lr.1| ≤ Ql0 / R := (norm_fst_le (lp - lr)).trans herrL
  have herrLB : |lp.2 - lr.2| ≤ Ql0 / R := (norm_snd_le (lp - lr)).trans herrL
  have hlpB : |lp.2| ≤ Dl := by
    have hQR : Ql0 / R ≤ Ql0 := div_le_self hQl0 hR1
    calc
      |lp.2| = |(lp.2 - lr.2) + lr.2| := by congr 1; ring
      _ ≤ |lp.2 - lr.2| + |lr.2| := abs_add_le _ _
      _ ≤ Ql0 / R + Dm := add_le_add herrLB ((norm_snd_le lr).trans (hrefM _ hs))
      _ ≤ Dl := by dsimp [Dl]; linarith
  have hglobal := upper_parameters_propagate hm μ hR haPlus hUpperInit n
  refine ⟨hglobal, hlow, obs.1, ?_, obs.2.1, obs.2.2⟩
  intro k hk hcone
  let x := (k : ℝ) / R
  have hkR : (k : ℝ) ≤ L * R := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    linarith
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hxL : x ≤ L := by
    apply (div_le_iff₀ hR).mpr
    exact hkR
  have hpropU := hglobal k
  have hpropL := hlow k hk hcone
  change R ^ 2 * iteratedCoeff m μ n k ≤ up.1 * Real.exp (up.2 * x) at hpropU
  change lp.1 * Real.exp (lp.2 * x) ≤ R ^ 2 * iteratedCoeff m μ n k at hpropL
  have hqUL : (Qu0 / R) * L ≤ 1 := by
    calc
      (Qu0 / R) * L = Qu0 * L / R := by ring
      _ ≤ 1 := (div_le_one hR).mpr (by linarith)
  have hqLL : (Ql0 / R) * L ≤ 1 := by
    calc
      (Ql0 / R) * L = Ql0 * L / R := by ring
      _ ≤ 1 := (div_le_one hR).mpr (by linarith)
  have hpU := profile_approx_of_bounds (An := up.1) (A := ur.1) (Bn := up.2) (B := ur.2)
    (q := Qu0 / R) (D := Dp) (L := L) (x := x) hupA0 hurA0 (by positivity) hDp hL
    hupA hurA hupB hurB herrUA herrUB hx0 hxL hqUL
  have hpL := profile_approx_of_bounds (An := lp.1) (A := lr.1) (Bn := lp.2) (B := lr.2)
    (q := Ql0 / R) (D := Dl) (L := L) (x := x) hlpA0 hlrA0 (by positivity) hDl hL
    hlpA hlrA hlpB hlrB herrLA herrLB hx0 hxL hqLL
  constructor
  · have hleft : lr.1 * Real.exp (lr.2 * x) - Ql / R ≤ lp.1 * Real.exp (lp.2 * x) := by
      have ha := neg_abs_le (lp.1 * Real.exp (lp.2 * x) - lr.1 * Real.exp (lr.2 * x))
      have heq : (Ql0 / R) * (Real.exp (Dl * L) * (1 + 2 * Dl * L)) = Ql / R := by
        dsimp [Ql]
        ring
      rw [heq] at hpL
      linarith
    exact hleft.trans hpropL
  · have hright : up.1 * Real.exp (up.2 * x) ≤ ur.1 * Real.exp (ur.2 * x) + Qu / R := by
      have ha := le_abs_self (up.1 * Real.exp (up.2 * x) - ur.1 * Real.exp (ur.2 * x))
      have heq : (Qu0 / R) * (Real.exp (Dp * L) * (1 + 2 * Dp * L)) = Qu / R := by
        dsimp [Qu]
        ring
      rw [heq] at hpU
      linarith
    exact hpropU.trans hright

/-- The general two-sided geometric barrier, with the survival and mean bounds used by the
lower penalty. -/
theorem geometric_barriers {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    {aMinus aPlus bMinus bPlus L t : ℝ}
    (haMinus : 0 < aMinus) (haPlus : 0 < aPlus) (hL : 0 ≤ L) (ht : 0 ≤ t)
    (hvMinus : ∀ s ∈ Set.Icc 0 t, 0 < geometricV aMinus bMinus s)
    (hvPlus : ∀ s ∈ Set.Icc 0 t, 0 < geometricV aPlus bPlus s) :
    ∃ R0 Ql Qu Qs Qm : ℝ, 0 < R0 ∧ 0 ≤ Ql ∧ 0 ≤ Qu ∧ 0 ≤ Qs ∧ 0 ≤ Qm ∧
      ∀ R ≥ R0,
        (∀ k, R ^ 2 * tiltedCoeff m μ k ≤ aPlus * Real.exp (bPlus * (k / R))) →
        (∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ L * R →
          aMinus * Real.exp (bMinus * (k / R)) ≤ R ^ 2 * tiltedCoeff m μ k) →
        ∀ n : ℕ, (n : ℝ) / R ≤ t →
          (∀ k : ℕ, 1 ≤ k → (k : ℝ) + n ≤ L * R →
            geometricA aMinus bMinus (n / R) * Real.exp (geometricB aMinus bMinus (n / R) * (k / R)) -
                Ql / R ≤ R ^ 2 * iteratedCoeff m μ n k ∧
              R ^ 2 * iteratedCoeff m μ n k ≤
                geometricA aPlus bPlus (n / R) * Real.exp (geometricB aPlus bPlus (n / R) * (k / R)) +
                  Qu / R) ∧
          1 - iteratedZero m μ n ≤ Qs / R ^ 2 ∧
          pmfMean (iteratedLaw m μ n) ≤ Qm / R ^ 2 := by
  obtain ⟨R0, Ql, Qu, Qs, Qm, _, hR0, hQl, hQu, hQs, hQm, _, h⟩ :=
    geometric_cone_sandwich hm haMinus haPlus hL ht hvMinus hvPlus
  refine ⟨R0, Ql, Qu, Qs, Qm, hR0, hQl, hQu, hQs, hQm, ?_⟩
  intro R hR hUpper hLower n hn
  exact (h R hR μ (fun k _ => hUpper k) hLower n hn).2.2.2

/-- The prescribed atom of the geometric profile at a positive mass. -/
noncomputable def geometricAtom (m : ℕ) (R a b : ℝ) (k : ℕ) : ℝ :=
  a * Real.exp (b * (k / R)) / (((m : ℝ) - 1) * R ^ 2 * (m : ℝ) ^ k)

/-- Total prescribed positive mass in the geometric profile. -/
noncomputable def geometricPositiveMass (m : ℕ) (R a b : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (geometricAtom m R a b (k + 1))

/-- The parameters for which the prescribed positive atoms give a subprobability. -/
def GeometricLawValid (m : ℕ) (R a b : ℝ) : Prop :=
  2 ≤ m ∧ 0 < R ∧ 0 ≤ a ∧ geometricPositiveMass m R a b ≤ 1

/-- The geometric PMF at admissible parameters. -/
noncomputable def geometricLawCore {m : ℕ} {R a b : ℝ}
    (h : GeometricLawValid m R a b) : PMF ℕ :=
  ⟨(fun
    | 0 => 1 - geometricPositiveMass m R a b
    | k + 1 => ENNReal.ofReal (geometricAtom m R a b (k + 1))),
    ENNReal.summable.hasSum_iff.mpr <| by
      rw [tsum_eq_zero_add' ENNReal.summable]
      exact tsub_add_cancel_of_le h.2.2.2⟩

/-- The law `γ_R(a,b)` puts the remaining mass at zero. The family is extended by
the point mass at zero outside its admissible parameters. -/
noncomputable def geometricLaw (m : ℕ) (R a b : ℝ) : PMF ℕ := by
  classical
  exact if h : GeometricLawValid m R a b then geometricLawCore h else PMF.pure 0

/-- The geometric law with masses above `⌊L R⌋` moved to zero. -/
noncomputable def truncatedGeometricLaw (m : ℕ) (R a b L : ℝ) : PMF ℕ :=
  truncatedLaw (geometricLaw m R a b) (L * R)

lemma geometricLaw_zero {m : ℕ} {R a b : ℝ} (h : GeometricLawValid m R a b) :
    geometricLaw m R a b 0 = 1 - geometricPositiveMass m R a b := by
  unfold geometricLaw
  rw [dite_eq_left h]
  rfl

lemma geometricLaw_apply_pos {m : ℕ} {R a b : ℝ} (h : GeometricLawValid m R a b)
    {k : ℕ} (hk : k ≠ 0) :
    geometricLaw m R a b k = ENNReal.ofReal (geometricAtom m R a b k) := by
  unfold geometricLaw
  rw [dite_eq_left h]
  cases k with
  | zero => exact (hk rfl).elim
  | succ _ => rfl

lemma truncatedGeometricLaw_apply_pos (m : ℕ) (R a b L : ℝ) {k : ℕ} (hk : k ≠ 0) :
    truncatedGeometricLaw m R a b L k =
      if (k : ℝ) ≤ L * R then geometricLaw m R a b k else 0 := by
  classical
  rw [truncatedGeometricLaw, truncatedLaw, PMF.map_apply, tsum_eq_single k]
  · simp [truncateToZero, apply_ite (fun j : ℕ => k = j), hk]
  · intro j hj
    simp [truncateToZero, apply_ite (fun i : ℕ => k = i), Ne.symm hj, hk]

private lemma geometricAtom_eq_pow {m : ℕ} (hm : 0 < (m : ℝ)) (R a b : ℝ) (k : ℕ) :
    geometricAtom m R a b k =
      (a / (((m : ℝ) - 1) * R ^ 2)) * Real.exp (b / R - Real.log m) ^ k := by
  have hmexp : Real.exp ((k : ℝ) * Real.log m) = (m : ℝ) ^ k := by
    rw [Real.exp_nat_mul, Real.exp_log hm]
  rw [← Real.exp_nat_mul, mul_sub, Real.exp_sub, hmexp]
  have hx : (k : ℝ) * (b / R) = b * (k / R) := by ring
  rw [hx, geometricAtom]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The prescribed positive mass is at most one at every sufficiently large real scale,
for slopes of either sign. -/
theorem geometric_law_large_real_scale {m : ℕ} (hm : 2 ≤ m) {a : ℝ}
    (ha : 0 < a) (b : ℝ) :
    ∃ R0 : ℝ, 0 < R0 ∧ ∀ R ≥ R0, GeometricLawValid m R a b := by
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hm0 : (0 : ℝ) < m := zero_lt_one.trans hm1
  have hβ : 0 < (m : ℝ) - 1 := sub_pos.mpr hm1
  have hlog : 0 < Real.log m := Real.log_pos hm1
  let r := Real.exp (-Real.log m / 2)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let C := a / ((m : ℝ) - 1) * (1 - r)⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨1 + 2 * |b| / Real.log m + C, by positivity, ?_⟩
  intro R hR
  have hb0 : 0 ≤ 2 * |b| / Real.log m := by positivity
  have hR1 : 1 ≤ R := by linarith
  have hRpos : 0 < R := zero_lt_one.trans_le hR1
  have hbR : 2 * |b| / Real.log m ≤ R := by linarith
  have hratio : Real.exp (b / R - Real.log m) ≤ r := by
    apply Real.exp_le_exp.mpr
    have h := (div_le_iff₀ hlog).mp hbR
    have hbhalf : b / R ≤ Real.log m / 2 := by
      apply (div_le_iff₀ hRpos).mpr
      nlinarith [le_abs_self b]
    linarith
  let c := a / (((m : ℝ) - 1) * R ^ 2)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hnonneg : ∀ k : ℕ, 0 ≤ geometricAtom m R a b (k + 1) := by
    intro k
    rw [geometricAtom_eq_pow hm0]
    positivity
  have hpoint : ∀ k : ℕ, geometricAtom m R a b (k + 1) ≤ c * r ^ k := by
    intro k
    rw [geometricAtom_eq_pow hm0]
    apply mul_le_mul_of_nonneg_left _ hc
    calc
      _ ≤ r ^ (k + 1) := pow_le_pow_left₀ (Real.exp_nonneg _) hratio _
      _ ≤ r ^ k := by rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hr1.le
  have hmajor : Summable (fun k : ℕ => c * r ^ k) :=
    (summable_geometric_of_lt_one hr0.le hr1).mul_left c
  have hsum := Summable.of_nonneg_of_le hnonneg hpoint hmajor
  refine ⟨hm, hRpos, ha.le, ?_⟩
  rw [geometricPositiveMass, ← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum,
    ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑' k : ℕ, c * r ^ k := hsum.tsum_le_tsum hpoint hmajor
    _ = C / R ^ 2 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1]
      dsimp [c, C]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ 1 := (div_le_one (sq_pos_of_pos hRpos)).mpr (by nlinarith)

lemma geometricLaw_scaled_coeff {m : ℕ} {R a b : ℝ} (h : GeometricLawValid m R a b)
    {k : ℕ} (hk : 1 ≤ k) :
    R ^ 2 * tiltedCoeff m (geometricLaw m R a b) k = a * Real.exp (b * (k / R)) := by
  have hk0 : k ≠ 0 := by omega
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m from h.1)
  have hm0 : (0 : ℝ) < m := zero_lt_one.trans hm1
  have hβ : 0 < (m : ℝ) - 1 := sub_pos.mpr hm1
  have hR := h.2.1
  have ha := h.2.2.1
  rw [tiltedCoeff_of_ne_zero _ _ hk0, geometricLaw_apply_pos h hk0,
    ENNReal.toReal_ofReal (by unfold geometricAtom; positivity), geometricAtom]
  field_simp

/-- The global upper barrier and its Euler and moment bounds, with no lower initial
bound. The continuous-profile error is uniform on the bounded cone. -/
theorem upper_parameters_and_means {m : ℕ} (hm : 2 ≤ m)
    {a b L t : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (ht : 0 ≤ t)
    (hv : ∀ s ∈ Set.Icc 0 t, 0 < geometricV a b s) :
    ∃ R0 D Qe Qu Qs Qm : ℝ,
      0 < R0 ∧ 0 ≤ D ∧ 0 ≤ Qe ∧ 0 ≤ Qu ∧ 0 ≤ Qs ∧ 0 ≤ Qm ∧
      ∀ R ≥ R0, ∀ μ : PMF ℕ,
        (∀ k : ℕ, 1 ≤ k → R ^ 2 * tiltedCoeff m μ k ≤ a * Real.exp (b * (k / R))) →
        ∀ n : ℕ, (n : ℝ) / R ≤ t →
          ‖upperParams R (a, b) n - geometricReference a b (n / R)‖ ≤ Qe / R ∧
          |(upperParams R (a, b) n).1| ≤ D ∧ |(upperParams R (a, b) n).2| ≤ D ∧
          (∀ k : ℕ, R ^ 2 * iteratedCoeff m μ n k ≤
            (upperParams R (a, b) n).1 * Real.exp ((upperParams R (a, b) n).2 * (k / R))) ∧
          (∀ k : ℕ, 1 ≤ k → (k : ℝ) + n ≤ L * R →
            R ^ 2 * iteratedCoeff m μ n k ≤
              geometricA a b (n / R) * Real.exp (geometricB a b (n / R) * (k / R)) + Qu / R) ∧
          Summable (pmfMeanTerm (iteratedLaw m μ n)) ∧
          1 - iteratedZero m μ n ≤ Qs / R ^ 2 ∧
          pmfMean (iteratedLaw m μ n) ≤ Qm / R ^ 2 := by
  obtain ⟨_, Re, Qe, hQe, hRe, hEuler⟩ := upper_parameters_euler ha ht hv
  obtain ⟨Rp, Qs, Qm, hRp, hQs, hQm, hObs⟩ := upper_survival_mean_uniform hm ha ht hv
  obtain ⟨D, Rb, hD, hRb, hRef, hBound⟩ := upper_parameters_bounded ha ht hv
  let Qu := Qe * (Real.exp (D * L) * (1 + 2 * D * L))
  have hTail : 0 ≤ Qe * L := mul_nonneg hQe hL
  refine ⟨Re + Rp + Rb + 1 + Qe * L, D, Qe, Qu, Qs, Qm, by positivity, hD, hQe,
    by dsimp [Qu]; positivity, hQs, hQm, ?_⟩
  intro R hR0 μ hinit n hn
  have hR : 0 < R := by linarith
  have hinit' := upper_initial_bound_at_zero ha.le hinit
  have herr := hEuler R (by linarith) n hn
  have hB := hBound R (by linarith) n hn
  have hglobal := upper_parameters_propagate hm μ hR ha hinit' n
  refine ⟨herr, hB.1, hB.2, hglobal, ?_, hObs R (by linarith) μ hinit' n hn⟩
  intro k _ hk
  let p := upperParams R (a, b) n
  let z := geometricReference a b ((n : ℝ) / R)
  let x := (k : ℝ) / R
  have hs : (n : ℝ) / R ∈ Set.Icc 0 t := ⟨by positivity, hn⟩
  have hz := hRef _ hs
  have hxL : x ≤ L := (div_le_iff₀ hR).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hqL : Qe / R * L ≤ 1 := by
    rw [div_mul_eq_mul_div]
    exact (div_le_one hR).mpr (by linarith)
  have hp := profile_approx_of_bounds
    (An := p.1) (Bn := p.2) (A := z.1) (B := z.2) (x := x)
    (upperParams_amplitude_pos hR ha n).le
    (geometricA_pos ha (ne_of_gt (hv _ hs))).le
    (div_nonneg hQe hR.le) hD hL hB.1 ((norm_fst_le z).trans hz)
    hB.2 ((norm_snd_le z).trans hz) ((norm_fst_le (p - z)).trans herr)
    ((norm_snd_le (p - z)).trans herr) (by dsimp [x]; positivity) hxL hqL
  have heq : Qe / R * (Real.exp (D * L) * (1 + 2 * D * L)) = Qu / R := by
    dsimp [Qu]
    ring
  rw [heq] at hp
  exact (hglobal k).trans (by
    change p.1 * Real.exp (p.2 * x) ≤ z.1 * Real.exp (z.2 * x) + Qu / R
    linarith [(le_abs_self _).trans hp])

lemma truncatedGeometricLaw_scaled_coeff {m : ℕ} {R a b : ℝ}
    (h : GeometricLawValid m R a b) (L : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    R ^ 2 * tiltedCoeff m (truncatedGeometricLaw m R a b L) k =
      if (k : ℝ) ≤ L * R then a * Real.exp (b * (k / R)) else 0 := by
  have hk0 : k ≠ 0 := by omega
  by_cases hcut : (k : ℝ) ≤ L * R
  · rw [ite_eq_left hcut, tiltedCoeff_of_ne_zero _ _ hk0,
      truncatedGeometricLaw_apply_pos m R a b L hk0, ite_eq_left hcut,
      ← tiltedCoeff_of_ne_zero _ _ hk0, geometricLaw_scaled_coeff h hk]
  · rw [ite_eq_right hcut, tiltedCoeff_of_ne_zero _ _ hk0,
      truncatedGeometricLaw_apply_pos m R a b L hk0, ite_eq_right hcut,
      ENNReal.toReal_zero, mul_zero, mul_zero]

/-- Lemma 5.2 (geometric trajectories). Both geometric initializations have the same
continuous-profile approximation, uniformly on the bounded cone before the pole. -/
theorem geometric_trajectories {m : ℕ} (hm : 2 ≤ m)
    {a b L t : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (ht : 0 ≤ t)
    (hv : ∀ s ∈ Set.Icc 0 t, 0 < geometricV a b s) :
    ∃ R0 Q Qs Qm c : ℝ, 0 < R0 ∧ 0 ≤ Q ∧ 0 ≤ Qs ∧ 0 ≤ Qm ∧ 0 ≤ c ∧
      ∀ R ≥ R0, GeometricLawValid m R a b ∧
        ∀ μ : PMF ℕ, (μ = geometricLaw m R a b ∨ μ = truncatedGeometricLaw m R a b L) →
          ∀ n : ℕ, (n : ℝ) / R ≤ t →
            (∀ k : ℕ, R ^ 2 * iteratedCoeff m μ n k ≤
              (upperParams R (a, b) n).1 * Real.exp ((upperParams R (a, b) n).2 * (k / R))) ∧
            (∀ k : ℕ, 1 ≤ k → (k : ℝ) + n ≤ L * R →
              (lowerParams R c (a, b) n).1 *
                Real.exp ((lowerParams R c (a, b) n).2 * (k / R)) ≤ R ^ 2 * iteratedCoeff m μ n k) ∧
            Summable (pmfMeanTerm (iteratedLaw m μ n)) ∧
            (∀ k : ℕ, 1 ≤ k → (k : ℝ) + n ≤ L * R →
              |R ^ 2 * iteratedCoeff m μ n k -
                geometricA a b (n / R) * Real.exp (geometricB a b (n / R) * (k / R))| ≤ Q / R) ∧
            1 - iteratedZero m μ n ≤ Qs / R ^ 2 ∧
            pmfMean (iteratedLaw m μ n) ≤ Qm / R ^ 2 := by
  obtain ⟨Rv, hRv, hValid⟩ := geometric_law_large_real_scale hm ha b
  obtain ⟨Rb, Ql, Qu, Qs, Qm, c, hRb, hQl, hQu, hQs, hQm, hc, hBarrier⟩ :=
    geometric_cone_sandwich hm ha ha hL ht hv hv
  refine ⟨max Rv Rb, max Ql Qu, Qs, Qm, c, hRv.trans_le (le_max_left _ _),
    (le_max_left Ql Qu).trans' hQl, hQs, hQm, hc, ?_⟩
  intro R hR
  have hV := hValid R ((le_max_left _ _).trans hR)
  refine ⟨hV, ?_⟩
  intro μ hμ n hn
  have hfull : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ L * R →
      R ^ 2 * tiltedCoeff m μ k = a * Real.exp (b * (k / R)) := by
    intro k hk hkL
    rcases hμ with rfl | rfl
    · exact geometricLaw_scaled_coeff hV hk
    · rw [truncatedGeometricLaw_scaled_coeff hV L hk, ite_eq_left hkL]
  have hup : ∀ k : ℕ, 1 ≤ k → R ^ 2 * tiltedCoeff m μ k ≤ a * Real.exp (b * (k / R)) := by
    intro k hk1
    rcases hμ with rfl | rfl
    · exact (geometricLaw_scaled_coeff hV hk1).le
    · rw [truncatedGeometricLaw_scaled_coeff hV L hk1]
      split
      · exact le_rfl
      · positivity
  obtain ⟨hUpper, hLower, hSummable, hcone, hs, hm'⟩ :=
    hBarrier R ((le_max_right _ _).trans hR) μ hup (fun k hk hkL => (hfull k hk hkL).ge) n hn
  refine ⟨hUpper, hLower, hSummable, ?_, hs, hm'⟩
  intro k hk hkL
  obtain ⟨hlo, hhi⟩ := hcone k hk hkL
  have hl := div_le_div_of_nonneg_right (le_max_left Ql Qu) hV.2.1.le
  have hu := div_le_div_of_nonneg_right (le_max_right Ql Qu) hV.2.1.le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end
end DerridaRetaux
