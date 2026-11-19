module

public import DerridaRetaux.Model.Law
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.Cast
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Tilted coefficients and their convolution recursion

Convolution in this file is convolution of sequences on `ℕ`.  The sequences to which
it is applied vanish at zero, as required by Lemma 2.4 of the manuscript.
-/

@[expose] public section

open scoped ENNReal NNReal BigOperators

open MeasureTheory

namespace DerridaRetaux

/-- The finite convolution of two sequences on `ℕ`. -/
noncomputable def seqConv (f g : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ ij ∈ Finset.antidiagonal k, f ij.1 * g ij.2

/-- Convolution powers, with the zero-th power equal to the point mass at zero. -/
noncomputable def convPow (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | a + 1, k => seqConv (convPow f a) f k

@[simp] lemma convPow_zero (f : ℕ → ℝ) (k : ℕ) :
    convPow f 0 k = if k = 0 then 1 else 0 := rfl

@[simp] lemma convPow_succ (f : ℕ → ℝ) (a k : ℕ) :
    convPow f (a + 1) k = ∑ ij ∈ Finset.antidiagonal k, convPow f a ij.1 * f ij.2 := rfl

/-- The formal power series with coefficients `f`. -/
private noncomputable def seriesOf (f : ℕ → ℝ) : PowerSeries ℝ := PowerSeries.mk f

private lemma seriesOf_convPow (f : ℕ → ℝ) (a : ℕ) :
    seriesOf f ^ a = seriesOf (convPow f a) := by
  induction a with
  | zero =>
      apply PowerSeries.ext
      intro k
      simp [seriesOf, convPow, PowerSeries.coeff_one]
  | succ a ih =>
      rw [pow_succ, ih]
      apply PowerSeries.ext
      intro k
      simp [seriesOf, PowerSeries.coeff_mul, convPow_succ]

@[simp] lemma convPow_one (f : ℕ → ℝ) (k : ℕ) : convPow f 1 k = f k := by
  have h := congrArg (PowerSeries.coeff k) (seriesOf_convPow f 1)
  simpa [seriesOf] using h.symm

/-- A sequence supported on positive integers has `a`-fold convolution supported at `a` and above. -/
lemma convPow_eq_zero_of_lt {f : ℕ → ℝ} (hf : f 0 = 0) {a k : ℕ} (hk : k < a) :
    convPow f a k = 0 := by
  induction a generalizing k with
  | zero => omega
  | succ a ih =>
      rw [convPow_succ]
      apply Finset.sum_eq_zero
      rintro ⟨i, j⟩ hij
      rw [Finset.mem_antidiagonal] at hij
      by_cases hi : i < a
      · rw [ih hi, zero_mul]
      · have hj : j = 0 := by omega
        simp [hj, hf]

/-- The real mass at a positive integer, with zero extension at zero. -/
noncomputable def posMass (μ : PMF ℕ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else (μ k).toReal

@[simp] lemma posMass_zero (μ : PMF ℕ) : posMass μ 0 = 0 := by simp [posMass]

lemma posMass_of_ne_zero (μ : PMF ℕ) {k : ℕ} (hk : k ≠ 0) :
    posMass μ k = (μ k).toReal := by simp [posMass, hk]

private lemma sumLaw_toReal_eq_convPow (μ : PMF ℕ) (r k : ℕ) :
    (sumLaw μ r k).toReal = convPow (fun j ↦ (μ j).toReal) r k := by
  induction r generalizing k with
  | zero => cases k <;> simp [sumLaw, convPow]
  | succ r ih =>
      rw [sumLaw_succ_apply_antidiagonal, ENNReal.toReal_sum]
      · simp only [ENNReal.toReal_mul, ih, convPow_succ]
      · intro ij hij
        exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

/-- Decompose an independent sum according to its number of positive summands. -/
lemma sumLaw_toReal_eq_sum_posMass_convPow (μ : PMF ℕ) (r k : ℕ) :
    (sumLaw μ r k).toReal =
      ∑ a ∈ Finset.range (r + 1),
        (r.choose a : ℝ) * (μ 0).toReal ^ (r - a) * convPow (posMass μ) a k := by
  have hseries : seriesOf (fun j ↦ (μ j).toReal) =
      seriesOf (posMass μ) + PowerSeries.C (μ 0).toReal := by
    apply PowerSeries.ext
    intro j
    cases j <;> simp [seriesOf, posMass]
  rw [sumLaw_toReal_eq_convPow]
  have hcoeff : convPow (fun j ↦ (μ j).toReal) r k =
      PowerSeries.coeff k (seriesOf (fun j ↦ (μ j).toReal) ^ r) := by
    have h := congrArg (PowerSeries.coeff k) (seriesOf_convPow
      (fun j ↦ (μ j).toReal) r)
    simpa [seriesOf] using h.symm
  rw [hcoeff, hseries, add_pow]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [seriesOf_convPow]
  have hC : PowerSeries.C ((μ 0).toReal ^ (r - a)) =
      (PowerSeries.C (μ 0).toReal : PowerSeries ℝ) ^ (r - a) := by
    exact map_pow PowerSeries.C _ _
  rw [← hC]
  simp only [PowerSeries.coeff_mul_natCast, PowerSeries.coeff_mul_C, seriesOf,
    PowerSeries.coeff_mk]
  ring

/-- The tilted sequence attached to an arbitrary law on `ℕ`. -/
noncomputable def tiltedCoeff (m : ℕ) (μ : PMF ℕ) (k : ℕ) : ℝ :=
  ((m : ℝ) - 1) * (m : ℝ) ^ k * posMass μ k

/-- The manuscript's normalizing constant `c_a = binom(m,a) / (m β^(a-1))`. -/
noncomputable def coefficientWeight (m a : ℕ) : ℝ :=
  (m.choose a : ℝ) / ((m : ℝ) * ((m : ℝ) - 1) ^ (a - 1))

lemma tiltedCoeff_zero (m : ℕ) (μ : PMF ℕ) : tiltedCoeff m μ 0 = 0 := by
  simp [tiltedCoeff]

lemma tiltedCoeff_of_ne_zero (m : ℕ) (μ : PMF ℕ) {k : ℕ} (hk : k ≠ 0) :
    tiltedCoeff m μ k = ((m : ℝ) - 1) * (m : ℝ) ^ k * (μ k).toReal := by
  simp [tiltedCoeff, posMass, hk]

/-- Convolution commutes with the exponential tilt, with the scalar factor `β^a m^k`. -/
lemma convPow_tiltedCoeff (m : ℕ) (μ : PMF ℕ) (a k : ℕ) :
    convPow (tiltedCoeff m μ) a k =
      ((m : ℝ) - 1) ^ a * (m : ℝ) ^ k * convPow (posMass μ) a k := by
  induction a generalizing k with
  | zero => by_cases hk : k = 0 <;> simp [convPow, hk]
  | succ a ih =>
      simp only [convPow_succ, ih, tiltedCoeff, pow_succ, Finset.mul_sum]
      apply Finset.sum_congr rfl
      rintro ⟨i, j⟩ hij
      rw [Finset.mem_antidiagonal] at hij
      rw [← hij, pow_add]
      ring

private lemma tilt_scalar {m a k : ℕ} (hm : (m : ℝ) ≠ 0)
    (hβ : (m : ℝ) - 1 ≠ 0) (ha : 1 ≤ a) (b z q : ℝ) :
    ((m : ℝ) - 1) * (m : ℝ) ^ k * (b * z * q) =
      (b / ((m : ℝ) * ((m : ℝ) - 1) ^ (a - 1))) * z *
        (((m : ℝ) - 1) ^ a * (m : ℝ) ^ (k + 1) * q) := by
  have hpow : ((m : ℝ) - 1) ^ a =
      ((m : ℝ) - 1) ^ (a - 1) * ((m : ℝ) - 1) := by
    calc
      ((m : ℝ) - 1) ^ a = ((m : ℝ) - 1) ^ ((a - 1) + 1) := by congr 1; omega
      _ = ((m : ℝ) - 1) ^ (a - 1) * ((m : ℝ) - 1) := pow_succ _ _
  rw [hpow, pow_succ]
  field_simp

private lemma sum_range_split_two {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ)
    (hm : 1 ≤ m) :
    (∑ a ∈ Finset.range (m + 1), f a) =
      f 0 + f 1 + ∑ i ∈ Finset.range (m - 1), f (i + 2) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.succ_sub_one]
  abel

private lemma Icc_two_eq_map (m : ℕ) (hm : 2 ≤ m) :
    Finset.Icc 2 m = (Finset.range (m - 1)).map
      ⟨fun i ↦ i + 2, fun _ _ h ↦ Nat.add_right_cancel h⟩ := by
  ext a
  simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
  change (2 ≤ a ∧ a ≤ m) ↔ ∃ i, i < m - 1 ∧ i + 2 = a
  constructor
  · rintro ⟨h2, ham⟩
    exact ⟨a - 2, by omega, by omega⟩
  · rintro ⟨i, hi, rfl⟩
    omega

/-- The coefficient recursion for one recursion step applied to an arbitrary law. -/
lemma tiltedCoeff_step {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ) {k : ℕ} (hk : 1 ≤ k) :
    tiltedCoeff m (step m μ) k =
      (μ 0).toReal ^ (m - 1) * tiltedCoeff m μ (k + 1) +
        ∑ a ∈ Finset.Icc 2 m, coefficientWeight m a * (μ 0).toReal ^ (m - a) *
          convPow (tiltedCoeff m μ) a (k + 1) := by
  have hmR : (m : ℝ) ≠ 0 := by positivity
  have hβ : (m : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    linarith
  have hstep : (step m μ k).toReal = (sumLaw μ m (k + 1)).toReal := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [step_apply_succ]
  rw [tiltedCoeff_of_ne_zero _ _ (by omega : k ≠ 0), hstep,
    sumLaw_toReal_eq_sum_posMass_convPow, Finset.mul_sum,
    sum_range_split_two _ _ (by omega : 1 ≤ m)]
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, convPow_zero,
    Nat.succ_ne_zero, ↓reduceIte, mul_zero, zero_add]
  rw [Icc_two_eq_map m hm, Finset.sum_map]
  have hfirst :
      ((m : ℝ) - 1) * (m : ℝ) ^ k *
          ((m.choose 1 : ℝ) * (μ 0).toReal ^ (m - 1) * convPow (posMass μ) 1 (k + 1)) =
        (μ 0).toReal ^ (m - 1) * tiltedCoeff m μ (k + 1) := by
    rw [convPow_one]
    simpa [coefficientWeight, tiltedCoeff, hmR] using
      tilt_scalar (m := m) (a := 1) (k := k) hmR hβ (by omega)
        (m.choose 1 : ℝ) ((μ 0).toReal ^ (m - 1)) (posMass μ (k + 1))
  rw [hfirst]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [convPow_tiltedCoeff]
  exact tilt_scalar (m := m) (a := i + 2) (k := k) hmR hβ (by omega)
    (m.choose (i + 2) : ℝ) ((μ 0).toReal ^ (m - (i + 2))) (convPow (posMass μ) (i + 2) (k + 1))

/-- The positive-support sequence `w_n(k)`, equal to `coeff` at positive integers and zero at zero. -/
noncomputable def wPos (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) : ℕ → ℝ :=
  tiltedCoeff m (law m Y p n)

@[simp] lemma wPos_zero (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) : wPos m Y p n 0 = 0 :=
  tiltedCoeff_zero _ _

lemma wPos_of_ne_zero (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) {k : ℕ} (hk : k ≠ 0) :
    wPos m Y p n k = coeff m Y p n k := by
  simp [wPos, tiltedCoeff_of_ne_zero _ _ hk, coeff, prob]

lemma convPow_wPos_eq_zero_of_lt (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n a k : ℕ)
    (hk : k < a) : convPow (wPos m Y p n) a k = 0 :=
  convPow_eq_zero_of_lt (wPos_zero m Y p n) hk

/-- **Lemma 2.4 (`eq:w`)**: recursion of the positive-support tilted coefficients. -/
theorem wRecursion {m : ℕ} (hm : 2 ≤ m) (Y : PMF ℕ) (p : ℝ) (n : ℕ) {k : ℕ}
    (hk : 1 ≤ k) :
    wPos m Y p (n + 1) k =
      (prob m Y p n 0) ^ (m - 1) * wPos m Y p n (k + 1) +
        ∑ a ∈ Finset.Icc 2 m,
          coefficientWeight m a * (prob m Y p n 0) ^ (m - a) *
            convPow (wPos m Y p n) a (k + 1) := by
  simpa [wPos, prob, law_succ] using tiltedCoeff_step hm (law m Y p n) hk

private lemma cast_descFactorial_eq_prod {m a : ℕ} (ha : a ≤ m) :
    (m.descFactorial a : ℝ) = ∏ i ∈ Finset.range a, ((m : ℝ) - i) := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [Nat.descFactorial_succ, Nat.cast_mul, ih (by omega), Finset.prod_range_succ,
        Nat.cast_sub (by omega : a ≤ m)]
      ac_rfl

private lemma cast_descFactorial_eq_mul_tail {m a : ℕ} (ha₀ : 1 ≤ a) (ha : a ≤ m) :
    (m.descFactorial a : ℝ) =
      (m : ℝ) * ∏ i ∈ Finset.range (a - 1), ((m : ℝ) - (i + 1)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  rw [cast_descFactorial_eq_prod ha, Finset.prod_range_succ']
  simp
  ac_rfl

/-- The normalizing constants as the product in Lemma 2.4. -/
lemma coefficientWeight_eq_prod {m a : ℕ} (ha₀ : 1 ≤ a) (ha : a ≤ m) :
    coefficientWeight m a = (1 / (a.factorial : ℝ)) *
      ∏ i ∈ Finset.range (a - 1), ((m : ℝ) - (i + 1)) / ((m : ℝ) - 1) := by
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hfact : (a.factorial : ℝ) ≠ 0 := by exact_mod_cast a.factorial_ne_zero
  have hchoose : (m.choose a : ℝ) = (m.descFactorial a : ℝ) / (a.factorial : ℝ) := by
    rw [eq_div_iff_mul_eq hfact]
    norm_cast
    simpa [mul_comm] using (Nat.descFactorial_eq_factorial_mul_choose m a).symm
  rw [coefficientWeight, hchoose, cast_descFactorial_eq_mul_tail ha₀ ha,
    Finset.prod_div_distrib]
  simp only [Finset.prod_const, Finset.card_range]
  field_simp

/-- The second normalizing constant is always `1/2` when `m ≥ 2`. -/
lemma coefficientWeight_two {m : ℕ} (hm : 2 ≤ m) : coefficientWeight m 2 = 1 / 2 := by
  have hmR : (m : ℝ) ≠ 0 := by positivity
  have hβ : (m : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    linarith
  rw [coefficientWeight, Nat.cast_choose_two]
  field_simp
  ring

/-- The bound `c_a ≤ 1/a!` for the coefficients occurring in `eq:w`. -/
lemma coefficientWeight_le_inv_factorial {m a : ℕ} (ha₀ : 2 ≤ a) (ha : a ≤ m) :
    coefficientWeight m a ≤ 1 / (a.factorial : ℝ) := by
  rw [coefficientWeight_eq_prod (by omega) ha]
  have hm : 2 ≤ m := le_trans ha₀ ha
  have hβpos : 0 < (m : ℝ) - 1 := by
    have : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    linarith
  have hβ : 0 ≤ (m : ℝ) - 1 := hβpos.le
  have hnonneg : ∀ i ∈ Finset.range (a - 1),
      0 ≤ ((m : ℝ) - (i + 1)) / ((m : ℝ) - 1) := by
    intro i hi
    apply div_nonneg _ hβ
    have hi' : i + 1 ≤ m := by
      simp only [Finset.mem_range] at hi
      omega
    exact sub_nonneg.mpr (by exact_mod_cast hi')
  have hle : ∀ i ∈ Finset.range (a - 1),
      ((m : ℝ) - (i + 1)) / ((m : ℝ) - 1) ≤ 1 := by
    intro i hi
    apply (div_le_one hβpos).mpr
    have hi' : 1 ≤ i + 1 := by omega
    have hiR : (1 : ℝ) ≤ (i : ℝ) + 1 := by exact_mod_cast hi'
    linarith
  have hprod := Finset.prod_le_one₀ hnonneg hle
  have hfact : (0 : ℝ) < 1 / (a.factorial : ℝ) := by positivity
  calc
    _ ≤ (1 / (a.factorial : ℝ)) * 1 := mul_le_mul_of_nonneg_left hprod hfact.le
    _ = 1 / (a.factorial : ℝ) := mul_one _

/-- Sanity check at `m = 2`: the only quadratic-sum coefficient is `1/2`. -/
example : coefficientWeight 2 2 = 1 / 2 := by norm_num [coefficientWeight]

/-- Sanity checks at `m = 3`: `c₂ = 1/2` and `c₃ = 1/12`. -/
example : coefficientWeight 3 2 = 1 / 2 ∧ coefficientWeight 3 3 = 1 / 12 := by
  constructor <;> norm_num [coefficientWeight]

/-- At `m = 2`, the recursion is `ζ w(k+1) + (1/2) w^{*2}(k+1)`. -/
example (μ : PMF ℕ) {k : ℕ} (hk : 1 ≤ k) :
    tiltedCoeff 2 (step 2 μ) k =
      (μ 0).toReal * tiltedCoeff 2 μ (k + 1) +
        (1 / 2) * convPow (tiltedCoeff 2 μ) 2 (k + 1) := by
  have h := tiltedCoeff_step (m := 2) (by omega) μ hk
  simp only [Finset.Icc_self, Finset.sum_singleton, coefficientWeight_two (m := 2) (by omega),
    Nat.reduceSub, pow_one, pow_zero, mul_one] at h
  exact h

/-- At `m = 3`, the two convolution coefficients are `ζ/2` and `1/12`. -/
example (μ : PMF ℕ) {k : ℕ} (hk : 1 ≤ k) :
    tiltedCoeff 3 (step 3 μ) k =
      (μ 0).toReal ^ 2 * tiltedCoeff 3 μ (k + 1) +
        ((1 / 2) * (μ 0).toReal * convPow (tiltedCoeff 3 μ) 2 (k + 1) +
          (1 / 12) * convPow (tiltedCoeff 3 μ) 3 (k + 1)) := by
  have h := tiltedCoeff_step (m := 3) (by omega) μ hk
  have hIcc : Finset.Icc 2 3 = {2, 3} := by ext a; simp; omega
  have hc2 : coefficientWeight 3 2 = 1 / 2 := by norm_num [coefficientWeight]
  have hc3 : coefficientWeight 3 3 = 1 / 12 := by norm_num [coefficientWeight]
  rw [hIcc, Finset.sum_insert (by simp), Finset.sum_singleton, hc2, hc3] at h
  simp only [Nat.reduceSub, pow_zero, mul_one, pow_one] at h
  exact h


end DerridaRetaux
