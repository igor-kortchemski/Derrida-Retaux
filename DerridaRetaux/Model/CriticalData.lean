module

public import DerridaRetaux.Model.Law
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Critical parameters and critical laws

This module proves the elementary positivity and representation statements for critical
laws of the Derrida--Retaux recursion.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace DerridaRetaux

/-- The summand in the denominator of `criticalParameter`. -/
noncomputable def criticalWeight (m : ℕ) (μ : PMF ℕ) (k : ℕ) : ℝ :=
  (((m : ℝ) - 1) * k - 1) * (m : ℝ) ^ k * (μ k).toReal

/-- The summand in the series defining `cubicConstant`, before multiplication by `p_c`. -/
noncomputable def cubicWeight (m : ℕ) (μ : PMF ℕ) (k : ℕ) : ℝ :=
  (k : ℝ) * (k + 1) * (((m : ℝ) - 1) * k - 1) * (m : ℝ) ^ k * (μ k).toReal

/-- The summand in the tilted third moment. -/
noncomputable def tiltedThirdWeight (m : ℕ) (μ : PMF ℕ) (k : ℕ) : ℝ :=
  (k : ℝ) ^ 3 * (m : ℝ) ^ k * (μ k).toReal

/-- `μ` is critical when its signed tilted first moment is defined and vanishes. -/
def CriticalLaw (m : ℕ) (μ : PMF ℕ) : Prop :=
  Summable (criticalWeight m μ) ∧ ∑' k, criticalWeight m μ k = 0

/-- The real masses of a probability mass function sum to one. -/
theorem hasSum_mass_toReal (μ : PMF ℕ) : HasSum (fun k => (μ k).toReal) 1 := by
  have h := ENNReal.hasSum_toReal (μ.tsum_coe_ne_top)
  have hvalue : (∑' k, (μ k).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun k => PMF.apply_ne_top μ k), μ.tsum_coe]
    simp
  rw [hvalue] at h
  exact h

/-- The mass on positive integers is `1 - μ 0`. -/
theorem tsum_mass_succ (μ : PMF ℕ) :
    ∑' k, (μ (k + 1)).toReal = 1 - (μ 0).toReal := by
  have h := hasSum_mass_toReal μ
  have h' := h.summable.tsum_eq_zero_add
  rw [h.tsum_eq] at h'
  linarith

@[simp] theorem criticalWeight_zero (m : ℕ) (μ : PMF ℕ) :
    criticalWeight m μ 0 = -(μ 0).toReal := by
  simp [criticalWeight]

@[simp] theorem cubicWeight_zero (m : ℕ) (μ : PMF ℕ) :
    cubicWeight m μ 0 = 0 := by
  simp [cubicWeight]

@[simp] theorem tiltedThirdWeight_zero (m : ℕ) (μ : PMF ℕ) :
    tiltedThirdWeight m μ 0 = 0 := by
  simp [tiltedThirdWeight]

theorem criticalLinearFactor_nonneg {m k : ℕ} (hm : 2 ≤ m) (hk : k ≠ 0) :
    0 ≤ ((m : ℝ) - 1) * k - 1 := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  nlinarith [mul_nonneg (sub_nonneg.mpr (show (1 : ℝ) ≤ m by linarith))
    (sub_nonneg.mpr hk')]

theorem criticalWeight_nonneg {m : ℕ} {μ : PMF ℕ} {k : ℕ}
    (hm : 2 ≤ m) (hk : k ≠ 0) : 0 ≤ criticalWeight m μ k := by
  have hm0 : (0 : ℝ) ≤ m := by positivity
  exact mul_nonneg (mul_nonneg (criticalLinearFactor_nonneg hm hk)
    (pow_nonneg hm0 k)) ENNReal.toReal_nonneg

theorem cubicWeight_nonneg {m : ℕ} {μ : PMF ℕ} {k : ℕ}
    (hm : 2 ≤ m) (hk : k ≠ 0) : 0 ≤ cubicWeight m μ k := by
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hfac : 0 ≤ (k : ℝ) * (k + 1) * (((m : ℝ) - 1) * k - 1) :=
    mul_nonneg (mul_nonneg hk0 (by positivity)) (criticalLinearFactor_nonneg hm hk)
  exact mul_nonneg (mul_nonneg hfac (pow_nonneg hm0 k)) ENNReal.toReal_nonneg

theorem criticalWeight_le_tiltedThird {m : ℕ} {μ : PMF ℕ} {k : ℕ}
    (hm : 2 ≤ m) (hμ : μ 0 = 0) :
    criticalWeight m μ k ≤ (m : ℝ) * tiltedThirdWeight m μ k := by
  cases k with
  | zero => simp [hμ]
  | succ k =>
      have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
      have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
      have hk0 : (0 : ℝ) ≤ k := by positivity
      have hkpow : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 3 := by
        have hp : 0 ≤ ((k : ℝ) + 1) * (((k : ℝ) + 1) - 1) * (((k : ℝ) + 1) + 1) :=
          mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
        nlinarith
      have hfac : ((m : ℝ) - 1) * ((k : ℝ) + 1) - 1 ≤
          (m : ℝ) * ((k : ℝ) + 1) ^ 3 := by
        calc
          ((m : ℝ) - 1) * ((k : ℝ) + 1) - 1 ≤ (m : ℝ) * ((k : ℝ) + 1) := by nlinarith
          _ ≤ (m : ℝ) * ((k : ℝ) + 1) ^ 3 := by nlinarith
      unfold criticalWeight tiltedThirdWeight
      push_cast
      calc
        (((m : ℝ) - 1) * ((k : ℝ) + 1) - 1) * (m : ℝ) ^ (k + 1) * (μ (k + 1)).toReal
            ≤ ((m : ℝ) * ((k : ℝ) + 1) ^ 3) * (m : ℝ) ^ (k + 1) * (μ (k + 1)).toReal := by
              gcongr
        _ = (m : ℝ) * (((k : ℝ) + 1) ^ 3 * (m : ℝ) ^ (k + 1) * (μ (k + 1)).toReal) := by
              ring

theorem cubicWeight_le_tiltedThird {m : ℕ} {μ : PMF ℕ} {k : ℕ}
    (hm : 2 ≤ m) (_hμ : μ 0 = 0) :
    cubicWeight m μ k ≤ (2 * (m : ℝ)) * tiltedThirdWeight m μ k := by
  cases k with
  | zero => simp
  | succ k =>
      have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
      have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
      have hA0 : 0 ≤ ((m : ℝ) - 1) * ((k : ℝ) + 1) - 1 :=
        by simpa only [Nat.cast_succ] using
          criticalLinearFactor_nonneg hm (Nat.succ_ne_zero k)
      have hA : ((m : ℝ) - 1) * ((k : ℝ) + 1) - 1 ≤ (m : ℝ) * ((k : ℝ) + 1) := by
        nlinarith
      have hB : ((k : ℝ) + 1) * (((k : ℝ) + 1) + 1) ≤ 2 * ((k : ℝ) + 1) ^ 2 := by
        nlinarith [sq_nonneg (k : ℝ)]
      have hB0 : 0 ≤ ((k : ℝ) + 1) * (((k : ℝ) + 1) + 1) := by positivity
      have hfac : ((k : ℝ) + 1) * (((k : ℝ) + 1) + 1) *
          (((m : ℝ) - 1) * ((k : ℝ) + 1) - 1) ≤ (2 * (m : ℝ)) * ((k : ℝ) + 1) ^ 3 := by
        calc
          _ ≤ (2 * ((k : ℝ) + 1) ^ 2) * ((m : ℝ) * ((k : ℝ) + 1)) :=
            mul_le_mul hB hA hA0 (mul_nonneg (by positivity) (sq_nonneg ((k : ℝ) + 1)))
          _ = (2 * (m : ℝ)) * ((k : ℝ) + 1) ^ 3 := by ring
      unfold cubicWeight tiltedThirdWeight
      push_cast
      calc
        _ ≤ ((2 * (m : ℝ)) * ((k : ℝ) + 1) ^ 3) * (m : ℝ) ^ (k + 1) * (μ (k + 1)).toReal := by
              gcongr
        _ = (2 * (m : ℝ)) * (((k : ℝ) + 1) ^ 3 * (m : ℝ) ^ (k + 1) * (μ (k + 1)).toReal) := by
              ring

theorem summable_criticalWeight {m : ℕ} {μ : PMF ℕ} (hm : 2 ≤ m)
    (hμ : μ 0 = 0) (hthird : Summable (tiltedThirdWeight m μ)) :
    Summable (criticalWeight m μ) := by
  apply Summable.of_nonneg_of_le (g := criticalWeight m μ)
    (f := fun k => (m : ℝ) * tiltedThirdWeight m μ k)
  · intro k
    cases k with
    | zero => simp [hμ]
    | succ k => exact criticalWeight_nonneg hm (Nat.succ_ne_zero k)
  · exact fun k => criticalWeight_le_tiltedThird hm hμ
  · exact hthird.mul_left _

theorem summable_cubicWeight {m : ℕ} {μ : PMF ℕ} (hm : 2 ≤ m)
    (hμ : μ 0 = 0) (hthird : Summable (tiltedThirdWeight m μ)) :
    Summable (cubicWeight m μ) := by
  apply Summable.of_nonneg_of_le (g := cubicWeight m μ)
    (f := fun k => (2 * (m : ℝ)) * tiltedThirdWeight m μ k)
  · intro k
    cases k with
    | zero => simp
    | succ k => exact cubicWeight_nonneg hm (Nat.succ_ne_zero k)
  · exact fun k => cubicWeight_le_tiltedThird hm hμ
  · exact hthird.mul_left _

theorem two_mul_criticalWeight_le_cubicWeight {m : ℕ} {μ : PMF ℕ} {k : ℕ}
    (hm : 2 ≤ m) (hμ : μ 0 = 0) :
    2 * criticalWeight m μ k ≤ cubicWeight m μ k := by
  cases k with
  | zero => simp [hμ]
  | succ k =>
      have hfac0 : 0 ≤ ((m : ℝ) - 1) * ((k : ℕ) + 1 : ℕ) - 1 :=
        by simpa only [Nat.cast_succ] using
          criticalLinearFactor_nonneg hm (Nat.succ_ne_zero k)
      have hfac : 2 ≤ (((k : ℕ) + 1 : ℕ) : ℝ) * ((((k : ℕ) + 1 : ℕ) : ℝ) + 1) := by
        norm_num
        nlinarith [show (0 : ℝ) ≤ k by positivity]
      unfold criticalWeight cubicWeight
      calc
        _ = (((((k : ℕ) + 1 : ℕ) : ℝ) * ((((k : ℕ) + 1 : ℕ) : ℝ) + 1)) *
            (((m : ℝ) - 1) * (((k : ℕ) + 1 : ℕ) : ℝ) - 1) * (m : ℝ) ^ (k + 1) *
              (μ (k + 1)).toReal) := by ring
        _ ≥ 2 * ((((m : ℝ) - 1) * (((k : ℕ) + 1 : ℕ) : ℝ) - 1) * (m : ℝ) ^ (k + 1) *
              (μ (k + 1)).toReal) := by
            have hpow : 0 ≤ (m : ℝ) ^ (k + 1) * (μ (k + 1)).toReal := by positivity
            nlinarith [mul_le_mul_of_nonneg_right hfac
              (mul_nonneg hfac0 hpow)]

theorem standing_tiltedThird {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    Summable (tiltedThirdWeight m Y) := by
  unfold tiltedThirdWeight
  exact h.tilted_third

/-- The denominator series of `p_c` is summable under the standing hypotheses. -/
theorem summable_criticalWeight_of_standing {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    Summable (criticalWeight m Y) :=
  summable_criticalWeight h.two_le h.apply_zero (standing_tiltedThird h)

/-- The cubic series defining `P_c` is summable under the standing hypotheses. -/
theorem summable_cubicWeight_of_standing {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    Summable (cubicWeight m Y) :=
  summable_cubicWeight h.two_le h.apply_zero (standing_tiltedThird h)

private theorem criticalWeight_tsum_nonneg {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    0 ≤ ∑' k, criticalWeight m Y k := by
  apply tsum_nonneg
  intro k
  cases k with
  | zero => simp [h.apply_zero]
  | succ k => exact criticalWeight_nonneg h.two_le (Nat.succ_ne_zero k)

/-- The critical parameter is strictly positive. -/
theorem criticalParameter_pos {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    0 < criticalParameter m Y := by
  have hsum : 0 ≤ ∑' k, criticalWeight m Y k := criticalWeight_tsum_nonneg h
  unfold criticalParameter
  change 0 < 1 / (1 + ∑' k, criticalWeight m Y k)
  positivity

private theorem criticalParameter_mul_tsum {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    criticalParameter m Y * (∑' k, criticalWeight m Y k) = 1 - criticalParameter m Y := by
  have hsum : 0 ≤ ∑' k, criticalWeight m Y k := criticalWeight_tsum_nonneg h
  have hden : (1 : ℝ) + ∑' k, criticalWeight m Y k ≠ 0 := by positivity
  unfold criticalParameter
  change (1 / (1 + ∑' k, criticalWeight m Y k)) * (∑' k, criticalWeight m Y k) =
    1 - 1 / (1 + ∑' k, criticalWeight m Y k)
  field_simp
  ring

/-- `P_c ≥ 2 (1 - p_c)`, with both sides summable under the standing hypotheses. -/
theorem cubicConstant_ge_two_mul_one_sub {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    2 * (1 - criticalParameter m Y) ≤ cubicConstant m Y := by
  have hA := summable_criticalWeight_of_standing h
  have hC := summable_cubicWeight_of_standing h
  have hle : 2 * (∑' k, criticalWeight m Y k) ≤ ∑' k, cubicWeight m Y k := by
    rw [← hA.tsum_mul_left 2]
    exact (hA.mul_left 2).tsum_le_tsum
      (fun k => two_mul_criticalWeight_le_cubicWeight h.two_le h.apply_zero) hC
  have hid := criticalParameter_mul_tsum h
  change 2 * (1 - criticalParameter m Y) ≤
    criticalParameter m Y * ∑' k, cubicWeight m Y k
  calc
    2 * (1 - criticalParameter m Y) = criticalParameter m Y *
        (2 * ∑' k, criticalWeight m Y k) := by nlinarith
    _ ≤ criticalParameter m Y * ∑' k, cubicWeight m Y k :=
      mul_le_mul_of_nonneg_left hle (criticalParameter_pos h).le

/-- The lower bound on `P_c` is strictly positive. -/
theorem two_mul_one_sub_criticalParameter_pos {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    0 < 2 * (1 - criticalParameter m Y) := by
  have hp := h.criticalParameter_lt_one
  linarith

/-- `P_c` is strictly positive under the standing hypotheses. -/
theorem cubicConstant_pos {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    0 < cubicConstant m Y :=
  (two_mul_one_sub_criticalParameter_pos h).trans_le (cubicConstant_ge_two_mul_one_sub h)

/-- The constant `kappa` is strictly positive. -/
theorem kappa_pos {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) : 0 < kappa m Y := by
  unfold kappa
  apply Real.sqrt_pos.mpr
  exact div_pos (by norm_num)
    (mul_pos (mul_pos (by norm_num) (criticalParameter_pos h)) (cubicConstant_pos h))

/-- Squaring `kappa` recovers its defining quotient. -/
theorem kappa_sq {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    kappa m Y ^ 2 = 3 / (2 * criticalParameter m Y * cubicConstant m Y) := by
  unfold kappa
  exact Real.sq_sqrt (div_nonneg (by norm_num)
    (mul_nonneg (mul_nonneg (by norm_num) (criticalParameter_pos h).le) (cubicConstant_pos h).le))

theorem tsum_criticalWeight_eq {m : ℕ} {μ : PMF ℕ} (h : Summable (criticalWeight m μ)) :
    ∑' k, criticalWeight m μ k =
      -(μ 0).toReal + ∑' k, criticalWeight m μ (k + 1) := by
  rw [h.tsum_eq_zero_add, criticalWeight_zero]


theorem mass_toReal_le_one (μ : PMF ℕ) (k : ℕ) : (μ k).toReal ≤ 1 := by
  rw [← ENNReal.toReal_one]
  exact ENNReal.toReal_mono (by simp) (PMF.coe_le_one μ k)

private theorem eq_pure_of_apply_toReal_eq_one (μ : PMF ℕ) {a : ℕ}
    (ha : (μ a).toReal = 1) : μ = PMF.pure a := by
  have hμa : μ a = 1 := (ENNReal.toReal_eq_one_iff (μ a)).mp ha
  apply PMF.ext
  intro k
  by_cases hk : k = a
  · subst k
    simp [hμa]
  · have hks : k ∉ μ.support := by
      rw [(μ.apply_eq_one_iff a).mp hμa]
      simpa using hk
    rw [(μ.apply_eq_zero_iff k).mpr hks]
    simp [PMF.pure_apply, hk]

/-- A critical law on positive integers with mean-zero linear part is concentrated at one. -/
private theorem eq_pure_one_of_critical_of_zero {m : ℕ} {μ : PMF ℕ} (hm : 2 ≤ m)
    (hc : CriticalLaw m μ) (hμ0 : μ 0 = 0) : μ = PMF.pure 1 := by
  have hshift : Summable (fun k => criticalWeight m μ (k + 1)) :=
    (summable_nat_add_iff 1).mpr hc.1
  have hsum : ∑' k, criticalWeight m μ (k + 1) = 0 := by
    have hs := tsum_criticalWeight_eq hc.1
    rw [hc.2, hμ0] at hs
    simpa using hs.symm
  have hw (j : ℕ) : criticalWeight m μ (j + 1) = 0 := by
    apply le_antisymm
    · rw [← hsum]
      exact hshift.le_tsum j
        (fun i _ => criticalWeight_nonneg hm (Nat.succ_ne_zero i))
    · exact criticalWeight_nonneg hm (Nat.succ_ne_zero j)
  obtain ⟨k, hk⟩ := μ.support_nonempty
  have hk0 : k ≠ 0 := by
    intro h
    subst k
    exact hk hμ0
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmass : 0 < (μ (j + 1)).toReal :=
    ENNReal.toReal_pos hk (PMF.apply_ne_top _ _)
  have hlin : ((m : ℝ) - 1) * ((j + 1 : ℕ) : ℝ) - 1 = 0 := by
    by_contra hf
    have hne : criticalWeight m μ (j + 1) ≠ 0 := by
      unfold criticalWeight
      exact mul_ne_zero (mul_ne_zero hf (pow_ne_zero _ hmpos.ne')) hmass.ne'
    exact hne (hw j)
  have hm1 : 1 ≤ m := by omega
  have hnatcast : (((m - 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) = 1 := by
    rw [Nat.cast_sub hm1, Nat.cast_one, Nat.cast_succ]
    rw [Nat.cast_succ] at hlin
    linarith
  have hnat : (m - 1) * (j + 1) = 1 := by exact_mod_cast hnatcast
  have hm2 : m = 2 := by
    have hfac := Nat.eq_one_of_mul_eq_one_right hnat
    omega
  have hj0 : j = 0 := by
    have hfac := Nat.eq_one_of_mul_eq_one_left hnat
    omega
  subst m
  subst j
  have hμsucc (j : ℕ) (hj : j ≠ 0) : (μ (j + 1)).toReal = 0 := by
    have hwj := hw j
    have hpow : (2 : ℝ) ^ (j + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hjR : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj
    unfold criticalWeight at hwj
    norm_num [Nat.cast_add, Nat.cast_one] at hwj
    rcases hwj with hj' | hwj
    · exact (hjR (by exact_mod_cast hj')).elim
    · exact hwj
  have hzero (k : ℕ) (hk : k ≠ 1) : (μ k).toReal = 0 := by
    cases k with
    | zero => simp [hμ0]
    | succ j =>
        apply hμsucc
        intro hj
        subst j
        exact hk rfl
  have hmass1 : (μ 1).toReal = 1 := by
    calc
      (μ 1).toReal = ∑' k, (μ k).toReal := (tsum_eq_single 1 hzero).symm
      _ = 1 := (hasSum_mass_toReal μ).tsum_eq
  exact eq_pure_of_apply_toReal_eq_one μ hmass1

/-- The positive mass of a nonconstant critical law lies strictly between zero and one. -/
theorem positiveMass_mem_Ioo {m : ℕ} {μ : PMF ℕ} (hm : 2 ≤ m)
    (hc : CriticalLaw m μ) (hnc : ∀ a : ℕ, μ ≠ PMF.pure a) :
    0 < 1 - (μ 0).toReal ∧ 1 - (μ 0).toReal < 1 := by
  have hle : 1 - (μ 0).toReal ≤ 1 := by
    have := ENNReal.toReal_nonneg (a := μ 0)
    linarith
  have hqpos : 0 < 1 - (μ 0).toReal := by
    by_contra hq
    have hmass : (μ 0).toReal = 1 := by
      have hupper := mass_toReal_le_one μ 0
      linarith
    exact hnc 0 (eq_pure_of_apply_toReal_eq_one μ hmass)
  refine ⟨hqpos, lt_of_le_of_ne hle ?_⟩
  intro hq
  have hmass : (μ 0).toReal = 0 := by linarith
  have hμ0 : μ 0 = 0 := by
    rcases (ENNReal.toReal_eq_zero_iff (μ 0)).mp hmass with h | h
    · exact h
    · exact (PMF.apply_ne_top μ 0 h).elim
  exact hnc 1 (eq_pure_one_of_critical_of_zero hm hc hμ0)

private theorem exists_positive_atom {μ : PMF ℕ} (hq : 0 < 1 - (μ 0).toReal) :
    ∃ k, k ≠ 0 ∧ μ k ≠ 0 := by
  by_contra hn
  push Not at hn
  have hz (j : ℕ) : (μ (j + 1)).toReal = 0 := by
    have hμ : μ (j + 1) = 0 := hn (j + 1) (Nat.succ_ne_zero j)
    simp [hμ]
  have hs : ∑' j, (μ (j + 1)).toReal = 0 := by
    rw [tsum_congr hz]
    exact tsum_zero
  have hm := tsum_mass_succ μ
  linarith


/-- Conditioning a probability mass function on the positive integers. -/
noncomputable def conditionalPositive (μ : PMF ℕ) (h : ∃ k, k ≠ 0 ∧ μ k ≠ 0) : PMF ℕ :=
  μ.filter {k | k ≠ 0} h

@[simp] theorem conditionalPositive_apply_zero (μ : PMF ℕ)
    (h : ∃ k, k ≠ 0 ∧ μ k ≠ 0) : conditionalPositive μ h 0 = 0 := by
  unfold conditionalPositive
  apply PMF.filter_apply_eq_zero_of_notMem
  simp

private theorem tsum_positiveIndicator_toReal (μ : PMF ℕ) :
    (∑' k, Set.indicator {k : ℕ | k ≠ 0} μ k).toReal = 1 - (μ 0).toReal := by
  rw [ENNReal.tsum_toReal_eq]
  · have hs := (ENNReal.hasSum_toReal
      (μ.tsum_coe_indicator_ne_top {k : ℕ | k ≠ 0})).summable
    rw [hs.tsum_eq_zero_add]
    simp only [Set.indicator_of_notMem (by simp : (0 : ℕ) ∉ {k : ℕ | k ≠ 0}),
      ENNReal.toReal_zero, zero_add]
    calc
      (∑' k, (Set.indicator {k : ℕ | k ≠ 0} μ (k + 1)).toReal) =
          ∑' k, (μ (k + 1)).toReal := by
        apply tsum_congr
        intro k
        rw [Set.indicator_of_mem (show k + 1 ∈ {k : ℕ | k ≠ 0} from Nat.succ_ne_zero k)]
      _ = 1 - (μ 0).toReal := tsum_mass_succ μ
  · intro k
    by_cases hk : k ≠ 0
    · rw [Set.indicator_of_mem (show k ∈ {k : ℕ | k ≠ 0} from hk)]
      exact PMF.apply_ne_top _ _
    · rw [Set.indicator_of_notMem (show k ∉ {k : ℕ | k ≠ 0} from hk)]
      exact ENNReal.zero_ne_top

/-- Pointwise formula for the real masses of the conditional law. -/
theorem conditionalPositive_toReal_apply_succ (μ : PMF ℕ)
    (h : ∃ k, k ≠ 0 ∧ μ k ≠ 0) (k : ℕ) :
    (conditionalPositive μ h (k + 1)).toReal =
      (μ (k + 1)).toReal / (1 - (μ 0).toReal) := by
  classical
  unfold conditionalPositive
  rw [PMF.filter_apply (h := by simpa using h), ENNReal.toReal_mul, ENNReal.toReal_inv,
    tsum_positiveIndicator_toReal]
  simp [Set.indicator_of_mem, div_eq_mul_inv]

private theorem tiltedThirdWeight_conditionalPositive (μ : PMF ℕ) (m : ℕ)
    (h : ∃ k, k ≠ 0 ∧ μ k ≠ 0) :
    tiltedThirdWeight m (conditionalPositive μ h) =
      fun k => tiltedThirdWeight m μ k / (1 - (μ 0).toReal) := by
  funext k
  cases k with
  | zero => simp
  | succ k =>
      unfold tiltedThirdWeight
      rw [conditionalPositive_toReal_apply_succ]
      ring

private theorem criticalWeight_conditionalPositive_succ (μ : PMF ℕ) (m : ℕ)
    (h : ∃ k, k ≠ 0 ∧ μ k ≠ 0) (k : ℕ) :
    criticalWeight m (conditionalPositive μ h) (k + 1) =
      criticalWeight m μ (k + 1) / (1 - (μ 0).toReal) := by
  unfold criticalWeight
  rw [conditionalPositive_toReal_apply_succ]
  ring

private theorem criticalParameter_conditionalPositive {m : ℕ} {μ : PMF ℕ}
    (hm : 2 ≤ m) (hc : CriticalLaw m μ)
    (hpos : 0 < 1 - (μ 0).toReal) (_hlt : 1 - (μ 0).toReal < 1)
    (hthird : Summable (tiltedThirdWeight m μ))
    (h : ∃ k, k ≠ 0 ∧ μ k ≠ 0) :
    criticalParameter m (conditionalPositive μ h) = 1 - (μ 0).toReal := by
  have hYthird : Summable (tiltedThirdWeight m (conditionalPositive μ h)) := by
    rw [tiltedThirdWeight_conditionalPositive]
    exact hthird.div_const _
  have hY : Summable (criticalWeight m (conditionalPositive μ h)) :=
    summable_criticalWeight hm (conditionalPositive_apply_zero μ h) hYthird
  have hs : ∑' k, criticalWeight m μ (k + 1) = (μ 0).toReal := by
    have heq := tsum_criticalWeight_eq hc.1
    rw [hc.2] at heq
    linarith
  have hYsum : ∑' k, criticalWeight m (conditionalPositive μ h) k =
      (μ 0).toReal / (1 - (μ 0).toReal) := by
    rw [tsum_criticalWeight_eq hY, conditionalPositive_apply_zero]
    simp only [ENNReal.toReal_zero, neg_zero, zero_add]
    rw [tsum_congr (criticalWeight_conditionalPositive_succ μ m h), tsum_div_const, hs]
  unfold criticalParameter
  change 1 / (1 + ∑' k, criticalWeight m (conditionalPositive μ h) k) =
    1 - (μ 0).toReal
  rw [hYsum]
  have hden : 1 + (μ 0).toReal / (1 - (μ 0).toReal) ≠ 0 := by
    have hμ : 0 ≤ (μ 0).toReal := ENNReal.toReal_nonneg
    positivity
  apply (div_eq_iff hden).mpr
  field_simp [ne_of_gt hpos]
  nlinarith

private theorem standingHyp_conditionalPositive {m : ℕ} {μ : PMF ℕ}
    (hm : 2 ≤ m) (hc : CriticalLaw m μ) (hnc : ∀ a : ℕ, μ ≠ PMF.pure a)
    (hthird : Summable (tiltedThirdWeight m μ))
    (h : ∃ k, k ≠ 0 ∧ μ k ≠ 0) : StandingHyp m (conditionalPositive μ h) := by
  obtain ⟨hpos, hlt⟩ := positiveMass_mem_Ioo hm hc hnc
  refine ⟨hm, conditionalPositive_apply_zero μ h, ?_, ?_⟩
  · change Summable (tiltedThirdWeight m (conditionalPositive μ h))
    rw [tiltedThirdWeight_conditionalPositive]
    exact hthird.div_const _
  · rw [criticalParameter_conditionalPositive hm hc hpos hlt hthird h]
    exact hlt

/-- Representation of a nonconstant critical law with finite tilted third moment. -/
theorem criticalLaw_representation {m : ℕ} {μ : PMF ℕ} (hm : 2 ≤ m)
    (hc : CriticalLaw m μ) (hnc : ∀ a : ℕ, μ ≠ PMF.pure a)
    (hthird : Summable fun k : ℕ => (k : ℝ) ^ 3 * (m : ℝ) ^ k * (μ k).toReal) :
    ∃ Y : PMF ℕ, StandingHyp m Y ∧
      μ = initLaw Y (criticalParameter m Y) ∧
      criticalParameter m Y = 1 - (μ 0).toReal ∧
      Y 0 = 0 ∧
      ∀ k : ℕ, (Y (k + 1)).toReal = (μ (k + 1)).toReal / (1 - (μ 0).toReal) := by
  obtain ⟨hpos, hlt⟩ := positiveMass_mem_Ioo hm hc hnc
  have hex : ∃ k, k ≠ 0 ∧ μ k ≠ 0 := exists_positive_atom hpos
  have ht : Summable (tiltedThirdWeight m μ) := by
    unfold tiltedThirdWeight
    exact hthird
  let Y := conditionalPositive μ hex
  have hY : StandingHyp m Y := standingHyp_conditionalPositive hm hc hnc ht hex
  have hpc : criticalParameter m Y = 1 - (μ 0).toReal :=
    criticalParameter_conditionalPositive hm hc hpos hlt ht hex
  refine ⟨Y, hY, ?_, hpc, conditionalPositive_apply_zero μ hex, ?_⟩
  · rw [hpc]
    apply PMF.ext
    intro k
    apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _)).mp
    cases k with
    | zero =>
        rw [initLaw_toReal_apply_zero Y hpos.le hlt.le, hY.apply_zero]
        simp
    | succ k =>
        rw [initLaw_toReal_apply_succ Y hpos.le hlt.le]
        change (μ (k + 1)).toReal = (1 - (μ 0).toReal) *
          (conditionalPositive μ hex (k + 1)).toReal
        rw [conditionalPositive_toReal_apply_succ]
        field_simp [ne_of_gt hpos]
  · exact conditionalPositive_toReal_apply_succ μ hex


private theorem criticalWeight_pure_tsum (m a : ℕ) :
    ∑' k, criticalWeight m (PMF.pure a) k = criticalWeight m (PMF.pure a) a := by
  apply tsum_eq_single
  intro b hb
  simp [criticalWeight, PMF.pure_apply_of_ne _ _ hb]

private theorem summable_criticalWeight_pure (m a : ℕ) :
    Summable (criticalWeight m (PMF.pure a)) := by
  apply HasSum.summable (a := criticalWeight m (PMF.pure a) a)
  exact hasSum_single a (fun b hb => by simp [criticalWeight, PMF.pure_apply_of_ne _ _ hb])

/-- Criticality of a point mass is exactly the vanishing of its linear tilt. -/
theorem criticalLaw_pure_iff {m : ℕ} (hm : 0 < m) (a : ℕ) :
    CriticalLaw m (PMF.pure a) ↔ ((m : ℝ) - 1) * a - 1 = 0 := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  constructor
  · intro hc
    have hsum := hc.2
    rw [criticalWeight_pure_tsum] at hsum
    unfold criticalWeight at hsum
    rw [PMF.pure_apply_self, ENNReal.toReal_one, mul_one] at hsum
    have hp : (m : ℝ) ^ a ≠ 0 := pow_ne_zero _ hmR
    exact (mul_eq_zero.mp hsum).resolve_right hp
  · intro hlin
    refine ⟨summable_criticalWeight_pure m a, ?_⟩
    rw [criticalWeight_pure_tsum]
    unfold criticalWeight
    rw [PMF.pure_apply_self, ENNReal.toReal_one, mul_one, hlin, zero_mul]

/-- The only critical point mass is at one in the binary model. -/
theorem criticalLaw_pure_eq_two_one {m a : ℕ} (hm : 2 ≤ m)
    (hc : CriticalLaw m (PMF.pure a)) : m = 2 ∧ a = 1 := by
  have hlin := (criticalLaw_pure_iff (by omega) a).mp hc
  have hm1 : 1 ≤ m := by omega
  have hnatcast : (((m - 1 : ℕ) : ℝ) * (a : ℝ)) = 1 := by
    rw [Nat.cast_sub hm1, Nat.cast_one]
    linarith
  have hnat : (m - 1) * a = 1 := by exact_mod_cast hnatcast
  constructor
  · have h := Nat.eq_one_of_mul_eq_one_right hnat
    omega
  · exact Nat.eq_one_of_mul_eq_one_left hnat

/-- The point mass at one is critical for `m = 2`. -/
theorem criticalLaw_two_pure_one : CriticalLaw 2 (PMF.pure 1) :=
  (criticalLaw_pure_iff (by norm_num) 1).mpr (by norm_num)

/-- For deterministic `Y = 1`, the critical parameter is `1 / (m - 1)²`. -/
theorem criticalParameter_pure_one (m : ℕ) :
    criticalParameter m (PMF.pure 1) = 1 / ((m : ℝ) - 1) ^ 2 := by
  unfold criticalParameter
  change 1 / (1 + ∑' k, criticalWeight m (PMF.pure 1) k) = 1 / ((m : ℝ) - 1) ^ 2
  rw [criticalWeight_pure_tsum]
  simp only [criticalWeight, PMF.pure_apply_self, ENNReal.toReal_one, mul_one, pow_one,
    Nat.cast_one]
  congr 1
  ring

/-- The binary deterministic law is critical exactly at `p_c = 1`. -/
theorem criticalParameter_two_pure_one : criticalParameter 2 (PMF.pure 1) = 1 := by
  rw [criticalParameter_pure_one]
  norm_num

/-- The deterministic law satisfies the standing hypotheses in every arity at least three. -/
theorem standingHyp_pure_one {m : ℕ} (hm : 3 ≤ m) : StandingHyp m (PMF.pure 1) := by
  refine ⟨by omega, by simp, ?_, ?_⟩
  · change Summable (tiltedThirdWeight m (PMF.pure 1))
    apply HasSum.summable (a := tiltedThirdWeight m (PMF.pure 1) 1)
    exact hasSum_single 1
      (fun b hb => by simp [tiltedThirdWeight, PMF.pure_apply_of_ne _ _ hb])
  · rw [criticalParameter_pure_one]
    have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
    have hpos : 0 < ((m : ℝ) - 1) ^ 2 := by nlinarith [sq_nonneg ((m : ℝ) - 2)]
    apply (div_lt_one hpos).mpr
    nlinarith [sq_nonneg ((m : ℝ) - 2)]

/-- Deterministic `Y = 1` violates the standing hypotheses in the binary model. -/
theorem not_standingHyp_two_pure_one : ¬ StandingHyp 2 (PMF.pure 1) := by
  intro h
  have hlt := h.criticalParameter_lt_one
  rw [criticalParameter_two_pure_one] at hlt
  exact (lt_irrefl 1 hlt)

/-- The deterministic initial law at `p = 1` is the point mass at one. -/
theorem initLaw_pure_one_one : initLaw (PMF.pure 1) 1 = PMF.pure 1 := by
  apply PMF.ext
  intro k
  cases k with
  | zero =>
      rw [initLaw_apply_zero (PMF.pure 1) (by norm_num) (by norm_num)]
      simp
  | succ k =>
      rw [initLaw_apply_succ (PMF.pure 1) (by norm_num) (by norm_num)]
      cases k with
      | zero => simp
      | succ k => simp [PMF.pure_apply_of_ne _ _ (by omega : k + 1 + 1 ≠ 1)]

/-- The unique critical point mass is the deterministic binary representation at `p_c = 1`. -/
theorem critical_point_mass_representation :
    PMF.pure 1 = initLaw (PMF.pure 1) (criticalParameter 2 (PMF.pure 1)) := by
  rw [criticalParameter_two_pure_one, initLaw_pure_one_one]

end DerridaRetaux
