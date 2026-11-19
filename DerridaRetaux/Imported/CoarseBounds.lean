module

public import DerridaRetaux.Discrete.Identities
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Coarse bounds at criticality

This module proves the coarse critical bounds directly from the generating-function
recurrence and the first three tilted moments.  No critical asymptotics are used.
-/

@[expose] public section

open scoped ENNReal NNReal Topology BigOperators

namespace DerridaRetaux

open Filter Set

noncomputable abbrev criticalLawAt (m : ℕ) (Y : PMF ℕ) (n : ℕ) : PMF ℕ :=
  law m Y (criticalParameter m Y) n

noncomputable abbrev GM (m : ℕ) (Y : PMF ℕ) (n : ℕ) (j : ℕ) (s : ℝ) : ℝ :=
  realTiltedMoment (criticalLawAt m Y n) j s

noncomputable abbrev criticalG (m : ℕ) (Y : PMF ℕ) (n : ℕ) (s : ℝ) : ℝ :=
  realPGF (criticalLawAt m Y n) s

private lemma critical_weight_summable {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (n : ℕ) : Summable (criticalWeight m (criticalLawAt m Y n)) := by
  have h0 := summable_tilted_law_of_le_three h (criticalParameter_pos h).le
    h.criticalParameter_lt_one.le (j := 0) (by omega) n
  have h1 := summable_tilted_law_of_le_three h (criticalParameter_pos h).le
    h.criticalParameter_lt_one.le (j := 1) (by omega) n
  have hs := h1.mul_left ((m : ℝ) - 1) |>.sub h0
  apply hs.congr
  intro k
  simp only [criticalWeight, prob, pow_one]
  ring

private lemma criticalLaw_at {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) (n : ℕ) :
    CriticalLaw m (criticalLawAt m Y n) := by
  refine ⟨critical_weight_summable h n, ?_⟩
  have hd := d_critical_eq_zero h n
  simp only [d, g, realPGF, prob] at hd
  have h0 := summable_tilted_law_of_le_three h (criticalParameter_pos h).le
    h.criticalParameter_lt_one.le (j := 0) (by omega) n
  have h1 := summable_tilted_law_of_le_three h (criticalParameter_pos h).le
    h.criticalParameter_lt_one.le (j := 1) (by omega) n
  simp only [pow_zero, pow_one, one_mul] at h0 h1
  have hsub := (h1.hasSum.mul_left ((m : ℝ) - 1)).sub h0.hasSum
  calc
    (∑' k, criticalWeight m (criticalLawAt m Y n) k) =
        ∑' k : ℕ, (((m : ℝ) - 1) * ((k : ℝ) * (m : ℝ) ^ k * prob m Y
          (criticalParameter m Y) n k) - (m : ℝ) ^ k * prob m Y
          (criticalParameter m Y) n k) := by
      apply tsum_congr
      intro k
      simp only [criticalWeight, prob, pow_one]
      ring
    _ = ((m : ℝ) - 1) * (∑' k : ℕ, (k : ℝ) * (m : ℝ) ^ k *
          prob m Y (criticalParameter m Y) n k) -
        ∑' k : ℕ, (m : ℝ) ^ k * prob m Y (criticalParameter m Y) n k := hsub.tsum_eq
    _ = 0 := hd

private lemma zero_mass_pos {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) (n : ℕ) :
    0 < prob m Y (criticalParameter m Y) n 0 := by
  induction n with
  | zero =>
      rw [show prob m Y (criticalParameter m Y) 0 0 = 1 - criticalParameter m Y by
        simp only [prob, law_zero]
        rw [initLaw_toReal_apply_zero Y (criticalParameter_pos h).le
          h.criticalParameter_lt_one.le]
        simp [h.apply_zero]]
      exact sub_pos.mpr h.criticalParameter_lt_one
  | succ n ih =>
      have he : (criticalLawAt m Y n 0) ^ m ≤ criticalLawAt m Y (n + 1) 0 := by
        rw [show criticalLawAt m Y (n + 1) = step m (criticalLawAt m Y n) from law_succ ..]
        rw [step_apply_zero, ← sumLaw_apply_zero]
        exact le_add_of_nonneg_right (show (0 : ℝ≥0∞) ≤ sumLaw (criticalLawAt m Y n) m 1 from zero_le)
      have heR := ENNReal.toReal_mono (PMF.apply_ne_top _ _) he
      rw [ENNReal.toReal_pow] at heR
      exact (pow_pos ih m).trans_le heR

private lemma zero_mass_mem_Ioo {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) (n : ℕ) :
    0 < prob m Y (criticalParameter m Y) n 0 ∧
      prob m Y (criticalParameter m Y) n 0 < 1 := by
  have hs := survival_pos m Y (criticalParameter_pos h) h.criticalParameter_lt_one.le
    h.apply_zero h.two_le n
  rw [survival] at hs
  exact ⟨zero_mass_pos h n, by linarith⟩

private lemma one_le_pgf {m : ℕ} {μ : PMF ℕ} (hm : 2 ≤ m)
    (h0 : Summable fun k : ℕ => (m : ℝ) ^ k * (μ k).toReal) :
    1 ≤ realPGF μ (m : ℝ) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast ((by decide : 1 ≤ 2).trans hm)
  calc
    (1 : ℝ) = ∑' k : ℕ, (μ k).toReal := (hasSum_mass_toReal μ).tsum_eq.symm
    _ ≤ ∑' k : ℕ, (m : ℝ) ^ k * (μ k).toReal := by
      have H := hasSum_le (fun k => by
        simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ hm1 (n := k))
          (ENNReal.toReal_nonneg (a := μ k))) (hasSum_mass_toReal μ) h0.hasSum
      simpa only [(hasSum_mass_toReal μ).tsum_eq] using H
    _ = realPGF μ (m : ℝ) := rfl

private lemma one_le_criticalG {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) (n : ℕ) :
    1 ≤ g m Y (criticalParameter m Y) n := by
  apply one_le_pgf h.two_le
  · simpa only [criticalLawAt, prob, pow_zero, one_mul] using
      (summable_tilted_law_of_le_three h (criticalParameter_pos h).le
        h.criticalParameter_lt_one.le (j := 0) (by omega) n)

private lemma critical_first_moment {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) (n : ℕ) :
    ((m : ℝ) - 1) * GM m Y n 1 (m : ℝ) = g m Y (criticalParameter m Y) n := by
  have hd := d_critical_eq_zero h n
  simp only [d, GM, realTiltedMoment, pow_one, prob] at hd ⊢
  exact eq_of_sub_eq_zero hd

private lemma critical_cubic_summable {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (n : ℕ) : Summable (cubicWeight m (criticalLawAt m Y n)) := by
  have h0 := summable_tilted_law_of_le_three h (criticalParameter_pos h).le
    h.criticalParameter_lt_one.le (j := 1) (by omega) n
  have h1 := summable_tilted_law_of_le_three h (criticalParameter_pos h).le
    h.criticalParameter_lt_one.le (j := 2) (by omega) n
  have h2 := summable_tilted_law_of_le_three h (criticalParameter_pos h).le
    h.criticalParameter_lt_one.le (j := 3) (by omega) n
  have hs := ((h2.mul_left ((m : ℝ) - 1)).add
    (h1.mul_left ((m : ℝ) - 2))).sub h0
  apply hs.congr
  intro k
  simp only [cubicWeight, prob]
  ring

private lemma tiltedPi_pos {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) (n : ℕ) :
    0 < tiltedPi m Y (criticalParameter m Y) n := by
  apply Finset.prod_pos
  intro j hj
  exact pow_pos (lt_of_lt_of_le zero_lt_one (one_le_criticalG h j)) _

private lemma one_le_tiltedPi {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) (n : ℕ) :
    1 ≤ tiltedPi m Y (criticalParameter m Y) n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [tiltedPi_succ]
      have hg := one_le_pow₀ (one_le_criticalG h n) (n := m - 1)
      have H := mul_le_mul ih hg (by norm_num : (0 : ℝ) ≤ 1)
        (le_trans zero_le_one ih)
      simpa using H

/-- The basic moment data at criticality, including positivity of the zero-state mass,
the product, and the initial third moment. -/
theorem critical_moment_data {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) (n : ℕ) :
    Summable (tiltedThirdWeight m (criticalLawAt m Y n)) ∧
    d m Y (criticalParameter m Y) n = 0 ∧
    ((m : ℝ) - 1) * GM m Y n 1 (m : ℝ) = g m Y (criticalParameter m Y) n ∧
    1 ≤ g m Y (criticalParameter m Y) n ∧
    1 ≤ tiltedPi m Y (criticalParameter m Y) n ∧
    P m Y (criticalParameter m Y) n = cubicConstant m Y *
      tiltedPi m Y (criticalParameter m Y) n ∧
    0 < prob m Y (criticalParameter m Y) n 0 ∧
    prob m Y (criticalParameter m Y) n 0 < 1 := by
  refine ⟨?_, d_critical_eq_zero h n, critical_first_moment h n,
    one_le_criticalG h n, one_le_tiltedPi h n,
    P_critical_eq_cubicConstant_mul_tiltedPi h n, (zero_mass_mem_Ioo h n).1,
    (zero_mass_mem_Ioo h n).2⟩
  exact summable_tilted_third_law h (criticalParameter_pos h).le
    h.criticalParameter_lt_one.le n

noncomputable abbrev criticalB (m : ℕ) (Y : PMF ℕ) (n : ℕ) (s : ℝ) : ℝ :=
  criticalG m Y n s - ((m : ℝ) - 1) * GM m Y n 1 s

noncomputable abbrev criticalRatio (m : ℕ) (Y : PMF ℕ) (n : ℕ) (s : ℝ) : ℝ :=
  criticalG m Y n s ^ (m - 1) / s

private lemma factorialMoment_zero (μ : PMF ℕ) (s : ℝ) :
    factorialMoment μ 0 s = realPGF μ s := by
  simp [factorialMoment, realPGF]

private lemma mul_factorialMoment_one {μ : PMF ℕ} {s : ℝ}
    (h : Summable fun k : ℕ => (k.descFactorial 1 : ℝ) * s ^ (k - 1) * (μ k).toReal) :
    s * factorialMoment μ 1 s = realTiltedMoment μ 1 s := by
  rw [factorialMoment, realTiltedMoment, ← h.tsum_mul_left s]
  apply tsum_congr
  intro k
  cases k with
  | zero => simp
  | succ k => simp [pow_succ]; ring

private lemma hasDerivAt_criticalG {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (n : ℕ) {s : ℝ} (hs0 : 0 < s) (hsm : s < m) :
    HasDerivAt (criticalG m Y n) (GM m Y n 1 s / s) s := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) h.two_le)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast ((by decide : 1 ≤ 2).trans h.two_le)
  have ht := summable_tilted_third_law h (criticalParameter_pos h).le
    h.criticalParameter_lt_one.le n
  have h0 := summable_factorialMoment_of_tilted (criticalLawAt m Y n)
    (j := 0) (r := 3) (by omega) hm1 ht
  have h1 := summable_factorialMoment_of_tilted (criticalLawAt m Y n)
    (j := 1) (r := 3) (by omega) hm1 ht
  have hd := hasDerivAt_factorialMoment_of_lt (criticalLawAt m Y n) 0
    (by rw [abs_of_pos hs0]; exact hsm) hm0 h0 h1
  have hfun : factorialMoment (criticalLawAt m Y n) 0 = criticalG m Y n := by
    funext t
    exact factorialMoment_zero _ _
  simp only [zero_add] at hd
  rw [hfun] at hd
  have hval : factorialMoment (criticalLawAt m Y n) 1 s = GM m Y n 1 s / s := by
    apply mul_left_cancel₀ hs0.ne'
    rw [mul_factorialMoment_one
      (summable_factorialMoment_mono (criticalLawAt m Y n) 1 hs0.le hsm.le h1)]
    field_simp
  rwa [hval] at hd

private lemma hasDerivAt_criticalRatio {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (n : ℕ) {s : ℝ} (hs0 : 0 < s) (hsm : s < m) :
    HasDerivAt (criticalRatio m Y n)
      (-criticalG m Y n s ^ (m - 2) * criticalB m Y n s / s ^ 2) s := by
  have hG := hasDerivAt_criticalG h n hs0 hsm
  have hd := (hG.pow (m - 1)).div (hasDerivAt_id s) hs0.ne'
  convert hd using 1
  · rfl
  · have hm2 : m - 1 - 1 = m - 2 := by omega
    have hmc : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub ((by decide : 1 ≤ 2).trans h.two_le), Nat.cast_one]
    have hpow : criticalG m Y n s ^ (m - 1) =
        criticalG m Y n s ^ (m - 2) * criticalG m Y n s := by
      rw [show m - 1 = (m - 2) + 1 by have := h.two_le; omega, pow_succ]
    rw [hm2, hmc]
    dsimp [criticalB]
    field_simp [hs0.ne']
    rw [hpow]
    ring

private lemma criticalWeight_series_summable {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Summable fun k : ℕ => criticalWeight m (criticalLawAt m Y n) k * (1 - x ^ k) := by
  apply Summable.of_norm_bounded (critical_weight_summable h n).abs
  intro k
  rw [norm_mul]
  have hk : ‖1 - x ^ k‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [pow_nonneg hx0 k, pow_le_one₀ (n := k) hx0 hx1]
  calc
    ‖criticalWeight m (criticalLawAt m Y n) k‖ * ‖1 - x ^ k‖ ≤
        ‖criticalWeight m (criticalLawAt m Y n) k‖ * 1 :=
      mul_le_mul_of_nonneg_left hk (norm_nonneg _)
    _ = ‖criticalWeight m (criticalLawAt m Y n) k‖ := mul_one _

private lemma criticalB_series {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (n : ℕ) {s : ℝ} (hs0 : 0 < s) (hsm : s ≤ m) :
    criticalB m Y n s = ∑' k : ℕ, criticalWeight m (criticalLawAt m Y n) k *
      (1 - (s / m) ^ k) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) h.two_le)
  have hx0 : 0 ≤ s / m := div_nonneg hs0.le (Nat.cast_nonneg m)
  have hx1 : s / m ≤ 1 := (div_le_one hm0).mpr hsm
  have hq := criticalWeight_series_summable h n hx0 hx1
  have hG := summable_pgf h (criticalParameter_pos h).le h.criticalParameter_lt_one.le
    hs0.le hsm n
  have hM0 := summable_tilted_law_of_le_three h (criticalParameter_pos h).le
    h.criticalParameter_lt_one.le (j := 1) (by omega) n
  have hM : Summable fun k : ℕ => (k : ℝ) * s ^ k * prob m Y
      (criticalParameter m Y) n k := by
    apply Summable.of_nonneg_of_le (fun k => mul_nonneg
      (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hs0.le _)) (prob_nonneg ..)) _ hM0
    intro k
    simp only [pow_one]
    calc
      (k : ℝ) * s ^ k * (criticalLawAt m Y n k).toReal =
          (k : ℝ) * (s ^ k * (criticalLawAt m Y n k).toReal) := by ring
      _ ≤ (k : ℝ) * ((m : ℝ) ^ k * (criticalLawAt m Y n k).toReal) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hs0.le hsm k) ENNReal.toReal_nonneg) (Nat.cast_nonneg k)
      _ = (k : ℝ) * (m : ℝ) ^ k * (criticalLawAt m Y n k).toReal := by ring
  let x := s / (m : ℝ)
  have hqx : Summable fun k : ℕ => criticalWeight m (criticalLawAt m Y n) k *
      x ^ k := by
    apply Summable.of_norm_bounded (critical_weight_summable h n).abs
    intro k
    rw [norm_mul]
    have hx : ‖x ^ k‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx0 k)]
      exact pow_le_one₀ hx0 hx1 (n := k)
    simpa using mul_le_mul_of_nonneg_left hx
      (norm_nonneg (criticalWeight m (criticalLawAt m Y n) k))
  have hsplit : (∑' k : ℕ, criticalWeight m (criticalLawAt m Y n) k * (1 - x ^ k)) =
      (∑' k : ℕ, criticalWeight m (criticalLawAt m Y n) k) -
        ∑' k : ℕ, criticalWeight m (criticalLawAt m Y n) k * x ^ k := by
    rw [← (critical_weight_summable h n).tsum_sub hqx]
    apply tsum_congr
    intro k
    ring
  rw [hsplit, (criticalLaw_at h n).2]
  have hqxval : (∑' k : ℕ, criticalWeight m (criticalLawAt m Y n) k * x ^ k) =
      ((m : ℝ) - 1) * GM m Y n 1 s - criticalG m Y n s := by
    have hs := (hM.hasSum.mul_left ((m : ℝ) - 1)).sub hG.hasSum
    calc
      (∑' k : ℕ, criticalWeight m (criticalLawAt m Y n) k * x ^ k) =
          ∑' k : ℕ, (((m : ℝ) - 1) * ((k : ℝ) * s ^ k * prob m Y
            (criticalParameter m Y) n k) - s ^ k * prob m Y
            (criticalParameter m Y) n k) := by
        apply tsum_congr
        intro k
        dsimp [x]
        simp only [criticalWeight, prob, pow_one]
        rw [div_pow]
        field_simp [hm0.ne']
      _ = ((m : ℝ) - 1) * (∑' k : ℕ, (k : ℝ) * s ^ k * prob m Y
            (criticalParameter m Y) n k) - ∑' k : ℕ, s ^ k * prob m Y
            (criticalParameter m Y) n k := hs.tsum_eq
      _ = ((m : ℝ) - 1) * GM m Y n 1 s - criticalG m Y n s := by
        simp only [GM, criticalG, realTiltedMoment, realPGF, pow_one, criticalLawAt, prob]
  rw [hqxval]
  dsimp [criticalB]
  ring

private lemma criticalB_nonneg {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (n : ℕ) {s : ℝ} (hs0 : 0 < s) (hsm : s ≤ m) : 0 ≤ criticalB m Y n s := by
  rw [criticalB_series h n hs0 hsm]
  apply tsum_nonneg
  intro k
  cases k with
  | zero => simp
  | succ k =>
      apply mul_nonneg (criticalWeight_nonneg h.two_le (Nat.succ_ne_zero k))
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) h.two_le)
      have hx0 : 0 ≤ s / m := div_nonneg hs0.le (Nat.cast_nonneg m)
      have hx1 : s / m ≤ 1 := (div_le_one hm0).mpr hsm
      linarith [pow_le_one₀ (n := k + 1) hx0 hx1]

/-- At criticality, $B_n\ge0$, the ratio $G_n^eta/s$ has the displayed nonpositive
interior derivative, and $g_n^eta/m\le G_n(s)^eta/s$ on $[1,m]$. -/
theorem critical_pgf_ratio_antitone {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) (n : ℕ) :
    (∀ {s : ℝ}, 0 < s → s ≤ m → 0 ≤ criticalB m Y n s) ∧
    (∀ {s : ℝ}, 1 < s → s < m → HasDerivAt (criticalRatio m Y n)
      (-criticalG m Y n s ^ (m - 2) * criticalB m Y n s / s ^ 2) s) ∧
    (∀ {s : ℝ}, 1 ≤ s → s ≤ m → criticalRatio m Y n (m : ℝ) ≤ criticalRatio m Y n s) := by
  refine ⟨fun hs0 hsm => criticalB_nonneg h n hs0 hsm,
    fun hs1 hsm => hasDerivAt_criticalRatio h n (zero_lt_one.trans hs1) hsm, ?_⟩
  intro s hs1 hsm
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) h.two_le)
  have hdiff : DifferentiableOn ℝ (criticalRatio m Y n) (Set.Icc 1 (m : ℝ)) := by
    intro t ht
    by_cases htm : t = m
    · subst t
      have ht0 : 0 < (m : ℝ) := zero_lt_one.trans hm1
      have ht1 : 1 ≤ (m : ℝ) := hm1.le
      have htilt := summable_tilted_third_law h (criticalParameter_pos h).le
        h.criticalParameter_lt_one.le n
      have h0 := summable_factorialMoment_of_tilted (criticalLawAt m Y n)
        (j := 0) (r := 3) (by omega) ht1 htilt
      have h1 := summable_factorialMoment_of_tilted (criticalLawAt m Y n)
        (j := 1) (r := 3) (by omega) ht1 htilt
      have hdt := hasDerivWithinAt_factorialMoment (criticalLawAt m Y n) 0 ht0 le_rfl h0 h1
      have hfun : factorialMoment (criticalLawAt m Y n) 0 = criticalG m Y n := by
        funext t
        exact factorialMoment_zero _ _
      simp only [zero_add] at hdt
      rw [hfun] at hdt
      have hp := (hdt.pow (m - 1)).div
        (hasDerivAt_id (m : ℝ)).hasDerivWithinAt ht0.ne'
      exact hp.differentiableWithinAt.mono Set.Icc_subset_Iic_self
    · have hlt : t < m := lt_of_le_of_ne ht.2 htm
      exact (hasDerivAt_criticalRatio h n (lt_of_lt_of_le zero_lt_one ht.1) hlt).differentiableAt.differentiableWithinAt
  have hanti : AntitoneOn (criticalRatio m Y n) (Set.Icc 1 (m : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hdiff.continuousOn
    · intro t ht
      have ht' : 1 < t ∧ t < m := by simpa [interior_Icc] using ht
      exact (hasDerivAt_criticalRatio h n (zero_lt_one.trans ht'.1) ht'.2).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : 1 < t ∧ t < m := by simpa [interior_Icc] using ht
      rw [(hasDerivAt_criticalRatio h n (zero_lt_one.trans ht'.1) ht'.2).deriv]
      have hB := criticalB_nonneg h n (zero_lt_one.trans ht'.1) ht'.2.le
      have hG0 : 0 ≤ criticalG m Y n t := by
        apply tsum_nonneg
        intro k
        exact mul_nonneg (pow_nonneg (zero_lt_one.trans ht'.1).le _)
          (prob_nonneg m Y (criticalParameter m Y) n k)
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pow_nonneg hG0 _)) hB) (sq_nonneg t)
  exact hanti (Set.mem_Icc.mpr ⟨hs1, hsm⟩)
    (Set.mem_Icc.mpr ⟨hm1.le, le_rfl⟩) hsm

private lemma criticalRatio_tilt {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) (n : ℕ) :
    criticalRatio m Y n (m : ℝ) = g m Y (criticalParameter m Y) n ^ (m - 1) / m := rfl

private lemma criticalG_one (m : ℕ) (Y : PMF ℕ) (n : ℕ) : criticalG m Y n 1 = 1 := by
  change realPGF (law m Y (criticalParameter m Y) n) 1 = 1
  rw [realPGF_law, pgf_one]

private lemma critical_g_pow_le {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) (n : ℕ) :
    g m Y (criticalParameter m Y) n ^ (m - 1) ≤ m := by
  have hr := (critical_pgf_ratio_antitone h n).2.2 (s := 1) le_rfl
    (by exact_mod_cast ((by decide : 1 ≤ 2).trans h.two_le))
  rw [criticalRatio_tilt h n, show criticalRatio m Y n 1 = 1 by simp [criticalRatio, criticalG_one]] at hr
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) h.two_le)
  exact (div_le_one hm0).mp hr

noncomputable abbrev criticalKernel (k : ℕ) (x : ℝ) : ℝ :=
  1 - (k + 1) * x ^ k + k * x ^ (k + 1)

/-- The kernel satisfies $(1-x^k)^2/2\le L_k(x)\le1$ for $k\ge1$ and $0\le x\le1$. -/
theorem critical_kernel_bounds {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 - x ^ k) ^ 2 / 2 ≤ criticalKernel k x ∧ criticalKernel k x ≤ 1 := by
  have hpow (r : ℕ) : 0 ≤ x ^ r := pow_nonneg hx0 r
  have hpair (i : ℕ) (hi : i ∈ Finset.range k) :
      2 * x ^ k ≤ x ^ i + x ^ (k + (k - 1 - i)) := by
    have hik : i < k := Finset.mem_range.mp hi
    have hsq : (x ^ k) ^ 2 ≤ x ^ i * x ^ (k + (k - 1 - i)) := by
      calc
        (x ^ k) ^ 2 = x ^ (2 * k) := by rw [pow_two, ← pow_add]; congr 1; omega
        _ ≤ x ^ (2 * k - 1) := by
          rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ]
          exact mul_le_of_le_one_right (hpow _) hx1
        _ = x ^ i * x ^ (k + (k - 1 - i)) := by
          rw [← pow_add]
          congr 1
          omega
    exact two_mul_le_add_of_sq_le_mul (hpow i) (hpow _) hsq
  have hsum : 2 * (k : ℝ) * x ^ k ≤ ∑ r ∈ Finset.range (2 * k), x ^ r := by
    rw [show 2 * k = k + k by omega, Finset.sum_range_add]
    rw [← Finset.sum_range_reflect (fun i => x ^ (k + i)) k]
    calc
      2 * (k : ℝ) * x ^ k = ∑ _i ∈ Finset.range k, 2 * x ^ k := by
        simp [mul_assoc, mul_comm, mul_left_comm]
      _ ≤ ∑ i ∈ Finset.range k, (x ^ i + x ^ (k + (k - 1 - i))) :=
        Finset.sum_le_sum hpair
      _ = (∑ i ∈ Finset.range k, x ^ i) +
          ∑ i ∈ Finset.range k, x ^ (k + (k - 1 - i)) := Finset.sum_add_distrib
  have hmul := mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr hx1)
  have hgeom := geom_sum_mul_neg x (2 * k)
  have hmain : 2 * (k : ℝ) * x ^ k * (1 - x) ≤ 1 - x ^ (2 * k) := by
    rw [hgeom] at hmul
    simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
  have hsquare : (x ^ k) ^ 2 = x ^ (2 * k) := by
    rw [pow_two, ← pow_add]
    congr 1
    omega
  have hks : x ^ (k + 1) = x ^ k * x := pow_succ x k
  constructor
  · dsimp [criticalKernel]
    rw [← hsquare] at hmain
    rw [hks]
    nlinarith
  · have hnonneg : 0 ≤ (x ^ k) * ((k + 1 : ℝ) - k * x) := by
      apply mul_nonneg (hpow k)
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    dsimp [criticalKernel]
    rw [hks]
    nlinarith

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

noncomputable abbrev criticalDelta (m : ℕ) (Y : PMF ℕ) (n : ℕ) (s : ℝ) : ℝ :=
  criticalG m Y n s - (s - 1) * GM m Y n 1 s -
    ((m : ℝ) - 1) * (1 - s / m) * (GM m Y n 2 s + GM m Y n 1 s)

private lemma summable_GM_at {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (n j : ℕ) (hj : j ≤ 3) {s : ℝ} (hs0 : 0 < s) (hsm : s ≤ m) :
    Summable fun k : ℕ => (k : ℝ) ^ j * s ^ k * prob m Y
      (criticalParameter m Y) n k := by
  have hM0 := summable_tilted_law_of_le_three h (criticalParameter_pos h).le
    h.criticalParameter_lt_one.le (j := j) hj n
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg k) _) (pow_nonneg hs0.le _))
    (prob_nonneg ..)) _ hM0
  intro k
  calc
    (k : ℝ) ^ j * s ^ k * prob m Y (criticalParameter m Y) n k =
        (k : ℝ) ^ j * (s ^ k * prob m Y (criticalParameter m Y) n k) := by ring
    _ ≤ (k : ℝ) ^ j * ((m : ℝ) ^ k * prob m Y (criticalParameter m Y) n k) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs0.le hsm k)
          (prob_nonneg m Y (criticalParameter m Y) n k)) (pow_nonneg (Nat.cast_nonneg k) _)
    _ = (k : ℝ) ^ j * (m : ℝ) ^ k * prob m Y (criticalParameter m Y) n k := by ring

private lemma criticalWeight_pos_sum {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (n : ℕ) : Summable (fun k : ℕ => criticalWeight m (criticalLawAt m Y n) (k + 1)) ∧
      (∑' k : ℕ, criticalWeight m (criticalLawAt m Y n) (k + 1)) =
        prob m Y (criticalParameter m Y) n 0 := by
  have hq := critical_weight_summable h n
  have hs := tsum_criticalWeight_eq hq
  rw [(criticalLaw_at h n).2] at hs
  refine ⟨(summable_nat_add_iff 1).mpr hq, ?_⟩
  change _ = (criticalLawAt m Y n 0).toReal
  linarith

private lemma criticalWeight_le_one {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (n k : ℕ) : criticalWeight m (criticalLawAt m Y n) (k + 1) ≤ 1 := by
  have hsum := criticalWeight_pos_sum h n
  have hz := zero_mass_mem_Ioo h n
  calc
    criticalWeight m (criticalLawAt m Y n) (k + 1) ≤
        ∑' j : ℕ, criticalWeight m (criticalLawAt m Y n) (j + 1) :=
      hsum.1.le_tsum k (fun i _ => criticalWeight_nonneg h.two_le (Nat.succ_ne_zero i))
    _ = prob m Y (criticalParameter m Y) n 0 := hsum.2
    _ ≤ 1 := hz.2.le

private lemma criticalDelta_series_summable {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Summable fun k : ℕ => criticalWeight m (criticalLawAt m Y n) k * criticalKernel k x := by
  apply Summable.of_norm_bounded (critical_weight_summable h n).abs
  intro k
  rw [norm_mul]
  have hk : ‖criticalKernel k x‖ ≤ 1 := by
    cases k with
    | zero => simp [criticalKernel]
    | succ k =>
        have hb := critical_kernel_bounds (Nat.succ_le_succ (Nat.zero_le k)) hx0 hx1
        rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (by positivity) hb.1)]
        exact hb.2
  simpa using mul_le_mul_of_nonneg_left hk
    (norm_nonneg (criticalWeight m (criticalLawAt m Y n) k))

private lemma criticalDelta_series {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (n : ℕ) {s : ℝ} (hs1 : 1 ≤ s) (hsm : s ≤ m) :
    criticalDelta m Y n s = ∑' k : ℕ, criticalWeight m (criticalLawAt m Y n) k *
      criticalKernel k (s / m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) h.two_le)
  have hs0 : 0 < s := zero_lt_one.trans_le hs1
  have hx0 : 0 ≤ s / m := div_nonneg hs0.le (Nat.cast_nonneg m)
  have hx1 : s / m ≤ 1 := (div_le_one hm0).mpr hsm
  have hG := summable_pgf h (criticalParameter_pos h).le h.criticalParameter_lt_one.le
    hs0.le hsm n
  have hM1 := summable_GM_at h n 1 (by omega) hs0 hsm
  simp only [pow_one] at hM1
  have hM2 := summable_GM_at h n 2 (by omega) hs0 hsm
  have hq := critical_weight_summable h n
  have hL := criticalDelta_series_summable h n hx0 hx1
  have hs := ((hG.hasSum.add hM1.hasSum).sub
    ((hM1.hasSum.mul_left s).add
      ((hM2.hasSum.add hM1.hasSum).mul_left (((m : ℝ) - 1) * (1 - s / m))))).add hq.hasSum
  have heq : (∑' k : ℕ, criticalWeight m (criticalLawAt m Y n) k * criticalKernel k (s / m)) =
      (∑' k : ℕ, s ^ k * prob m Y (criticalParameter m Y) n k) +
        (∑' k : ℕ, (k : ℝ) * s ^ k * prob m Y (criticalParameter m Y) n k) -
      ((s * ∑' k : ℕ, (k : ℝ) * s ^ k * prob m Y (criticalParameter m Y) n k) +
        ((m : ℝ) - 1) * (1 - s / m) *
          ((∑' k : ℕ, (k : ℝ) ^ 2 * s ^ k * prob m Y (criticalParameter m Y) n k) +
            ∑' k : ℕ, (k : ℝ) * s ^ k * prob m Y (criticalParameter m Y) n k)) +
      ∑' k : ℕ, criticalWeight m (criticalLawAt m Y n) k := by
    rw [← hs.tsum_eq]
    apply tsum_congr
    intro k
    simp only [criticalWeight, criticalKernel, prob]
    simp only [div_pow]
    field_simp [hm0.ne', pow_ne_zero k hm0.ne', pow_ne_zero (k + 1) hm0.ne']
    ring
  rw [heq]
  dsimp [criticalDelta]
  rw [(criticalLaw_at h n).2]
  simp only [GM, criticalG, realTiltedMoment, realPGF, pow_one, criticalLawAt, prob]
  ring

private lemma criticalDelta_eq_zero {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (n : ℕ) : criticalDelta m Y n (m : ℝ) = 0 := by
  rw [criticalDelta_series h n (by exact_mod_cast ((by decide : 1 ≤ 2).trans h.two_le)) le_rfl]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) h.two_le)
  rw [div_self hm0.ne']
  simp [criticalKernel]

private lemma criticalWeight_kernel_le {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (n k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    criticalWeight m (criticalLawAt m Y n) (k + 1) * criticalKernel (k + 1) x ≤
      criticalWeight m (criticalLawAt m Y n) (k + 1) := by
  have hq := criticalWeight_nonneg (μ := criticalLawAt m Y n) h.two_le (Nat.succ_ne_zero k)
  have hb := critical_kernel_bounds (Nat.succ_le_succ (Nat.zero_le k)) hx0 hx1
  exact mul_le_of_le_one_right hq hb.2

/-- The delta series has the expected nonnegative bounds and the quadratic lower bound. -/
theorem critical_delta_series_bounds {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (n : ℕ) {s : ℝ} (hs1 : 1 ≤ s) (hsm : s ≤ m) :
    criticalDelta m Y n s = ∑' k : ℕ, criticalWeight m (criticalLawAt m Y n) k *
        criticalKernel k (s / m) ∧
    0 ≤ criticalDelta m Y n s ∧
    criticalDelta m Y n s ≤ prob m Y (criticalParameter m Y) n 0 ∧
    criticalDelta m Y n s ≥ prob m Y (criticalParameter m Y) n 0 *
      (1 - s / m) ^ 2 / 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) h.two_le)
  have hs0 : 0 < s := zero_lt_one.trans_le hs1
  have hx0 : 0 ≤ s / m := div_nonneg hs0.le (Nat.cast_nonneg m)
  have hx1 : s / m ≤ 1 := (div_le_one hm0).mpr hsm
  have hL := criticalDelta_series_summable h n hx0 hx1
  have hpos := criticalWeight_pos_sum h n
  have hshift : (∑' k : ℕ, criticalWeight m (criticalLawAt m Y n) k *
      criticalKernel k (s / m)) = ∑' k : ℕ,
      criticalWeight m (criticalLawAt m Y n) (k + 1) * criticalKernel (k + 1) (s / m) := by
    rw [hL.tsum_eq_zero_add]
    simp [criticalKernel]
  refine ⟨criticalDelta_series h n hs1 hsm, ?_, ?_, ?_⟩
  · rw [criticalDelta_series h n hs1 hsm, hshift]
    apply tsum_nonneg
    intro k
    exact mul_nonneg (criticalWeight_nonneg h.two_le (Nat.succ_ne_zero k))
      (le_trans (by positivity)
        (critical_kernel_bounds (Nat.succ_le_succ (Nat.zero_le k)) hx0 hx1).1)
  · rw [criticalDelta_series h n hs1 hsm, hshift, ← hpos.2]
    apply hasSum_le (fun k => criticalWeight_kernel_le h n k hx0 hx1)
      ((summable_nat_add_iff 1).mpr hL |>.hasSum) hpos.1.hasSum
  · rw [criticalDelta_series h n hs1 hsm, hshift, ← hpos.2]
    have hright := hpos.1.hasSum.mul_right ((1 - s / m) ^ 2 / 2)
    have H := hasSum_le (fun k => ?_) hright ((summable_nat_add_iff 1).mpr hL |>.hasSum)
    · convert H using 1 <;> ring
    have hk := critical_kernel_bounds (Nat.succ_le_succ (Nat.zero_le k)) hx0 hx1
    have hq := criticalWeight_nonneg (μ := criticalLawAt m Y n) h.two_le (Nat.succ_ne_zero k)
    have hpow : (1 - (s / m) ^ (k + 1)) ^ 2 ≥ (1 - s / m) ^ 2 := by
      have hxk : 1 - s / m ≤ 1 - (s / m) ^ (k + 1) := by
        have hp : (s / m) ^ (k + 1) ≤ s / m := by
          rw [pow_succ]
          exact mul_le_of_le_one_left hx0 (pow_le_one₀ hx0 hx1)
        linarith
      exact pow_le_pow_left₀ (sub_nonneg.mpr hx1) hxk 2
    calc
      criticalWeight m (criticalLawAt m Y n) (k + 1) * ((1 - s / m) ^ 2 / 2) ≤
          criticalWeight m (criticalLawAt m Y n) (k + 1) *
            ((1 - (s / m) ^ (k + 1)) ^ 2 / 2) := by
        have heq := mul_le_mul_of_nonneg_left hpow hq
        nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hk.1 hq

private lemma cast_descFactorial_two_real (k : ℕ) :
    (k.descFactorial 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
  cases k with
  | zero => simp
  | succ k => simp [Nat.descFactorial_succ]; ring

private lemma pow_two_mul_factorialMoment_two {μ : PMF ℕ} {s : ℝ}
    (hF : Summable fun k : ℕ => (k.descFactorial 2 : ℝ) * s ^ (k - 2) * (μ k).toReal)
    (h1 : Summable fun k : ℕ => (k : ℝ) * s ^ k * (μ k).toReal)
    (h2 : Summable fun k : ℕ => (k : ℝ) ^ 2 * s ^ k * (μ k).toReal) :
    s ^ 2 * factorialMoment μ 2 s = realTiltedMoment μ 2 s - realTiltedMoment μ 1 s := by
  simp only [factorialMoment, realTiltedMoment, pow_one]
  rw [← (h2.hasSum.sub h1.hasSum).tsum_eq, ← hF.tsum_mul_left (s ^ 2)]
  apply tsum_congr
  intro k
  cases k with
  | zero => simp
  | succ k =>
      cases k with
      | zero => simp
      | succ k =>
          rw [cast_descFactorial_two_real, show k + 1 + 1 - 2 = k by omega]
          have hp : s ^ 2 * s ^ k = s ^ (k + 1 + 1) := by
            rw [show k + 1 + 1 = (k + 1) + 1 by omega, pow_add, pow_add, pow_two]
            ring
          push_cast
          linear_combination (((k : ℝ) + 1 + 1) * (μ (k + 1 + 1)).toReal) * hp

private lemma criticalDelta_factorial {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (n : ℕ) {s : ℝ} (hs0 : 0 < s) (hsm : s ≤ m) :
    criticalDelta m Y n s = criticalG m Y n s - (s - 1) * s *
      factorialMoment (criticalLawAt m Y n) 1 s -
      ((m : ℝ) - 1) * (1 - s / m) *
        (2 * s * factorialMoment (criticalLawAt m Y n) 1 s +
          s ^ 2 * factorialMoment (criticalLawAt m Y n) 2 s) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast ((by decide : 1 ≤ 2).trans h.two_le)
  have ht := summable_tilted_third_law h (criticalParameter_pos h).le
    h.criticalParameter_lt_one.le n
  have h1 := summable_factorialMoment_of_tilted (criticalLawAt m Y n)
    (j := 1) (r := 3) (by omega) hm1 ht
  have h2 := summable_factorialMoment_of_tilted (criticalLawAt m Y n)
    (j := 2) (r := 3) (by omega) hm1 ht
  have h1s := summable_factorialMoment_mono (criticalLawAt m Y n) 1 hs0.le hsm h1
  have h2s := summable_factorialMoment_mono (criticalLawAt m Y n) 2 hs0.le hsm h2
  have hM1 := mul_factorialMoment_one h1s
  have hM2 := pow_two_mul_factorialMoment_two h2s
    (by simpa only [criticalLawAt, prob, pow_one] using summable_GM_at h n 1 (by omega) hs0 hsm)
    (by simpa only [criticalLawAt, prob, pow_one] using summable_GM_at h n 2 (by omega) hs0 hsm)
  dsimp [criticalDelta, GM]
  rw [← hM1]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) h.two_le)
  field_simp [hm0.ne']
  linear_combination ((m : ℝ) - 1) * (m - s) * hM2 + ((m : ℝ) - 1) * (m - s) * hM1

private lemma hasDerivAt_factorial_critical {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (n j : ℕ) (hj : j + 1 ≤ 3) {s : ℝ} (hs0 : 0 < s) (hsm : s < m) :
    HasDerivAt (factorialMoment (criticalLawAt m Y n) j)
      (factorialMoment (criticalLawAt m Y n) (j + 1) s) s := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) h.two_le)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast ((by decide : 1 ≤ 2).trans h.two_le)
  have ht := summable_tilted_third_law h (criticalParameter_pos h).le
    h.criticalParameter_lt_one.le n
  have h0 := summable_factorialMoment_of_tilted (criticalLawAt m Y n)
    (j := j) (r := 3) (by omega) hm1 ht
  have h1 := summable_factorialMoment_of_tilted (criticalLawAt m Y n)
    (j := j + 1) (r := 3) hj hm1 ht
  exact hasDerivAt_factorialMoment_of_lt (criticalLawAt m Y n) j
    (by rw [abs_of_pos hs0]; exact hsm) hm0 h0 h1

private lemma hasDerivAt_G_factorial {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (n : ℕ) {s : ℝ} (hs0 : 0 < s) (hsm : s < m) :
    HasDerivAt (criticalG m Y n) (factorialMoment (criticalLawAt m Y n) 1 s) s := by
  have hd := hasDerivAt_factorial_critical h n 0 (by omega) hs0 hsm
  have hfun : factorialMoment (criticalLawAt m Y n) 0 = criticalG m Y n := by
    funext t
    exact factorialMoment_zero _ _
  simpa only [zero_add, hfun] using hd

private noncomputable def deltaJet (m : ℕ) (s G F1 F2 : ℝ) : ℝ :=
  G - (s - 1) * s * F1 - ((m : ℝ) - 1) * (1 - s / m) * (2 * s * F1 + s ^ 2 * F2)

private lemma criticalDelta_eq_deltaJet {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (n : ℕ) {s : ℝ} (hs0 : 0 < s) (hsm : s ≤ m) :
    criticalDelta m Y n s = deltaJet m s (criticalG m Y n s)
      (factorialMoment (criticalLawAt m Y n) 1 s)
      (factorialMoment (criticalLawAt m Y n) 2 s) := by
  rw [criticalDelta_factorial h n hs0 hsm]
  rfl

/-- One-step identity for the defect series, valid throughout $1<s<m$. -/
theorem critical_delta_step {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) (n : ℕ)
    {s : ℝ} (hs1 : 1 < s) (hsm : s < m) :
    criticalDelta m Y (n + 1) s = (m / s) * criticalG m Y n s ^ (m - 1) *
        criticalDelta m Y n s - ((m - s) / s) * criticalG m Y n s ^ (m - 2) *
          criticalB m Y n s ^ 2 := by
  have hs0 : 0 < s := zero_lt_one.trans hs1
  let G : ℝ → ℝ := criticalG m Y n
  let F1 : ℝ → ℝ := factorialMoment (criticalLawAt m Y n) 1
  let F2 : ℝ → ℝ := factorialMoment (criticalLawAt m Y n) 2
  let ζ : ℝ := prob m Y (criticalParameter m Y) n 0
  let R : ℝ → ℝ := fun t => t⁻¹ * G t ^ m + (1 - t⁻¹) * ζ ^ m
  let R1 : ℝ → ℝ := fun t => t⁻¹ * ((m : ℝ) * G t ^ (m - 1) * F1 t) +
    (t⁻¹ * t⁻¹) * (ζ ^ m - G t ^ m)
  let R2 : ℝ → ℝ := fun t =>
    (-(t⁻¹ * t⁻¹) * ((m : ℝ) * G t ^ (m - 1) * F1 t) +
      t⁻¹ * ((m : ℝ) * (((m : ℝ) - 1) * G t ^ (m - 2) * F1 t ^ 2 + G t ^ (m - 1) * F2 t))) +
    ((-2 * (t⁻¹ * t⁻¹) * t⁻¹) * (ζ ^ m - G t ^ m) - (t⁻¹ * t⁻¹) * ((m : ℝ) * G t ^ (m - 1) * F1 t))
  have hG : HasDerivAt G (F1 s) s := hasDerivAt_G_factorial h n hs0 hsm
  have hF1 : HasDerivAt F1 (F2 s) s := hasDerivAt_factorial_critical h n 1 (by omega) hs0 hsm
  have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-(s⁻¹ * s⁻¹)) s := by
    have hd := (hasDerivAt_id s).inv hs0.ne'
    convert hd using 1
    · funext t
      rfl
    · simp only [id_eq]
      field_simp [hs0.ne']
  have hR : HasDerivAt R (R1 s) s := by
    have hd := (hinv.mul (hG.pow m)).add
      (((hasDerivAt_const s (1 : ℝ)).sub hinv).const_mul (ζ ^ m))
    convert hd using 1
    · funext t
      dsimp [R]
      ring
    · dsimp [R1]
      field_simp [hs0.ne']
      ring
  have hR1 : HasDerivAt R1 (R2 s) s := by
    have hA := hinv.mul (((hG.pow (m - 1)).mul hF1).const_mul (m : ℝ))
    have hB := (hinv.mul hinv).mul ((hasDerivAt_const s (ζ ^ m)).sub (hG.pow m))
    have hd := hA.add hB
    convert hd using 1
    · funext t
      dsimp [R1]
      ring
    · dsimp [R2]
      have hm2 : m - 1 - 1 = m - 2 := by omega
      have hmc : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub ((by decide : 1 ≤ 2).trans h.two_le), Nat.cast_one]
      simp only [hm2, hmc]
      field_simp [hs0.ne']
      ring
  have hnext : HasDerivAt (criticalG m Y (n + 1)) (R1 s) s := by
    apply hR.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs0 hsm] with t ht
    change realPGF (law m Y (criticalParameter m Y) (n + 1)) t = R t
    rw [law_succ]
    dsimp [R, G, ζ, criticalG, criticalLawAt]
    simpa only [law_succ] using (pgf_identity h (criticalParameter_pos h).le h.criticalParameter_lt_one.le n ht.1 ht.2.le)
  have hnext1 : factorialMoment (criticalLawAt m Y (n + 1)) 1 s = R1 s :=
    (hasDerivAt_G_factorial h (n + 1) hs0 hsm).unique hnext
  have hR1next : HasDerivAt (factorialMoment (criticalLawAt m Y (n + 1)) 1) (R2 s) s := by
    apply hR1.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs0 hsm] with t ht
    have htG : HasDerivAt G (F1 t) t := hasDerivAt_G_factorial h n ht.1 ht.2
    have htinv : HasDerivAt (fun u : ℝ => u⁻¹) (-(t⁻¹ * t⁻¹)) t := by
      have hd := (hasDerivAt_id t).inv ht.1.ne'
      convert hd using 1
      · funext u
        rfl
      · simp only [id_eq]
        field_simp [ht.1.ne']
    have hd := (htinv.mul (htG.pow m)).add
      (((hasDerivAt_const t (1 : ℝ)).sub htinv).const_mul (ζ ^ m))
    have hRt : HasDerivAt R (R1 t) t := by
      convert hd using 1
      · funext u
        dsimp [R]
        ring
      · dsimp [R1]
        field_simp [ht.1.ne']
        ring
    have hnt : HasDerivAt (criticalG m Y (n + 1)) (R1 t) t := by
      apply hRt.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      change realPGF (law m Y (criticalParameter m Y) (n + 1)) u = R u
      rw [law_succ]
      dsimp [R, G, ζ, criticalG, criticalLawAt]
      simpa only [law_succ] using (pgf_identity h (criticalParameter_pos h).le
        h.criticalParameter_lt_one.le n hu.1 hu.2.le)
    exact (hasDerivAt_G_factorial h (n + 1) ht.1 ht.2).unique hnt
  have hnext2 : factorialMoment (criticalLawAt m Y (n + 1)) 2 s = R2 s :=
    (hasDerivAt_factorial_critical h (n + 1) 1 (by omega) hs0 hsm).unique hR1next
  rw [criticalDelta_eq_deltaJet h (n + 1) hs0 hsm.le,
    criticalDelta_eq_deltaJet h n hs0 hsm.le, hnext1, hnext2]
  have hrec : criticalG m Y (n + 1) s = R s :=
    pgf_identity h (criticalParameter_pos h).le h.criticalParameter_lt_one.le n hs0 hsm.le
  rw [hrec]
  have hpow1_gen (a : ℝ) : a ^ m = a ^ (m - 1) * a := by
    rw [show m = (m - 1) + 1 by have := h.two_le; omega, pow_succ]
    simp only [Nat.add_sub_cancel]
  have hpow1 : criticalG m Y n s ^ m = criticalG m Y n s ^ (m - 1) * criticalG m Y n s :=
    hpow1_gen _
  have hpow2_gen (a : ℝ) : a ^ (m - 1) = a ^ (m - 2) * a := by
    rw [show m - 1 = (m - 2) + 1 by have := h.two_le; omega, pow_succ]
  have hpow2 : criticalG m Y n s ^ (m - 1) = criticalG m Y n s ^ (m - 2) * criticalG m Y n s :=
    hpow2_gen _
  have hB : criticalB m Y n s = G s - ((m : ℝ) - 1) * s * F1 s := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast ((by decide : 1 ≤ 2).trans h.two_le)
    have ht := summable_tilted_third_law h (criticalParameter_pos h).le
      h.criticalParameter_lt_one.le n
    have h1 := summable_factorialMoment_of_tilted (criticalLawAt m Y n)
      (j := 1) (r := 3) (by omega) hm1 ht
    have h1s := summable_factorialMoment_mono (criticalLawAt m Y n) 1 hs0.le hsm.le h1
    dsimp [criticalB, G, F1, GM]
    rw [← mul_factorialMoment_one h1s]
    ring
  change deltaJet m s (R s) (R1 s) (R2 s) =
    (m / s) * G s ^ (m - 1) * deltaJet m s (G s) (F1 s) (F2 s) -
      ((m - s) / s) * G s ^ (m - 2) * criticalB m Y n s ^ 2
  dsimp [deltaJet, R, R1, R2]
  simp only [hB, hpow1_gen (G s), hpow2_gen (G s)]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) h.two_le)
  field_simp [hs0.ne', hm0.ne']
  simp only [Nat.add_sub_cancel, pow_two, sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc]
  ring_nf

private lemma zero_mass_le_criticalG {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (n : ℕ) {s : ℝ} (hs0 : 0 < s) (hsm : s ≤ m) :
    prob m Y (criticalParameter m Y) n 0 ≤ criticalG m Y n s := by
  have hsum := summable_pgf h (criticalParameter_pos h).le h.criticalParameter_lt_one.le
    hs0.le hsm n
  have H := hsum.sum_le_tsum {0} (fun k _ => mul_nonneg (pow_nonneg hs0.le k) (prob_nonneg ..))
  change prob m Y (criticalParameter m Y) n 0 ≤
    ∑' k : ℕ, s ^ k * (law m Y (criticalParameter m Y) n k).toReal
  calc
    prob m Y (criticalParameter m Y) n 0 =
        s ^ 0 * (law m Y (criticalParameter m Y) n 0).toReal := by simp [prob]
    _ = ∑ k ∈ ({0} : Finset ℕ), s ^ k *
        (law m Y (criticalParameter m Y) n k).toReal := by simp
    _ ≤ _ := H

private lemma tsum_succ_eq_of_zero {f : ℕ → ℝ} (hf : Summable f) (h0 : f 0 = 0) :
    (∑' k : ℕ, f (k + 1)) = ∑' k : ℕ, f k := by
  have heq := hf.tsum_eq_zero_add
  rw [h0, zero_add] at heq
  exact heq.symm

private lemma criticalB_sq_le_delta {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (n : ℕ) {s : ℝ} (hs1 : 1 ≤ s) (hsm : s ≤ m) :
    criticalB m Y n s ^ 2 ≤ 2 * prob m Y (criticalParameter m Y) n 0 *
      criticalDelta m Y n s := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) h.two_le)
  have hs0 : 0 < s := zero_lt_one.trans_le hs1
  have hx0 : 0 ≤ s / m := div_nonneg hs0.le (Nat.cast_nonneg m)
  have hx1 : s / m ≤ 1 := (div_le_one hm0).mpr hsm
  let q : ℕ → ℝ := fun k => criticalWeight m (criticalLawAt m Y n) (k + 1)
  let r : ℕ → ℝ := fun k => q k * (1 - (s / m) ^ (k + 1))
  have hq0 : ∀ k, 0 ≤ q k := fun k => criticalWeight_nonneg h.two_le (Nat.succ_ne_zero k)
  have hq1 : ∀ k, q k ≤ 1 := fun k => criticalWeight_le_one h n k
  have hpos := criticalWeight_pos_sum h n
  have hB := criticalWeight_series_summable h n hx0 hx1
  have hBshift := (summable_nat_add_iff 1).mpr hB
  have hr : Summable r := hBshift
  have hL := (summable_nat_add_iff 1).mpr (criticalDelta_series_summable h n hx0 hx1)
  have hcs := tsum_sq_le_mul_of_nonneg (fun k => mul_nonneg (by norm_num) (hq0 k))
    (fun k => mul_nonneg (hq0 k) (le_trans (by positivity)
      (critical_kernel_bounds (Nat.succ_le_succ (Nat.zero_le k)) hx0 hx1).1))
    (hpos.1.mul_left 2) hL hr (fun k => by
      have hk := critical_kernel_bounds (Nat.succ_le_succ (Nat.zero_le k)) hx0 hx1
      dsimp [r, q]
      rw [mul_pow]
      calc
        q k ^ 2 * (1 - (s / m) ^ (k + 1)) ^ 2 =
            2 * q k * (q k * ((1 - (s / m) ^ (k + 1)) ^ 2 / 2)) := by ring
        _ ≤ 2 * q k * (q k * criticalKernel (k + 1) (s / m)) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hk.1 (hq0 k)) (mul_nonneg (by norm_num) (hq0 k)))
  have hBval : (∑' k, r k) = criticalB m Y n s := by
    calc
      (∑' k, r k) = ∑' k : ℕ, criticalWeight m (criticalLawAt m Y n) k *
        (1 - (s / m) ^ k) := tsum_succ_eq_of_zero hB (by simp)
      _ = criticalB m Y n s := (criticalB_series h n hs0 hsm).symm
  have hLval : (∑' k : ℕ, criticalWeight m (criticalLawAt m Y n) (k + 1) *
      criticalKernel (k + 1) (s / m)) = criticalDelta m Y n s := by
    calc
      _ = ∑' k : ℕ, criticalWeight m (criticalLawAt m Y n) k *
        criticalKernel k (s / m) := tsum_succ_eq_of_zero ((summable_nat_add_iff 1).mp hL)
          (by simp [criticalKernel])
      _ = criticalDelta m Y n s := (criticalDelta_series h n hs1 hsm).symm
  have hfval : (∑' k : ℕ, 2 * q k) = 2 * prob m Y (criticalParameter m Y) n 0 := by
    rw [← hpos.2, hpos.1.tsum_mul_left 2]
  rw [hfval, hLval] at hcs
  rwa [← hBval]

/-- The one-sided recurrence lower bound used at a fixed moving point. -/
theorem critical_delta_step_lower {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) (n : ℕ)
    {s : ℝ} (hs1 : 1 < s) (hms : m / 2 < s) (hsm : s < m) :
    ((2 * s - m) / m) * g m Y (criticalParameter m Y) n ^ (m - 1) *
        criticalDelta m Y n s ≤ criticalDelta m Y (n + 1) s := by
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hm0 : (0 : ℝ) < m := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) h.two_le)
  have hms0 : 0 ≤ (m : ℝ) - s := sub_nonneg.mpr hsm.le
  have hsmm0 : 0 ≤ 2 * s - m := by linarith
  have hD := (critical_delta_series_bounds h n hs1.le hsm.le).2.1
  have hB := criticalB_sq_le_delta h n hs1.le hsm.le
  have hζ := zero_mass_le_criticalG h n hs0 hsm.le
  have hpow (a : ℝ) : a ^ (m - 1) = a ^ (m - 2) * a := by
    rw [show m - 1 = (m - 2) + 1 by have := h.two_le; omega, pow_succ]
  have hratio := (critical_pgf_ratio_antitone h n).2.2 hs1.le hsm.le
  dsimp [criticalRatio] at hratio
  change g m Y (criticalParameter m Y) n ^ (m - 1) / (m : ℝ) ≤
    criticalG m Y n s ^ (m - 1) / s at hratio
  rw [critical_delta_step h n hs1 hsm]
  have hloss : ((m - s) / s) * criticalG m Y n s ^ (m - 2) *
      criticalB m Y n s ^ 2 ≤
      ((m - s) / s) * criticalG m Y n s ^ (m - 2) *
        (2 * criticalG m Y n s * criticalDelta m Y n s) := by
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (div_nonneg hms0 hs0.le) (pow_nonneg
      (le_trans (prob_nonneg ..) hζ) _))
    exact hB.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hζ (by norm_num)) hD)
  have hmain : ((2 * s - m) / s) * criticalG m Y n s ^ (m - 1) *
      criticalDelta m Y n s ≤
      (m / s) * criticalG m Y n s ^ (m - 1) * criticalDelta m Y n s -
        ((m - s) / s) * criticalG m Y n s ^ (m - 2) *
          criticalB m Y n s ^ 2 := by
    calc
      _ = (m / s) * criticalG m Y n s ^ (m - 1) * criticalDelta m Y n s -
          ((m - s) / s) * criticalG m Y n s ^ (m - 2) *
            (2 * criticalG m Y n s * criticalDelta m Y n s) := by
        rw [hpow]
        field_simp [hs0.ne']
        ring
      _ ≤ _ := sub_le_sub_left hloss _
  apply hmain.trans' 
  have hratio' : g m Y (criticalParameter m Y) n ^ (m - 1) ≤
      (m : ℝ) * criticalG m Y n s ^ (m - 1) / s := by
    apply (div_le_div_iff_of_pos_right hm0).mp
    convert hratio using 1 <;> field_simp [hm0.ne']
  calc
    ((2 * s - m) / m) * g m Y (criticalParameter m Y) n ^ (m - 1) *
        criticalDelta m Y n s ≤
      ((2 * s - m) / m) * ((m : ℝ) * criticalG m Y n s ^ (m - 1) / s) *
        criticalDelta m Y n s := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hratio' (div_nonneg hsmm0 hm0.le)) hD
    _ = ((2 * s - m) / s) * criticalG m Y n s ^ (m - 1) *
        criticalDelta m Y n s := by
      field_simp [hm0.ne', hs0.ne']

private lemma initial_cubic_le_third {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    cubicConstant m Y ≤ 2 * ((m : ℝ) - 1) * GM m Y 0 3 (m : ℝ) := by
  rw [← P_zero_critical h]
  have hthird := summable_tilted_law_of_le_three h (criticalParameter_pos h).le
    h.criticalParameter_lt_one.le (j := 3) (by omega) 0
  change (∑' k : ℕ, cubicWeight m (criticalLawAt m Y 0) k) ≤
    2 * ((m : ℝ) - 1) * ∑' k : ℕ, (k : ℝ) ^ 3 * (m : ℝ) ^ k *
      prob m Y (criticalParameter m Y) 0 k
  apply hasSum_le _ (critical_cubic_summable h 0).hasSum
    (hthird.hasSum.mul_left (2 * ((m : ℝ) - 1)))
  intro k
  cases k with
  | zero => simp [cubicWeight, prob]
  | succ k =>
      have hm : (2 : ℝ) ≤ m := by exact_mod_cast h.two_le
      have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      have hlin : 0 ≤ ((m : ℝ) - 1) * ((k : ℝ) + 1) - 1 := by
        simpa only [Nat.cast_succ] using
          criticalLinearFactor_nonneg h.two_le (Nat.succ_ne_zero k)
      have hfac : ((k : ℝ) + 1) * (((k : ℝ) + 1) + 1) *
          (((m : ℝ) - 1) * ((k : ℝ) + 1) - 1) ≤
          2 * ((m : ℝ) - 1) * ((k : ℝ) + 1) ^ 3 := by
        have hA : ((k : ℝ) + 1) * (((k : ℝ) + 1) + 1) ≤ 2 * ((k : ℝ) + 1) ^ 2 := by
          nlinarith [sq_nonneg (k : ℝ)]
        have hB : ((m : ℝ) - 1) * ((k : ℝ) + 1) - 1 ≤
            ((m : ℝ) - 1) * ((k : ℝ) + 1) := by linarith
        calc
          _ ≤ (2 * ((k : ℝ) + 1) ^ 2) * (((m : ℝ) - 1) * ((k : ℝ) + 1)) := by
            exact mul_le_mul hA hB hlin (by positivity)
          _ = _ := by ring
      simp only [cubicWeight, Nat.cast_add, Nat.cast_one, prob]
      have hp : 0 ≤ (m : ℝ) ^ (k + 1) * (criticalLawAt m Y 0 (k + 1)).toReal := by
        positivity
      calc
        _ = (((k : ℝ) + 1) * (((k : ℝ) + 1) + 1) *
            (((m : ℝ) - 1) * ((k : ℝ) + 1) - 1)) *
            ((m : ℝ) ^ (k + 1) * (criticalLawAt m Y 0 (k + 1)).toReal) := by ring
        _ ≤ (2 * ((m : ℝ) - 1) * ((k : ℝ) + 1) ^ 3) *
            ((m : ℝ) ^ (k + 1) * (criticalLawAt m Y 0 (k + 1)).toReal) :=
          mul_le_mul_of_nonneg_right hfac hp
        _ = _ := by ring

private lemma inv_beta_le_initial_third {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    1 / ((m : ℝ) - 1) ≤ GM m Y 0 3 (m : ℝ) := by
  have hb : (0 : ℝ) < (m : ℝ) - 1 := by
    have hm : (2 : ℝ) ≤ m := by exact_mod_cast h.two_le
    linarith
  have hfirst := summable_tilted_law_of_le_three h (criticalParameter_pos h).le
    h.criticalParameter_lt_one.le (j := 1) (by omega) 0
  have hthird := summable_tilted_law_of_le_three h (criticalParameter_pos h).le
    h.criticalParameter_lt_one.le (j := 3) (by omega) 0
  have hle : GM m Y 0 1 (m : ℝ) ≤ GM m Y 0 3 (m : ℝ) := by
    apply hasSum_le _ hfirst.hasSum hthird.hasSum
    intro k
    simp only [pow_one]
    have hk : (k : ℝ) ≤ (k : ℝ) ^ 3 := by
      cases k with
      | zero => simp
      | succ k =>
          push_cast
          have H : 0 ≤ ((k : ℝ) + 1) * (k : ℝ) * ((k : ℝ) + 2) := by positivity
          nlinarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hk (pow_nonneg (Nat.cast_nonneg m) k)) (prob_nonneg ..)
  have hg := (critical_first_moment h 0).symm.trans_le
    (mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ (m : ℝ) - 1 by linarith))
  have hg1 := (one_le_criticalG h 0).trans hg
  apply (div_le_iff₀ hb).2
  convert hg1 using 1 <;> ring

private lemma moving_factor_pow_le_exp_four {n : ℕ} (hn : 1 ≤ n) :
    (1 + 2 / (n : ℝ)) ^ (n + 1) ≤ Real.exp 4 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
  have hx : (0 : ℝ) < 1 + 2 / n := by positivity
  rw [← Real.log_le_iff_le_exp (pow_pos hx (n + 1)), Real.log_pow]
  push_cast
  calc
    ((n : ℝ) + 1) * Real.log (1 + 2 / (n : ℝ)) ≤
        ((n : ℝ) + 1) * (2 / n) := by
      exact mul_le_mul_of_nonneg_left
        ((Real.log_le_sub_one_of_pos hx).trans_eq (by ring)) (by positivity)
    _ = (((n : ℝ) + 1) * 2) / n := by ring
    _ ≤ 4 := by
      apply (div_le_iff₀ hn0).2
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith

private lemma delta_product_iterated_lower {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    {s : ℝ} (hs1 : 1 < s) (hms : m / 2 < s) (hsm : s < m) (N : ℕ) :
    (((2 * s - m) / m) ^ N) * tiltedPi m Y (criticalParameter m Y) N *
        criticalDelta m Y 0 s ≤ criticalDelta m Y N s := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hg : (0 : ℝ) ≤ g m Y (criticalParameter m Y) N ^ (m - 1) := by
        exact pow_nonneg (le_trans zero_le_one (one_le_criticalG h N)) _
      have hc : (0 : ℝ) ≤ (2 * s - m) / m := by
        have hm0 : (0 : ℝ) < m := by
          exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) h.two_le)
        exact div_nonneg (by linarith) hm0.le
      rw [pow_succ, tiltedPi_succ]
      calc
        (((2 * s - m) / m) ^ N * ((2 * s - m) / m)) *
            (tiltedPi m Y (criticalParameter m Y) N *
              g m Y (criticalParameter m Y) N ^ (m - 1)) * criticalDelta m Y 0 s =
            ((2 * s - m) / m) * g m Y (criticalParameter m Y) N ^ (m - 1) *
              (((2 * s - m) / m) ^ N * tiltedPi m Y (criticalParameter m Y) N *
                criticalDelta m Y 0 s) := by ring
        _ ≤ ((2 * s - m) / m) * g m Y (criticalParameter m Y) N ^ (m - 1) *
            criticalDelta m Y N s :=
          mul_le_mul_of_nonneg_left ih (mul_nonneg hc hg)
        _ ≤ criticalDelta m Y (N + 1) s := critical_delta_step_lower h N hs1 hms hsm

/-- The inclusive quadratic upper bound for the critical tilted product. -/
theorem critical_product_upper_inclusive {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    {n : ℕ} (hn : 1 ≤ n) :
    tiltedPi m Y (criticalParameter m Y) (n + 1) ≤
      (18 * Real.exp 4) * (n : ℝ) ^ 2 / prob m Y (criticalParameter m Y) 0 0 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
  have hm0 : (0 : ℝ) < m := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) h.two_le)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast h.two_le
  let q : ℝ := (n : ℝ) + 2
  let s : ℝ := (m : ℝ) * (1 - 1 / q)
  have hq : (3 : ℝ) ≤ q := by
    dsimp [q]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hq0 : 0 < q := by linarith
  have hqi : 0 < 1 / q := one_div_pos.mpr hq0
  have hqi1 : 1 / q ≤ 1 / 3 := by
    exact (div_le_div_iff₀ hq0 (by norm_num)).2 (by simpa using hq)
  have hsfac : 2 / 3 ≤ 1 - 1 / q := by linarith
  have hsfac1 : 1 - 1 / q < 1 := by linarith
  have hs1 : 1 < s := by
    have H := mul_le_mul_of_nonneg_left hsfac (show (0 : ℝ) ≤ m by linarith)
    dsimp [s]
    nlinarith
  have hms : (m : ℝ) / 2 < s := by
    have hhalf : 1 / q < 1 / 2 := by linarith
    dsimp [s]
    have H := mul_lt_mul_of_pos_left hhalf hm0
    nlinarith
  have hsm : s < m := by
    dsimp [s]
    have H := mul_lt_mul_of_pos_left hsfac1 hm0
    nlinarith
  have hπ := delta_product_iterated_lower h hs1 hms hsm (n + 1)
  have hΔ0lower := (critical_delta_series_bounds h 0 hs1.le hsm.le).2.2.2
  have hx : 1 - s / (m : ℝ) = 1 / q := by
    dsimp [s]
    field_simp [hm0.ne']
    ring
  rw [hx] at hΔ0lower
  have hζ0 : 0 < prob m Y (criticalParameter m Y) 0 0 := zero_mass_pos h 0
  have hΔ0pos : 0 < prob m Y (criticalParameter m Y) 0 0 * (1 / q) ^ 2 / 2 := by
    positivity
  have hΔN : criticalDelta m Y (n + 1) s ≤ 1 :=
    ((critical_delta_series_bounds h (n + 1) hs1.le hsm.le).2.2.1).trans
      (prob_le_one m Y (criticalParameter m Y) (n + 1) 0)
  let c : ℝ := (2 * s - m) / m
  have hc : c = (n : ℝ) / q := by
    dsimp [c, s, q]
    field_simp [hm0.ne']
    ring
  have hc0 : 0 < c := by rw [hc]; positivity
  have hcN : 0 < c ^ (n + 1) := pow_pos hc0 _
  have hprod : tiltedPi m Y (criticalParameter m Y) (n + 1) ≤
      (c ^ (n + 1))⁻¹ / (prob m Y (criticalParameter m Y) 0 0 * (1 / q) ^ 2 / 2) := by
    apply (le_div_iff₀ hΔ0pos).2
    calc
      tiltedPi m Y (criticalParameter m Y) (n + 1) *
          (prob m Y (criticalParameter m Y) 0 0 * (1 / q) ^ 2 / 2) ≤
          (c ^ (n + 1))⁻¹ * ((c ^ (n + 1)) *
            tiltedPi m Y (criticalParameter m Y) (n + 1) * criticalDelta m Y 0 s) := by
        calc
          tiltedPi m Y (criticalParameter m Y) (n + 1) *
              (prob m Y (criticalParameter m Y) 0 0 * (1 / q) ^ 2 / 2) ≤
              tiltedPi m Y (criticalParameter m Y) (n + 1) * criticalDelta m Y 0 s :=
            mul_le_mul_of_nonneg_left hΔ0lower
              (le_trans zero_le_one (one_le_tiltedPi h (n + 1)))
          _ = _ := by
            conv_rhs => rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hcN.ne', one_mul]
      _ ≤ (c ^ (n + 1))⁻¹ * criticalDelta m Y (n + 1) s := by
        exact mul_le_mul_of_nonneg_left hπ (inv_nonneg.mpr hcN.le)
      _ ≤ (c ^ (n + 1))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hΔN (inv_nonneg.mpr hcN.le)
      _ = (c ^ (n + 1))⁻¹ := mul_one _
  have hfactor : (c ^ (n + 1))⁻¹ ≤ Real.exp 4 := by
    rw [← inv_pow]
    have hinv : c⁻¹ = 1 + 2 / (n : ℝ) := by
      rw [hc]
      dsimp [q]
      field_simp [hn0.ne']
    rw [hinv]
    exact moving_factor_pow_le_exp_four hn
  calc
    tiltedPi m Y (criticalParameter m Y) (n + 1) ≤ _ := hprod
    _ ≤ Real.exp 4 / (prob m Y (criticalParameter m Y) 0 0 * (1 / q) ^ 2 / 2) :=
      div_le_div_of_nonneg_right hfactor hΔ0pos.le
    _ = (2 * Real.exp 4) * q ^ 2 / prob m Y (criticalParameter m Y) 0 0 := by
      field_simp [hζ0.ne', hq0.ne']
    _ ≤ (18 * Real.exp 4) * (n : ℝ) ^ 2 / prob m Y (criticalParameter m Y) 0 0 := by
      apply (div_le_div_iff_of_pos_right hζ0).2
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      dsimp [q]
      nlinarith [Real.exp_pos 4, sq_nonneg ((n : ℝ) - 1)]

/-- The third tilted moment is dominated by the initial third moment times the product. -/
theorem critical_third_moment_le_product {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (n : ℕ) :
    GM m Y n 3 (m : ℝ) ≤ ((m : ℝ) * ((m : ℝ) - 1) + 4) *
      GM m Y 0 3 (m : ℝ) * tiltedPi m Y (criticalParameter m Y) n := by
  have hb : (0 : ℝ) < (m : ℝ) - 1 := by
    have hm : (2 : ℝ) ≤ m := by exact_mod_cast h.two_le
    linarith
  have hb1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by
    have hm : (2 : ℝ) ≤ m := by exact_mod_cast h.two_le
    linarith
  let e : ℕ → ℝ := fun k => if k = 1 then
    (m : ℝ) * prob m Y (criticalParameter m Y) n 1 else 0
  have he : Summable e := by
    apply summable_of_hasFiniteSupport
    refine (Set.finite_singleton 1).subset ?_
    intro k hk
    have hk1 : k = 1 := by
      by_contra hne
      simp [e, hne] at hk
    simpa using hk1
  have hc := critical_cubic_summable h n
  have hsum : Summable (fun k => e k +
      (2 / ((m : ℝ) - 1)) * cubicWeight m (criticalLawAt m Y n) k) :=
    he.add (hc.mul_left _)
  have hpoint (k : ℕ) : tiltedThirdWeight m (criticalLawAt m Y n) k ≤ e k +
      (2 / ((m : ℝ) - 1)) * cubicWeight m (criticalLawAt m Y n) k := by
    by_cases hk0 : k = 0
    · subst k
      simp [e, tiltedThirdWeight, cubicWeight]
    by_cases hk1 : k = 1
    · subst k
      have hm2 : (0 : ℝ) ≤ (m : ℝ) - 2 := by
        have hm : (2 : ℝ) ≤ m := by exact_mod_cast h.two_le
        linarith
      simp [e, tiltedThirdWeight, cubicWeight]
      have H : 0 ≤ (2 / ((m : ℝ) - 1)) *
          (2 * (((m : ℝ) - 1) - 1) * (m : ℝ) *
            (criticalLawAt m Y n 1).toReal) := by positivity
      have H' := add_le_add_left H ((m : ℝ) * prob m Y (criticalParameter m Y) n 1)
      norm_num1
      simpa only [prob, zero_add, add_comm] using H' 
    · have hk2 : 2 ≤ k := by omega
      have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      have hm2 : (0 : ℝ) ≤ (m : ℝ) - 2 := by
        have hm : (2 : ℝ) ≤ m := by exact_mod_cast h.two_le
        linarith
      have hk1R : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
      have H : 0 ≤ 2 * (k : ℝ) * (((m : ℝ) - 2) * (k : ℝ) ^ 2 +
          (k : ℝ) * ((k : ℝ) - 1)) := by positivity
      have hp : (k : ℝ) ^ 3 ≤ (2 / ((m : ℝ) - 1)) *
          ((k : ℝ) * (k + 1) * (((m : ℝ) - 1) * k - 1)) := by
        rw [show (2 / ((m : ℝ) - 1)) *
          ((k : ℝ) * (k + 1) * (((m : ℝ) - 1) * k - 1)) =
          (2 * ((k : ℝ) * (k + 1) * (((m : ℝ) - 1) * k - 1))) /
            ((m : ℝ) - 1) by ring]
        apply (le_div_iff₀ hb).2
        nlinarith
      simp only [e, hk1, ↓reduceIte, zero_add, tiltedThirdWeight, cubicWeight]
      calc
        (k : ℝ) ^ 3 * (m : ℝ) ^ k * (criticalLawAt m Y n k).toReal =
            (k : ℝ) ^ 3 * ((m : ℝ) ^ k * (criticalLawAt m Y n k).toReal) := by ring
        _ ≤ ((2 / ((m : ℝ) - 1)) *
            ((k : ℝ) * (k + 1) * (((m : ℝ) - 1) * k - 1))) *
              ((m : ℝ) ^ k * (criticalLawAt m Y n k).toReal) :=
          mul_le_mul_of_nonneg_right hp (mul_nonneg (pow_nonneg (Nat.cast_nonneg m) k)
            ENNReal.toReal_nonneg)
        _ = _ := by ring
  have hthird := (critical_moment_data h n).1
  have hbound := hasSum_le hpoint hthird.hasSum hsum.hasSum
  have hsumval : (∑' k : ℕ, (e k + (2 / ((m : ℝ) - 1)) *
      cubicWeight m (criticalLawAt m Y n) k)) =
      (m : ℝ) * prob m Y (criticalParameter m Y) n 1 +
        (2 / ((m : ℝ) - 1)) * P m Y (criticalParameter m Y) n := by
    calc
      _ = (∑' k : ℕ, e k) + ∑' k : ℕ, (2 / ((m : ℝ) - 1)) *
          cubicWeight m (criticalLawAt m Y n) k :=
        (he.hasSum.add (hc.mul_left _).hasSum).tsum_eq
      _ = _ := by
        rw [show (∑' k : ℕ, e k) = (m : ℝ) * prob m Y (criticalParameter m Y) n 1 by
          dsimp [e]
          rw [tsum_eq_single 1 (fun k hk => by simp [hk])]
          simp]
        rw [hc.tsum_mul_left]
        rfl
  have hΛ := inv_beta_le_initial_third h
  have hΛpos : 0 < GM m Y 0 3 (m : ℝ) := (one_div_pos.mpr hb).trans_le hΛ
  have hPi := one_le_tiltedPi h n
  have hPn : P m Y (criticalParameter m Y) n ≤
      (2 * ((m : ℝ) - 1) * GM m Y 0 3 (m : ℝ)) *
        tiltedPi m Y (criticalParameter m Y) n := by
    rw [P_critical_eq_cubicConstant_mul_tiltedPi h n]
    exact mul_le_mul_of_nonneg_right (initial_cubic_le_third h)
      (le_trans zero_le_one hPi)
  have hbΛ : 1 ≤ ((m : ℝ) - 1) * GM m Y 0 3 (m : ℝ) := by
    have H := mul_le_mul_of_nonneg_left hΛ hb.le
    rw [show ((m : ℝ) - 1) * (1 / ((m : ℝ) - 1)) = 1 by field_simp] at H
    exact H
  have hbLambdaPi : 1 ≤ ((m : ℝ) - 1) * GM m Y 0 3 (m : ℝ) *
      tiltedPi m Y (criticalParameter m Y) n := by
    calc
      1 ≤ ((m : ℝ) - 1) * GM m Y 0 3 (m : ℝ) := hbΛ
      _ = ((m : ℝ) - 1) * GM m Y 0 3 (m : ℝ) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hPi
        (mul_nonneg hb.le hΛpos.le)
  calc
    GM m Y n 3 (m : ℝ) ≤ (m : ℝ) * prob m Y (criticalParameter m Y) n 1 +
        (2 / ((m : ℝ) - 1)) * P m Y (criticalParameter m Y) n :=
      hbound.trans_eq hsumval
    _ ≤ (m : ℝ) + (2 / ((m : ℝ) - 1)) *
        ((2 * ((m : ℝ) - 1) * GM m Y 0 3 (m : ℝ)) *
          tiltedPi m Y (criticalParameter m Y) n) := by
      apply add_le_add
      · simpa using mul_le_mul_of_nonneg_left
          (prob_le_one m Y (criticalParameter m Y) n 1) (Nat.cast_nonneg m)
      · exact mul_le_mul_of_nonneg_left hPn (div_nonneg (by norm_num) hb.le)
    _ = (m : ℝ) + 4 * GM m Y 0 3 (m : ℝ) *
        tiltedPi m Y (criticalParameter m Y) n := by
      field_simp [hb.ne']
      ring
    _ ≤ (m : ℝ) * (((m : ℝ) - 1) * GM m Y 0 3 (m : ℝ) *
        tiltedPi m Y (criticalParameter m Y) n) + 4 * GM m Y 0 3 (m : ℝ) *
          tiltedPi m Y (criticalParameter m Y) n := by
      have H := mul_le_mul_of_nonneg_left hbLambdaPi (Nat.cast_nonneg m)
      simp only [mul_one] at H
      linarith
    _ = _ := by ring

private lemma critical_moment_interpolation {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (n : ℕ) :
    GM m Y n 1 (m : ℝ) ^ 3 ≤
      (∑' k : ℕ, (m : ℝ) ^ (k + 1) * prob m Y (criticalParameter m Y) n (k + 1)) ^ 2 *
        GM m Y n 3 (m : ℝ) := by
  have hb : (0 : ℝ) < (m : ℝ) - 1 := by
    have hm : (2 : ℝ) ≤ m := by exact_mod_cast h.two_le
    linarith
  let w : ℕ → ℝ := fun k => (m : ℝ) ^ (k + 1) *
    prob m Y (criticalParameter m Y) n (k + 1)
  let S : ℕ → ℝ := fun j => ∑' k : ℕ, ((k : ℝ) + 1) ^ j * w k
  have hS (j : ℕ) (hj : j ≤ 3) : Summable fun k : ℕ => ((k : ℝ) + 1) ^ j * w k := by
    have hj' := summable_tilted_law_of_le_three h (criticalParameter_pos h).le
      h.criticalParameter_lt_one.le (j := j) hj n
    apply ((summable_nat_add_iff 1).mpr hj').congr
    intro k
    simp only [w, Nat.cast_add, Nat.cast_one]
    ring
  have hS0 : Summable w := by simpa only [pow_zero, one_mul] using hS 0 (by omega)
  have hw0 : ∀ k, 0 ≤ w k := fun k => mul_nonneg (pow_nonneg (Nat.cast_nonneg m) _)
    (prob_nonneg ..)
  have hcs1 : S 1 ^ 2 ≤ S 0 * S 2 := by
    dsimp [S]
    simp only [pow_zero, one_mul]
    apply tsum_sq_le_mul_of_nonneg hw0 (fun k => mul_nonneg (sq_nonneg _) (hw0 k))
      hS0 (hS 2 (by omega)) (hS 1 (by omega))
    intro k
    rw [mul_pow]
    apply le_of_eq
    ring
  have hcs2 : S 2 ^ 2 ≤ S 1 * S 3 := by
    dsimp [S]
    apply tsum_sq_le_mul_of_nonneg
      (fun k => mul_nonneg (by positivity) (hw0 k))
      (fun k => mul_nonneg (by positivity) (hw0 k))
      (hS 1 (by omega)) (hS 3 (by omega)) (hS 2 (by omega))
    intro k
    apply le_of_eq
    ring
  have hfirst := summable_tilted_law_of_le_three h (criticalParameter_pos h).le
    h.criticalParameter_lt_one.le (j := 1) (by omega) n
  have hthird := summable_tilted_law_of_le_three h (criticalParameter_pos h).le
    h.criticalParameter_lt_one.le (j := 3) (by omega) n
  have hS1val : S 1 = GM m Y n 1 (m : ℝ) := by
    dsimp [S, w]
    simp only [pow_one]
    calc
      _ = ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 1 * (m : ℝ) ^ (k + 1) *
          prob m Y (criticalParameter m Y) n (k + 1) := by
        apply tsum_congr
        intro k
        push_cast
        ring
      _ = ∑' k : ℕ, (k : ℝ) ^ 1 * (m : ℝ) ^ k *
          prob m Y (criticalParameter m Y) n k := tsum_succ_eq_of_zero hfirst (by simp)
      _ = _ := rfl
  have hS3val : S 3 = GM m Y n 3 (m : ℝ) := by
    dsimp [S, w]
    calc
      _ = ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ 3 * (m : ℝ) ^ (k + 1) *
          prob m Y (criticalParameter m Y) n (k + 1) := by
        apply tsum_congr
        intro k
        push_cast
        ring
      _ = ∑' k : ℕ, (k : ℝ) ^ 3 * (m : ℝ) ^ k *
          prob m Y (criticalParameter m Y) n k := tsum_succ_eq_of_zero hthird (by simp)
      _ = _ := rfl
  have hS1pos : 0 < S 1 := by
    rw [hS1val]
    have hm := critical_first_moment h n
    have hg := one_le_criticalG h n
    nlinarith
  have hinterp : S 1 ^ 3 ≤ S 0 ^ 2 * S 3 := by
    apply (mul_le_mul_iff_left₀ hS1pos).mp
    calc
      S 1 ^ 3 * S 1 = S 1 ^ 4 := by ring
      _ = (S 1 ^ 2) ^ 2 := by ring
      _ ≤ (S 0 * S 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
      _ = S 0 ^ 2 * S 2 ^ 2 := by ring
      _ ≤ S 0 ^ 2 * (S 1 * S 3) :=
        mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
      _ = (S 0 ^ 2 * S 3) * S 1 := by ring
  rw [hS1val, hS3val] at hinterp
  simpa [S, w] using hinterp

set_option maxHeartbeats 800000 in
/-- Moment interpolation gives a positive inverse-square-root lower bound for the PGF excess. -/
theorem critical_pgf_excess_ge_inv_sqrt_product {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (n : ℕ) :
    0 < g m Y (criticalParameter m Y) n - 1 ∧
    1 / ((m : ℝ) * Real.sqrt (((m : ℝ) - 1) * ((m : ℝ) * ((m : ℝ) - 1) + 4)) *
      Real.sqrt (GM m Y 0 3 (m : ℝ) * tiltedPi m Y (criticalParameter m Y) n)) ≤
        g m Y (criticalParameter m Y) n - 1 := by
  have hm0 : (0 : ℝ) < m := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) h.two_le)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast ((by decide : 1 ≤ 2).trans h.two_le)
  have hb : (0 : ℝ) < (m : ℝ) - 1 := by
    have hm : (2 : ℝ) ≤ m := by exact_mod_cast h.two_le
    linarith
  let S0 : ℝ := ∑' k : ℕ, (m : ℝ) ^ (k + 1) *
    prob m Y (criticalParameter m Y) n (k + 1)
  let A : ℝ := ∑' k : ℕ, (criticalLawAt m Y n (k + 1)).toReal
  have hpgf := summable_pgf h (criticalParameter_pos h).le h.criticalParameter_lt_one.le
    hm0.le le_rfl n
  have hmass : Summable fun k : ℕ => (criticalLawAt m Y n k).toReal :=
    (hasSum_mass_toReal (criticalLawAt m Y n)).summable
  have hS0 : Summable fun k : ℕ => (m : ℝ) ^ (k + 1) *
      prob m Y (criticalParameter m Y) n (k + 1) := (summable_nat_add_iff 1).mpr hpgf
  have hA : Summable fun k : ℕ => (criticalLawAt m Y n (k + 1)).toReal :=
    (summable_nat_add_iff 1).mpr hmass
  have hgdecomp : g m Y (criticalParameter m Y) n =
      prob m Y (criticalParameter m Y) n 0 + S0 := by
    dsimp [S0]
    simpa [g, realPGF, criticalLawAt, prob] using hpgf.tsum_eq_zero_add
  have hmassdecomp : 1 = prob m Y (criticalParameter m Y) n 0 + A := by
    dsimp [A]
    calc
      1 = ∑' k : ℕ, (criticalLawAt m Y n k).toReal :=
        (hasSum_mass_toReal (criticalLawAt m Y n)).tsum_eq.symm
      _ = (criticalLawAt m Y n 0).toReal +
          ∑' k : ℕ, (criticalLawAt m Y n (k + 1)).toReal := hmass.tsum_eq_zero_add
      _ = _ := rfl
  have hdiff : Summable fun k : ℕ => ((m : ℝ) ^ (k + 1) - 1) *
      prob m Y (criticalParameter m Y) n (k + 1) := by
    apply (hS0.sub hA).congr
    intro k
    simp only [prob]
    ring
  have hEsum : (∑' k : ℕ, ((m : ℝ) ^ (k + 1) - 1) *
      prob m Y (criticalParameter m Y) n (k + 1)) =
      g m Y (criticalParameter m Y) n - 1 := by
    calc
      _ = ∑' k : ℕ, ((m : ℝ) ^ (k + 1) *
          prob m Y (criticalParameter m Y) n (k + 1) -
          (criticalLawAt m Y n (k + 1)).toReal) := by
        apply tsum_congr
        intro k
        simp only [prob]
        ring
      _ = S0 - A := by
        dsimp [S0, A]
        exact (hS0.hasSum.sub hA.hasSum).tsum_eq
      _ = _ := by linarith
  have hterm (k : ℕ) : (((m : ℝ) - 1) / m) * ((m : ℝ) ^ (k + 1) *
      prob m Y (criticalParameter m Y) n (k + 1)) ≤
      ((m : ℝ) ^ (k + 1) - 1) * prob m Y (criticalParameter m Y) n (k + 1) := by
    have hpow : (1 : ℝ) ≤ (m : ℝ) ^ k := one_le_pow₀ hm1
    have hmr : (m : ℝ) ≤ (m : ℝ) ^ (k + 1) := by
      rw [pow_succ]
      simpa only [mul_one, mul_comm] using mul_le_mul_of_nonneg_left hpow hm0.le
    have hscalar : ((m : ℝ) - 1) / m * (m : ℝ) ^ (k + 1) ≤
        (m : ℝ) ^ (k + 1) - 1 := by
      rw [show ((m : ℝ) - 1) / m * (m : ℝ) ^ (k + 1) =
        (((m : ℝ) - 1) * (m : ℝ) ^ (k + 1)) / m by ring]
      apply (div_le_iff₀ hm0).2
      nlinarith
    calc
      _ = (((m : ℝ) - 1) / m * (m : ℝ) ^ (k + 1)) *
          prob m Y (criticalParameter m Y) n (k + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hscalar (prob_nonneg ..)
  have hEps : ((m : ℝ) - 1) / m * S0 ≤ g m Y (criticalParameter m Y) n - 1 := by
    calc
      _ = ∑' k : ℕ, ((m : ℝ) - 1) / m * ((m : ℝ) ^ (k + 1) *
          prob m Y (criticalParameter m Y) n (k + 1)) := by
        dsimp [S0]
        exact hS0.tsum_mul_left _ |>.symm
      _ ≤ _ := hasSum_le hterm (hS0.mul_left _).hasSum hdiff.hasSum
      _ = _ := hEsum
  have hS0_nonneg : 0 ≤ S0 := by
    dsimp [S0]
    exact tsum_nonneg (fun k => mul_nonneg (pow_nonneg (Nat.cast_nonneg m) _)
      (prob_nonneg ..))
  have hS0eps : S0 ≤ (m : ℝ) / ((m : ℝ) - 1) *
      (g m Y (criticalParameter m Y) n - 1) := by
    have H := mul_le_mul_of_nonneg_left hEps (div_nonneg hm0.le hb.le)
    calc
      S0 = (m : ℝ) / ((m : ℝ) - 1) * (((m : ℝ) - 1) / m) * S0 := by
        field_simp [hm0.ne', hb.ne']
      _ ≤ _ := by simpa only [mul_assoc] using H
  let C : ℝ := (m : ℝ) * ((m : ℝ) - 1) + 4
  let T : ℝ := GM m Y 0 3 (m : ℝ) * tiltedPi m Y (criticalParameter m Y) n
  have hC : 0 < C := by dsimp [C]; positivity
  have hΛ : 0 < GM m Y 0 3 (m : ℝ) :=
    (one_div_pos.mpr hb).trans_le (inv_beta_le_initial_third h)
  have hT : 0 < T := mul_pos hΛ (tiltedPi_pos h n)
  have hI := critical_moment_interpolation h n
  change GM m Y n 1 (m : ℝ) ^ 3 ≤ S0 ^ 2 * GM m Y n 3 (m : ℝ) at hI
  have hthird : GM m Y n 3 (m : ℝ) ≤ C * T := by
    simpa only [C, T, mul_assoc] using critical_third_moment_le_product h n
  have hI' : GM m Y n 1 (m : ℝ) ^ 3 ≤ S0 ^ 2 * (C * T) :=
    hI.trans (mul_le_mul_of_nonneg_left hthird (sq_nonneg S0))
  have hε : 0 ≤ g m Y (criticalParameter m Y) n - 1 := sub_nonneg.mpr (one_le_criticalG h n)
  have hS0sq : S0 ^ 2 ≤ ((m : ℝ) / ((m : ℝ) - 1)) ^ 2 *
      (g m Y (criticalParameter m Y) n - 1) ^ 2 := by
    have H := mul_self_le_mul_self hS0_nonneg hS0eps
    nlinarith
  have hI'' : GM m Y n 1 (m : ℝ) ^ 3 ≤
      ((m : ℝ) / ((m : ℝ) - 1)) ^ 2 * (g m Y (criticalParameter m Y) n - 1) ^ 2 *
        (C * T) := by
    apply hI'.trans
    exact mul_le_mul_of_nonneg_right hS0sq (mul_nonneg hC.le hT.le)
  have hscaled := mul_le_mul_of_nonneg_left hI'' (pow_nonneg hb.le 3)
  have hβS := critical_first_moment h n
  have hfinal : g m Y (criticalParameter m Y) n ^ 3 ≤
      ((m : ℝ) - 1) * (m : ℝ) ^ 2 * (g m Y (criticalParameter m Y) n - 1) ^ 2 *
        (C * T) := by
    calc
      g m Y (criticalParameter m Y) n ^ 3 =
          ((m : ℝ) - 1) ^ 3 * GM m Y n 1 (m : ℝ) ^ 3 := by
        rw [← hβS]
        ring
      _ ≤ ((m : ℝ) - 1) ^ 3 *
          (((m : ℝ) / ((m : ℝ) - 1)) ^ 2 *
            (g m Y (criticalParameter m Y) n - 1) ^ 2 * (C * T)) := hscaled
      _ = _ := by field_simp [hb.ne']
  have hg3 : 1 ≤ g m Y (criticalParameter m Y) n ^ 3 := by
    simpa using pow_le_pow_left₀ zero_le_one (one_le_criticalG h n) 3
  have hone : 1 ≤ (g m Y (criticalParameter m Y) n - 1) ^ 2 *
      (((m : ℝ) - 1) * C) * (m : ℝ) ^ 2 * T := by
    have H := hg3.trans hfinal
    nlinarith
  let D : ℝ := (m : ℝ) * Real.sqrt (((m : ℝ) - 1) * C) * Real.sqrt T
  have hD : 0 < D := by dsimp [D]; positivity
  have hDsquare : D ^ 2 = (((m : ℝ) - 1) * C) * (m : ℝ) ^ 2 * T := by
    dsimp [D]
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hb.le hC.le), Real.sq_sqrt hT.le]
    ring
  have hsquare : 1 ≤ ((g m Y (criticalParameter m Y) n - 1) * D) ^ 2 := by
    rw [mul_pow, hDsquare]
    simpa only [mul_assoc] using hone
  have hεD : 0 ≤ (g m Y (criticalParameter m Y) n - 1) * D := mul_nonneg hε hD.le
  have hlower : 1 / D ≤ g m Y (criticalParameter m Y) n - 1 := by
    apply (div_le_iff₀ hD).2
    exact (sq_le_sq₀ zero_le_one hεD).mp (by simpa using hsquare)
  have hDpos : 0 < 1 / D := one_div_pos.mpr hD
  exact ⟨hDpos.trans_le hlower, hlower⟩

private lemma exp_neg_quadratic_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t ^ 2 - 2 * t + 2 - 2 * Real.exp (-t) := by
  let f0 : ℝ → ℝ := fun x => x ^ 2 - 2 * x + 2 - 2 * Real.exp (-x)
  let f1 : ℝ → ℝ := fun x => 2 * x - 2 + 2 * Real.exp (-x)
  let f2 : ℝ → ℝ := fun x => 2 - 2 * Real.exp (-x)
  have hf01 (x : ℝ) : HasDerivAt f0 (f1 x) x := by
    have he : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x := by
      convert (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg using 1
      · funext x
        rfl
      · ring
    convert (((hasDerivAt_id x).pow 2).sub ((hasDerivAt_id x).const_mul 2)).add
      (hasDerivAt_const x (2 : ℝ)) |>.sub (he.const_mul 2) using 1
    · funext x
      dsimp [f0]
    · dsimp [f1]
      norm_num
  have hf12 (x : ℝ) : HasDerivAt f1 (f2 x) x := by
    have he : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-x)) x := by
      convert (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg using 1
      · funext x
        rfl
      · ring
    convert (((hasDerivAt_id x).const_mul 2).sub (hasDerivAt_const x (2 : ℝ))).add
      (he.const_mul 2) using 1
    · funext x
      dsimp [f1]
    · dsimp [f2]
      norm_num
      ring
  have hf2 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f2 x := by
    dsimp [f2]
    have he : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hmono1 : MonotoneOn f1 (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro x hx
      exact (hf12 x).continuousAt.continuousWithinAt
    · intro x hx
      exact (hf12 x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hf12 x).deriv]
      exact hf2 x (by simpa [interior_Ici] using hx : 0 < x).le
  have hf1 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f1 x := by
    have H := hmono1 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
    dsimp [f1] at H ⊢
    norm_num at H
    linarith
  have hmono0 : MonotoneOn f0 (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro x hx
      exact (hf01 x).continuousAt.continuousWithinAt
    · intro x hx
      exact (hf01 x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hf01 x).deriv]
      exact hf1 x (by simpa [interior_Ici] using hx : 0 < x).le
  have H := hmono0 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  dsimp [f0] at H ⊢
  norm_num at H
  linarith

private lemma logSlope_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t / Real.log (1 + t))
      ((Real.log (1 + x) - x / (1 + x)) / Real.log (1 + x) ^ 2) x := by
  have hlog := ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).log
    (by positivity : 1 + x ≠ 0)
  convert (hasDerivAt_id x).div hlog (Real.log_pos (by linarith : 1 < 1 + x)).ne' using 1
  · funext t
    rfl
  · simp only [id_eq, Pi.add_apply, Pi.one_apply, zero_add]
    field_simp [(Real.log_pos (by linarith : 1 < 1 + x)).ne']

private lemma logSlope_deriv_le {x : ℝ} (hx : 0 < x) :
    (Real.log (1 + x) - x / (1 + x)) / Real.log (1 + x) ^ 2 ≤ 1 / 2 := by
  let t : ℝ := Real.log (1 + x)
  have ht : 0 < t := Real.log_pos (by linarith : 1 < 1 + x)
  have he : Real.exp (-t) = 1 / (1 + x) := by
    dsimp [t]
    rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 1 + x)]
    simp only [one_div]
  have H := exp_neg_quadratic_nonneg ht.le
  rw [he] at H
  dsimp [t] at H ⊢
  apply (div_le_iff₀ (sq_pos_of_pos ht)).2
  change Real.log (1 + x) - x / (1 + x) ≤ 1 / 2 * Real.log (1 + x) ^ 2
  have hid : x / (1 + x) = 1 - 1 / (1 + x) := by
    field_simp
    ring
  rw [hid]
  nlinarith

private lemma logSlope_sub_le {a y : ℝ} (ha : 1 ≤ a) (hy : 0 < y) :
    (a * y) / Real.log (1 + a * y) - y / Real.log (1 + y) ≤ (a - 1) * y / 2 := by
  have hay : 0 < a * y := mul_pos (zero_lt_one.trans_le ha) hy
  have H := (convex_Ioi (0 : ℝ)).image_sub_le_mul_sub_of_deriv_le
    (f := fun t : ℝ => t / Real.log (1 + t))
    (fun x hx => (logSlope_hasDerivAt (by simpa using hx : 0 < x)).continuousAt.continuousWithinAt)
    (fun x hx => (logSlope_hasDerivAt (by simpa using hx : 0 < x)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [(logSlope_hasDerivAt (by simpa using hx : 0 < x)).deriv]
      exact logSlope_deriv_le (by simpa using hx))
    y hy (a * y) hay (by nlinarith)
  convert H using 1 <;> ring

private lemma div_log_scale_le {a y : ℝ} (ha : 1 ≤ a) (hy : 0 < y) :
    a / Real.log (1 + a * y) ≤ 1 / Real.log (1 + y) + (a - 1) / 2 := by
  have H := logSlope_sub_le ha hy
  have H' := (div_le_div_iff_of_pos_right hy).mpr H
  have H'' : a / Real.log (1 + a * y) - 1 / Real.log (1 + y) ≤ (a - 1) / 2 := by
    calc
      _ = (a * y / Real.log (1 + a * y) - y / Real.log (1 + y)) / y := by
        field_simp [hy.ne']
      _ ≤ (a - 1) * y / 2 / y := H'
      _ = _ := by field_simp [hy.ne']
  linarith

/-- Reciprocal logarithms cannot decrease too quickly at criticality. -/
theorem critical_reciprocal_log_backstep {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (n : ℕ) :
    1 / Real.log (g m Y (criticalParameter m Y) n) ≤
      1 / Real.log (g m Y (criticalParameter m Y) (n + 1)) + ((m : ℝ) - 1) / 2 := by
  have hm0 : (0 : ℝ) < m := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) h.two_le)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast ((by decide : 1 ≤ 2).trans h.two_le)
  have hrec := pgf_identity h (criticalParameter_pos h).le h.criticalParameter_lt_one.le
    n (z := (m : ℝ)) hm0 le_rfl
  change g m Y (criticalParameter m Y) (n + 1) =
    (m : ℝ)⁻¹ * g m Y (criticalParameter m Y) n ^ m +
      (1 - (m : ℝ)⁻¹) * prob m Y (criticalParameter m Y) n 0 ^ m at hrec
  have hζ : prob m Y (criticalParameter m Y) n 0 ^ m ≤ 1 :=
    pow_le_one₀ (prob_nonneg ..) (prob_le_one ..)
  have hmrec : (m : ℝ) * g m Y (criticalParameter m Y) (n + 1) ≤
      g m Y (criticalParameter m Y) n ^ m + (m : ℝ) - 1 := by
    calc
      _ = g m Y (criticalParameter m Y) n ^ m +
          ((m : ℝ) - 1) * prob m Y (criticalParameter m Y) n 0 ^ m := by
        rw [hrec]
        field_simp [hm0.ne']
      _ ≤ g m Y (criticalParameter m Y) n ^ m + (m : ℝ) - 1 := by
        have H := mul_le_mul_of_nonneg_left hζ (show (0 : ℝ) ≤ (m : ℝ) - 1 by linarith)
        nlinarith
  have hε : 0 < g m Y (criticalParameter m Y) (n + 1) - 1 :=
    (critical_pgf_excess_ge_inv_sqrt_product h (n + 1)).1
  have hεprev : 0 < g m Y (criticalParameter m Y) n - 1 :=
    (critical_pgf_excess_ge_inv_sqrt_product h n).1
  have hgn : 1 < g m Y (criticalParameter m Y) n := by linarith
  have hbin : 1 + (m : ℝ) * (g m Y (criticalParameter m Y) (n + 1) - 1) ≤
      (1 + (g m Y (criticalParameter m Y) n - 1)) ^ m := by
    calc
      _ ≤ g m Y (criticalParameter m Y) n ^ m := by nlinarith
      _ = _ := by ring
  have hlogpow : Real.log (1 + (m : ℝ) *
      (g m Y (criticalParameter m Y) (n + 1) - 1)) ≤
      (m : ℝ) * Real.log (g m Y (criticalParameter m Y) n) := by
    have H := Real.log_le_log (show 0 < 1 + (m : ℝ) *
      (g m Y (criticalParameter m Y) (n + 1) - 1) by nlinarith) hbin
    rw [Real.log_pow] at H
    convert H using 1 <;> ring
  have hu : 0 < Real.log (g m Y (criticalParameter m Y) n) := Real.log_pos hgn
  have hL : 0 < Real.log (1 + (m : ℝ) *
      (g m Y (criticalParameter m Y) (n + 1) - 1)) := by
    apply Real.log_pos
    nlinarith
  have hfirst : 1 / Real.log (g m Y (criticalParameter m Y) n) ≤
      (m : ℝ) / Real.log (1 + (m : ℝ) *
        (g m Y (criticalParameter m Y) (n + 1) - 1)) := by
    apply (div_le_div_iff₀ hu hL).2
    simpa using hlogpow
  have hsecond : (m : ℝ) / Real.log (1 + (m : ℝ) *
      (g m Y (criticalParameter m Y) (n + 1) - 1)) ≤
      1 / Real.log (g m Y (criticalParameter m Y) (n + 1)) + ((m : ℝ) - 1) / 2 := by
    convert div_log_scale_le (a := (m : ℝ))
      (y := g m Y (criticalParameter m Y) (n + 1) - 1) hm1 hε using 1 <;> ring
  exact hfirst.trans hsecond

private lemma critical_reciprocal_log_backstep_iterated {m : ℕ} {Y : PMF ℕ}
    (h : StandingHyp m Y) (n r : ℕ) (hr : r ≤ n) :
    1 / Real.log (g m Y (criticalParameter m Y) (n - r)) ≤
      1 / Real.log (g m Y (criticalParameter m Y) n) + ((m : ℝ) - 1) / 2 * r := by
  induction r with
  | zero => simp
  | succ r ih =>
      have hr' : r ≤ n := by omega
      have hi := ih hr'
      have hb := critical_reciprocal_log_backstep h (n - (r + 1))
      have hindex : n - (r + 1) + 1 = n - r := by omega
      rw [hindex] at hb
      push_cast at *
      linarith

set_option maxHeartbeats 800000 in
/-- A backward block product is bounded below linearly in its length and terminal excess. -/
theorem critical_backward_block_product {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    {j n : ℕ} (hjn : j < n) :
    1 + (((m : ℝ) - 1) / (2 * m)) * (n - j : ℝ) *
        (g m Y (criticalParameter m Y) n - 1) ≤
      Real.sqrt (tiltedPi m Y (criticalParameter m Y) (n + 1) /
        tiltedPi m Y (criticalParameter m Y) (j + 1)) := by
  have hm0 : (0 : ℝ) < m := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) h.two_le)
  have ha : 0 < ((m : ℝ) - 1) / 2 := by
    have hm : (2 : ℝ) ≤ m := by exact_mod_cast h.two_le
    linarith
  let u : ℕ → ℝ := fun i => Real.log (g m Y (criticalParameter m Y) i)
  let a : ℝ := ((m : ℝ) - 1) / 2
  let L : ℕ := n - j
  let A : ℝ := 1 / u n
  have hu (i : ℕ) : 0 < u i := by
    dsimp [u]
    exact Real.log_pos (by linarith [(critical_pgf_excess_ge_inv_sqrt_product h i).1])
  have hA : 0 < A := one_div_pos.mpr (hu n)
  have hL : j + 1 + L = n + 1 := by dsimp [L]; omega
  have hden (r : ℕ) : 0 < A + a * r :=
    add_pos_of_pos_of_nonneg hA (mul_nonneg ha.le (Nat.cast_nonneg r))
  have hul (r : ℕ) (hr : r ≤ L) : 1 / (A + a * r) ≤ u (n - r) := by
    have hb := critical_reciprocal_log_backstep_iterated h n r (by dsimp [L] at hr; omega)
    change 1 / u (n - r) ≤ A + a * r at hb
    have H := (div_le_iff₀ (hu (n - r))).mp hb
    apply (div_le_iff₀ (hden r)).2
    simpa only [mul_comm] using H
  have hlogterm (r : ℕ) (hr : r ≤ L) :
      Real.log (A + a * (r + 1)) - Real.log (A + a * r) ≤ a * u (n - r) := by
    have hul' := hul r hr
    have hmul := mul_le_mul_of_nonneg_left hul' ha.le
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hden (r + 1)) (hden r))
    rw [Real.log_div (hden (r + 1)).ne' (hden r).ne'] at hlog
    push_cast at hlog
    have hid : (A + a * (r + 1)) / (A + a * r) - 1 = a / (A + a * r) := by
      rw [div_sub_one (hden r).ne']
      push_cast
      ring
    rw [hid] at hlog
    change a * (1 / (A + a * r)) ≤ a * u (n - r) at hmul
    exact hlog.trans (by simpa only [div_eq_mul_inv, one_mul] using hmul)
  have hsum : Real.log (A + a * L) - Real.log A ≤
      a * ∑ r ∈ Finset.range L, u (n - r) := by
    calc
      _ = ∑ r ∈ Finset.range L,
          (Real.log (A + a * (r + 1)) - Real.log (A + a * r)) := by
        simpa using (Finset.sum_range_sub (fun r => Real.log (A + a * r)) L).symm
      _ ≤ ∑ r ∈ Finset.range L, a * u (n - r) := by
        apply Finset.sum_le_sum
        intro r hr
        exact hlogterm r (Nat.le_of_lt (Finset.mem_range.mp hr))
      _ = _ := by rw [Finset.mul_sum]
  have hlogratio : Real.log (A + a * L) - Real.log A =
      Real.log (1 + a * L * u n) := by
    rw [← Real.log_div (by positivity : A + a * L ≠ 0) hA.ne']
    congr 1
    dsimp [A]
    field_simp [(hu n).ne']
  rw [hlogratio] at hsum
  have hExp : 1 + a * L * u n ≤ Real.exp (a * ∑ r ∈ Finset.range L, u (n - r)) :=
    (Real.log_le_iff_le_exp (show 0 < 1 + a * L * u n by
      have H : 0 ≤ a * L * u n :=
        mul_nonneg (mul_nonneg ha.le (Nat.cast_nonneg L)) (hu n).le
      linarith)).mp hsum
  let Q : ℝ := ∏ r ∈ Finset.range L, g m Y (criticalParameter m Y) (j + 1 + r) ^ (m - 1)
  have hQpos : 0 < Q := by
    dsimp [Q]
    apply Finset.prod_pos
    intro r hr
    exact pow_pos (lt_of_lt_of_le zero_lt_one (one_le_criticalG h _)) _
  have hreindex : (∑ r ∈ Finset.range L, u (j + 1 + r)) =
      ∑ r ∈ Finset.range L, u (n - r) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro r hr
    have hindex : j + 1 + (L - 1 - r) = n - r := by
      dsimp [L]
      have := Finset.mem_range.mp hr
      omega
    rw [hindex]
  have hlogQ : Real.log Q = ((m : ℝ) - 1) * ∑ r ∈ Finset.range L, u (n - r) := by
    rw [← hreindex]
    dsimp [Q]
    rw [Real.log_prod (fun r hr => pow_ne_zero _
      (ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_criticalG h (j + 1 + r)))))]
    simp_rw [Real.log_pow]
    have hmc : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub ((by decide : 1 ≤ 2).trans h.two_le), Nat.cast_one]
    simp_rw [hmc]
    rw [Finset.mul_sum]
  have hExpSq : Real.exp (a * ∑ r ∈ Finset.range L, u (n - r)) ^ 2 = Q := by
    rw [← Real.exp_nat_mul]
    have hid : 2 * (a * ∑ r ∈ Finset.range L, u (n - r)) = Real.log Q := by
      rw [hlogQ]
      dsimp [a]
      ring
    change Real.exp (2 * (a * ∑ r ∈ Finset.range L, u (n - r))) = Q
    rw [hid, Real.exp_log hQpos]
  have hQlower : 1 + a * L * u n ≤ Real.sqrt Q := by
    rw [← hExpSq, Real.sqrt_sq (Real.exp_nonneg _)]
    exact hExp
  have hQ : Q = tiltedPi m Y (criticalParameter m Y) (n + 1) /
      tiltedPi m Y (criticalParameter m Y) (j + 1) := by
    dsimp [Q, tiltedPi]
    rw [← hL, Finset.prod_range_add]
    have hne : (∏ i ∈ Finset.range (j + 1),
        g m Y (criticalParameter m Y) i ^ (m - 1)) ≠ 0 := by
      apply ne_of_gt
      apply Finset.prod_pos
      intro i hi
      exact pow_pos (lt_of_lt_of_le zero_lt_one (one_le_criticalG h i)) _
    field_simp [hne]
  have hgn : 1 < g m Y (criticalParameter m Y) n := by
    linarith [(critical_pgf_excess_ge_inv_sqrt_product h n).1]
  have hgm : g m Y (criticalParameter m Y) n ≤ m :=
    (le_self_pow₀ (one_le_criticalG h n) (by have := h.two_le; omega)).trans
      (critical_g_pow_le h n)
  have huEps : (g m Y (criticalParameter m Y) n - 1) / m ≤ u n := by
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr (zero_lt_one.trans hgn))
    rw [Real.log_inv] at hlog
    have hid : (g m Y (criticalParameter m Y) n)⁻¹ - 1 =
        -((g m Y (criticalParameter m Y) n - 1) / g m Y (criticalParameter m Y) n) := by
      field_simp [(zero_lt_one.trans hgn).ne']
      ring
    rw [hid] at hlog
    have hdiv := div_le_div_of_nonneg_left (sub_nonneg.mpr hgn.le)
      (zero_lt_one.trans hgn) hgm
    dsimp [u]
    linarith
  rw [hQ] at hQlower
  apply le_trans _ hQlower
  have hmul := mul_le_mul_of_nonneg_left huEps (mul_nonneg ha.le (Nat.cast_nonneg L))
  have hmul' : a * L * ((g m Y (criticalParameter m Y) n - 1) / m) ≤ a * L * u n := by
    simpa only [mul_assoc] using hmul
  have hid : ((m : ℝ) - 1) / (2 * m) * (n - j : ℝ) *
      (g m Y (criticalParameter m Y) n - 1) =
      a * L * ((g m Y (criticalParameter m Y) n - 1) / m) := by
    dsimp [a, L]
    rw [Nat.cast_sub (Nat.le_of_lt hjn)]
    field_simp [hm0.ne']
  rw [hid]
  linarith

/-- The square root of the product has a uniform positive increment. -/
theorem critical_sqrt_product_increment {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    let c : ℝ := 1 / ((m : ℝ) * Real.sqrt (((m : ℝ) - 1) *
      ((m : ℝ) * ((m : ℝ) - 1) + 4)) * (Real.sqrt m + 1) * Real.sqrt (GM m Y 0 3 (m : ℝ)))
    0 < c ∧ ∀ n : ℕ, c ≤ Real.sqrt (tiltedPi m Y (criticalParameter m Y) (n + 1)) -
      Real.sqrt (tiltedPi m Y (criticalParameter m Y) n) := by
  have hm0 : (0 : ℝ) < m := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) h.two_le)
  have hb : (0 : ℝ) < (m : ℝ) - 1 := by
    have hm : (2 : ℝ) ≤ m := by exact_mod_cast h.two_le
    linarith
  have hΛ : 0 < GM m Y 0 3 (m : ℝ) :=
    (one_div_pos.mpr hb).trans_le (inv_beta_le_initial_third h)
  let K : ℝ := (m : ℝ) * Real.sqrt (((m : ℝ) - 1) *
    ((m : ℝ) * ((m : ℝ) - 1) + 4))
  let L : ℝ := Real.sqrt m + 1
  let z : ℝ := GM m Y 0 3 (m : ℝ)
  have hK : 0 < K := by dsimp [K]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hz : 0 < z := hΛ
  let c : ℝ := 1 / (K * L * Real.sqrt z)
  have hc : 0 < c := by dsimp [c]; positivity
  dsimp only
  change 0 < c ∧ ∀ n : ℕ, c ≤ _
  refine ⟨hc, fun n => ?_⟩
  let x : ℝ := Real.sqrt (tiltedPi m Y (criticalParameter m Y) n)
  let y : ℝ := Real.sqrt (g m Y (criticalParameter m Y) n ^ (m - 1))
  have hx : 0 < x := Real.sqrt_pos.mpr (tiltedPi_pos h n)
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hg : 1 ≤ g m Y (criticalParameter m Y) n := one_le_criticalG h n
  have hgp : 1 ≤ g m Y (criticalParameter m Y) n ^ (m - 1) := one_le_pow₀ hg
  have hgple : g m Y (criticalParameter m Y) n ^ (m - 1) ≤ m := critical_g_pow_le h n
  have hyL : y + 1 ≤ L := by
    dsimp [L, y]
    exact add_le_add (Real.sqrt_le_sqrt hgple) le_rfl
  have hε : 1 / (K * Real.sqrt (z * tiltedPi m Y (criticalParameter m Y) n)) ≤
      g m Y (criticalParameter m Y) n - 1 := by
    simpa only [K, z] using (critical_pgf_excess_ge_inv_sqrt_product h n).2
  have hTsqrt : Real.sqrt (z * tiltedPi m Y (criticalParameter m Y) n) =
      Real.sqrt z * x := by
    dsimp [x]
    exact Real.sqrt_mul hz.le _
  have hnum0 : 1 / (K * Real.sqrt z) ≤ x * (g m Y (criticalParameter m Y) n - 1) := by
    calc
      1 / (K * Real.sqrt z) = x * (1 / (K * Real.sqrt
          (z * tiltedPi m Y (criticalParameter m Y) n))) := by
        rw [hTsqrt]
        field_simp [hK.ne', (Real.sqrt_pos.mpr hz).ne', hx.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hε hx.le
  have hself : g m Y (criticalParameter m Y) n ≤
      g m Y (criticalParameter m Y) n ^ (m - 1) :=
    le_self_pow₀ hg (by have := h.two_le; omega)
  have hnum : 1 / (K * Real.sqrt z) ≤ x * (g m Y (criticalParameter m Y) n ^ (m - 1) - 1) := by
    apply hnum0.trans
    exact mul_le_mul_of_nonneg_left (by linarith) hx.le
  have hfrac : c ≤ x * (g m Y (criticalParameter m Y) n ^ (m - 1) - 1) / (y + 1) := by
    calc
      c = (1 / (K * Real.sqrt z)) / L := by
        dsimp [c]
        field_simp [hK.ne', hL.ne', (Real.sqrt_pos.mpr hz).ne']
      _ ≤ _ := by
        apply (div_le_div_iff₀ hL (by positivity : 0 < y + 1)).2
        exact mul_le_mul hnum hyL (by positivity)
          (mul_nonneg hx.le (sub_nonneg.mpr hgp))
  have hrec : Real.sqrt (tiltedPi m Y (criticalParameter m Y) (n + 1)) - x =
      x * (g m Y (criticalParameter m Y) n ^ (m - 1) - 1) / (y + 1) := by
    rw [tiltedPi_succ, Real.sqrt_mul (le_trans zero_le_one (one_le_tiltedPi h n))]
    change x * y - x = _
    have hy2 : y ^ 2 = g m Y (criticalParameter m Y) n ^ (m - 1) :=
      Real.sq_sqrt (le_trans zero_le_one hgp)
    field_simp [show y + 1 ≠ 0 by positivity]
    nlinarith
  change c ≤ Real.sqrt (tiltedPi m Y (criticalParameter m Y) (n + 1)) - x
  rw [hrec]
  exact hfrac

/-- Iterating the square-root increments gives the inclusive quadratic lower bound. -/
theorem critical_sqrt_product_lower {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    let c : ℝ := 1 / ((m : ℝ) * Real.sqrt (((m : ℝ) - 1) *
      ((m : ℝ) * ((m : ℝ) - 1) + 4)) * (Real.sqrt m + 1) * Real.sqrt (GM m Y 0 3 (m : ℝ)))
    ∀ n : ℕ, 1 + (n : ℝ) * c ≤ Real.sqrt (tiltedPi m Y (criticalParameter m Y) n) := by
  dsimp only
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      have hstep := (critical_sqrt_product_increment h).2 n
      push_cast
      linarith

private lemma critical_pgf_excess_lower_inclusive {m : ℕ} {Y : PMF ℕ}
    (h : StandingHyp m Y) {n : ℕ} (hn : 1 ≤ n) :
    (1 / ((m : ℝ) * Real.sqrt (((m : ℝ) - 1) * ((m : ℝ) * ((m : ℝ) - 1) + 4)) *
      Real.sqrt (18 * Real.exp 4))) *
      Real.sqrt (prob m Y (criticalParameter m Y) 0 0 / GM m Y 0 3 (m : ℝ)) /
        (n : ℝ) ≤ g m Y (criticalParameter m Y) n - 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
  have hb : (0 : ℝ) < (m : ℝ) - 1 := by
    have hm : (2 : ℝ) ≤ m := by exact_mod_cast h.two_le
    linarith
  have hΛ : 0 < GM m Y 0 3 (m : ℝ) :=
    (one_div_pos.mpr hb).trans_le (inv_beta_le_initial_third h)
  have hζ : 0 < prob m Y (criticalParameter m Y) 0 0 := zero_mass_pos h 0
  let E : ℝ := 18 * Real.exp 4
  let Q : ℝ := (m : ℝ) * Real.sqrt (((m : ℝ) - 1) * ((m : ℝ) * ((m : ℝ) - 1) + 4)) *
    Real.sqrt E
  let D : ℝ := (m : ℝ) * Real.sqrt (((m : ℝ) - 1) * ((m : ℝ) * ((m : ℝ) - 1) + 4)) *
    Real.sqrt (GM m Y 0 3 (m : ℝ) * tiltedPi m Y (criticalParameter m Y) n)
  let U : ℝ := Q * (n : ℝ) * Real.sqrt (GM m Y 0 3 (m : ℝ) /
    prob m Y (criticalParameter m Y) 0 0)
  have hE : 0 < E := by dsimp [E]; positivity
  have hK : 0 < (m : ℝ) * Real.sqrt (((m : ℝ) - 1) *
      ((m : ℝ) * ((m : ℝ) - 1) + 4)) := by
    have hm : (0 : ℝ) < m := by
      exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) h.two_le)
    exact mul_pos hm (Real.sqrt_pos.mpr (mul_pos hb (by positivity)))
  have hQ : 0 < Q := by
    dsimp [Q]
    exact mul_pos hK (Real.sqrt_pos.mpr hE)
  have hD : 0 < D := by
    dsimp [D]
    exact mul_pos hK (Real.sqrt_pos.mpr (mul_pos hΛ (tiltedPi_pos h n)))
  have hU : 0 < U := by
    dsimp [U]
    exact mul_pos (mul_pos hQ hn0) (Real.sqrt_pos.mpr (div_pos hΛ hζ))
  have hPiMono : tiltedPi m Y (criticalParameter m Y) n ≤
      tiltedPi m Y (criticalParameter m Y) (n + 1) := by
    rw [tiltedPi_succ]
    simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ (one_le_criticalG h n))
      (le_trans zero_le_one (one_le_tiltedPi h n))
  have hPi : tiltedPi m Y (criticalParameter m Y) n ≤
      E * (n : ℝ) ^ 2 / prob m Y (criticalParameter m Y) 0 0 := by
    dsimp [E]
    exact hPiMono.trans (critical_product_upper_inclusive h hn)
  have hSqrtPi : Real.sqrt (tiltedPi m Y (criticalParameter m Y) n) ≤
      Real.sqrt E * (n : ℝ) / Real.sqrt (prob m Y (criticalParameter m Y) 0 0) := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    calc
      tiltedPi m Y (criticalParameter m Y) n ≤
          E * (n : ℝ) ^ 2 / prob m Y (criticalParameter m Y) 0 0 := hPi
      _ = (Real.sqrt E * (n : ℝ) / Real.sqrt (prob m Y (criticalParameter m Y) 0 0)) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt hE.le, Real.sq_sqrt hζ.le]
  have hT : Real.sqrt (GM m Y 0 3 (m : ℝ) * tiltedPi m Y (criticalParameter m Y) n) ≤
      Real.sqrt (GM m Y 0 3 (m : ℝ)) * (Real.sqrt E * (n : ℝ) /
        Real.sqrt (prob m Y (criticalParameter m Y) 0 0)) := by
    rw [Real.sqrt_mul hΛ.le]
    exact mul_le_mul_of_nonneg_left hSqrtPi (Real.sqrt_nonneg _)
  have hDU : D ≤ U := by
    dsimp [D, U, Q]
    calc
      _ ≤ (m : ℝ) * Real.sqrt (((m : ℝ) - 1) * ((m : ℝ) * ((m : ℝ) - 1) + 4)) *
          (Real.sqrt (GM m Y 0 3 (m : ℝ)) * (Real.sqrt E * (n : ℝ) /
            Real.sqrt (prob m Y (criticalParameter m Y) 0 0))) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
      _ = _ := by
        rw [Real.sqrt_div hΛ.le]
        field_simp [hΛ.ne', hζ.ne', hE.ne', hn0.ne']
  have hinv : 1 / U ≤ 1 / D := one_div_le_one_div_of_le hD hDU
  have hlower : 1 / D ≤ g m Y (criticalParameter m Y) n - 1 := by
    simpa only [D] using (critical_pgf_excess_ge_inv_sqrt_product h n).2
  have H := hinv.trans hlower
  dsimp [U, Q, E] at H
  convert H using 1
  rw [Real.sqrt_div hΛ.le, Real.sqrt_div hζ.le]
  field_simp [hΛ.ne', hζ.ne', hn0.ne', (Real.sqrt_pos.mpr hΛ).ne',
    (Real.sqrt_pos.mpr hζ).ne']

private lemma critical_pgf_excess_upper_inclusive {m : ℕ} {Y : PMF ℕ}
    (h : StandingHyp m Y) {n : ℕ} (hn : 1 ≤ n) :
    g m Y (criticalParameter m Y) n - 1 ≤
      (4 * (Real.sqrt (18 * Real.exp 4) /
        (1 / ((m : ℝ) * Real.sqrt (((m : ℝ) - 1) * ((m : ℝ) * ((m : ℝ) - 1) + 4)) *
          (Real.sqrt m + 1)))) / (((m : ℝ) - 1) / (2 * m))) *
      Real.sqrt (GM m Y 0 3 (m : ℝ) / prob m Y (criticalParameter m Y) 0 0) /
        (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
  have hm0 : (0 : ℝ) < m := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) h.two_le)
  have hb : (0 : ℝ) < (m : ℝ) - 1 := by
    have hm : (2 : ℝ) ≤ m := by exact_mod_cast h.two_le
    linarith
  have hΛ : 0 < GM m Y 0 3 (m : ℝ) :=
    (one_div_pos.mpr hb).trans_le (inv_beta_le_initial_third h)
  have hζ : 0 < prob m Y (criticalParameter m Y) 0 0 := zero_mass_pos h 0
  let j : ℕ := n / 2
  let a : ℝ := ((m : ℝ) - 1) / (2 * m)
  let c : ℝ := 1 / ((m : ℝ) * Real.sqrt (((m : ℝ) - 1) *
    ((m : ℝ) * ((m : ℝ) - 1) + 4)) * (Real.sqrt m + 1))
  let E : ℝ := 18 * Real.exp 4
  let K : ℝ := Real.sqrt E / c
  let V : ℝ := Real.sqrt (GM m Y 0 3 (m : ℝ) / prob m Y (criticalParameter m Y) 0 0)
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hK : 0 < K := div_pos (Real.sqrt_pos.mpr hE) hc
  have hV : 0 < V := Real.sqrt_pos.mpr (div_pos hΛ hζ)
  have hjn : j < n := by
    dsimp [j]
    exact Nat.div_lt_self (by omega) (by omega)
  have hp : n ≤ 2 * (j + 1) := by dsimp [j]; omega
  have hq : n ≤ 2 * (n - j) := by dsimp [j]; omega
  have hp0 : 0 < (j : ℝ) + 1 := by positivity
  have hpR : (n : ℝ) ≤ 2 * ((j : ℝ) + 1) := by exact_mod_cast hp
  have hqR : (n : ℝ) / 2 ≤ (n - j : ℝ) := by
    have H : (n : ℝ) ≤ 2 * ((n - j : ℕ) : ℝ) := by exact_mod_cast hq
    rw [Nat.cast_sub (Nat.le_of_lt hjn)] at H
    linarith
  have hε : 0 < g m Y (criticalParameter m Y) n - 1 :=
    (critical_pgf_excess_ge_inv_sqrt_product h n).1
  have hblock := critical_backward_block_product h hjn
  rw [Real.sqrt_div (le_trans zero_le_one (one_le_tiltedPi h (n + 1)))] at hblock
  have hUpperN : Real.sqrt (tiltedPi m Y (criticalParameter m Y) (n + 1)) ≤
      Real.sqrt E * (n : ℝ) / Real.sqrt (prob m Y (criticalParameter m Y) 0 0) := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    calc
      tiltedPi m Y (criticalParameter m Y) (n + 1) ≤
          E * (n : ℝ) ^ 2 / prob m Y (criticalParameter m Y) 0 0 :=
        critical_product_upper_inclusive h hn
      _ = (Real.sqrt E * (n : ℝ) / Real.sqrt (prob m Y (criticalParameter m Y) 0 0)) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt hE.le, Real.sq_sqrt hζ.le]
  have hLowerJ : c * ((j : ℝ) + 1) / Real.sqrt (GM m Y 0 3 (m : ℝ)) ≤
      Real.sqrt (tiltedPi m Y (criticalParameter m Y) (j + 1)) := by
    have H := critical_sqrt_product_lower h (j + 1)
    push_cast at H
    have hs : 0 < Real.sqrt (GM m Y 0 3 (m : ℝ)) := Real.sqrt_pos.mpr hΛ
    have Hpos : 0 ≤ ((j : ℝ) + 1) *
        (1 / ((m : ℝ) * Real.sqrt (((m : ℝ) - 1) * ((m : ℝ) * ((m : ℝ) - 1) + 4)) *
          (Real.sqrt m + 1) * Real.sqrt (GM m Y 0 3 (m : ℝ)))) := by positivity
    have H1 : ((j : ℝ) + 1) *
        (1 / ((m : ℝ) * Real.sqrt (((m : ℝ) - 1) * ((m : ℝ) * ((m : ℝ) - 1) + 4)) *
          (Real.sqrt m + 1) * Real.sqrt (GM m Y 0 3 (m : ℝ)))) ≤
        Real.sqrt (tiltedPi m Y (criticalParameter m Y) (j + 1)) := by
      linarith [Hpos, H]
    dsimp [c]
    convert H1 using 1
    field_simp [hs.ne']
  have hPij : 0 < Real.sqrt (tiltedPi m Y (criticalParameter m Y) (j + 1)) :=
    Real.sqrt_pos.mpr (tiltedPi_pos h (j + 1))
  have hden : 0 < c * ((j : ℝ) + 1) / Real.sqrt (GM m Y 0 3 (m : ℝ)) := by positivity
  have hUpper : Real.sqrt (tiltedPi m Y (criticalParameter m Y) (n + 1)) /
      Real.sqrt (tiltedPi m Y (criticalParameter m Y) (j + 1)) ≤
      (Real.sqrt E * (n : ℝ) / Real.sqrt (prob m Y (criticalParameter m Y) 0 0)) /
        (c * ((j : ℝ) + 1) / Real.sqrt (GM m Y 0 3 (m : ℝ))) := by
    apply (div_le_div_iff₀ hPij hden).2
    exact mul_le_mul hUpperN hLowerJ hden.le (by positivity)
  have hleft : a * (n - j : ℝ) * (g m Y (criticalParameter m Y) n - 1) ≤
      (Real.sqrt E * (n : ℝ) / Real.sqrt (prob m Y (criticalParameter m Y) 0 0)) /
        (c * ((j : ℝ) + 1) / Real.sqrt (GM m Y 0 3 (m : ℝ))) := by
    change 1 + a * (n - j : ℝ) * (g m Y (criticalParameter m Y) n - 1) ≤ _ at hblock
    have H := hblock.trans hUpper
    linarith
  have hformula : (Real.sqrt E * (n : ℝ) / Real.sqrt (prob m Y (criticalParameter m Y) 0 0)) /
      (c * ((j : ℝ) + 1) / Real.sqrt (GM m Y 0 3 (m : ℝ))) =
      K * ((n : ℝ) / ((j : ℝ) + 1)) * V := by
    dsimp [K, V]
    rw [Real.sqrt_div hΛ.le]
    field_simp [hc.ne', hζ.ne', hΛ.ne', hp0.ne', (Real.sqrt_pos.mpr hΛ).ne',
      (Real.sqrt_pos.mpr hζ).ne']
  rw [hformula] at hleft
  have hNp : (n : ℝ) / ((j : ℝ) + 1) ≤ 2 := (div_le_iff₀ hp0).2 (by nlinarith)
  have hcoef : K * ((n : ℝ) / ((j : ℝ) + 1)) ≤ 2 * K := by
    have H := mul_le_mul_of_nonneg_left hNp hK.le
    nlinarith
  have hblock' : a * (n - j : ℝ) * (g m Y (criticalParameter m Y) n - 1) ≤
      2 * K * V := by
    apply hleft.trans
    exact mul_le_mul_of_nonneg_right hcoef hV.le
  have hhalf : a * ((n : ℝ) / 2) * (g m Y (criticalParameter m Y) n - 1) ≤
      a * (n - j : ℝ) * (g m Y (criticalParameter m Y) n - 1) := by
    have H := mul_le_mul_of_nonneg_left hqR (mul_nonneg ha.le hε.le)
    nlinarith
  have hmain := hhalf.trans hblock'
  have hscaled := mul_le_mul_of_nonneg_left hmain (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha.le)
  have hfinal : (n : ℝ) * (g m Y (criticalParameter m Y) n - 1) ≤
      4 * (K / a) * V := by
    convert hscaled using 1 <;> field_simp [ha.ne'] <;> ring
  apply (le_div_iff₀ hn0).2
  simpa only [K, V, a, c, E, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hfinal

/-- Two-sided inverse-linear bounds for the critical PGF excess. -/
theorem critical_pgf_excess_two_sided {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    {n : ℕ} (hn : 1 ≤ n) :
    (1 / ((m : ℝ) * Real.sqrt (((m : ℝ) - 1) * ((m : ℝ) * ((m : ℝ) - 1) + 4)) *
      Real.sqrt (18 * Real.exp 4))) *
      Real.sqrt (prob m Y (criticalParameter m Y) 0 0 / GM m Y 0 3 (m : ℝ)) /
        (n : ℝ) ≤ g m Y (criticalParameter m Y) n - 1 ∧
    g m Y (criticalParameter m Y) n - 1 ≤
      (4 * (Real.sqrt (18 * Real.exp 4) /
        (1 / ((m : ℝ) * Real.sqrt (((m : ℝ) - 1) * ((m : ℝ) * ((m : ℝ) - 1) + 4)) *
          (Real.sqrt m + 1)))) / (((m : ℝ) - 1) / (2 * m))) *
      Real.sqrt (GM m Y 0 3 (m : ℝ) / prob m Y (criticalParameter m Y) 0 0) /
        (n : ℝ) := ⟨critical_pgf_excess_lower_inclusive h hn,
  critical_pgf_excess_upper_inclusive h hn⟩

/-- The four simultaneous coarse bounds at criticality, for every generation. -/
theorem critical_coarse_bounds {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    ∃ a A b B : ℝ, 0 < a ∧ 0 < A ∧ 0 < b ∧ 0 < B ∧
      ∀ n : ℕ, a / (n + 1 : ℝ) ≤ g m Y (criticalParameter m Y) n - 1 ∧
        g m Y (criticalParameter m Y) n - 1 ≤ A / (n + 1 : ℝ) ∧
        b * (n + 1 : ℝ) ^ 2 ≤ tiltedPi m Y (criticalParameter m Y) n ∧
        tiltedPi m Y (criticalParameter m Y) n ≤ B * (n + 1 : ℝ) ^ 2 := by
  have hm0 : (0 : ℝ) < m := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) h.two_le)
  have hb : (0 : ℝ) < (m : ℝ) - 1 := by
    have hm : (2 : ℝ) ≤ m := by exact_mod_cast h.two_le
    linarith
  have hΛ : 0 < GM m Y 0 3 (m : ℝ) :=
    (one_div_pos.mpr hb).trans_le (inv_beta_le_initial_third h)
  have hζ : 0 < prob m Y (criticalParameter m Y) 0 0 := zero_mass_pos h 0
  have hε0 : 0 < g m Y (criticalParameter m Y) 0 - 1 :=
    (critical_pgf_excess_ge_inv_sqrt_product h 0).1
  let cL : ℝ := (1 / ((m : ℝ) * Real.sqrt (((m : ℝ) - 1) *
    ((m : ℝ) * ((m : ℝ) - 1) + 4)) * Real.sqrt (18 * Real.exp 4))) *
    Real.sqrt (prob m Y (criticalParameter m Y) 0 0 / GM m Y 0 3 (m : ℝ))
  let cU : ℝ := (4 * (Real.sqrt (18 * Real.exp 4) /
    (1 / ((m : ℝ) * Real.sqrt (((m : ℝ) - 1) * ((m : ℝ) * ((m : ℝ) - 1) + 4)) *
      (Real.sqrt m + 1)))) / (((m : ℝ) - 1) / (2 * m))) *
    Real.sqrt (GM m Y 0 3 (m : ℝ) / prob m Y (criticalParameter m Y) 0 0)
  let c0 : ℝ := 1 / ((m : ℝ) * Real.sqrt (((m : ℝ) - 1) *
    ((m : ℝ) * ((m : ℝ) - 1) + 4)) * (Real.sqrt m + 1))
  let E : ℝ := 18 * Real.exp 4
  have hcL : 0 < cL := by dsimp [cL]; positivity
  have hcU : 0 < cU := by dsimp [cU]; positivity
  have hc0 : 0 < c0 := by dsimp [c0]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  let a : ℝ := min (g m Y (criticalParameter m Y) 0 - 1) cL
  let A : ℝ := max (g m Y (criticalParameter m Y) 0 - 1) (2 * cU)
  let b : ℝ := min 1 (min (tiltedPi m Y (criticalParameter m Y) 1 / 4)
    (c0 ^ 2 / (4 * GM m Y 0 3 (m : ℝ))))
  let B : ℝ := max 1 (max (tiltedPi m Y (criticalParameter m Y) 1 / 4)
    (E / prob m Y (criticalParameter m Y) 0 0))
  have hP1 : 0 < tiltedPi m Y (criticalParameter m Y) 1 := tiltedPi_pos h 1
  refine ⟨a, A, b, B, lt_min hε0 hcL, lt_max_of_lt_left hε0,
    lt_min zero_lt_one (lt_min (div_pos hP1 (by norm_num))
      (div_pos (pow_pos hc0 _) (by positivity))),
    lt_max_of_lt_left zero_lt_one, ?_⟩
  intro n
  by_cases hn0 : n = 0
  · subst n
    simp only [Nat.cast_zero, zero_add, div_one, one_pow, mul_one, tiltedPi_zero]
    exact ⟨min_le_left _ _, le_max_left _ _, min_le_left _ _, le_max_left _ _⟩
  have hn : 1 ≤ n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
  have hL : cL / (n : ℝ) ≤ g m Y (criticalParameter m Y) n - 1 := by
    simpa only [cL] using critical_pgf_excess_lower_inclusive h hn
  have hU : g m Y (criticalParameter m Y) n - 1 ≤ cU / (n : ℝ) := by
    simpa only [cU] using critical_pgf_excess_upper_inclusive h hn
  have hga : a / (n + 1 : ℝ) ≤ g m Y (criticalParameter m Y) n - 1 := by
    have hna : a ≤ cL := min_le_right _ _
    calc
      a / (n + 1 : ℝ) ≤ cL / (n + 1 : ℝ) :=
        div_le_div_of_nonneg_right hna (by positivity)
      _ ≤ cL / (n : ℝ) := div_le_div_of_nonneg_left hcL.le hnR
        (by exact_mod_cast Nat.le_succ n)
      _ ≤ _ := hL
  have hgA : g m Y (criticalParameter m Y) n - 1 ≤ A / (n + 1 : ℝ) := by
    have hfrac : 1 / (n : ℝ) ≤ 2 / (n + 1 : ℝ) := by
      field_simp [hnR.ne', (show (n + 1 : ℝ) ≠ 0 by positivity)]
      have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hfrac hcU.le
    have hAU : 2 * cU ≤ A := le_max_right _ _
    calc
      g m Y (criticalParameter m Y) n - 1 ≤ cU / (n : ℝ) := hU
      _ ≤ 2 * cU / (n + 1 : ℝ) := by convert hmul using 1 <;> ring
      _ ≤ A / (n + 1 : ℝ) := div_le_div_of_nonneg_right hAU (by positivity)
  by_cases hn1 : n = 1
  · subst n
    have hbP : b ≤ tiltedPi m Y (criticalParameter m Y) 1 / 4 :=
      (min_le_right 1 _).trans (min_le_left _ _)
    have hBP : tiltedPi m Y (criticalParameter m Y) 1 / 4 ≤ B :=
      (le_max_left _ _).trans (le_max_right _ _)
    rw [tiltedPi_succ, tiltedPi_zero, one_mul] at hbP hBP
    refine ⟨hga, hgA, ?_, ?_⟩
    · rw [tiltedPi_succ, tiltedPi_zero, one_mul]
      norm_num
      nlinarith
    · rw [tiltedPi_succ, tiltedPi_zero, one_mul]
      norm_num
      nlinarith
  have hn2 : 2 ≤ n := by omega
  have hPiLower : b * (n + 1 : ℝ) ^ 2 ≤ tiltedPi m Y (criticalParameter m Y) n := by
    have Hsqrt := critical_sqrt_product_lower h n
    have H0 : 0 ≤ (n : ℝ) * c0 / Real.sqrt (GM m Y 0 3 (m : ℝ)) := by positivity
    have Hbase : (n : ℝ) *
        (1 / ((m : ℝ) * Real.sqrt (((m : ℝ) - 1) * ((m : ℝ) * ((m : ℝ) - 1) + 4)) *
          (Real.sqrt m + 1) * Real.sqrt (GM m Y 0 3 (m : ℝ)))) ≤
        Real.sqrt (tiltedPi m Y (criticalParameter m Y) n) := by
      have Hpos : 0 ≤ (n : ℝ) *
          (1 / ((m : ℝ) * Real.sqrt (((m : ℝ) - 1) * ((m : ℝ) * ((m : ℝ) - 1) + 4)) *
            (Real.sqrt m + 1) * Real.sqrt (GM m Y 0 3 (m : ℝ)))) := by positivity
      linarith [Hsqrt, Hpos]
    have Hle : (n : ℝ) * c0 / Real.sqrt (GM m Y 0 3 (m : ℝ)) ≤
        Real.sqrt (tiltedPi m Y (criticalParameter m Y) n) := by
      dsimp [c0]
      convert Hbase using 1
      field_simp [(Real.sqrt_pos.mpr hΛ).ne']
    have Hsq := (sq_le_sq₀ H0 (Real.sqrt_nonneg _)).mpr Hle
    rw [Real.sq_sqrt (le_trans zero_le_one (one_le_tiltedPi h n))] at Hsq
    have hbC : b ≤ c0 ^ 2 / (4 * GM m Y 0 3 (m : ℝ)) :=
      (min_le_right 1 _).trans (min_le_right _ _)
    have hsquares : (n + 1 : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by
      have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      nlinarith
    have Hmul := mul_le_mul_of_nonneg_left hsquares
      (show 0 ≤ c0 ^ 2 / (4 * GM m Y 0 3 (m : ℝ)) by positivity)
    calc
      b * (n + 1 : ℝ) ^ 2 ≤ (c0 ^ 2 / (4 * GM m Y 0 3 (m : ℝ))) *
          (n + 1 : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hbC (sq_nonneg _)
      _ ≤ (c0 ^ 2 / (4 * GM m Y 0 3 (m : ℝ))) * (4 * (n : ℝ) ^ 2) := Hmul
      _ = ((n : ℝ) * c0 / Real.sqrt (GM m Y 0 3 (m : ℝ))) ^ 2 := by
        field_simp [(Real.sqrt_pos.mpr hΛ).ne']
        exact Real.sq_sqrt hΛ.le
      _ ≤ _ := Hsq
  have hPiUpper : tiltedPi m Y (criticalParameter m Y) n ≤ B * (n + 1 : ℝ) ^ 2 := by
    have H := critical_product_upper_inclusive h (n := n - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at H
    have hBE : E / prob m Y (criticalParameter m Y) 0 0 ≤ B :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    have hsquares : ((n - 1 : ℕ) : ℝ) ^ 2 ≤ (n + 1 : ℝ) ^ 2 := by
      rw [hcast]
      have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      nlinarith
    have Hmul := mul_le_mul_of_nonneg_left hsquares
      (show 0 ≤ E / prob m Y (criticalParameter m Y) 0 0 by positivity)
    calc
      tiltedPi m Y (criticalParameter m Y) n ≤
          (E / prob m Y (criticalParameter m Y) 0 0) * ((n - 1 : ℕ) : ℝ) ^ 2 := by
        dsimp [E]
        convert H using 1 <;> ring
      _ ≤ (E / prob m Y (criticalParameter m Y) 0 0) * (n + 1 : ℝ) ^ 2 := Hmul
      _ ≤ B * (n + 1 : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hBE (sq_nonneg _)
  exact ⟨hga, hgA, hPiLower, hPiUpper⟩

/-- The defect series tends to zero at the left endpoint, by dominated convergence. -/
theorem criticalDelta_tendsto_left {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) (n : ℕ) :
    Tendsto (criticalDelta m Y n) (𝓝[<] (m : ℝ)) (𝓝 0) := by
  have hm0 : (0 : ℝ) < m := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) h.two_le)
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) h.two_le)
  have hx : Tendsto (fun s : ℝ => s / m) (𝓝[<] (m : ℝ)) (𝓝 1) := by
    have hid : Tendsto (fun x : ℝ => x) (𝓝[<] (m : ℝ)) (𝓝 (m : ℝ)) :=
      (hasDerivAt_id (m : ℝ)).continuousAt.mono_left nhdsWithin_le_nhds
    have H := hid.div_const (m : ℝ)
    rw [div_self hm0.ne'] at H
    simpa only [id_eq] using H
  have hlimit (k : ℕ) : Tendsto (fun s : ℝ =>
      criticalWeight m (criticalLawAt m Y n) k * criticalKernel k (s / m))
      (𝓝[<] (m : ℝ)) (𝓝 0) := by
    have hk : Tendsto (criticalKernel k) (𝓝 1) (𝓝 0) := by
      change Tendsto (fun x : ℝ => 1 - (k + 1) * x ^ k + k * x ^ (k + 1)) (𝓝 1) (𝓝 0)
      have hid : Tendsto (fun x : ℝ => x) (𝓝 1) (𝓝 1) := tendsto_id
      have hp : Tendsto (fun x : ℝ => x ^ k) (𝓝 1) (𝓝 1) := by
        simpa only [id_eq, one_pow] using hid.pow k
      have hq : Tendsto (fun x : ℝ => x ^ (k + 1)) (𝓝 1) (𝓝 1) := by
        simpa only [id_eq, one_pow] using hid.pow (k + 1)
      convert (tendsto_const_nhds.sub (hp.const_mul ((k : ℝ) + 1))).add
        (hq.const_mul (k : ℝ)) using 1 <;> norm_num
    simpa using (hk.comp hx).const_mul (criticalWeight m (criticalLawAt m Y n) k)
  have hbound : ∀ᶠ s in 𝓝[<] (m : ℝ), ∀ k : ℕ,
      ‖criticalWeight m (criticalLawAt m Y n) k * criticalKernel k (s / m)‖ ≤
        ‖criticalWeight m (criticalLawAt m Y n) k‖ := by
    filter_upwards [Ioo_mem_nhdsLT hm1] with s hs k
    rw [norm_mul]
    have hx0 : 0 ≤ s / m := div_nonneg (by linarith [hs.1] : (0 : ℝ) ≤ s) hm0.le
    have hx1 : s / m ≤ 1 := (div_le_one hm0).mpr hs.2.le
    have hk : ‖criticalKernel k (s / m)‖ ≤ 1 := by
      cases k with
      | zero => simp [criticalKernel]
      | succ k =>
          have hb := critical_kernel_bounds (Nat.succ_le_succ (Nat.zero_le k)) hx0 hx1
          rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (by positivity) hb.1)]
          exact hb.2
    simpa using mul_le_mul_of_nonneg_left hk
      (norm_nonneg (criticalWeight m (criticalLawAt m Y n) k))
  have ht := tendsto_tsum_of_dominated_convergence (critical_weight_summable h n).abs
    hlimit hbound
  have ht0 : Tendsto (fun s : ℝ => ∑' k : ℕ,
      criticalWeight m (criticalLawAt m Y n) k * criticalKernel k (s / m))
      (𝓝[<] (m : ℝ)) (𝓝 0) := by simpa only [tsum_zero] using ht
  apply ht0.congr'
  filter_upwards [Ioo_mem_nhdsLT hm1] with s hs
  exact (criticalDelta_series h n hs.1.le hs.2.le).symm

end DerridaRetaux

