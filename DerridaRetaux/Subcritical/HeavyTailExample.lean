module

public import DerridaRetaux.Subcritical.RadiusLower
public import DerridaRetaux.Discrete.Identities
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The heavy-tail example with zero subcritical logarithmic rates

For `m ≥ 2`, this file normalizes the weights `m⁻ᵏ k⁻⁵` on the positive integers.  The
resulting law has a finite third moment at tilt `m`, no exponential moment at any larger
tilt, and moment radius exactly `m` throughout the subcritical regime.
-/

@[expose] public section

open scoped ENNReal NNReal Topology BigOperators

namespace DerridaRetaux

open Filter Set

/-- The unnormalized weight `m⁻ᵏ k⁻⁵`, with the atom at zero removed. -/
noncomputable def heavyTailWeight (m : ℕ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else ((m : ℝ) ^ k * (k : ℝ) ^ 5)⁻¹

/-- The normalizing constant `Z_m = ∑_{k≥1} m⁻ᵏ k⁻⁵`. -/
noncomputable def heavyTailNormalizer (m : ℕ) : ℝ :=
  ∑' k : ℕ, heavyTailWeight m k

@[simp] theorem heavyTailWeight_zero (m : ℕ) : heavyTailWeight m 0 = 0 := by
  simp [heavyTailWeight]

theorem heavyTailWeight_pos {m k : ℕ} (hm : 1 ≤ m) (hk : k ≠ 0) :
    0 < heavyTailWeight m k := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  simp only [heavyTailWeight, if_neg hk]
  positivity

theorem heavyTailWeight_nonneg (m : ℕ) (k : ℕ) : 0 ≤ heavyTailWeight m k := by
  by_cases hk : k = 0
  · simp [hk]
  · by_cases hm : 1 ≤ m
    · exact (heavyTailWeight_pos hm hk).le
    · have hm0 : m = 0 := by omega
      simp [heavyTailWeight, hk, hm0]

/-- The unnormalized weights are summable, already by comparison with `∑ k⁻⁵`. -/
theorem summable_heavyTailWeight {m : ℕ} (hm : 1 ≤ m) :
    Summable (heavyTailWeight m) := by
  apply Summable.of_nonneg_of_le (heavyTailWeight_nonneg m) ?_
    (Real.summable_nat_pow_inv.mpr (by omega : 1 < 5))
  intro k
  by_cases hk : k = 0
  · simp [hk]
  · have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    simp only [heavyTailWeight, if_neg hk]
    rw [← one_div, ← one_div]
    apply one_div_le_one_div_of_le (pow_pos hk' 5)
    nth_rewrite 1 [← one_mul ((k : ℝ) ^ 5)]
    gcongr
    exact one_le_pow₀ hm'

/-- The normalizing constant is strictly positive. -/
theorem heavyTailNormalizer_pos {m : ℕ} (hm : 1 ≤ m) : 0 < heavyTailNormalizer m := by
  apply (summable_heavyTailWeight hm).tsum_pos (heavyTailWeight_nonneg m) 1
  simpa using heavyTailWeight_pos (m := m) hm one_ne_zero

/-- The normalized heavy-tail law.  Its atoms are displayed explicitly in
`normalizedHeavyTailLaw_apply`. -/
noncomputable def normalizedHeavyTailLaw (m : ℕ) (hm : 2 ≤ m) : PMF ℕ :=
  ⟨fun k => ENNReal.ofReal (heavyTailWeight m k / heavyTailNormalizer m), by
    have hnonneg (k : ℕ) : 0 ≤ heavyTailWeight m k / heavyTailNormalizer m :=
      div_nonneg (heavyTailWeight_nonneg m k) (heavyTailNormalizer_pos (by omega)).le
    have hs : Summable (fun k => heavyTailWeight m k / heavyTailNormalizer m) :=
      (summable_heavyTailWeight (m := m) (by omega)).div_const _
    have heq : (∑' k : ℕ, ENNReal.ofReal (heavyTailWeight m k / heavyTailNormalizer m)) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hs, tsum_div_const]
      change ENNReal.ofReal (heavyTailNormalizer m / heavyTailNormalizer m) = 1
      rw [div_self (heavyTailNormalizer_pos (m := m) (by omega)).ne', ENNReal.ofReal_one]
    exact heq ▸ ENNReal.summable.hasSum⟩

/-- Explicit formula for every atom: zero at `k=0`, and `Z_m⁻¹ m⁻ᵏ k⁻⁵` otherwise. -/
theorem normalizedHeavyTailLaw_apply (m : ℕ) (hm : 2 ≤ m) (k : ℕ) :
    normalizedHeavyTailLaw m hm k =
      if k = 0 then 0 else
        ENNReal.ofReal ((((m : ℝ) ^ k * (k : ℝ) ^ 5)⁻¹) / heavyTailNormalizer m) := by
  by_cases hk : k = 0
  · subst k
    change ENNReal.ofReal (heavyTailWeight m 0 / heavyTailNormalizer m) = 0
    simp
  · change ENNReal.ofReal (heavyTailWeight m k / heavyTailNormalizer m) = _
    simp [heavyTailWeight, hk]

@[simp] theorem normalizedHeavyTailLaw_apply_zero (m : ℕ) (hm : 2 ≤ m) :
    normalizedHeavyTailLaw m hm 0 = 0 := by
  rw [normalizedHeavyTailLaw_apply]
  simp

/-- Real-valued unnormalized form of the atoms, convenient for moment computations. -/
theorem normalizedHeavyTailLaw_toReal_apply (m : ℕ) (hm : 2 ≤ m) (k : ℕ) :
    (normalizedHeavyTailLaw m hm k).toReal = heavyTailWeight m k / heavyTailNormalizer m := by
  change (ENNReal.ofReal (heavyTailWeight m k / heavyTailNormalizer m)).toReal = _
  rw [ENNReal.toReal_ofReal]
  exact div_nonneg (heavyTailWeight_nonneg m k) (heavyTailNormalizer_pos (by omega)).le

/-- Every positive atom is nonzero. -/
theorem normalizedHeavyTailLaw_apply_pos {m k : ℕ} (hm : 2 ≤ m) (hk : k ≠ 0) :
    0 < normalizedHeavyTailLaw m hm k := by
  rw [normalizedHeavyTailLaw_apply, if_neg hk, ENNReal.ofReal_pos]
  exact div_pos (by simpa [heavyTailWeight, hk] using heavyTailWeight_pos (m := m) (by omega) hk)
    (heavyTailNormalizer_pos (by omega))

/-- The third `m`-tilted moment is the convergent series `Z_m⁻¹ ∑ k⁻²`. -/
theorem heavy_tail_summable_tilted_third (m : ℕ) (hm : 2 ≤ m) :
    Summable fun k : ℕ => (k : ℝ) ^ 3 * (m : ℝ) ^ k *
      (normalizedHeavyTailLaw m hm k).toReal := by
  have hs : Summable (fun k : ℕ => ((k : ℝ) ^ 2)⁻¹ / heavyTailNormalizer m) :=
    (Real.summable_nat_pow_inv.mpr (by omega : 1 < 2)).div_const _
  apply hs.congr
  intro k
  rw [normalizedHeavyTailLaw_toReal_apply]
  by_cases hk : k = 0
  · subst k
    simp
  · have hm0 : (m : ℝ) ≠ 0 := by
      exact_mod_cast (show m ≠ 0 by omega)
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    simp only [heavyTailWeight, if_neg hk]
    field_simp

/-- The heavy-tail law satisfies all the standing hypotheses of the paper. -/
theorem heavy_tail_standing_hypotheses (m : ℕ) (hm : 2 ≤ m) :
    StandingHyp m (normalizedHeavyTailLaw m hm) := by
  have hthird := heavy_tail_summable_tilted_third m hm
  have hcrit : Summable (criticalWeight m (normalizedHeavyTailLaw m hm)) :=
    summable_criticalWeight hm (normalizedHeavyTailLaw_apply_zero m hm) hthird
  have hnonneg (k : ℕ) : 0 ≤ criticalWeight m (normalizedHeavyTailLaw m hm) k := by
    cases k with
    | zero => simp [normalizedHeavyTailLaw_apply_zero]
    | succ k => exact criticalWeight_nonneg hm (Nat.succ_ne_zero k)
  have htwo : 0 < criticalWeight m (normalizedHeavyTailLaw m hm) 2 := by
    have hfac : 0 < ((m : ℝ) - 1) * 2 - 1 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    exact mul_pos (mul_pos hfac (by positivity))
      (by rw [normalizedHeavyTailLaw_toReal_apply]
          exact div_pos (heavyTailWeight_pos (by omega) (by omega))
            (heavyTailNormalizer_pos (by omega)))
  have hsum : 0 < ∑' k : ℕ, criticalWeight m (normalizedHeavyTailLaw m hm) k :=
    hcrit.tsum_pos hnonneg 2 htwo
  refine ⟨hm, normalizedHeavyTailLaw_apply_zero m hm, hthird, ?_⟩
  change 1 / (1 + ∑' k : ℕ, criticalWeight m (normalizedHeavyTailLaw m hm) k) < 1
  rw [div_lt_one (by linarith : (0 : ℝ) < 1 + ∑' k : ℕ,
    criticalWeight m (normalizedHeavyTailLaw m hm) k)]
  linarith


/-- At every real tilt `s > m`, the exponential generating series is not summable. -/
theorem heavy_tail_above_tilt_not_summable (m : ℕ) (hm : 2 ≤ m) {s : ℝ}
    (hms : (m : ℝ) < s) :
    ¬ Summable (fun k : ℕ => s ^ k * (normalizedHeavyTailLaw m hm k).toReal) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hs0 : 0 < s := hm0.trans hms
  have hZ := heavyTailNormalizer_pos (m := m) (by omega)
  have hq : 1 < s / m := (one_lt_div hm0).mpr hms
  let f : ℕ → ℝ := fun k => s ^ k * (normalizedHeavyTailLaw m hm k).toReal
  have hf (k : ℕ) : 0 ≤ f k := by
    dsimp [f]
    positivity
  have hlim : Tendsto (fun n : ℕ => ‖f (n + 1)‖ / ‖f n‖) atTop (𝓝 (s / m)) := by
    have ht : Tendsto (fun n : ℕ => (s / (m : ℝ)) * ((n : ℝ) / (n + 1)) ^ 5) atTop
        (𝓝 (s / (m : ℝ))) := by
      simpa using ((tendsto_natCast_div_add_atTop (1 : ℝ)).pow 5).const_mul (s / (m : ℝ))
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    have hns0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Real.norm_of_nonneg (hf _), f]
    rw [normalizedHeavyTailLaw_toReal_apply, normalizedHeavyTailLaw_toReal_apply]
    simp only [heavyTailWeight, if_neg (Nat.succ_ne_zero n), if_neg (Nat.ne_of_gt hn)]
    field_simp [hm0.ne', hs0.ne', hZ.ne', hn0, hns0, pow_succ]
    push_cast
    ring
  exact not_summable_of_ratio_test_tendsto_gt_one hq hlim

/-- For every real `s > m`, the extended exponential moment of the heavy-tail law is infinite. -/
theorem heavy_tail_above_tilt_infinite (m : ℕ) (hm : 2 ≤ m) {s : ℝ}
    (hms : (m : ℝ) < s) : extPGF (normalizedHeavyTailLaw m hm) (ENNReal.ofReal s) = ∞ := by
  by_contra hfin
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hs0 : 0 < s := hm0.trans hms
  exact heavy_tail_above_tilt_not_summable m hm hms
    ((summable_realPGF_iff (normalizedHeavyTailLaw m hm) hs0.le).mpr hfin)


/-- A positive mixture inherits an infinite PGF. -/
theorem extPGF_initLaw_eq_top {Y : PMF ℕ} {p s : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hs : 0 ≤ s)
    (hY : extPGF Y (ENNReal.ofReal s) = ∞) :
    extPGF (initLaw Y p) (ENNReal.ofReal s) = ∞ := by
  by_contra hfin
  have hmix : Summable (fun k : ℕ => s ^ k * (initLaw Y p k).toReal) :=
    (summable_realPGF_iff (initLaw Y p) hs).mpr hfin
  have hsumY : Summable (fun k : ℕ => s ^ k * (Y k).toReal) := by
    apply (summable_nat_add_iff 1).mp
    apply (((summable_nat_add_iff 1).mpr hmix).mul_left p⁻¹).congr
    intro k
    rw [initLaw_toReal_apply_succ Y hp.le hp1]
    field_simp [hp.ne']
  exact ((summable_realPGF_iff Y hs).mp hsumY) hY

/-- The initial defect of the mixture is negative below the critical parameter. -/
theorem iteratedDefect_initLaw_neg {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpp : p < criticalParameter m Y) :
    iteratedDefect m (initLaw Y p) 0 < 0 := by
  have hd : d m Y p 0 < 0 := by
    rw [d_zero hh hp0 hp1]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hpp) (criticalParameter_pos hh)
  simpa [iteratedDefect, iteratedPGF, realTiltedMoment, d, g, prob] using hd

/-- The first `m`-tilted moment of a subcritical initial mixture is summable. -/
theorem summable_first_initLaw {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (initLaw Y p k).toReal := by
  simpa [prob] using summable_tilted_law_of_le_three hh hp0 hp1 (j := 1) (by omega) 0


/-- If a standing law has no exponential moment above `m`, every nondegenerate subcritical
mixture has moment radius exactly `m`. -/
theorem momentRadius_eq_m_of_above_tilt_infinite {m : ℕ} {Y : PMF ℕ}
    (hh : StandingHyp m Y) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hpp : p < criticalParameter m Y)
    (hdiv : ∀ {s : ℝ}, (m : ℝ) < s → extPGF Y (ENNReal.ofReal s) = ∞) :
    momentRadius m (initLaw Y p) = (m : ℝ≥0∞) := by
  have hfirst := summable_first_initLaw hh hp.le hp1
  have hd := iteratedDefect_initLaw_neg hh hp.le hp1 hpp
  apply le_antisymm
  · by_contra hle
    have hmR : (m : ℝ≥0∞) < momentRadius m (initLaw Y p) := lt_of_not_ge hle
    obtain ⟨s, hs0, hms, hsR⟩ := ENNReal.lt_iff_exists_real_btwn.mp hmR
    have hmsreal : (m : ℝ) < s := by
      have h := ENNReal.toReal_lt_of_lt_ofReal hms
      simpa using h
    have hm1 : (1 : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by
      exact_mod_cast (show 1 ≤ m from (by decide : 1 ≤ 2).trans hh.two_le)
    have hs1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal s := hm1.trans hms.le
    have hmem := bounded_argument_below_momentRadius (μ := initLaw Y p)
      (s := ENNReal.ofReal s) hs1 hsR
    rcases hmem with ⟨-, B, hB, hbound⟩
    have h0 := hbound 0
    rw [iteratedLaw_zero] at h0
    have hfin : extPGF (initLaw Y p) (ENNReal.ofReal s) ≠ ∞ :=
      ne_top_of_le_ne_top hB h0
    exact hfin (extPGF_initLaw_eq_top hp hp1 hs0 (hdiv hmsreal))
  · exact momentRadius_ge_m hh.two_le (initLaw Y p) hfirst hd

/-- Heavy-tail subcritical mixtures have moment radius exactly the branching number. -/
theorem heavy_tail_momentRadius (m : ℕ) (hm : 2 ≤ m) {p : ℝ}
    (hp : 0 < p) (hpp : p < criticalParameter m (normalizedHeavyTailLaw m hm)) :
    momentRadius m (initLaw (normalizedHeavyTailLaw m hm) p) = (m : ℝ≥0∞) := by
  have hp1 : p ≤ 1 := hpp.trans (heavy_tail_standing_hypotheses m hm).criticalParameter_lt_one |>.le
  exact momentRadius_eq_m_of_above_tilt_infinite (heavy_tail_standing_hypotheses m hm)
    hp hp1 hpp (fun hms => heavy_tail_above_tilt_infinite m hm hms)


/-- In the setting of `momentRadius_eq_m_of_above_tilt_infinite`, both extended logarithmic
rates converge to zero. -/
theorem tendsto_ext_log_rates_zero_of_above_tilt_infinite {m : ℕ} {Y : PMF ℕ}
    (hh : StandingHyp m Y) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hpp : p < criticalParameter m Y)
    (hdiv : ∀ {s : ℝ}, (m : ℝ) < s → extPGF Y (ENNReal.ofReal s) = ∞) :
    Tendsto (fun n => ENNReal.log (extSurvival m (initLaw Y p) n) / (n : EReal)) atTop (𝓝 0) ∧
      Tendsto (fun n => ENNReal.log (extMean m (initLaw Y p) n) / (n : EReal)) atTop (𝓝 0) := by
  have hfirst := summable_first_initLaw hh hp.le hp1
  have hd := iteratedDefect_initLaw_neg hh hp.le hp1 hpp
  have hR := momentRadius_eq_m_of_above_tilt_infinite hh hp hp1 hpp hdiv
  have H := tendsto_ext_log_rates hh.two_le (initLaw Y p) hfirst hd
  have hm0 : (m : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (show m ≠ 0 from Nat.ne_of_gt ((by decide : 0 < 2).trans_le hh.two_le))
  rw [hR, ENNReal.div_self hm0 (by simp), ENNReal.log_one] at H
  exact H

/-- Real-valued form: the survival and mean logarithmic rates both converge to zero. -/
theorem tendsto_real_log_rates_zero_of_above_tilt_infinite {m : ℕ} {Y : PMF ℕ}
    (hh : StandingHyp m Y) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hpp : p < criticalParameter m Y)
    (hdiv : ∀ {s : ℝ}, (m : ℝ) < s → extPGF Y (ENNReal.ofReal s) = ∞) :
    Tendsto (fun n => Real.log (realSurvival (iteratedLaw m (initLaw Y p) n)) / (n : ℝ))
        atTop (𝓝 0) ∧
      Tendsto (fun n => Real.log (pmfMean (iteratedLaw m (initLaw Y p) n)) / (n : ℝ))
        atTop (𝓝 0) := by
  have hfirst := summable_first_initLaw hh hp.le hp1
  have hd := iteratedDefect_initLaw_neg hh hp.le hp1 hpp
  have hR := momentRadius_eq_m_of_above_tilt_infinite hh hp hp1 hpp hdiv
  have hRtop : momentRadius m (initLaw Y p) ≠ ∞ := by simp [hR]
  have H := tendsto_real_log_rates_at_finite_radius hh.two_le (initLaw Y p) hfirst hd hRtop
  have hm0 : (m : ℝ) ≠ 0 := by
    exact_mod_cast (show m ≠ 0 from Nat.ne_of_gt ((by decide : 0 < 2).trans_le hh.two_le))
  simpa [hR, hm0] using H

/-- `rem:extra-moment`, extended-valued logarithmic form. -/
theorem heavy_tail_tendsto_ext_log_rates (m : ℕ) (hm : 2 ≤ m) {p : ℝ}
    (hp : 0 < p) (hpp : p < criticalParameter m (normalizedHeavyTailLaw m hm)) :
    Tendsto (fun n => ENNReal.log
        (extSurvival m (initLaw (normalizedHeavyTailLaw m hm) p) n) / (n : EReal))
        atTop (𝓝 0) ∧
      Tendsto (fun n => ENNReal.log (extMean m (initLaw (normalizedHeavyTailLaw m hm) p) n) /
        (n : EReal)) atTop (𝓝 0) := by
  have hp1 : p ≤ 1 := hpp.trans (heavy_tail_standing_hypotheses m hm).criticalParameter_lt_one |>.le
  exact tendsto_ext_log_rates_zero_of_above_tilt_infinite
    (heavy_tail_standing_hypotheses m hm) hp hp1 hpp
    (fun hms => heavy_tail_above_tilt_infinite m hm hms)

/-- `rem:extra-moment`, real-valued survival and mean forms. -/
theorem heavy_tail_tendsto_real_log_rates (m : ℕ) (hm : 2 ≤ m) {p : ℝ}
    (hp : 0 < p) (hpp : p < criticalParameter m (normalizedHeavyTailLaw m hm)) :
    Tendsto (fun n => Real.log (realSurvival
        (iteratedLaw m (initLaw (normalizedHeavyTailLaw m hm) p) n)) / (n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n => Real.log (pmfMean
        (iteratedLaw m (initLaw (normalizedHeavyTailLaw m hm) p) n)) / (n : ℝ)) atTop (𝓝 0) := by
  have hp1 : p ≤ 1 := hpp.trans (heavy_tail_standing_hypotheses m hm).criticalParameter_lt_one |>.le
  exact tendsto_real_log_rates_zero_of_above_tilt_infinite
    (heavy_tail_standing_hypotheses m hm) hp hp1 hpp
    (fun hms => heavy_tail_above_tilt_infinite m hm hms)

/-- The complete zero-radius-rate package for every `0 < p < p_c`. -/
theorem heavy_tail_common_rate_zero (m : ℕ) (hm : 2 ≤ m) {p : ℝ}
    (hp : 0 < p) (hpp : p < criticalParameter m (normalizedHeavyTailLaw m hm)) :
    momentRadius m (initLaw (normalizedHeavyTailLaw m hm) p) = (m : ℝ≥0∞) ∧
      (Tendsto (fun n => ENNReal.log
        (extSurvival m (initLaw (normalizedHeavyTailLaw m hm) p) n) / (n : EReal)) atTop (𝓝 0) ∧
        Tendsto (fun n => ENNReal.log (extMean m (initLaw (normalizedHeavyTailLaw m hm) p) n) /
          (n : EReal)) atTop (𝓝 0)) ∧
      (Tendsto (fun n => Real.log (realSurvival
        (iteratedLaw m (initLaw (normalizedHeavyTailLaw m hm) p) n)) / (n : ℝ)) atTop (𝓝 0) ∧
        Tendsto (fun n => Real.log (pmfMean
          (iteratedLaw m (initLaw (normalizedHeavyTailLaw m hm) p) n)) / (n : ℝ)) atTop (𝓝 0)) := by
  exact ⟨heavy_tail_momentRadius m hm hp hpp,
    heavy_tail_tendsto_ext_log_rates m hm hp hpp,
    heavy_tail_tendsto_real_log_rates m hm hp hpp⟩

end DerridaRetaux
