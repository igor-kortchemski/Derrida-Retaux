module

public import DerridaRetaux.Imported.Positivity
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The large-scale truncated geometric seed family

This is the fixed-seed calculation used in the proof of `lem:transfer`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal BigOperators Topology
open Filter Set MeasureTheory

namespace DerridaRetaux.SeedFamily

/-- The truncation point `⌊2t⌋`. -/
noncomputable def cutoff (t : ℝ) : ℕ := ⌊2 * t⌋₊

/-- The unnormalised atom at a positive integer. -/
noncomputable def raw (m : ℕ) (t : ℝ) (k : ℕ) : ℝ :=
  Real.exp ((k : ℝ) / t) / (((m : ℝ) - 1) * t ^ 2 * (m : ℝ) ^ k)

/-- The profile, before putting the remaining mass at zero. -/
noncomputable def positiveWeight (m : ℕ) (t : ℝ) (k : ℕ) : ℝ :=
  if 1 ≤ k ∧ k ≤ cutoff t then raw m t k else 0

/-- The total positive mass. -/
noncomputable def mass (m : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (cutoff t + 1), positiveWeight m t k

/-- The total positive mass after tilting by `m`. -/
noncomputable def tiltedMass (m : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (cutoff t + 1), positiveWeight m t k * (m : ℝ) ^ k

/-- All remaining mass is put at zero. -/
noncomputable def weight (m : ℕ) (t : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 - mass m t else positiveWeight m t k

lemma two_le_real {m : ℕ} (hm : 2 ≤ m) : (2 : ℝ) ≤ m := by exact_mod_cast hm

lemma beta_pos {m : ℕ} (hm : 2 ≤ m) : 0 < (m : ℝ) - 1 := by
  linarith [two_le_real hm]

lemma raw_nonneg {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (_ht : 0 < t) (k : ℕ) :
    0 ≤ raw m t k := by
  unfold raw
  exact div_nonneg (Real.exp_nonneg _)
    (mul_nonneg (mul_nonneg (beta_pos hm).le (sq_nonneg t))
      (pow_nonneg (by linarith [two_le_real hm]) _))

lemma positiveWeight_nonneg {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    0 ≤ positiveWeight m t k := by
  unfold positiveWeight
  split_ifs
  · exact raw_nonneg hm ht k
  · exact le_rfl

lemma mass_nonneg {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) :
    0 ≤ mass m t := by
  exact Finset.sum_nonneg fun k _ => positiveWeight_nonneg hm ht k

lemma weight_nonneg {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t)
    (h : mass m t ≤ 1) (k : ℕ) : 0 ≤ weight m t k := by
  unfold weight
  split_ifs
  · linarith
  · exact positiveWeight_nonneg hm ht k

lemma total_weight {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t)
    (h : mass m t ≤ 1) :
    ∑ k ∈ Finset.range (cutoff t + 1), ENNReal.ofReal (weight m t k) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => weight_nonneg hm ht h k)]
  congr 1
  simp [weight, mass, positiveWeight, Finset.sum_range_succ']

lemma weight_outside {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t)
    {k : ℕ} (hk : k ∉ Finset.range (cutoff t + 1)) : weight m t k = 0 := by
  have hk1 : cutoff t + 1 ≤ k := by simpa only [Finset.mem_range, not_lt] using hk
  have hk0 : k ≠ 0 := by omega
  have hkK : ¬ k ≤ cutoff t := by omega
  simp [weight, positiveWeight, hk0, hkK]

/-- The truncated profile `γ_t²(1,1)`, when its positive mass is at most one. -/
noncomputable def pmfCore {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t)
    (h : mass m t ≤ 1) : PMF ℕ :=
  PMF.ofFinset (fun k => ENNReal.ofReal (weight m t k)) (Finset.range (cutoff t + 1))
    (total_weight hm ht h) (fun _ hk => by simp [weight_outside hm ht hk])

/-- A total version, using the already constructed `t = 2` seed outside the valid range. -/
noncomputable def pmf {m : ℕ} (hm : 2 ≤ m) (t : ℝ) : PMF ℕ :=
  if h : 0 < t ∧ mass m t ≤ 1 then pmfCore hm h.1 h.2 else TruncatedSeed.pmf m hm

lemma pmf_eq_core {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) (h : mass m t ≤ 1) :
    pmf hm t = pmfCore hm ht h := by
  simp [pmf, ht, h]

lemma pmf_toReal_apply {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t)
    (h : mass m t ≤ 1) (k : ℕ) : (pmf hm t k).toReal = weight m t k := by
  rw [pmf_eq_core hm ht h]
  change (ENNReal.ofReal (weight m t k)).toReal = weight m t k
  exact ENNReal.toReal_ofReal (weight_nonneg hm ht h k)

lemma tsum_pmf {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t)
    (h : mass m t ≤ 1) (f : ℕ → ℝ) :
    (∑' k : ℕ, f k * (pmf hm t k).toReal) =
      ∑ k ∈ Finset.range (cutoff t + 1), f k * weight m t k := by
  rw [tsum_eq_sum (s := Finset.range (cutoff t + 1))]
  · apply Finset.sum_congr rfl
    intro k _
    rw [pmf_toReal_apply hm ht h]
  · intro k hk
    rw [pmf_toReal_apply hm ht h, weight_outside hm ht hk, mul_zero]

@[simp] lemma positiveWeight_zero (m : ℕ) (t : ℝ) : positiveWeight m t 0 = 0 := by
  simp [positiveWeight]

@[simp] lemma weight_succ (m : ℕ) (t : ℝ) (k : ℕ) :
    weight m t (k + 1) = positiveWeight m t (k + 1) := by
  simp [weight]

lemma mass_eq (m : ℕ) (t : ℝ) :
    mass m t = ∑ k ∈ Finset.range (cutoff t), positiveWeight m t (k + 1) := by
  simp [mass, Finset.sum_range_succ']

lemma tiltedMass_eq (m : ℕ) (t : ℝ) :
    tiltedMass m t = ∑ k ∈ Finset.range (cutoff t),
      positiveWeight m t (k + 1) * (m : ℝ) ^ (k + 1) := by
  simp [tiltedMass, Finset.sum_range_succ']

lemma realPGF_pmf {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t)
    (h : mass m t ≤ 1) :
    realPGF (pmf hm t) (m : ℝ) = 1 - mass m t + tiltedMass m t := by
  rw [realPGF, tsum_pmf hm ht h, Finset.sum_range_succ']
  simp only [weight, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    pow_zero, one_mul, tiltedMass_eq]
  have hsum :
      (∑ k ∈ Finset.range (cutoff t), (m : ℝ) ^ (k + 1) * positiveWeight m t (k + 1)) =
      ∑ k ∈ Finset.range (cutoff t), positiveWeight m t (k + 1) * (m : ℝ) ^ (k + 1) := by
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hsum]
  ring

lemma beta_first_moment {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t)
    (h : mass m t ≤ 1) :
    ((m : ℝ) - 1) * realTiltedMoment (pmf hm t) 1 (m : ℝ) =
      t⁻¹ * ∑ k ∈ Finset.range (cutoff t),
        (((k + 1 : ℕ) : ℝ) / t) * Real.exp (((k + 1 : ℕ) : ℝ) / t) := by
  rw [realTiltedMoment, Finset.mul_sum, tsum_pmf hm ht h, Finset.sum_range_succ']
  simp only [pow_one, Nat.cast_zero, zero_mul, weight_succ, add_zero]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkK : k + 1 ≤ cutoff t := by simpa [Finset.mem_range] using hk
  unfold positiveWeight
  rw [ite_eq_left ⟨by omega, hkK⟩]
  unfold raw
  simp only [Nat.cast_add, Nat.cast_one]
  have hm0 : (m : ℝ) ≠ 0 := ne_of_gt (by linarith [two_le_real hm])
  have hβ : (m : ℝ) - 1 ≠ 0 := ne_of_gt (beta_pos hm)
  have htk : (m : ℝ) ^ (k + 1) ≠ 0 := pow_ne_zero _ hm0
  field_simp [ht.ne', hβ, htk]

lemma summable_first_moment {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t)
    (h : mass m t ≤ 1) :
    Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (pmf hm t k).toReal := by
  apply summable_of_ne_finset_zero (s := Finset.range (cutoff t + 1))
  intro k hk
  rw [pmf_toReal_apply hm ht h, weight_outside hm ht hk, mul_zero]


/-- The continuous profile whose right Riemann sums compute the first moment. -/
noncomputable def profile (x : ℝ) : ℝ := x * Real.exp x

/-- The right Riemann sum on `[0, ⌊2t⌋ / t]`. -/
noncomputable def riemannSum (t : ℝ) : ℝ :=
  t⁻¹ * ∑ k ∈ Finset.range (cutoff t),
    profile (((k + 1 : ℕ) : ℝ) / t)

lemma profile_continuous : Continuous profile := by
  exact continuous_id.mul Real.continuous_exp

lemma profile_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : profile x ≤ profile y := by
  exact mul_le_mul hxy (Real.exp_le_exp.mpr hxy) (Real.exp_nonneg _) (hx.trans hxy)

lemma profile_monotoneOn (b : ℝ) : MonotoneOn profile (Icc 0 b) := by
  intro x hx y _ hxy
  exact profile_le hx.1 hxy

@[simp] lemma profile_zero : profile 0 = 0 := by simp [profile]

lemma integral_profile (a b : ℝ) :
    (∫ x in a..b, profile x) = (b - 1) * Real.exp b - (a - 1) * Real.exp a := by
  unfold profile
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => (x - 1) * Real.exp x)
  · intro x _
    convert ((hasDerivAt_id x).sub_const 1).mul (Real.hasDerivAt_exp x) using 1
    · funext y
      dsimp
    · dsimp
      ring
  · exact (profile_continuous).intervalIntegrable _ _

lemma integral_profile_zero_two : (∫ x in (0 : ℝ)..2, profile x) = Real.exp 2 + 1 := by
  rw [integral_profile]
  norm_num

lemma tendsto_cutoff_div : Tendsto (fun t : ℝ => (cutoff t : ℝ) / t) atTop (𝓝 2) := by
  simpa [cutoff] using
    (tendsto_nat_floor_mul_div_atTop (R := ℝ) (by norm_num : (0 : ℝ) ≤ 2))

lemma tendsto_integral_cutoff :
    Tendsto (fun t : ℝ => ∫ x in (0 : ℝ)..(cutoff t : ℝ) / t, profile x)
      atTop (𝓝 (Real.exp 2 + 1)) := by
  have hc : Tendsto (fun t : ℝ => Real.exp ((cutoff t : ℝ) / t)) atTop
      (𝓝 (Real.exp 2)) := Real.continuous_exp.continuousAt.tendsto.comp tendsto_cutoff_div
  have h := ((tendsto_cutoff_div.sub_const 1).mul hc).sub_const
    (((0 : ℝ) - 1) * Real.exp 0)
  simpa only [integral_profile, zero_sub, zero_mul, Real.exp_zero, neg_mul, one_mul,
    sub_neg_eq_add, zero_add, one_mul, neg_one_mul, sub_neg_eq_add,
    show (2 - 1 : ℝ) = 1 by norm_num] using h

lemma tendsto_profile_cutoff_inv :
    Tendsto (fun t : ℝ => profile ((cutoff t : ℝ) / t) * t⁻¹) atTop (𝓝 0) := by
  have hp : Tendsto (fun t : ℝ => profile ((cutoff t : ℝ) / t)) atTop
      (𝓝 (profile 2)) := profile_continuous.continuousAt.tendsto.comp tendsto_cutoff_div
  simpa using hp.mul tendsto_inv_atTop_zero

lemma riemann_bounds {t : ℝ} (ht : 0 < t) :
    (∫ x in (0 : ℝ)..(cutoff t : ℝ) / t, profile x) ≤ riemannSum t ∧
    riemannSum t ≤ (∫ x in (0 : ℝ)..(cutoff t : ℝ) / t, profile x) +
      profile ((cutoff t : ℝ) / t) * t⁻¹ := by
  let K : ℕ := cutoff t
  let g : ℝ → ℝ := fun x => profile (x / t)
  have hg : MonotoneOn g (Icc 0 (K : ℝ)) := by
    intro x hx y _ hxy
    exact profile_le (div_nonneg hx.1 ht.le) (div_le_div_of_nonneg_right hxy ht.le)
  have hg0 : MonotoneOn g (Icc (0 : ℝ) (0 + (K : ℝ))) := by simpa using hg
  have hright : (∫ x in (0 : ℝ)..(K : ℝ), g x) ≤
      ∑ k ∈ Finset.range K, g ((k + 1 : ℕ) : ℝ) := by
    simpa using (MonotoneOn.integral_le_sum (x₀ := 0) (a := K) hg0)
  have hleft : (∑ k ∈ Finset.range K, g (k : ℝ)) ≤
      ∫ x in (0 : ℝ)..(K : ℝ), g x := by
    simpa using (MonotoneOn.sum_le_integral (x₀ := 0) (a := K) hg0)
  have hscale : (∫ x in (0 : ℝ)..(K : ℝ), g x) =
      t * ∫ x in (0 : ℝ)..(K : ℝ) / t, profile x := by
    simpa [g, smul_eq_mul] using
      (intervalIntegral.integral_comp_div (f := profile) (a := (0 : ℝ)) (b := (K : ℝ)) ht.ne')
  have htel : (∑ k ∈ Finset.range K, g ((k + 1 : ℕ) : ℝ)) =
      (∑ k ∈ Finset.range K, g (k : ℝ)) + profile ((K : ℝ) / t) := by
    have h : (∑ i ∈ Finset.range (K + 1), profile ((i : ℝ) / t)) -
        (∑ i ∈ Finset.range K, profile ((i : ℝ) / t)) = profile ((K : ℝ) / t) :=
      Finset.sum_range_succ_sub_sum _
    rw [Finset.sum_range_succ'] at h
    simp only [Nat.cast_zero, zero_div, profile_zero] at h
    simp only [g]
    linarith
  have hlow : (∫ x in (0 : ℝ)..(K : ℝ) / t, profile x) ≤
      t⁻¹ * ∑ k ∈ Finset.range K, g ((k + 1 : ℕ) : ℝ) := by
    calc
      _ = t⁻¹ * (t * ∫ x in (0 : ℝ)..(K : ℝ) / t, profile x) := by
        field_simp
      _ = t⁻¹ * ∫ x in (0 : ℝ)..(K : ℝ), g x := by rw [hscale]
      _ ≤ _ := mul_le_mul_of_nonneg_left hright (inv_nonneg.mpr ht.le)
  have hleft' : t⁻¹ * (∑ k ∈ Finset.range K, g (k : ℝ)) ≤
      ∫ x in (0 : ℝ)..(K : ℝ) / t, profile x := by
    calc
      _ ≤ t⁻¹ * ∫ x in (0 : ℝ)..(K : ℝ), g x :=
        mul_le_mul_of_nonneg_left hleft (inv_nonneg.mpr ht.le)
      _ = t⁻¹ * (t * ∫ x in (0 : ℝ)..(K : ℝ) / t, profile x) := by rw [hscale]
      _ = _ := by field_simp
  change (∫ x in (0 : ℝ)..(K : ℝ) / t, profile x) ≤
      t⁻¹ * ∑ k ∈ Finset.range K, g ((k + 1 : ℕ) : ℝ) ∧
    t⁻¹ * ∑ k ∈ Finset.range K, g ((k + 1 : ℕ) : ℝ) ≤
      (∫ x in (0 : ℝ)..(K : ℝ) / t, profile x) + profile ((K : ℝ) / t) * t⁻¹
  refine ⟨hlow, ?_⟩
  calc
    _ = t⁻¹ * (∑ k ∈ Finset.range K, g (k : ℝ)) + profile ((K : ℝ) / t) * t⁻¹ := by
      rw [htel]
      ring
    _ ≤ _ := add_le_add hleft' (le_refl _)

/-- The first-moment Riemann sum tends to `∫₀² x eˣ dx = e² + 1`. -/
theorem tendsto_riemannSum : Tendsto riemannSum atTop (𝓝 (Real.exp 2 + 1)) := by
  have hup : Tendsto (fun t : ℝ =>
      (∫ x in (0 : ℝ)..(cutoff t : ℝ) / t, profile x) +
        profile ((cutoff t : ℝ) / t) * t⁻¹) atTop (𝓝 (Real.exp 2 + 1)) := by
    simpa using tendsto_integral_cutoff.add tendsto_profile_cutoff_inv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_integral_cutoff hup
  · exact (eventually_gt_atTop (0 : ℝ)).mono fun _ ht => (riemann_bounds ht).1
  · exact (eventually_gt_atTop (0 : ℝ)).mono fun _ ht => (riemann_bounds ht).2


lemma tiltedMass_nonneg {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) :
    0 ≤ tiltedMass m t := by
  apply Finset.sum_nonneg
  intro k _
  exact mul_nonneg (positiveWeight_nonneg hm ht k)
    (pow_nonneg (by linarith [two_le_real hm]) _)

lemma positiveWeight_tilted_eq {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t)
    {k : ℕ} (hk : 1 ≤ k ∧ k ≤ cutoff t) :
    positiveWeight m t k * (m : ℝ) ^ k =
      Real.exp ((k : ℝ) / t) / (((m : ℝ) - 1) * t ^ 2) := by
  rw [positiveWeight, ite_eq_left hk]
  unfold raw
  have hm0 : (m : ℝ) ≠ 0 := ne_of_gt (by linarith [two_le_real hm])
  field_simp [(beta_pos hm).ne', hm0]

lemma tiltedMass_le {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 1 ≤ t) :
    tiltedMass m t ≤ ((cutoff t : ℝ) / t) *
      ((Real.exp 2 / ((m : ℝ) - 1)) * t⁻¹) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hfloor : (cutoff t : ℝ) ≤ 2 * t := Nat.floor_le (by positivity)
  rw [tiltedMass_eq]
  calc
    _ ≤ ∑ _k ∈ Finset.range (cutoff t),
        Real.exp 2 / (((m : ℝ) - 1) * t ^ 2) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkK : k + 1 ≤ cutoff t := by simpa [Finset.mem_range] using hk
      rw [positiveWeight_tilted_eq hm ht0 ⟨by omega, hkK⟩]
      have hkreal : ((k + 1 : ℕ) : ℝ) ≤ (cutoff t : ℝ) := by exact_mod_cast hkK
      have hx : (((k + 1 : ℕ) : ℝ) / t) ≤ 2 := by
        apply (div_le_iff₀ ht0).2
        nlinarith
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hx)
        (mul_nonneg (beta_pos hm).le (sq_nonneg t))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [ht0.ne', (beta_pos hm).ne']

lemma tendsto_tiltedMass_bound {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun t : ℝ => ((cutoff t : ℝ) / t) *
      ((Real.exp 2 / ((m : ℝ) - 1)) * t⁻¹)) atTop (𝓝 0) := by
  have hC : Tendsto (fun t : ℝ => (Real.exp 2 / ((m : ℝ) - 1)) * t⁻¹)
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0)))
  simpa using tendsto_cutoff_div.mul hC

/-- The total positive tilted mass is `O(t⁻¹)`, hence tends to zero. -/
theorem tendsto_tiltedMass {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun t : ℝ => tiltedMass m t) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_tiltedMass_bound hm)
  · exact (eventually_gt_atTop (0 : ℝ)).mono fun _ ht => tiltedMass_nonneg hm ht
  · exact (eventually_ge_atTop (1 : ℝ)).mono fun _ ht => tiltedMass_le hm ht

lemma mass_le_tiltedMass {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) :
    mass m t ≤ tiltedMass m t := by
  apply Finset.sum_le_sum
  intro k _
  have hm1 : (1 : ℝ) ≤ m := by linarith [two_le_real hm]
  nth_rewrite 1 [← mul_one (positiveWeight m t k)]
  exact mul_le_mul_of_nonneg_left (one_le_pow₀ hm1) (positiveWeight_nonneg hm ht k)

/-- The untilted positive mass also tends to zero. -/
theorem tendsto_mass {m : ℕ} (hm : 2 ≤ m) : Tendsto (fun t : ℝ => mass m t) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_tiltedMass hm)
  · exact (eventually_gt_atTop (0 : ℝ)).mono fun _ ht => mass_nonneg hm ht
  · exact (eventually_gt_atTop (0 : ℝ)).mono fun _ ht => mass_le_tiltedMass hm ht

/-- Eventually the truncated profile is a genuine probability law. -/
theorem eventually_valid {m : ℕ} (hm : 2 ≤ m) :
    ∀ᶠ t : ℝ in atTop, 0 < t ∧ mass m t ≤ 1 := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_mass hm).eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with t ht hmass
  exact ⟨ht, hmass.le⟩


/-- For the full PMF family, the scaled tilted first moment tends to `e² + 1`. -/
theorem tendsto_beta_first_moment {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun t : ℝ => ((m : ℝ) - 1) *
      realTiltedMoment (pmf hm t) 1 (m : ℝ)) atTop (𝓝 (Real.exp 2 + 1)) := by
  apply tendsto_riemannSum.congr'
  filter_upwards [eventually_valid hm] with t ht
  simpa [riemannSum, profile] using (beta_first_moment hm ht.1 ht.2).symm

/-- The generating function at `m`, denoted `G₀` in the seed calculation, tends to one. -/
theorem tendsto_realPGF {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun t : ℝ => realPGF (pmf hm t) (m : ℝ)) atTop (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => 1 - mass m t + tiltedMass m t) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub (tendsto_mass hm)).add (tendsto_tiltedMass hm)
  apply h.congr'
  filter_upwards [eventually_valid hm] with t ht
  exact (realPGF_pmf hm ht.1 ht.2).symm

/-- The seed defect tends to `e²`, and in particular is eventually positive. -/
theorem tendsto_criticalityDefect {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun t : ℝ => criticalityDefect (pmf hm t) (m : ℝ)) atTop
      (𝓝 (Real.exp 2)) := by
  simpa [criticalityDefect] using
    (tendsto_beta_first_moment hm).sub (tendsto_realPGF hm)

/-- Every sufficiently large scale has positive criticality defect. -/
theorem eventually_positive_defect {m : ℕ} (hm : 2 ≤ m) :
    ∀ᶠ t : ℝ in atTop, 0 < criticalityDefect (pmf hm t) (m : ℝ) :=
  (tendsto_criticalityDefect hm).eventually (Ioi_mem_nhds (Real.exp_pos 2))

/-- At a valid scale of positive defect, the free-energy limit exists and is positive. -/
theorem free_energy_pos_at_scale {m : ℕ} (hm : 2 ≤ m) {t : ℝ}
    (ht : 0 < t) (hvalid : mass m t ≤ 1)
    (hd : 0 < criticalityDefect (pmf hm t) (m : ℝ)) :
    ∃ F : ℝ,
      Tendsto (fun n => pmfMean ((step m)^[n] (pmf hm t)) / (m : ℝ) ^ n) atTop (𝓝 F) ∧
      Tendsto (fun n => (pmfMean ((step m)^[n] (pmf hm t)) - ((m : ℝ) - 1)⁻¹) /
        (m : ℝ) ^ n) atTop (𝓝 F) ∧
      Antitone (fun n => pmfMean ((step m)^[n] (pmf hm t)) / (m : ℝ) ^ n) ∧
      Monotone (fun n => (pmfMean ((step m)^[n] (pmf hm t)) - ((m : ℝ) - 1)⁻¹) /
        (m : ℝ) ^ n) ∧
      0 < F ∧ F ≤ pmfMean (pmf hm t) :=
  free_energy_pos_of_positive_defect hm _ (summable_first_moment hm ht hvalid) hd

/-- Every sufficiently large real scale is a positive-defect, positive-free-energy seed. -/
theorem eventually_free_energy_pos {m : ℕ} (hm : 2 ≤ m) :
    ∀ᶠ t : ℝ in atTop, 0 < t ∧ mass m t ≤ 1 ∧
      0 < criticalityDefect (pmf hm t) (m : ℝ) ∧
      ∃ F : ℝ,
        Tendsto (fun n => pmfMean ((step m)^[n] (pmf hm t)) / (m : ℝ) ^ n) atTop (𝓝 F) ∧
        Tendsto (fun n => (pmfMean ((step m)^[n] (pmf hm t)) - ((m : ℝ) - 1)⁻¹) /
          (m : ℝ) ^ n) atTop (𝓝 F) ∧
        Antitone (fun n => pmfMean ((step m)^[n] (pmf hm t)) / (m : ℝ) ^ n) ∧
        Monotone (fun n => (pmfMean ((step m)^[n] (pmf hm t)) - ((m : ℝ) - 1)⁻¹) /
          (m : ℝ) ^ n) ∧
        0 < F ∧ F ≤ pmfMean (pmf hm t) := by
  filter_upwards [eventually_valid hm, eventually_positive_defect hm] with t ht hd
  exact ⟨ht.1, ht.2, hd, free_energy_pos_at_scale hm ht.1 ht.2 hd⟩

/-- In particular, a fixed large-scale positive seed exists. -/
theorem exists_free_energy_pos {m : ℕ} (hm : 2 ≤ m) :
    ∃ t : ℝ, 0 < t ∧ mass m t ≤ 1 ∧
      0 < criticalityDefect (pmf hm t) (m : ℝ) ∧
      ∃ F : ℝ,
        Tendsto (fun n => pmfMean ((step m)^[n] (pmf hm t)) / (m : ℝ) ^ n) atTop (𝓝 F) ∧
        Tendsto (fun n => (pmfMean ((step m)^[n] (pmf hm t)) - ((m : ℝ) - 1)⁻¹) /
          (m : ℝ) ^ n) atTop (𝓝 F) ∧
        Antitone (fun n => pmfMean ((step m)^[n] (pmf hm t)) / (m : ℝ) ^ n) ∧
        Monotone (fun n => (pmfMean ((step m)^[n] (pmf hm t)) - ((m : ℝ) - 1)⁻¹) /
          (m : ℝ) ^ n) ∧
        0 < F ∧ F ≤ pmfMean (pmf hm t) := by
  exact (eventually_free_energy_pos hm).exists

end DerridaRetaux.SeedFamily
