module

public import DerridaRetaux.Entrance.LimitSystem
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Order.ExtendFrom

/-!
# Corrected continuum moments

This module proves `lem:corrected` from the frozen `EntranceLimitData` interface.
The entrance primitives use `extendFrom (Ioi 0)`, so the arbitrary value of a
moment at time zero has no effect on their interval integrals.
-/

@[expose] public section

open scoped Topology
open Set MeasureTheory Filter

namespace DerridaRetaux.Entrance

/-- The primitive from the entrance of a function continuously extended by its limit at zero. -/
noncomputable def entrancePrimitive (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in 0..t, extendFrom (Ioi 0) g u

/-- The primitive of the defect, denoted `D(t) = ∫₀ᵗ d` in the proof of `lem:corrected`. -/
noncomputable def defectPrimitive (f : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  entrancePrimitive (defect f) t

/-- The primitive of the second moment, `L(t) = ∫₀ᵗ K`. -/
noncomputable def secondMomentPrimitive (f : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  entrancePrimitive (secondMoment f) t

/-- The corrected second moment `K̃ = K - d ∫₀ᵗ d`. -/
noncomputable def correctedSecondMoment (f : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  secondMoment f t - defect f t * defectPrimitive f t

/-- The corrected third moment `P̃ = P - 3d ∫₀ᵗ K`. -/
noncomputable def correctedThirdMoment (f : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  thirdMoment f t - 3 * defect f t * secondMomentPrimitive f t

/-- The corrected moment ratio `ξ = K̃² / P̃`. -/
noncomputable def correctedXi (f : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  correctedSecondMoment f t ^ 2 / correctedThirdMoment f t

/-- The explicit common horizon used below; only `T₀, cₑ, Cₑ` occur. -/
noncomputable def correctedTime (T₀ cₑ Cₑ : ℝ) : ℝ :=
  min (T₀ / 2) (cₑ / (3 * Cₑ ^ 2))

private lemma continuousOn_extendFrom_Ioi {T₀ : ℝ} {g : ℝ → ℝ} {t : ℝ}
    (hg : ContinuousOn g (Ioo 0 T₀)) (hg0 : Tendsto g (𝓝[>] 0) (𝓝 0))
    (_ht : 0 < t) (htT : t < T₀) : ContinuousOn (extendFrom (Ioi 0) g) (Icc 0 t) := by
  apply continuousOn_extendFrom
  · intro x hx
    rw [closure_Ioi]
    exact hx.1
  · intro x hx
    rcases hx.1.eq_or_lt with hx0 | hx0
    · subst x
      exact ⟨0, hg0⟩
    refine ⟨g x, ?_⟩
    exact (hg.continuousAt (isOpen_Ioo.mem_nhds ⟨hx0, lt_of_le_of_lt hx.2 htT⟩)).continuousWithinAt

private lemma extendFrom_Ioi_eq {g : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hg : ContinuousAt g t) : extendFrom (Ioi 0) g t = g t := by
  apply extendFrom_eq
  · rw [closure_Ioi]
    exact ht.le
  · exact hg.continuousWithinAt

private lemma hasDerivAt_entrancePrimitive {T₀ : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ioo 0 T₀)) (hg0 : Tendsto g (𝓝[>] 0) (𝓝 0))
    {t : ℝ} (ht : t ∈ Ioo 0 T₀) : HasDerivAt (entrancePrimitive g) (g t) t := by
  have hcont : ContinuousOn (extendFrom (Ioi 0) g) (Icc 0 t) :=
    continuousOn_extendFrom_Ioi hg hg0 ht.1 ht.2
  have hgt : ContinuousAt g t := hg.continuousAt (isOpen_Ioo.mem_nhds ht)
  have hext : ContinuousAt (extendFrom (Ioi 0) g) t := by
    apply hgt.congr
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    have hgu : ContinuousAt g u := hg.continuousAt (isOpen_Ioo.mem_nhds hu)
    exact (extendFrom_Ioi_eq hu.1 hgu).symm
  have hmeas : StronglyMeasurableAtFilter (extendFrom (Ioi 0) g) (𝓝 t) volume := by
    apply ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo _ t ht
    intro u hu
    have hgu : ContinuousAt g u := hg.continuousAt (isOpen_Ioo.mem_nhds hu)
    apply hgu.congr
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
    exact (extendFrom_Ioi_eq hv.1
      (hg.continuousAt (isOpen_Ioo.mem_nhds hv))).symm
  have hi : IntervalIntegrable (extendFrom (Ioi 0) g) volume 0 t :=
    hcont.intervalIntegrable_of_Icc ht.1.le
  change HasDerivAt (fun u => ∫ x in 0..u, extendFrom (Ioi 0) g x) (g t) t
  simpa only [extendFrom_Ioi_eq ht.1 hgt] using
    intervalIntegral.integral_hasDerivAt_right hi hmeas hext

private lemma abs_entrancePrimitive_le {T₀ C : ℝ} {g : ℝ → ℝ} {n : ℕ}
    (hg : ContinuousOn g (Ioo 0 T₀)) (hg0 : Tendsto g (𝓝[>] 0) (𝓝 0))
    (hbound : ∀ u ∈ Ioo 0 T₀, |g u| ≤ C * u ^ n) {t : ℝ} (ht : t ∈ Ioo 0 T₀) :
    |entrancePrimitive g t| ≤ C * t ^ (n + 1) / (n + 1) := by
  have hcont : ContinuousOn (extendFrom (Ioi 0) g) (Icc 0 t) :=
    continuousOn_extendFrom_Ioi hg hg0 ht.1 ht.2
  have hnorm : ∀ᵐ u : ℝ, u ∈ Ioc 0 t → ‖extendFrom (Ioi 0) g u‖ ≤ C * u ^ n := by
    filter_upwards [] with u hu
    have hut : u ∈ Ioo 0 T₀ := ⟨hu.1, lt_of_le_of_lt hu.2 ht.2⟩
    rw [Real.norm_eq_abs, extendFrom_Ioi_eq hu.1
      (hg.continuousAt (isOpen_Ioo.mem_nhds hut))]
    exact hbound u hut
  have hp : IntervalIntegrable (fun u : ℝ => C * u ^ n) volume 0 t :=
    (continuous_const.mul (continuous_id.pow n)).intervalIntegrable 0 t
  have h := intervalIntegral.norm_integral_le_of_norm_le ht.1.le hnorm hp
  rw [Real.norm_eq_abs] at h
  refine h.trans_eq ?_
  simp only [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
    sub_zero]
  rw [pow_succ]
  ring

private lemma hasDerivAt_of_integral_eq_sub {T₀ : ℝ} {F g : ℝ → ℝ}
    (hg : ContinuousOn g (Ioo 0 T₀))
    (hF : ∀ a ∈ Ioo 0 T₀, ∀ b ∈ Ioo 0 T₀, F b - F a = ∫ u in a..b, g u)
    {t : ℝ} (ht : t ∈ Ioo 0 T₀) : HasDerivAt F (g t) t := by
  let a := t / 2
  have ha : a ∈ Ioo 0 T₀ := by dsimp [a]; constructor <;> linarith [ht.1, ht.2]
  have hsub : uIcc a t ⊆ Ioo 0 T₀ := ordConnected_Ioo.uIcc_subset ha ht
  have hi : IntervalIntegrable g volume a t := (hg.mono hsub).intervalIntegrable
  have hgt : ContinuousAt g t := hg.continuousAt (isOpen_Ioo.mem_nhds ht)
  have hd : HasDerivAt (fun u => F a + ∫ x in a..u, g x) (g t) t := by
    have hmeas := ContinuousOn.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo hg t ht
    convert (intervalIntegral.integral_hasDerivAt_right hi hmeas hgt).const_add (F a) using 1
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
  have h := hF a ha u hu
  linarith

private lemma continuousOn_mass {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) : ContinuousOn (mass f) (Ioo 0 T₀) := by
  change ContinuousOn (moment f 0) (Ioo 0 T₀)
  exact D.continuousOn_moment 0 (by norm_num)

private lemma continuousOn_defect {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) : ContinuousOn (defect f) (Ioo 0 T₀) := by
  change ContinuousOn (fun t => moment f 1 t - 1) (Ioo 0 T₀)
  exact (D.continuousOn_moment 1 (by norm_num)).sub continuousOn_const

private lemma continuousOn_secondMoment {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) : ContinuousOn (secondMoment f) (Ioo 0 T₀) := by
  change ContinuousOn (moment f 2) (Ioo 0 T₀)
  exact D.continuousOn_moment 2 (by norm_num)

private lemma continuousOn_thirdMoment {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) : ContinuousOn (thirdMoment f) (Ioo 0 T₀) := by
  change ContinuousOn (moment f 3) (Ioo 0 T₀)
  exact D.continuousOn_moment 3 (by norm_num)

/-- Pointwise continuum equation `d' = S d` on `(0,T₀)`. -/
theorem hasDerivAt_defect {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {t : ℝ} (ht : t ∈ Ioo 0 T₀) :
    HasDerivAt (defect f) (mass f t * defect f t) t :=
  hasDerivAt_of_integral_eq_sub ((continuousOn_mass D).mul (continuousOn_defect D))
    D.defect_eq ht

/-- Pointwise continuum equation `K' = S K + d² - 1` on `(0,T₀)`. -/
theorem hasDerivAt_secondMoment {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {t : ℝ} (ht : t ∈ Ioo 0 T₀) :
    HasDerivAt (secondMoment f)
      (mass f t * secondMoment f t + defect f t ^ 2 - 1) t :=
  hasDerivAt_of_integral_eq_sub
    (((continuousOn_mass D).mul (continuousOn_secondMoment D)).add
      ((continuousOn_defect D).pow 2) |>.sub continuousOn_const) D.secondMoment_eq ht

/-- Pointwise continuum equation `P' = S P + 3dK` on `(0,T₀)`. -/
theorem hasDerivAt_thirdMoment {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {t : ℝ} (ht : t ∈ Ioo 0 T₀) :
    HasDerivAt (thirdMoment f)
      (mass f t * thirdMoment f t + 3 * defect f t * secondMoment f t) t :=
  hasDerivAt_of_integral_eq_sub
    ((continuousOn_mass D).mul (continuousOn_thirdMoment D) |>.add
      ((continuousOn_defect D).const_mul 3 |>.mul (continuousOn_secondMoment D)))
    D.thirdMoment_eq ht

/-- Pointwise continuum Riccati equation for the real transform. -/
theorem hasDerivAt_transform {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {s : ℝ} (hs : 0 ≤ s)
    {t : ℝ} (ht : t ∈ Ioo 0 T₀) :
    HasDerivAt (fun u => transform f u s)
      (mass f t * transform f t s + transform f t s ^ 2 / 2 - s ^ 2 / 2) t :=
  hasDerivAt_of_integral_eq_sub
    (((continuousOn_mass D).mul (D.continuousOn_transform s hs)).add
      ((D.continuousOn_transform s hs).pow 2 |>.div_const 2) |>.sub continuousOn_const)
    (D.transform_eq s hs) ht

private lemma tendsto_defect_zero {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) : Tendsto (defect f) (𝓝[>] 0) (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero (defect f)).2
  apply squeeze_zero' (g := fun t : ℝ => Cₑ * t ^ 2)
    (Eventually.of_forall fun t => abs_nonneg (defect f t))
  · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds D.T₀_pos), self_mem_nhdsWithin] with t ht ht0
    exact D.abs_defect_le t ⟨ht0, ht⟩
  · have h : Tendsto (fun t : ℝ => Cₑ * t ^ 2) (𝓝 0) (𝓝 (Cₑ * 0 ^ 2)) :=
      (continuous_const.mul (continuous_id.pow 2)).tendsto 0
    simpa using h.mono_left nhdsWithin_le_nhds

private lemma tendsto_secondMoment_zero {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) : Tendsto (secondMoment f) (𝓝[>] 0) (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero (secondMoment f)).2
  apply squeeze_zero' (g := fun t : ℝ => Cₑ * t)
    (Eventually.of_forall fun t => abs_nonneg (secondMoment f t))
  · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds D.T₀_pos), self_mem_nhdsWithin] with t ht ht0
    have h := D.secondMoment_mem t ⟨ht0, ht⟩
    rw [abs_of_nonneg (le_trans (mul_nonneg D.cₑ_pos.le ht0.le) h.1)]
    exact h.2
  · have h : Tendsto (fun t : ℝ => Cₑ * t) (𝓝 0) (𝓝 (Cₑ * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    simpa using h.mono_left nhdsWithin_le_nhds

/-- The entrance primitive of `d` has derivative `d` at positive times. -/
theorem hasDerivAt_defectPrimitive {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {t : ℝ} (ht : t ∈ Ioo 0 T₀) :
    HasDerivAt (defectPrimitive f) (defect f t) t :=
  hasDerivAt_entrancePrimitive (continuousOn_defect D) (tendsto_defect_zero D) ht

/-- The entrance primitive of `K` has derivative `K` at positive times. -/
theorem hasDerivAt_secondMomentPrimitive {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {t : ℝ} (ht : t ∈ Ioo 0 T₀) :
    HasDerivAt (secondMomentPrimitive f) (secondMoment f t) t :=
  hasDerivAt_entrancePrimitive (continuousOn_secondMoment D) (tendsto_secondMoment_zero D) ht

/-- The defect primitive satisfies `|∫₀ᵗ d| ≤ Cₑ t³/3`. -/
theorem abs_defectPrimitive_le {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {t : ℝ} (ht : t ∈ Ioo 0 T₀) :
    |defectPrimitive f t| ≤ Cₑ * t ^ 3 / 3 := by
  convert abs_entrancePrimitive_le (continuousOn_defect D) (tendsto_defect_zero D)
    D.abs_defect_le ht using 1 <;> norm_num [defectPrimitive]

/-- The second-moment primitive satisfies `|∫₀ᵗ K| ≤ Cₑ t²/2`. -/
theorem abs_secondMomentPrimitive_le {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {t : ℝ} (ht : t ∈ Ioo 0 T₀) :
    |secondMomentPrimitive f t| ≤ Cₑ * t ^ 2 / 2 := by
  have hb : ∀ u ∈ Ioo 0 T₀, |secondMoment f u| ≤ Cₑ * u ^ 1 := by
    intro u hu
    have h := D.secondMoment_mem u hu
    rw [abs_of_nonneg (le_trans (mul_nonneg D.cₑ_pos.le hu.1.le) h.1)]
    simpa using h.2
  convert abs_entrancePrimitive_le (continuousOn_secondMoment D)
    (tendsto_secondMoment_zero D) hb ht using 1 <;> norm_num [secondMomentPrimitive]

/-- Corrected second-moment equation `K̃' = S K̃ - 1`. -/
theorem hasDerivAt_correctedSecondMoment {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {t : ℝ} (ht : t ∈ Ioo 0 T₀) :
    HasDerivAt (correctedSecondMoment f)
      (mass f t * correctedSecondMoment f t - 1) t := by
  unfold correctedSecondMoment
  convert (hasDerivAt_secondMoment D ht).sub
    ((hasDerivAt_defect D ht).mul (hasDerivAt_defectPrimitive D ht)) using 1; ring

/-- Corrected third-moment equation `P̃' = S P̃`. -/
theorem hasDerivAt_correctedThirdMoment {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {t : ℝ} (ht : t ∈ Ioo 0 T₀) :
    HasDerivAt (correctedThirdMoment f) (mass f t * correctedThirdMoment f t) t := by
  unfold correctedThirdMoment
  convert (hasDerivAt_thirdMoment D ht).sub
    (((hasDerivAt_defect D ht).const_mul 3).mul
      (hasDerivAt_secondMomentPrimitive D ht)) using 1; ring

/-- The explicit horizon is positive. -/
theorem correctedTime_pos {T₀ cₑ Cₑ : ℝ} (hT₀ : 0 < T₀) (hcₑ : 0 < cₑ)
    (hCₑ : 1 ≤ Cₑ) : 0 < correctedTime T₀ cₑ Cₑ := by
  have hC : 0 < Cₑ := zero_lt_one.trans_le hCₑ
  exact lt_min (half_pos hT₀) (div_pos hcₑ (by positivity))

/-- The explicit horizon is strictly below `T₀`. -/
theorem correctedTime_lt {T₀ cₑ Cₑ : ℝ} (hT₀ : 0 < T₀) (_hcₑ : 0 < cₑ)
    (_hCₑ : 1 ≤ Cₑ) : correctedTime T₀ cₑ Cₑ < T₀ := by
  exact (min_le_left _ _).trans_lt (by linarith)

/-- All smallness inequalities used for the corrected bounds. The final two are the
extra upper-correction conditions isolated in the proof. -/
theorem correctedTime_smallness {T₀ cₑ Cₑ : ℝ}
    (hT₀ : 0 < T₀) (hcₑ : 0 < cₑ) (hc₁ : cₑ ≤ 1) (hCₑ : 1 ≤ Cₑ) :
    Cₑ * correctedTime T₀ cₑ Cₑ ^ 2 ≤ 1 / 2 ∧
    Cₑ ^ 2 * correctedTime T₀ cₑ Cₑ ^ 4 / 3 ≤ cₑ / 2 ∧
    3 * Cₑ ^ 2 * correctedTime T₀ cₑ Cₑ ^ 2 / 2 ≤ cₑ / 2 ∧
    Cₑ * correctedTime T₀ cₑ Cₑ ^ 4 / 3 ≤ 1 ∧
    3 * Cₑ * correctedTime T₀ cₑ Cₑ ^ 2 / 2 ≤ 1 := by
  let T := correctedTime T₀ cₑ Cₑ
  have hC : 0 < Cₑ := zero_lt_one.trans_le hCₑ
  have hC2 : 1 ≤ Cₑ ^ 2 := by nlinarith [sq_nonneg (Cₑ - 1)]
  have hT : 0 < T := correctedTime_pos hT₀ hcₑ hCₑ
  have hbound : T ≤ cₑ / (3 * Cₑ ^ 2) := min_le_right _ _
  have hTone : T ≤ 1 := by
    refine hbound.trans ((div_le_one (by positivity)).2 ?_)
    nlinarith
  have hT2 : T ^ 2 ≤ 1 := by nlinarith
  have hCT : Cₑ ^ 2 * T ≤ cₑ / 3 := by
    calc
      Cₑ ^ 2 * T ≤ Cₑ ^ 2 * (cₑ / (3 * Cₑ ^ 2)) :=
        mul_le_mul_of_nonneg_left hbound (sq_nonneg Cₑ)
      _ = cₑ / 3 := by field_simp [ne_of_gt hC]
  have hCT2 : Cₑ ^ 2 * T ^ 2 ≤ cₑ / 3 := by
    calc
      Cₑ ^ 2 * T ^ 2 = (Cₑ ^ 2 * T) * T := by ring
      _ ≤ (cₑ / 3) * T := mul_le_mul_of_nonneg_right hCT hT.le
      _ ≤ cₑ / 3 := by nlinarith
  have hCT4 : Cₑ ^ 2 * T ^ 4 ≤ cₑ / 3 := by
    calc
      Cₑ ^ 2 * T ^ 4 = (Cₑ ^ 2 * T ^ 2) * T ^ 2 := by ring
      _ ≤ (cₑ / 3) * T ^ 2 := mul_le_mul_of_nonneg_right hCT2 (sq_nonneg T)
      _ ≤ cₑ / 3 := by nlinarith
  have hCC : Cₑ ≤ Cₑ ^ 2 := by nlinarith
  have hfirst : Cₑ * T ^ 2 ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_right hCC (sq_nonneg T)
    nlinarith
  have hsecond : Cₑ ^ 2 * T ^ 4 / 3 ≤ cₑ / 2 := by nlinarith
  have hthird : 3 * Cₑ ^ 2 * T ^ 2 / 2 ≤ cₑ / 2 := by nlinarith
  have hfourth : Cₑ * T ^ 4 / 3 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hCC (pow_nonneg hT.le 4)
    nlinarith
  have hfifth : 3 * Cₑ * T ^ 2 / 2 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hCC (sq_nonneg T)
    nlinarith
  exact ⟨hfirst, hsecond, hthird, hfourth, hfifth⟩

private lemma mem_Ioo_of_mem_Ioc_correctedTime {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ)) : t ∈ Ioo 0 T₀ :=
  ⟨ht.1, ht.2.trans_lt (correctedTime_lt D.T₀_pos D.cₑ_pos D.one_le_Cₑ)⟩

private lemma correction_estimates {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ)) :
    |defect f t * defectPrimitive f t| ≤ cₑ / 2 * t ∧
    |3 * defect f t * secondMomentPrimitive f t| ≤ cₑ / 2 * t ^ 2 := by
  let T := correctedTime T₀ cₑ Cₑ
  have htT : t ∈ Ioo 0 T₀ := mem_Ioo_of_mem_Ioc_correctedTime D ht
  have hC : 0 < Cₑ := zero_lt_one.trans_le D.one_le_Cₑ
  have hs := correctedTime_smallness D.T₀_pos D.cₑ_pos D.cₑ_le_one D.one_le_Cₑ
  have ht2 : t ^ 2 ≤ T ^ 2 := by exact pow_le_pow_left₀ ht.1.le ht.2 2
  have ht4 : t ^ 4 ≤ T ^ 4 := by exact pow_le_pow_left₀ ht.1.le ht.2 4
  have hsmallK : Cₑ ^ 2 * t ^ 4 / 3 ≤ cₑ / 2 := by
    have h := mul_le_mul_of_nonneg_left ht4 (sq_nonneg Cₑ)
    dsimp [T] at h ⊢
    linarith [hs.2.1]
  have hsmallP : 3 * Cₑ ^ 2 * t ^ 2 / 2 ≤ cₑ / 2 := by
    have h := mul_le_mul_of_nonneg_left ht2 (by positivity : (0 : ℝ) ≤ 3 * Cₑ ^ 2)
    dsimp [T] at h ⊢
    linarith [hs.2.2.1]
  have hprodK : |defect f t * defectPrimitive f t| ≤ Cₑ ^ 2 * t ^ 5 / 3 := by
    calc
      |defect f t * defectPrimitive f t| = |defect f t| * |defectPrimitive f t| := abs_mul _ _
      _ ≤ (Cₑ * t ^ 2) * (Cₑ * t ^ 3 / 3) :=
        mul_le_mul (D.abs_defect_le t htT) (abs_defectPrimitive_le D htT)
          (abs_nonneg _) (by positivity)
      _ = Cₑ ^ 2 * t ^ 5 / 3 := by ring
  have hprodP : |3 * defect f t * secondMomentPrimitive f t| ≤ 3 * Cₑ ^ 2 * t ^ 4 / 2 := by
    calc
      |3 * defect f t * secondMomentPrimitive f t| =
          3 * |defect f t| * |secondMomentPrimitive f t| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      _ ≤ 3 * (Cₑ * t ^ 2) * (Cₑ * t ^ 2 / 2) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (D.abs_defect_le t htT) (by norm_num))
          (abs_secondMomentPrimitive_le D htT) (abs_nonneg _) (by positivity)
      _ = 3 * Cₑ ^ 2 * t ^ 4 / 2 := by ring
  constructor
  · refine hprodK.trans ?_
    have h := mul_le_mul_of_nonneg_right hsmallK ht.1.le
    nlinarith
  · refine hprodP.trans ?_
    have h := mul_le_mul_of_nonneg_right hsmallP (sq_nonneg t)
    nlinarith

/-- The defect is at most `1/2` in absolute value on the common horizon. -/
theorem abs_defect_le_half {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ)) : |defect f t| ≤ 1 / 2 := by
  let T := correctedTime T₀ cₑ Cₑ
  have htT := mem_Ioo_of_mem_Ioc_correctedTime D ht
  have hs := correctedTime_smallness D.T₀_pos D.cₑ_pos D.cₑ_le_one D.one_le_Cₑ
  have hC : 0 < Cₑ := zero_lt_one.trans_le D.one_le_Cₑ
  have ht2 : t ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ ht.1.le ht.2 2
  have h := mul_le_mul_of_nonneg_left ht2 hC.le
  exact (D.abs_defect_le t htT).trans (by dsimp [T] at h ⊢; linarith [hs.1])

/-- Two-sided corrected second-moment bounds on `(0,T₁]`. -/
theorem correctedSecondMoment_mem {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ)) :
    cₑ / 2 * t ≤ correctedSecondMoment f t ∧ correctedSecondMoment f t ≤ 2 * Cₑ * t := by
  have htT := mem_Ioo_of_mem_Ioc_correctedTime D ht
  have h := D.secondMoment_mem t htT
  have hc := correction_estimates D ht
  have hle := le_abs_self (defect f t * defectPrimitive f t)
  have hge := neg_abs_le (defect f t * defectPrimitive f t)
  have hcc : cₑ / 2 * t ≤ Cₑ * t := by
    have hC : cₑ ≤ Cₑ := D.cₑ_le_one.trans D.one_le_Cₑ
    nlinarith [mul_le_mul_of_nonneg_right hC ht.1.le]
  dsimp [correctedSecondMoment]
  constructor <;> linarith

/-- Two-sided corrected third-moment bounds on `(0,T₁]`. -/
theorem correctedThirdMoment_mem {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ)) :
    cₑ / 2 * t ^ 2 ≤ correctedThirdMoment f t ∧ correctedThirdMoment f t ≤ 2 * Cₑ * t ^ 2 := by
  have htT := mem_Ioo_of_mem_Ioc_correctedTime D ht
  have h := D.thirdMoment_mem t htT
  have hc := correction_estimates D ht
  have hle := le_abs_self (3 * defect f t * secondMomentPrimitive f t)
  have hge := neg_abs_le (3 * defect f t * secondMomentPrimitive f t)
  have hcc : cₑ / 2 * t ^ 2 ≤ Cₑ * t ^ 2 := by
    have hC : cₑ ≤ Cₑ := D.cₑ_le_one.trans D.one_le_Cₑ
    nlinarith [mul_le_mul_of_nonneg_right hC (sq_nonneg t)]
  dsimp [correctedThirdMoment]
  constructor <;> linarith

/-- Sharp absolute size of the second-moment correction on all of `(0,T₀)`. -/
theorem abs_defect_mul_defectPrimitive_le {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {t : ℝ} (ht : t ∈ Ioo 0 T₀) :
    |defect f t * defectPrimitive f t| ≤ Cₑ ^ 2 * t ^ 5 / 3 := by
  have hC : 0 < Cₑ := zero_lt_one.trans_le D.one_le_Cₑ
  calc
    |defect f t * defectPrimitive f t| = |defect f t| * |defectPrimitive f t| := abs_mul _ _
    _ ≤ (Cₑ * t ^ 2) * (Cₑ * t ^ 3 / 3) :=
      mul_le_mul (D.abs_defect_le t ht) (abs_defectPrimitive_le D ht)
        (abs_nonneg _) (by positivity)
    _ = Cₑ ^ 2 * t ^ 5 / 3 := by ring

/-- Sharp absolute size of the third-moment correction on all of `(0,T₀)`. -/
theorem abs_three_defect_mul_secondMomentPrimitive_le {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {t : ℝ} (ht : t ∈ Ioo 0 T₀) :
    |3 * defect f t * secondMomentPrimitive f t| ≤ 3 * Cₑ ^ 2 * t ^ 4 / 2 := by
  have hC : 0 < Cₑ := zero_lt_one.trans_le D.one_le_Cₑ
  calc
    |3 * defect f t * secondMomentPrimitive f t| =
        3 * |defect f t| * |secondMomentPrimitive f t| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    _ ≤ 3 * (Cₑ * t ^ 2) * (Cₑ * t ^ 2 / 2) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (D.abs_defect_le t ht) (by norm_num))
        (abs_secondMomentPrimitive_le D ht) (abs_nonneg _) (by positivity)
    _ = 3 * Cₑ ^ 2 * t ^ 4 / 2 := by ring

/-- The corrected third moment is strictly positive on `(0,T₁]`. -/
theorem correctedThirdMoment_pos {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ)) : 0 < correctedThirdMoment f t := by
  exact (mul_pos (half_pos D.cₑ_pos) (pow_pos ht.1 2)).trans_le
    (correctedThirdMoment_mem D ht).1

private lemma eventually_mem_Ioc_correctedTime {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ) := by
  have hT := correctedTime_pos D.T₀_pos D.cₑ_pos D.one_le_Cₑ
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hT), self_mem_nhdsWithin] with t ht ht0
  exact ⟨ht0, ht.le⟩

/-- The third-moment correction is negligible relative to `P` at the entrance. -/
theorem tendsto_correctedThirdMoment_div_thirdMoment {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) :
    Tendsto (fun t => correctedThirdMoment f t / thirdMoment f t) (𝓝[>] 0) (𝓝 1) := by
  let A := 3 * Cₑ ^ 2 / (2 * cₑ)
  have hdiff : Tendsto (fun t => correctedThirdMoment f t / thirdMoment f t - 1)
      (𝓝[>] 0) (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero
      (fun t => correctedThirdMoment f t / thirdMoment f t - 1)).2
    apply squeeze_zero' (g := fun t : ℝ => A * t ^ 2)
      (Eventually.of_forall fun t => abs_nonneg _)
    · filter_upwards [eventually_mem_Ioc_correctedTime D] with t ht
      have htT := mem_Ioo_of_mem_Ioc_correctedTime D ht
      have hP := D.thirdMoment_mem t htT
      have hPpos : 0 < thirdMoment f t :=
        (mul_pos D.cₑ_pos (pow_pos ht.1 2)).trans_le hP.1
      have hC : 0 < Cₑ := zero_lt_one.trans_le D.one_le_Cₑ
      have halg : correctedThirdMoment f t / thirdMoment f t - 1 =
          -(3 * defect f t * secondMomentPrimitive f t) / thirdMoment f t := by
        rw [correctedThirdMoment]
        field_simp [hPpos.ne']
        ring
      rw [halg, abs_div, abs_neg, abs_of_pos hPpos]
      calc
        |3 * defect f t * secondMomentPrimitive f t| / thirdMoment f t ≤
            (3 * Cₑ ^ 2 * t ^ 4 / 2) / thirdMoment f t :=
          div_le_div_of_nonneg_right
            (abs_three_defect_mul_secondMomentPrimitive_le D htT) hPpos.le
        _ ≤ (3 * Cₑ ^ 2 * t ^ 4 / 2) / (cₑ * t ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos D.cₑ_pos (pow_pos ht.1 2)) hP.1
        _ = A * t ^ 2 := by
          dsimp [A]
          field_simp [D.cₑ_pos.ne', ht.1.ne']
    · have h : Tendsto (fun t : ℝ => A * t ^ 2) (𝓝 0) (𝓝 (A * 0 ^ 2)) :=
        (continuous_const.mul (continuous_id.pow 2)).tendsto 0
      simpa using h.mono_left nhdsWithin_le_nhds
  simpa using hdiff.const_add 1

/-- The corrected defect-to-cubic ratio has entrance limit `ρ`. -/
theorem tendsto_defect_div_correctedThirdMoment {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) :
    Tendsto (fun t => defect f t / correctedThirdMoment f t) (𝓝[>] 0) (𝓝 ρ) := by
  have h := D.tendsto_defect_div_thirdMoment.div
    (tendsto_correctedThirdMoment_div_thirdMoment D) one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_mem_Ioc_correctedTime D] with t ht
  have htT := mem_Ioo_of_mem_Ioc_correctedTime D ht
  have hP : thirdMoment f t ≠ 0 := by
    have hp := D.thirdMoment_mem t htT
    exact (mul_pos D.cₑ_pos (pow_pos ht.1 2)).trans_le hp.1 |>.ne'
  have hPt := (correctedThirdMoment_pos D ht).ne'
  simp only [Pi.div_apply]
  field_simp [hP, hPt]

/-- The defect-to-corrected-cubic quotient has zero derivative on `(0,T₁]`. -/
theorem hasDerivAt_defect_div_correctedThirdMoment {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ)) :
    HasDerivAt (fun u => defect f u / correctedThirdMoment f u) 0 t := by
  have htT := mem_Ioo_of_mem_Ioc_correctedTime D ht
  convert (hasDerivAt_defect D htT).div (hasDerivAt_correctedThirdMoment D htT)
    (correctedThirdMoment_pos D ht).ne' using 1; ring

/-- The constant ratio in `lem:corrected`: `d / P̃ = ρ` at every time of `(0,T₁]`. -/
theorem defect_div_correctedThirdMoment {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ)) :
    defect f t / correctedThirdMoment f t = ρ := by
  let q := fun u => defect f u / correctedThirdMoment f u
  have hq : ∀ u ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ),
      ∀ v ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ), q u = q v := by
    intro u hu v hv
    apply (convex_Ioc 0 (correctedTime T₀ cₑ Cₑ)).is_const_of_fderivWithin_eq_zero
      (𝕜 := ℝ) (f := q)
    · intro x hx
      exact (hasDerivAt_defect_div_correctedThirdMoment D hx).differentiableAt.differentiableWithinAt
    · intro x hx
      have h := (hasDerivAt_defect_div_correctedThirdMoment D hx).hasFDerivAt.hasFDerivWithinAt
        (s := Ioc 0 (correctedTime T₀ cₑ Cₑ))
      have hf := h.fderivWithin (uniqueDiffOn_Ioc 0 (correctedTime T₀ cₑ Cₑ) x hx)
      simpa using hf
    · exact hu
    · exact hv
  have hq_const : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 (q t)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_mem_Ioc_correctedTime D] with u hu
    exact (hq u hu t ht).symm
  exact (tendsto_nhds_unique (tendsto_defect_div_correctedThirdMoment D) hq_const).symm

/-- Multiplicative form of the constant ratio, `d = ρ P̃` on `(0,T₁]`. -/
theorem defect_eq_ratio_mul_correctedThirdMoment {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ)) :
    defect f t = ρ * correctedThirdMoment f t :=
  (div_eq_iff (correctedThirdMoment_pos D ht).ne').mp (defect_div_correctedThirdMoment D ht)

/-- With the model normalization `ρ = 2c/3`, the defect is `(2c/3)P̃`. -/
theorem defect_eq_two_c_div_three_mul_correctedThirdMoment
    {T₀ cₑ Cₑ c : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ)) :
    defect f t = (2 * c / 3) * correctedThirdMoment f t :=
  defect_eq_ratio_mul_correctedThirdMoment D ht

/-- The corrected second moment is strictly positive on `(0,T₁]`. -/
theorem correctedSecondMoment_pos {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ)) : 0 < correctedSecondMoment f t := by
  exact (mul_pos (half_pos D.cₑ_pos) ht.1).trans_le (correctedSecondMoment_mem D ht).1

/-- The optimal constants supplied by the displayed corrected-moment bounds:
`cₑ²/(8Cₑ) ≤ ξ ≤ 8Cₑ²/cₑ`. -/
theorem correctedXi_mem {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ)) :
    cₑ ^ 2 / (8 * Cₑ) ≤ correctedXi f t ∧ correctedXi f t ≤ 8 * Cₑ ^ 2 / cₑ := by
  have hK := correctedSecondMoment_mem D ht
  have hP := correctedThirdMoment_mem D ht
  have hKpos := correctedSecondMoment_pos D ht
  have hPpos := correctedThirdMoment_pos D ht
  have hC : 0 < Cₑ := zero_lt_one.trans_le D.one_le_Cₑ
  have hPs : 0 < cₑ / 2 * t ^ 2 := mul_pos (half_pos D.cₑ_pos) (pow_pos ht.1 2)
  have hKs : 0 < 2 * Cₑ * t ^ 2 :=
    mul_pos (mul_pos (by norm_num) hC) (pow_pos ht.1 2)
  have hKl : (cₑ / 2 * t) ^ 2 ≤ correctedSecondMoment f t ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (half_pos D.cₑ_pos).le ht.1.le) hK.1 2
  have hKu : correctedSecondMoment f t ^ 2 ≤ (2 * Cₑ * t) ^ 2 :=
    pow_le_pow_left₀ hKpos.le hK.2 2
  constructor
  · calc
      cₑ ^ 2 / (8 * Cₑ) = (cₑ / 2 * t) ^ 2 / (2 * Cₑ * t ^ 2) := by
        field_simp [D.cₑ_pos.ne', hC.ne', ht.1.ne']
        ring
      _ ≤ correctedSecondMoment f t ^ 2 / (2 * Cₑ * t ^ 2) :=
        div_le_div_of_nonneg_right hKl hKs.le
      _ ≤ correctedXi f t := by
        unfold correctedXi
        exact div_le_div_of_nonneg_left (sq_nonneg _) hPpos hP.2
  · calc
      correctedXi f t ≤ (2 * Cₑ * t) ^ 2 / correctedThirdMoment f t := by
        unfold correctedXi
        exact div_le_div_of_nonneg_right hKu hPpos.le
      _ ≤ (2 * Cₑ * t) ^ 2 / (cₑ / 2 * t ^ 2) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hPs hP.1
      _ = 8 * Cₑ ^ 2 / cₑ := by
        field_simp [D.cₑ_pos.ne', ht.1.ne']
        ring

/-- In particular, `ξ > 0` on the common horizon. -/
theorem correctedXi_pos {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ)) : 0 < correctedXi f t := by
  unfold correctedXi
  exact div_pos (pow_pos (correctedSecondMoment_pos D ht) 2) (correctedThirdMoment_pos D ht)

/-- Explicit derivative of `ξ = K̃²/P̃` before logarithmic simplification. -/
theorem hasDerivAt_correctedXi {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ)) :
    HasDerivAt (correctedXi f)
      (((2 * correctedSecondMoment f t * (mass f t * correctedSecondMoment f t - 1)) *
          correctedThirdMoment f t -
        correctedSecondMoment f t ^ 2 * (mass f t * correctedThirdMoment f t)) /
        correctedThirdMoment f t ^ 2) t := by
  have htT := mem_Ioo_of_mem_Ioc_correctedTime D ht
  unfold correctedXi
  convert ((hasDerivAt_correctedSecondMoment D htT).pow 2).div
    (hasDerivAt_correctedThirdMoment D htT) (correctedThirdMoment_pos D ht).ne' using 1;
      simp only [Pi.pow_apply]
  field_simp [(correctedThirdMoment_pos D ht).ne']
  ring

/-- Logarithmic differentiation of `ξ`, with no assumption on a limit of `ξ` at zero. -/
theorem deriv_correctedXi_div {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ)) :
    deriv (correctedXi f) t / correctedXi f t = mass f t - 2 / correctedSecondMoment f t := by
  rw [(hasDerivAt_correctedXi D ht).deriv]
  have hK := (correctedSecondMoment_pos D ht).ne'
  have hP := (correctedThirdMoment_pos D ht).ne'
  have hXi := (correctedXi_pos D ht).ne'
  dsimp [correctedXi] at hXi ⊢
  field_simp [hK, hP, hXi]
  ring

private lemma contDiffOn_one_of_hasDerivAt {T₀ : ℝ} {F g : ℝ → ℝ}
    (hd : ∀ t ∈ Ioo 0 T₀, HasDerivAt F (g t) t) (hg : ContinuousOn g (Ioo 0 T₀)) :
    ContDiffOn ℝ 1 F (Ioo 0 T₀) := by
  apply (contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn).2
  refine ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt, ?_⟩
  apply hg.congr
  intro t ht
  exact (hd t ht).hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffOn t ht)

/-- The defect is continuously differentiable on `(0,T₀)`. -/
theorem contDiffOn_defect {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) : ContDiffOn ℝ 1 (defect f) (Ioo 0 T₀) :=
  contDiffOn_one_of_hasDerivAt (fun _t ht => hasDerivAt_defect D ht)
    ((continuousOn_mass D).mul (continuousOn_defect D))

/-- The second moment is continuously differentiable on `(0,T₀)`. -/
theorem contDiffOn_secondMoment {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) : ContDiffOn ℝ 1 (secondMoment f) (Ioo 0 T₀) :=
  contDiffOn_one_of_hasDerivAt (fun _t ht => hasDerivAt_secondMoment D ht)
    (((continuousOn_mass D).mul (continuousOn_secondMoment D)).add
      ((continuousOn_defect D).pow 2) |>.sub continuousOn_const)

/-- The third moment is continuously differentiable on `(0,T₀)`. -/
theorem contDiffOn_thirdMoment {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) : ContDiffOn ℝ 1 (thirdMoment f) (Ioo 0 T₀) :=
  contDiffOn_one_of_hasDerivAt (fun _t ht => hasDerivAt_thirdMoment D ht)
    ((continuousOn_mass D).mul (continuousOn_thirdMoment D) |>.add
      ((continuousOn_defect D).const_mul 3 |>.mul (continuousOn_secondMoment D)))

/-- For each nonnegative real `s`, `H(·,s)` is continuously differentiable on `(0,T₀)`. -/
theorem contDiffOn_transform {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {s : ℝ} (hs : 0 ≤ s) :
    ContDiffOn ℝ 1 (fun t => transform f t s) (Ioo 0 T₀) :=
  contDiffOn_one_of_hasDerivAt (fun _t ht => hasDerivAt_transform D hs ht)
    (((continuousOn_mass D).mul (D.continuousOn_transform s hs)).add
      ((D.continuousOn_transform s hs).pow 2 |>.div_const 2) |>.sub continuousOn_const)

end DerridaRetaux.Entrance
