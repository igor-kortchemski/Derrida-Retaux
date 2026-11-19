module

public import DerridaRetaux.Window.Continuation
public import DerridaRetaux.Subcritical.Shrinking
import DerridaRetaux.Analysis.StoppedEuler
import DerridaRetaux.Subcritical.Radius

/-! # The subcritical scalar transform before its pole -/

@[expose] public section

open Filter Topology Set
open scoped BigOperators ENNReal

namespace DerridaRetaux

noncomputable section

/-- The subcritical parameter at scale `N`. -/
def dualParameter (m : ℕ) (Y : PMF ℕ) (N : ℝ) : ℝ :=
  criticalParameter m Y - 1 / N ^ 2

/-- The argument of the subcritical generating function. -/
def dualArgument (m : ℕ) (a N : ℝ) : ℝ :=
  (m : ℝ) * Real.exp (a / N)

/-- The rescaled excess of the generating function at `dualArgument`. -/
def dualScalar (m : ℕ) (Y : PMF ℕ) (a N : ℝ) (n : ℕ) : ℝ :=
  ((m : ℝ) - 1) * N * (pgf m Y (dualParameter m Y N) n (dualArgument m a N) - 1)

/-- The height of the subcritical profile. -/
def dualAmplitude (κ t : ℝ) : ℝ :=
  4 / signedSine (-(κ ^ 2)) t ^ 2

/-- The positive decay rate in the mass coordinate. -/
def dualSlope (κ t : ℝ) : ℝ :=
  2 * (signedCos (-(κ ^ 2)) t / signedSine (-(κ ^ 2)) t)

/-- The limiting scalar transform. -/
def dualReference (κ a t : ℝ) : ℝ :=
  dualAmplitude κ t / (dualSlope κ t - a)

/-- The interval of positive times before the pole. -/
def dualTimeDomain (κ a : ℝ) : Set ℝ :=
  {t | 0 < t ∧ a < dualSlope κ t}

private theorem dual_admissible (κ : ℝ) {t : ℝ} (ht : 0 < t) :
    Admissible (-(κ ^ 2)) t :=
  ⟨ht, Or.inl (neg_nonpos.mpr (sq_nonneg κ))⟩

theorem dualAmplitude_pos {κ t : ℝ} (ht : 0 < t) : 0 < dualAmplitude κ t := by
  unfold dualAmplitude
  have := signedSine_pos_of_admissible (dual_admissible κ ht)
  positivity

theorem dual_profile_eq (κ t x : ℝ) :
    profile (-(κ ^ 2)) t x = dualAmplitude κ t * Real.exp (-dualSlope κ t * x) := by
  simp only [profile, dualAmplitude, dualSlope, deriv_signedSine]
  ring_nf

private theorem dualAmplitude_hasDerivAt {κ t : ℝ} (ht : 0 < t) :
    HasDerivAt (dualAmplitude κ) (-dualAmplitude κ t * dualSlope κ t) t := by
  have hu := (signedSine_pos_of_admissible (dual_admissible κ ht)).ne'
  have h := (hasDerivAt_const t (4 : ℝ)).fun_div
    ((hasDerivAt_signedSine (-(κ ^ 2)) t).fun_pow 2) (pow_ne_zero _ hu)
  change HasDerivAt (fun x => 4 / signedSine (-(κ ^ 2)) x ^ 2) _ t
  convert h using 1
  simp only [dualAmplitude, dualSlope]
  norm_num
  field_simp

private theorem dualSlope_hasDerivAt {κ t : ℝ} (ht : 0 < t) :
    HasDerivAt (dualSlope κ) (-dualAmplitude κ t / 2) t := by
  let c := -(κ ^ 2)
  let u := signedSine c t
  let v := signedCos c t
  have hu : u ≠ 0 := (signedSine_pos_of_admissible (dual_admissible κ ht)).ne'
  have h := ((hasDerivAt_signedCos c t).fun_div (hasDerivAt_signedSine c t) hu).const_mul 2
  change HasDerivAt (fun x => 2 * (signedCos c x / signedSine c x)) _ t
  convert h using 1
  change -(4 / u ^ 2) / 2 = 2 * ((-c * u * u - v * v) / u ^ 2)
  field_simp
  nlinarith only [signedCos_sq_add_mul_signedSine_sq c t]

/-- The scalar transform satisfies the Riccati equation throughout its domain. -/
theorem dual_reference_drift {κ a t : ℝ} (ht : t ∈ dualTimeDomain κ a) :
    HasDerivAt (dualReference κ a)
      (dualReference κ a t ^ 2 / 2 - a * dualReference κ a t - dualAmplitude κ t) t := by
  have hd := (sub_pos.mpr ht.2).ne'
  have h := (dualAmplitude_hasDerivAt (κ := κ) ht.1).fun_div
    ((dualSlope_hasDerivAt (κ := κ) ht.1).sub_const a) hd
  change HasDerivAt (fun x => dualAmplitude κ x / (dualSlope κ x - a)) _ t
  convert h using 1
  unfold dualReference
  field_simp
  ring

/-- The subcritical height and decay rate in hyperbolic form. -/
theorem dual_hyperbolic {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    dualAmplitude κ t = 4 * κ ^ 2 / Real.sinh (κ * t) ^ 2 ∧
    dualSlope κ t = 2 * κ * Real.cosh (κ * t) / Real.sinh (κ * t) := by
  have hc : -(κ ^ 2) < 0 := neg_neg_of_pos (pow_pos hκ _)
  simp only [dualAmplitude, dualSlope, signedSine_of_neg hc, signedCos_of_neg hc, neg_neg,
    Real.sqrt_sq hκ.le, div_pow, div_div_eq_mul_div]
  constructor
  · trivial
  · ring

private theorem dualSlope_strictAntiOn (κ : ℝ) : StrictAntiOn (dualSlope κ) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
    (fun t ht => (dualSlope_hasDerivAt (κ := κ) ht).continuousAt.continuousWithinAt)
  intro t ht
  have ht' : 0 < t := interior_subset ht
  rw [(dualSlope_hasDerivAt (κ := κ) ht').deriv]
  linarith [dualAmplitude_pos (κ := κ) ht']

private theorem dual_amplitude_eq_sq {κ t : ℝ} (ht : 0 < t) :
    dualAmplitude κ t = dualSlope κ t ^ 2 - 4 * κ ^ 2 := by
  have hu := (signedSine_pos_of_admissible (dual_admissible κ ht)).ne'
  have hi := signedCos_sq_add_mul_signedSine_sq (-(κ ^ 2)) t
  unfold dualAmplitude dualSlope
  field_simp
  nlinarith only [hi]

private theorem dualSlope_tendsto_atTop {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (dualSlope κ) atTop (𝓝 (2 * κ)) := by
  have he : Tendsto (fun t : ℝ => Real.exp (-(2 * κ) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
  have hq := (he.const_add 1).div (he.const_sub 1) (by norm_num : (1 : ℝ) - 0 ≠ 0)
  refine (show Tendsto (fun t : ℝ => 2 * κ *
      ((1 + Real.exp (-(2 * κ) * t)) / (1 - Real.exp (-(2 * κ) * t))))
      atTop (𝓝 (2 * κ)) by simpa using hq.const_mul (2 * κ)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [(dual_hyperbolic hκ t).2]
  have hh : Real.sinh (κ * t) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hκ ht)).ne'
  have heq : Real.exp (-(2 * κ) * t) * Real.exp (κ * t) = Real.exp (-(κ * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hex : Real.exp (-(2 * κ) * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hκ ht])
  rw [mul_div_assoc]
  congr 1
  apply (div_eq_div_iff (ne_of_gt (sub_pos.mpr hex)) hh).2
  rw [Real.cosh_eq, Real.sinh_eq, ← heq]
  ring

private theorem dualSlope_tendsto_zero_right (κ : ℝ) :
    Tendsto (dualSlope κ) (𝓝[>] 0) atTop := by
  let c := -(κ ^ 2)
  have hu : Tendsto (signedSine c) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [signedSine_zero_at_zero] using
        ((hasDerivAt_signedSine c 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    · exact (show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi 0 from self_mem_nhdsWithin).mono
        fun t ht => signedSine_pos_of_admissible (dual_admissible κ ht)
  have hv : Tendsto (fun t => 2 * signedCos c t) (𝓝[>] 0) (𝓝 2) := by
    simpa only [signedCos_zero_at_zero, mul_one] using
      (((hasDerivAt_signedCos c 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).const_mul 2)
  change Tendsto (fun t => 2 * (signedCos c t / signedSine c t)) (𝓝[>] 0) atTop
  simpa only [Function.comp_apply, div_eq_mul_inv, mul_assoc] using
    hv.pos_mul_atTop (by norm_num) (tendsto_inv_nhdsGT_zero.comp hu)

private theorem dualSlope_gt {κ t : ℝ} (hκ : 0 < κ) (ht : 0 < t) :
    2 * κ < dualSlope κ t := by
  have hanti := dualSlope_strictAntiOn κ
  refine lt_of_le_of_lt (le_of_tendsto (dualSlope_tendsto_atTop hκ) ?_)
    (hanti ht (show t + 1 ∈ Ioi (0 : ℝ) by simpa using (show 0 < t + 1 by linarith))
      (lt_add_one t))
  filter_upwards [eventually_ge_atTop (t + 1)] with u hu
  exact hanti.antitoneOn (by show 0 < t + 1; linarith)
    (by show 0 < u; linarith) hu

/-- For `a ≤ 2κ` every positive time precedes the pole. If the inequality is strict,
the scalar transform decays to zero. -/
theorem dual_reference_no_pole {κ a : ℝ} (hκ : 0 < κ) (ha : a ≤ 2 * κ) :
    dualTimeDomain κ a = Ioi 0 ∧
      (a < 2 * κ → Tendsto (dualReference κ a) atTop (𝓝 0)) := by
  refine ⟨Set.ext fun t => ⟨fun h => h.1, fun ht => ⟨ht, ha.trans_lt (dualSlope_gt hκ ht)⟩⟩, ?_⟩
  intro ha'
  have hb := dualSlope_tendsto_atTop hκ
  have hA : Tendsto (dualAmplitude κ) atTop (𝓝 0) := by
    have h := (hb.pow 2).sub_const (4 * κ ^ 2)
    rw [show (2 * κ) ^ 2 - 4 * κ ^ 2 = 0 by ring] at h
    exact h.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ ht => (dual_amplitude_eq_sq ht).symm)
  change Tendsto (fun t => dualAmplitude κ t / (dualSlope κ t - a)) atTop (𝓝 0)
  simpa [Pi.div_def] using hA.div (hb.sub_const a) (sub_pos.mpr ha').ne'

/-- Above the threshold the pole is the unique positive crossing of the decay rate. -/
theorem dual_reference_pole {κ a : ℝ} (hκ : 0 < κ) (ha : 2 * κ < a) :
    ∃ T > 0, dualSlope κ T = a ∧
      dualTimeDomain κ a = Ioo 0 T ∧
      Tendsto (dualReference κ a) (𝓝[<] T) atTop := by
  have hsmall := (dualSlope_tendsto_zero_right κ).eventually (eventually_gt_atTop a)
  obtain ⟨r, hr, hra⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi 0 from self_mem_nhdsWithin).and hsmall).exists
  obtain ⟨s, hrs, hsa⟩ := ((eventually_gt_atTop r).and
    ((dualSlope_tendsto_atTop hκ).eventually (gt_mem_nhds ha))).exists
  have hcont : ContinuousOn (dualSlope κ) (Icc r s) := fun t ht =>
    (dualSlope_hasDerivAt (κ := κ) (hr.trans_le ht.1)).continuousAt.continuousWithinAt
  obtain ⟨T, hT, hTa⟩ := intermediate_value_Icc' hrs.le hcont ⟨hsa.le, hra.le⟩
  have hT₀ : 0 < T := hr.trans_le hT.1
  have hanti := dualSlope_strictAntiOn κ
  have hD : dualTimeDomain κ a = Ioo 0 T := by
    ext t
    constructor
    · intro ht
      refine ⟨ht.1, lt_of_not_ge fun hge => ?_⟩
      exact (not_lt_of_ge ((hanti.antitoneOn hT₀ ht.1 hge).trans (le_of_eq hTa))) ht.2
    · intro ht
      exact ⟨ht.1, hTa ▸ hanti ht.1 hT₀ ht.2⟩
  refine ⟨T, hT₀, hTa, hD, ?_⟩
  have hden : Tendsto (fun t => dualSlope κ t - a) (𝓝[<] T) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h := ((dualSlope_hasDerivAt (κ := κ) hT₀).continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Iio T))).sub_const a
      simpa only [hTa, sub_self] using h
    · have hI : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T := by
        rw [← nhdsWithin_Ioo_eq_nhdsLT hT₀]
        exact self_mem_nhdsWithin
      exact hI.mono fun t ht => sub_pos.mpr (hTa ▸ hanti ht.1 hT₀ ht.2)
  have hnum := (dualAmplitude_hasDerivAt (κ := κ) hT₀).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio T))
  change Tendsto (fun t => dualAmplitude κ t / (dualSlope κ t - a)) (𝓝[<] T) atTop
  simpa only [Function.comp_apply, div_eq_mul_inv] using
    hnum.pos_mul_atTop (dualAmplitude_pos hT₀) (tendsto_inv_nhdsGT_zero.comp hden)

/-- The first positive time at which the profile's decay rate reaches `a`.
The infimum in `WithTop ℝ` is infinite if there is no crossing. -/
def dualPoleTime (κ a : ℝ) : WithTop ℝ :=
  sInf ((fun t : ℝ => (t : WithTop ℝ)) '' {t | 0 < t ∧ dualSlope κ t ≤ a})

/-- The pole is infinite through the threshold and is the positive crossing above it. -/
theorem dual_pole_time_spec {κ a : ℝ} (hκ : 0 < κ) :
    (a ≤ 2 * κ → dualPoleTime κ a = ⊤) ∧
    (2 * κ < a → ∃ T : ℝ, 0 < T ∧ dualPoleTime κ a = (T : WithTop ℝ) ∧
      dualSlope κ T = a ∧ dualTimeDomain κ a = Ioo 0 T ∧
      Tendsto (dualReference κ a) (𝓝[<] T) atTop) := by
  constructor
  · intro ha
    have hEmpty : {t | 0 < t ∧ dualSlope κ t ≤ a} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact (not_le_of_gt (ha.trans_lt (dualSlope_gt hκ ht.1))) ht.2
    simp only [dualPoleTime, hEmpty, Set.image_empty, WithTop.sInf_empty]
  · intro ha
    obtain ⟨T, hT, hTa, hD, hlim⟩ := dual_reference_pole hκ ha
    refine ⟨T, hT, ?_, hTa, hD, hlim⟩
    apply IsLeast.csInf_eq
    refine ⟨⟨T, ⟨hT, hTa.le⟩, rfl⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    apply WithTop.coe_le_coe.mpr
    exact le_of_not_gt fun htT => (not_le_of_gt
      (show a < dualSlope κ t from hTa ▸ dualSlope_strictAntiOn κ ht.1 hT htT)) ht.2

/-- The pre-pole domain is precisely the positive times below the first crossing. -/
theorem dualTimeDomain_eq {κ a : ℝ} (hκ : 0 < κ) :
    dualTimeDomain κ a = {t : ℝ | 0 < t ∧ (t : WithTop ℝ) < dualPoleTime κ a} := by
  rcases le_or_gt a (2 * κ) with ha | ha
  · rw [(dual_reference_no_pole hκ ha).1, (dual_pole_time_spec hκ).1 ha]
    ext t
    simp
  · obtain ⟨T, _, hp, _, hD, _⟩ := (dual_pole_time_spec hκ).2 ha
    rw [hD, hp]
    ext t
    simp

private theorem dual_tendsto_of_small_difference {ι : Type*} {l : Filter ι}
    {f g e : ι → ℝ} {a : ℝ} (hg : Tendsto g l (𝓝 a)) (he : Tendsto e l (𝓝 0))
    (h : ∀ᶠ i in l, |f i - g i| ≤ e i) : Tendsto f l (𝓝 a) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using hg.sub he)
    (by simpa only [add_zero] using hg.add he)
    (h.mono fun i hi => by linarith [(abs_le.mp hi).1])
    (h.mono fun i hi => by linarith [(abs_le.mp hi).2])

private theorem dual_floor_div {ι : Type*} {l : Filter ι} {N T : ι → ℝ} {t : ℝ}
    (hN : Tendsto N l atTop) (hT : Tendsto T l (𝓝 t)) (h0 : ∀ᶠ i in l, 0 ≤ T i) :
    Tendsto (fun i => (⌊N i * T i⌋₊ : ℝ) / N i) l (𝓝 t) := by
  apply dual_tendsto_of_small_difference hT (tendsto_inv_atTop_zero.comp hN)
  filter_upwards [hN.eventually (eventually_gt_atTop (0 : ℝ)), h0] with i hi hTi
  have he : (⌊N i * T i⌋₊ : ℝ) / N i - T i =
      ((⌊N i * T i⌋₊ : ℝ) - N i * T i) / N i := by field_simp
  change _ ≤ (N i)⁻¹
  rw [he, abs_div, abs_of_pos hi, ← one_div]
  exact div_le_div_of_nonneg_right (Nat.abs_floor_sub_le (mul_nonneg hi.le hTi)) hi.le

private theorem dual_exp_slope {ι : Type*} {l : Filter ι} {x : ι → ℝ}
    (hx : Tendsto x l (𝓝 0)) (hn : ∀ᶠ i in l, x i ≠ 0) :
    Tendsto (fun i => (Real.exp (x i) - 1) / x i) l (𝓝 1) := by
  have hd : HasDerivAt Real.exp 1 0 := by simpa using Real.hasDerivAt_exp 0
  have hxn : Tendsto x l (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hx, hn⟩
  simpa [Function.comp_def, slope_def_field] using hd.tendsto_slope.comp hxn

/-- The moving parameter eventually lies strictly between zero and criticality. -/
theorem dual_parameter_eventually {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y) :
    ∀ᶠ N : ℝ in atTop, dualParameter m Y N ∈ Ioo 0 (criticalParameter m Y) := by
  have hi := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have hz : (0 : ℝ) ^ 2 < criticalParameter m Y := by simpa using criticalParameter_pos hh
  filter_upwards [(hi.pow 2).eventually (gt_mem_nhds hz),
    eventually_gt_atTop (0 : ℝ)] with N hN hpos
  rw [dualParameter, one_div, ← inv_pow]
  exact ⟨sub_pos.mpr (by simpa using hN), sub_lt_self _ (by positivity)⟩

/-- The moving argument eventually lies below any fixed argument larger than `m`. -/
theorem dual_argument_eventually {m : ℕ} {a s₀ : ℝ} (hms : (m : ℝ) < s₀) :
    ∀ᶠ N : ℝ in atTop, dualArgument m a N < s₀ := by
  have hi : Tendsto (fun N : ℝ => a / N) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul a
  have hs : Tendsto (dualArgument m a) atTop (𝓝 (m : ℝ)) := by
    change Tendsto (fun N : ℝ => (m : ℝ) * Real.exp (a / N)) atTop (𝓝 (m : ℝ))
    simpa using (Real.continuous_exp.continuousAt.tendsto.comp hi).const_mul (m : ℝ)
  exact hs.eventually (gt_mem_nhds hms)

private theorem dual_arg_pos (m : ℕ) (hm : 1 ≤ m) (a N : ℝ) :
    0 < dualArgument m a N := by
  unfold dualArgument
  exact mul_pos (by exact_mod_cast (show 0 < m by omega)) (Real.exp_pos _)

/-- For all sufficiently large real scales, the PGF is finite at the moving argument
at every generation. -/
theorem dual_eventually_finite {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {s₀ a : ℝ} (hms : (m : ℝ) < s₀)
    (hY : Summable fun k : ℕ => s₀ ^ k * (Y k).toReal) :
    ∀ᶠ N : ℝ in atTop, ∀ n : ℕ,
      extPGF (law m Y (dualParameter m Y N) n) (ENNReal.ofReal (dualArgument m a N)) ≠ ∞ := by
  have hm : 1 ≤ m := by have := hh.two_le; omega
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  filter_upwards [dual_parameter_eventually hh, dual_argument_eventually (a := a) hms]
    with N hp hz
  intro n
  have hs := summable_mixture_realPGF hm (hm'.trans hms.le) hY
    ⟨hp.1.le, hp.2.le.trans hh.criticalParameter_lt_one.le⟩ n
  have hfin₀ := (summable_realPGF_iff _ (show 0 ≤ s₀ by linarith)).mp hs
  exact ne_top_of_le_ne_top hfin₀ (extPGF_mono (ENNReal.ofReal_le_ofReal hz.le))

private theorem dual_pgf_mono {μ : PMF ℕ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : extPGF μ (ENNReal.ofReal t) ≠ ∞) : realPGF μ s ≤ realPGF μ t := by
  have h := extPGF_mono (μ := μ) (ENNReal.ofReal_le_ofReal hst)
  rw [← extPGF_toReal μ hs (ne_top_of_le_ne_top ht h), ← extPGF_toReal μ (hs.trans hst) ht]
  exact ENNReal.toReal_mono ht h

/-- The scaled coefficient at mass `k + 1`, with exponential weight at `k / N`. -/
def dualWeightedCoeff (m : ℕ) (Y : PMF ℕ) (a t N : ℝ) (k : ℕ) : ℝ :=
  N * (Real.exp (a * (k : ℝ) / N) *
    coeff m Y (dualParameter m Y N) ⌊N * t⌋₊ (k + 1))

private theorem dual_weightedCoeff_summable {m : ℕ} {Y : PMF ℕ} {a t N : ℝ}
    (hm : 1 ≤ m)
    (hfin : extPGF (law m Y (dualParameter m Y N) ⌊N * t⌋₊)
      (ENNReal.ofReal (dualArgument m a N)) ≠ ∞) :
    Summable (dualWeightedCoeff m Y a t N) ∧
      dualScalar m Y a N ⌊N * t⌋₊ =
        Real.exp (a / N) * (∑' k, dualWeightedCoeff m Y a t N k) -
          ((m : ℝ) - 1) * N * survival m Y (dualParameter m Y N) ⌊N * t⌋₊ := by
  let p := dualParameter m Y N
  let n := ⌊N * t⌋₊
  let β := (m : ℝ) - 1
  let z := dualArgument m a N
  let f : ℕ → ℝ := fun k => z ^ k * prob m Y p n k
  have hf : Summable f :=
    (summable_realPGF_iff _ (dual_arg_pos m hm a N).le).mpr hfin
  have he : ∀ k : ℕ, dualWeightedCoeff m Y a t N k =
      (β * N / Real.exp (a / N)) * f (k + 1) := by
    intro k
    have hk : a / N * (((k + 1 : ℕ) : ℝ)) = a * (k : ℝ) / N + a / N := by
      push_cast
      ring
    dsimp [dualWeightedCoeff, coeff, β, f, z, dualArgument, n, p]
    rw [mul_pow, ← Real.exp_nat_mul, mul_comm ((↑(k + 1) : ℝ)) (a / N), hk, Real.exp_add]
    field_simp
  have hsum := (summable_nat_add_iff 1).mpr hf
  refine ⟨(hsum.mul_left _).congr fun k => (he k).symm, ?_⟩
  have hpgf : pgf m Y p n z = prob m Y p n 0 + ∑' k, f (k + 1) := by
    change (∑' k, f k) = _
    simpa only [f, pow_zero, one_mul] using hf.tsum_eq_zero_add
  change β * N * (pgf m Y p n z - 1) =
    Real.exp (a / N) * (∑' k, dualWeightedCoeff m Y a t N k) - β * N * survival m Y p n
  rw [hpgf]
  simp only [he, tsum_mul_left, survival]
  field_simp
  ring

private theorem dual_weightedCoeff_nonneg {m : ℕ} {Y : PMF ℕ} {a t N : ℝ} {k : ℕ}
    (hm : 1 ≤ m) (hN : 0 ≤ N) : 0 ≤ dualWeightedCoeff m Y a t N k :=
  mul_nonneg hN (mul_nonneg (Real.exp_nonneg _) (coeff_nonneg hm _ _ _ _))

private theorem dualArgument_scaled_diff (m : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun N : ℝ => N * (dualArgument m a N - m)) atTop (𝓝 ((m : ℝ) * a)) := by
  have hi : Tendsto (fun N : ℝ => a / N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul a
  have hs := dual_exp_slope hi ((eventually_gt_atTop (0 : ℝ)).mono
    fun _ hN => div_ne_zero ha.ne' hN.ne')
  have h := hs.const_mul ((m : ℝ) * a)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  dsimp only [dualArgument]
  field_simp

/-- A spare exponential moment is uniformly bounded at sufficiently small positive times.
The same event gives finiteness at both exponents. -/
theorem dual_entrance_spare_exponent {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {s₀ : ℝ} (hms : (m : ℝ) < s₀)
    (hY : Summable fun k : ℕ => s₀ ^ k * (Y k).toReal) :
    ∃ ω > 0, ∀ {a a' t : ℝ}, 0 < a → a < a' → 0 < t → (m : ℝ) * a' * t < ω →
      ∃ C > 0, ∀ᶠ N : ℝ in atTop,
        Summable (dualWeightedCoeff m Y a t N) ∧
        Summable (dualWeightedCoeff m Y a' t N) ∧
        (∑' k, dualWeightedCoeff m Y a' t N k) ≤ C := by
  obtain ⟨_, C₀, ω, _, hC, hω, _, hb⟩ := subcritical_all_generation_bounds hh hms hY
  refine ⟨ω, hω, ?_⟩
  intro a a' t ha haa' ht hsmall
  let β := (m : ℝ) - 1
  have hm : 1 ≤ m := hh.two_le.trans' (by decide)
  have hβ : 0 < β := sub_pos.mpr (by exact_mod_cast (show 1 < m from hh.two_le))
  have hfloor := dual_floor_div (N := id) (T := fun _ : ℝ => t) tendsto_id
    tendsto_const_nhds (Eventually.of_forall fun _ => ht.le)
  have hd : Tendsto (fun N : ℝ => (↑⌊N * t⌋₊ + 1 : ℝ) / N) atTop (𝓝 t) := by
    simpa only [id_eq, add_div, one_div, add_zero] using hfloor.add tendsto_inv_atTop_zero
  have hprod : Tendsto
      (fun N : ℝ => ((⌊N * t⌋₊ : ℝ) + 1) * (dualArgument m a' N - m))
      atTop (𝓝 ((m : ℝ) * a' * t)) := by
    refine ((dualArgument_scaled_diff m (ha.trans haa')).mul hd).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    field_simp
  have hshrink : ∀ᶠ N : ℝ in atTop, (m : ℝ) + ω / ((⌊N * t⌋₊ : ℝ) + 1) < s₀ := by
    have hdTop : Tendsto (fun N : ℝ => (↑⌊N * t⌋₊ + 1 : ℝ)) atTop atTop := by
      refine (tendsto_id.atTop_mul_pos ht hd).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
      dsimp
      field_simp
    exact ((hdTop.const_div_atTop ω).const_add (m : ℝ)).eventually
      (gt_mem_nhds (show (m : ℝ) + 0 < s₀ by simpa using hms))
  refine ⟨β * (4 * C₀ / t), by positivity, ?_⟩
  filter_upwards [dual_parameter_eventually hh, hshrink, hprod.eventually (gt_mem_nhds hsmall),
    hd.eventually (lt_mem_nhds (half_lt_self ht)), eventually_gt_atTop (0 : ℝ)]
    with N hp hsh hdom hratio hN
  let n := ⌊N * t⌋₊
  let p := dualParameter m Y N
  let d : ℝ := (n : ℝ) + 1
  have hd₁ : 1 ≤ d := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hd₀ : 0 < d := zero_lt_one.trans_le hd₁
  have h₁ : dualArgument m a N ≤ dualArgument m a' N := by
    unfold dualArgument
    gcongr
  have h₂ : dualArgument m a' N ≤ (m : ℝ) + ω / d := by
    have h := (lt_div_iff₀ hd₀).mpr (by simpa only [d, n, mul_comm] using hdom)
    linarith
  obtain ⟨hG, hq, hfin⟩ := hb n p hp.1.le hp.2.le
  have hfinR : extPGF (law m Y p n) (ENNReal.ofReal ((m : ℝ) + ω / d)) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (extPGF_mono (ENNReal.ofReal_le_ofReal hsh.le))
  have hf' : extPGF (law m Y p n) (ENNReal.ofReal (dualArgument m a' N)) ≠ ∞ :=
    ne_top_of_le_ne_top hfinR (extPGF_mono (ENNReal.ofReal_le_ofReal h₂))
  have hf : extPGF (law m Y p n) (ENNReal.ofReal (dualArgument m a N)) ≠ ∞ :=
    ne_top_of_le_ne_top hf' (extPGF_mono (ENNReal.ofReal_le_ofReal h₁))
  have hG' := dual_pgf_mono (dual_arg_pos m hm a' N).le h₂ hfinR
  obtain ⟨hs', he⟩ := dual_weightedCoeff_summable hm hf'
  refine ⟨(dual_weightedCoeff_summable hm hf).1, hs', ?_⟩
  have hq' : survival m Y p n ≤ C₀ / d :=
    hq.trans (div_le_div_of_nonneg_left hC.le hd₀ (le_self_pow₀ hd₁ (by decide)))
  have hbound : Real.exp (a' / N) * (∑' k, dualWeightedCoeff m Y a' t N k) ≤
      β * N * (2 * C₀ / d) := by
    rw [dualScalar] at he
    have hmain : pgf m Y p n (dualArgument m a' N) - 1 + survival m Y p n ≤
        2 * C₀ / d := by
      rw [← realPGF_law]
      change realPGF (law m Y p n) ((m : ℝ) + ω / d) - 1 ≤ C₀ / d at hG
      calc
        _ ≤ C₀ / d + C₀ / d := add_le_add ((sub_le_sub_right hG' 1).trans hG) hq'
        _ = _ := by ring
    have h := mul_le_mul_of_nonneg_left hmain (mul_nonneg hβ.le hN.le)
    change β * N * (pgf m Y p n (dualArgument m a' N) - 1) =
      Real.exp (a' / N) * (∑' k, dualWeightedCoeff m Y a' t N k) -
        β * N * survival m Y p n at he
    linarith only [he, h, mul_add (β * N) (pgf m Y p n (dualArgument m a' N) - 1)
      (survival m Y p n)]
  have hquot : N / d ≤ 2 / t := by
    have h := (lt_div_iff₀ hN).mp hratio
    apply (div_le_div_iff₀ hd₀ ht).mpr
    linarith
  calc
    (∑' k, dualWeightedCoeff m Y a' t N k) ≤
        Real.exp (a' / N) * (∑' k, dualWeightedCoeff m Y a' t N k) :=
      le_mul_of_one_le_left (tsum_nonneg fun _ => dual_weightedCoeff_nonneg hm hN.le)
        (Real.one_le_exp (div_nonneg (ha.trans haa').le hN.le))
    _ ≤ β * N * (2 * C₀ / d) := hbound
    _ = β * (2 * C₀) * (N / d) := by ring
    _ ≤ β * (2 * C₀) * (2 / t) := by gcongr
    _ = _ := by ring

private def dualGeometric (A d N : ℝ) (k : ℕ) : ℝ :=
  (A / N) * Real.exp (-d * (k : ℝ) / N)

private theorem dual_geometric_summable {A d N : ℝ} (hd : 0 < d) (hN : 0 < N) :
    Summable (dualGeometric A d N) := by
  have hq : Real.exp (-d / N) < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hd) hN)
  refine ((summable_geometric_of_lt_one (Real.exp_nonneg _) hq).mul_left (A / N)).congr ?_
  intro k
  simp only [dualGeometric, ← Real.exp_nat_mul]
  congr 2
  ring

private theorem dual_geometric_sum_limit {A d : ℝ} (hd : 0 < d) :
    Tendsto (fun N : ℝ => ∑' k, dualGeometric A d N k) atTop (𝓝 (A / d)) := by
  have hi : Tendsto (fun N : ℝ => -d / N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul (-d)
  have hs := dual_exp_slope hi ((eventually_gt_atTop (0 : ℝ)).mono
    fun _ hN => div_ne_zero (neg_ne_zero.mpr hd.ne') hN.ne')
  have hx : Tendsto (fun N : ℝ => A / (d * ((Real.exp (-d / N) - 1) / (-d / N))))
      atTop (𝓝 (A / d)) := by
    simpa only [mul_one, Pi.div_def] using tendsto_const_nhds.div (hs.const_mul d)
      (by simpa only [mul_one] using hd.ne')
  refine hx.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  have hq : Real.exp (-d / N) < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hd) hN)
  have he (k : ℕ) : dualGeometric A d N k = (A / N) * Real.exp (-d / N) ^ k := by
    simp only [dualGeometric, ← Real.exp_nat_mul]
    congr 2
    ring
  simp only [he, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _) hq]
  have hscale : d * ((Real.exp (-d / N) - 1) / (-d / N)) =
      N * (1 - Real.exp (-d / N)) := by
    field_simp
    ring
  rw [hscale]
  simp only [div_eq_mul_inv, mul_inv, mul_assoc]

private theorem dual_mesh_tail {f g : ℕ → ℝ} {j : ℕ} {r C : ℝ}
    (hf : Summable f) (hg : Summable g) (hg₀ : ∀ k, 0 ≤ g k)
    (hr : 0 ≤ r) (hC : (∑' k, g k) ≤ C)
    (hfg : ∀ k ≥ j, f k ≤ r * g k) :
    (∑' k, f (k + j)) ≤ r * C := by
  have hf' := (summable_nat_add_iff j).mpr hf
  have hg' := (summable_nat_add_iff j).mpr hg
  have htail : (∑' k, g (k + j)) ≤ ∑' k, g k := by
    rw [← hg.sum_add_tsum_nat_add j]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun k _ => hg₀ k)
  calc
    (∑' k, f (k + j)) ≤ ∑' k, r * g (k + j) :=
      hf'.tsum_le_tsum (fun k => hfg _ (Nat.le_add_left _ _)) (hg'.mul_left r)
    _ = r * (∑' k, g (k + j)) := tsum_mul_left
    _ ≤ r * C := mul_le_mul_of_nonneg_left (htail.trans hC) hr

/-- A spare exponential moment bounds the tail at the smaller exponent.
The tail starts at mesh index `j`, corresponding to positive mass `j + 1`. -/
theorem dual_entrance_tail_bound {m : ℕ} {Y : PMF ℕ} {a a' t N C L : ℝ} {j : ℕ}
    (hm : 1 ≤ m) (hN : 0 < N) (haa' : a < a')
    (hf : Summable (dualWeightedCoeff m Y a t N))
    (hf' : Summable (dualWeightedCoeff m Y a' t N))
    (hfB : (∑' k, dualWeightedCoeff m Y a' t N k) ≤ C)
    (hj : L ≤ (j : ℝ) / N) :
    (∑' k, dualWeightedCoeff m Y a t N (k + j)) ≤ Real.exp (-(a' - a) * L) * C := by
  apply dual_mesh_tail hf hf' (fun _ => dual_weightedCoeff_nonneg hm hN.le)
    (Real.exp_nonneg _) hfB
  intro k hk
  have htail : L ≤ (k : ℝ) / N :=
    hj.trans (div_le_div_of_nonneg_right (by exact_mod_cast hk) hN.le)
  have hExp : Real.exp (a * (k : ℝ) / N) ≤
      Real.exp (-(a' - a) * L) * Real.exp (a' * (k : ℝ) / N) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    apply sub_nonneg.mp
    rw [show -(a' - a) * L + a' * (k : ℝ) / N - a * (k : ℝ) / N =
      (a' - a) * ((k : ℝ) / N - L) by ring]
    exact mul_nonneg (sub_nonneg.mpr haa'.le) (sub_nonneg.mpr htail)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hExp (coeff_nonneg hm _ _ _ _)) hN.le |>.trans_eq (by
      dsimp [dualWeightedCoeff]
      ring)

-- The comparison sequence samples the limiting exponential on the same mesh.
-- Its full geometric sum converges to the Laplace integral.
private theorem dual_weighted_sum_limit {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {a a' t C : ℝ} (ha : 0 < a) (haa' : a < a') (ht : 0 < t)
    (hb : a' < dualSlope (kappa m Y) t)
    (hspare : ∀ᶠ N : ℝ in atTop, Summable (dualWeightedCoeff m Y a t N) ∧
      Summable (dualWeightedCoeff m Y a' t N) ∧
      (∑' k, dualWeightedCoeff m Y a' t N k) ≤ C) :
    Tendsto (fun N : ℝ => ∑' k, dualWeightedCoeff m Y a t N k) atTop
      (𝓝 (dualReference (kappa m Y) a t)) := by
  let κ := kappa m Y
  let b := dualSlope κ t
  let A := dualAmplitude κ t
  let f := dualWeightedCoeff m Y a t
  let f' := dualWeightedCoeff m Y a' t
  let g := dualGeometric A (b - a)
  let g' := dualGeometric A (b - a')
  have hA : 0 < A := dualAmplitude_pos ht
  have hd : 0 < b - a := sub_pos.mpr (haa'.trans hb)
  have hd' : 0 < b - a' := sub_pos.mpr hb
  have hgap : 0 < a' - a := sub_pos.mpr haa'
  let C' := A / (b - a') + 1
  have hC' : 0 < C' := by dsimp [C']; positivity
  have hg'Bound := (dual_geometric_sum_limit (A := A) hd').eventually
    (gt_mem_nhds (show A / (b - a') < C' from lt_add_one _))
  have hm : 1 ≤ m := by have := hh.two_le; omega
  have hG : Tendsto (fun N : ℝ => ∑' k, g N k) atTop (𝓝 (dualReference κ a t)) :=
    dual_geometric_sum_limit hd
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hdecay : Tendsto (fun L : ℝ => Real.exp (-(a' - a) * L) * (C + C')) atTop (𝓝 0) := by
    simpa only [zero_mul, Function.comp_apply, id_eq] using
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hgap))).mul_const
        (C + C')
  obtain ⟨L, hL, hLsmall⟩ := (eventually_gt_atTop (0 : ℝ) |>.and
    (hdecay.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity)))).exists
  let E := Real.exp (a * L)
  let η := ε / (4 * ((L + 1) * E))
  have hη : 0 < η := by dsimp [η, E]; positivity
  let K : Set (ℝ × ℝ × ℝ) := {(-1 : ℝ)} ×ˢ ({t} ×ˢ Icc 0 L)
  have hK : IsCompact K := isCompact_singleton.prod (isCompact_singleton.prod isCompact_Icc)
  have hKadm (q : ℝ × ℝ × ℝ) (hq : q ∈ K) :
      Admissible (kappa m Y ^ 2 * q.1) q.2.1 ∧ 0 ≤ q.2.2 := by
    obtain ⟨h₁, h₂, h₃⟩ := hq
    change q.1 = -1 at h₁
    change q.2.1 = t at h₂
    have hc : kappa m Y ^ 2 * q.1 = -(κ ^ 2) := by rw [h₁]; ring
    rw [hc, h₂]
    exact ⟨dual_admissible κ ht, h₃.1⟩
  have hlocal := Metric.tendstoUniformlyOn_iff.mp
    (signed_local_limit_uniform_proof hh K hK hKadm) η hη
  filter_upwards [hspare, hg'Bound, hlocal, eventually_ge_atTop (1 : ℝ),
    (Metric.tendsto_nhds.mp hG) (ε / 4) (by positivity)] with N hsp hg'B hloc hN₁ hGN
  have hN := zero_lt_one.trans_le hN₁
  obtain ⟨hf, hf', hfB⟩ := hsp
  have hg : Summable (g N) := dual_geometric_summable hd hN
  have hg' : Summable (g' N) := dual_geometric_summable hd' hN
  let j := ⌊N * L⌋₊ + 1
  have htail (k : ℕ) (hk : j ≤ k) : L ≤ (k : ℝ) / N := by
    apply (le_div_iff₀ hN).2
    have he : N * L < (j : ℝ) := by dsimp [j]; push_cast; exact Nat.lt_floor_add_one _
    rw [mul_comm]
    exact he.le.trans (by exact_mod_cast hk)
  let r := Real.exp (-(a' - a) * L)
  have htailf : (∑' k, f N (k + j)) ≤ r * C :=
    dual_entrance_tail_bound hm hN haa' hf hf' hfB (htail j le_rfl)
  have htailg : (∑' k, g N (k + j)) ≤ r * C' := by
    apply dual_mesh_tail hg hg' (fun _ => by dsimp [g', dualGeometric]; positivity)
      (Real.exp_nonneg _) hg'B.le
    intro k hk
    dsimp [g, g', dualGeometric]
    rw [← mul_left_comm, ← Real.exp_add]
    gcongr
    apply sub_nonneg.mp
    rw [show -(a' - a) * L + -(b - a') * (k : ℝ) / N - (-(b - a) * (k : ℝ) / N) =
      (a' - a) * ((k : ℝ) / N - L) by ring]
    exact mul_nonneg hgap.le (sub_nonneg.mpr (htail k hk))
  have hpre (k : ℕ) (hk : k ∈ Finset.range j) : |f N k - g N k| ≤ E * η / N := by
    have hk' : k ≤ ⌊N * L⌋₊ := by have := Finset.mem_range.mp hk; dsimp [j] at this; omega
    let x : ℝ := (k : ℝ) / N
    have hx : x ∈ Icc 0 L :=
      ⟨div_nonneg (Nat.cast_nonneg _) hN.le, (div_le_iff₀ hN).2 (by
        rw [mul_comm]
        exact (by exact_mod_cast hk' : (k : ℝ) ≤ ↑⌊N * L⌋₊).trans
          (Nat.floor_le (mul_nonneg hN.le hL.le)))⟩
    have h := hloc ((-1 : ℝ), t, x) (show ((-1 : ℝ), t, x) ∈ K from ⟨rfl, rfl, hx⟩)
    have hs : ⌊N * x⌋₊ = k := by rw [show N * x = (k : ℝ) by dsimp [x]; field_simp, Nat.floor_natCast]
    rw [dist_comm, Real.dist_eq, hs] at h
    have hp : criticalParameter m Y + -1 / N ^ 2 = dualParameter m Y N := by
      unfold dualParameter
      ring
    simp only [hp, show kappa m Y ^ 2 * -1 = -(κ ^ 2) by ring, add_comm 1 k, dual_profile_eq] at h
    have hEq : f N k - g N k = Real.exp (a * x) *
        (N ^ 2 * coeff m Y (dualParameter m Y N) ⌊N * t⌋₊ (k + 1) -
          A * Real.exp (-b * x)) / N := by
      dsimp [f, g, dualWeightedCoeff, dualGeometric]
      rw [mul_sub, mul_left_comm (Real.exp (a * x)) A, ← Real.exp_add]
      have he : a * x + -b * x = -(b - a) * (k : ℝ) / N := by dsimp [x]; ring
      rw [he, show a * x = a * (k : ℝ) / N by dsimp [x]; ring]
      field_simp
    rw [hEq, abs_div, abs_mul, abs_of_pos hN, abs_of_nonneg (Real.exp_nonneg _)]
    apply div_le_div_of_nonneg_right _ hN.le
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 ha.le))
      h.le (abs_nonneg _) (Real.exp_nonneg _)
  have hsum : |(∑ k ∈ Finset.range j, (f N k - g N k))| ≤ ε / 4 := by
    have hj : (j : ℝ) ≤ N * (L + 1) := by
      dsimp [j]
      push_cast
      linarith only [Nat.floor_le (mul_nonneg hN.le hL.le), hN₁]
    calc
      _ ≤ ∑ k ∈ Finset.range j, |f N k - g N k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range j, E * η / N := Finset.sum_le_sum hpre
      _ = (j : ℝ) * (E * η / N) := by simp
      _ ≤ (N * (L + 1)) * (E * η / N) := mul_le_mul_of_nonneg_right hj (by positivity)
      _ = ε / 4 := by dsimp [η, E]; field_simp
  have habs : |(∑' k, f N k) - ∑' k, g N k| ≤ ε / 2 := by
    rw [← hf.sum_add_tsum_nat_add j, ← hg.sum_add_tsum_nat_add j]
    rw [show (∑ k ∈ Finset.range j, f N k) + (∑' k, f N (k + j)) -
        ((∑ k ∈ Finset.range j, g N k) + ∑' k, g N (k + j)) =
        (∑ k ∈ Finset.range j, (f N k - g N k)) +
          ((∑' k, f N (k + j)) - ∑' k, g N (k + j)) by rw [Finset.sum_sub_distrib]; ring]
    refine (abs_add_le _ _).trans ?_
    have h₁ : 0 ≤ ∑' k, f N (k + j) := tsum_nonneg fun _ => dual_weightedCoeff_nonneg hm hN.le
    have h₂ : 0 ≤ ∑' k, g N (k + j) := tsum_nonneg fun _ => by
      dsimp [g, dualGeometric]
      positivity
    have he := abs_sub_le (∑' k, f N (k + j)) 0 (∑' k, g N (k + j))
    rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg h₁, abs_of_nonneg h₂] at he
    linarith only [hsum, he, htailf, htailg, hLsmall, mul_add r C C']
  rw [Real.dist_eq] at hGN ⊢
  exact (abs_sub_le _ _ _).trans_lt (by linarith only [habs, hGN, hε])

/-- The scalar transform converges at a restart time with a spare exponent. -/
theorem dual_transform_at_restart {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {s₀ a a' t C : ℝ} (hms : (m : ℝ) < s₀)
    (hY : Summable fun k : ℕ => s₀ ^ k * (Y k).toReal)
    (ha : 0 < a) (haa' : a < a') (ht : 0 < t)
    (hb : a' < dualSlope (kappa m Y) t)
    (hspare : ∀ᶠ N : ℝ in atTop, Summable (dualWeightedCoeff m Y a t N) ∧
      Summable (dualWeightedCoeff m Y a' t N) ∧
      (∑' k, dualWeightedCoeff m Y a' t N k) ≤ C) :
    Tendsto (fun N : ℝ => dualScalar m Y a N ⌊N * t⌋₊) atTop
      (𝓝 (dualReference (kappa m Y) a t)) := by
  let κ := kappa m Y
  let β := (m : ℝ) - 1
  have hm : 1 ≤ m := by have := hh.two_le; omega
  have hi : Tendsto (fun N : ℝ => a / N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul a
  have hex : Tendsto (fun N : ℝ => Real.exp (a / N)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hi
  have hq := (signed_ordinary_limits_moving hh (N := id) (ℓ := fun _ : ℝ => -1)
    (T := fun _ => t) tendsto_id tendsto_const_nhds tendsto_const_nhds
    (show Admissible (kappa m Y ^ 2 * -1) t by
      rw [show kappa m Y ^ 2 * -1 = -(κ ^ 2) by ring]
      exact dual_admissible κ ht)).1
  have hq' : Tendsto (fun N : ℝ => β * N * survival m Y (dualParameter m Y N) ⌊N * t⌋₊)
      atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.mul hq).const_mul β
    simp only [zero_mul, mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    dsimp only [id_eq]
    rw [show criticalParameter m Y + -1 / N ^ 2 = dualParameter m Y N by unfold dualParameter; ring]
    field_simp
  have h := (hex.mul (dual_weighted_sum_limit hh ha haa' ht hb hspare)).sub hq'
  simp only [one_mul, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [dual_eventually_finite hh (a := a) hms hY] with N hfin
  exact (dual_weightedCoeff_summable hm (hfin ⌊N * t⌋₊)).2.symm

-- The geometric sums factor the first two orders of the PGF recurrence.
private def dualPowerSlope (m : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range m, x ^ k

private def dualPowerCurvature (m : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range m, dualPowerSlope k x

private theorem dualPowerSlope_mul (m : ℕ) (x : ℝ) :
    (x - 1) * dualPowerSlope m x = x ^ m - 1 :=
  mul_geom_sum x m

private theorem dual_power_expansion (m : ℕ) (x : ℝ) :
    x ^ m = 1 + m * (x - 1) + (x - 1) ^ 2 * dualPowerCurvature m x := by
  have hcurv : (x - 1) * dualPowerCurvature m x = dualPowerSlope m x - m := by
    unfold dualPowerCurvature
    rw [Finset.mul_sum]
    simp_rw [dualPowerSlope_mul]
    rw [Finset.sum_sub_distrib]
    simp [dualPowerSlope]
  calc
    x ^ m = 1 + (x - 1) * dualPowerSlope m x := by linarith only [dualPowerSlope_mul m x]
    _ = _ := by rw [sq, mul_assoc, hcurv]; ring

private theorem dualPowerSlope_one (m : ℕ) : dualPowerSlope m 1 = m := by simp [dualPowerSlope]

private theorem dualPowerCurvature_one (m : ℕ) :
    dualPowerCurvature m 1 = m * (m - 1 : ℝ) / 2 := by
  induction m with
  | zero => simp [dualPowerCurvature]
  | succ m ih =>
    rw [dualPowerCurvature, Finset.sum_range_succ]
    change dualPowerCurvature m 1 + dualPowerSlope m 1 = _
    rw [ih, dualPowerSlope_one, Nat.cast_succ]
    ring

private def dualDiscreteDrift (m : ℕ) (a ε r Q V : ℝ) : ℝ :=
  let β := (m : ℝ) - 1
  let G := 1 + ε * V / β
  let Z := 1 - ε ^ 2 * Q
  let em := Real.exp (-a * ε) / m
  r * V + em * V ^ 2 / β * dualPowerCurvature m G -
    β * (1 - em) * Q * dualPowerSlope m Z

private theorem dualDiscreteDrift_zero {m : ℕ} (hm : 2 ≤ m) (a Q V : ℝ) :
    dualDiscreteDrift m a 0 (-a) Q V =
      V ^ 2 / 2 - a * V - ((m : ℝ) - 1) ^ 2 * Q := by
  have hm₀ : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hβ : (m : ℝ) - 1 ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast (show m ≠ 1 by omega))
  simp only [dualDiscreteDrift, mul_zero, zero_div, add_zero, zero_pow (by decide : 2 ≠ 0),
    zero_mul, sub_zero, Real.exp_zero, dualPowerSlope_one, dualPowerCurvature_one]
  field_simp
  ring

private theorem dualDiscreteDrift_smooth (m : ℕ) (a : ℝ) :
    ContDiff ℝ 1 (fun w : (ℝ × ℝ) × (ℝ × ℝ) => dualDiscreteDrift m a w.1.1 w.1.2 w.2.1 w.2.2) := by
  simp only [dualDiscreteDrift, dualPowerCurvature, dualPowerSlope]
  fun_prop

private theorem dual_discrete_drift_eq {m : ℕ} {Y : PMF ℕ}
    (hm : 2 ≤ m) {a N : ℝ} (hN : 0 < N) (n : ℕ)
    (hfin : extPGF (law m Y (dualParameter m Y N) n) (ENNReal.ofReal (dualArgument m a N)) ≠ ∞) :
    N * (dualScalar m Y a N (n + 1) - dualScalar m Y a N n) =
      dualDiscreteDrift m a N⁻¹
        ((Real.exp (-a * N⁻¹) - 1) * N) (N ^ 2 * survival m Y (dualParameter m Y N) n)
        (dualScalar m Y a N n) := by
  let β := (m : ℝ) - 1
  let s := dualArgument m a N
  let p := dualParameter m Y N
  let G₀ := pgf m Y p n s
  let G₁ := pgf m Y p (n + 1) s
  let Z := prob m Y p n 0
  have hm₀ : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hβ : β ≠ 0 := by dsimp [β]; exact sub_ne_zero.mpr (by exact_mod_cast (show m ≠ 1 by omega))
  have hs : 0 < s := dual_arg_pos m (by omega) a N
  have hpgf : s * G₁ = G₀ ^ m + (s - 1) * Z ^ m := pgf_law_recurrence m Y p n hs hfin
  have hInv : s⁻¹ = Real.exp (-a * N⁻¹) / m := by
    dsimp [s, dualArgument]
    rw [mul_inv, neg_mul, Real.exp_neg, div_eq_mul_inv, div_eq_mul_inv, mul_comm]
  have hG : 1 + N⁻¹ * (β * N * (G₀ - 1)) / β = G₀ := by field_simp; ring
  have hZ : 1 - N⁻¹ ^ 2 * (N ^ 2 * survival m Y p n) = Z := by
    change 1 - N⁻¹ ^ 2 * (N ^ 2 * (1 - Z)) = Z
    field_simp
    ring
  have hZpow : Z ^ m = 1 + (Z - 1) * dualPowerSlope m Z := by
    linarith only [dualPowerSlope_mul m Z]
  have hG₁ : G₁ = s⁻¹ * (G₀ ^ m + (s - 1) * Z ^ m) := by
    rw [← hpgf, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  have hem : Real.exp (-a * N⁻¹) = (m : ℝ) * s⁻¹ := by
    rw [hInv]
    field_simp
  change N * (β * N * (G₁ - 1) - β * N * (G₀ - 1)) = _
  unfold dualDiscreteDrift
  dsimp only
  change N * (β * N * (G₁ - 1) - β * N * (G₀ - 1)) =
    (Real.exp (-a * N⁻¹) - 1) * N * (β * N * (G₀ - 1)) +
      (Real.exp (-a * N⁻¹) / m) * (β * N * (G₀ - 1)) ^ 2 / β *
        dualPowerCurvature m (1 + N⁻¹ * (β * N * (G₀ - 1)) / β) -
      β * (1 - Real.exp (-a * N⁻¹) / m) * (N ^ 2 * survival m Y p n) *
        dualPowerSlope m (1 - N⁻¹ ^ 2 * (N ^ 2 * survival m Y p n))
  rw [hG, hZ, ← hInv, hem, hG₁, dual_power_expansion m G₀, hZpow]
  change _ = _ - β * (1 - s⁻¹) * (N ^ 2 * (1 - Z)) * dualPowerSlope m Z
  field_simp
  ring

/-- The rescaled increment has a uniform order `1/N` defect whenever both the
scalar state and the scaled survival probability are bounded. -/
theorem dual_euler_local_defect {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {s₀ a M B : ℝ} (hms : (m : ℝ) < s₀)
    (hY : Summable fun k : ℕ => s₀ ^ k * (Y k).toReal) (ha : 0 < a)
    (hM : 0 ≤ M) (hB : 0 ≤ B) :
    ∃ C ≥ 0, ∀ᶠ N : ℝ in atTop, ∀ n : ℕ,
      ‖dualScalar m Y a N n‖ ≤ M →
      ‖N ^ 2 * survival m Y (dualParameter m Y N) n‖ ≤ B →
      ‖N * (dualScalar m Y a N (n + 1) - dualScalar m Y a N n) -
        (dualScalar m Y a N n ^ 2 / 2 - a * dualScalar m Y a N n -
          ((m : ℝ) - 1) ^ 2 * (N ^ 2 * survival m Y (dualParameter m Y N) n))‖ ≤ C / N := by
  let R := 1 + a + a ^ 2 + M + B
  let f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ :=
    fun w => dualDiscreteDrift m a w.1.1 w.1.2 w.2.1 w.2.2
  have hSmooth : ContDiff ℝ 1 f := dualDiscreteDrift_smooth m a
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) R).exists_bound_of_continuousOn
    (hSmooth.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max K 0 * (1 + a ^ 2), by positivity, ?_⟩
  filter_upwards [dual_eventually_finite hh (a := a) hms hY,
    eventually_ge_atTop (max 1 a)] with N hfin hLarge
  intro n hV hQ
  have hN₁ : 1 ≤ N := (le_max_left _ _).trans hLarge
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  have hε : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN₁
  have hx : ‖-a * N⁻¹‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos ha, abs_of_pos (inv_pos.mpr hN), ← div_eq_mul_inv]
    exact (div_le_one₀ hN).mpr ((le_max_right _ _).trans hLarge)
  let r := (Real.exp (-a * N⁻¹) - 1) * N
  have hr : ‖r - (-a)‖ ≤ a ^ 2 / N := by
    have h := Real.norm_exp_sub_one_sub_id_le hx
    have he : r - (-a) = N * (Real.exp (-a * N⁻¹) - 1 - (-a * N⁻¹)) := by
      dsimp [r]
      field_simp
    rw [he, norm_mul, Real.norm_of_nonneg hN.le]
    refine (mul_le_mul_of_nonneg_left h hN.le).trans_eq ?_
    rw [show ‖-a * N⁻¹‖ = a * N⁻¹ by
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos ha, abs_of_pos (inv_pos.mpr hN)]]
    field_simp
  have hr₀ : ‖r‖ ≤ a + a ^ 2 := by
    calc
      ‖r‖ = ‖(r - (-a)) + (-a)‖ := by rw [sub_add_cancel]
      _ ≤ ‖r - (-a)‖ + ‖-a‖ := norm_add_le _ _
      _ ≤ a ^ 2 / N + a := by simpa [Real.norm_eq_abs, abs_of_pos ha] using add_le_add_right hr a
      _ ≤ _ := by linarith only [div_le_self (sq_nonneg a) hN₁]
  let p := dualParameter m Y N
  let Q := N ^ 2 * survival m Y p n
  let V := dualScalar m Y a N n
  let w : (ℝ × ℝ) × (ℝ × ℝ) := ((N⁻¹, r), (Q, V))
  let w₀ : (ℝ × ℝ) × (ℝ × ℝ) := ((0, -a), (Q, V))
  have hw : w ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall, dist_zero_right, show w = ((N⁻¹, r), (Q, V)) from rfl,
      Prod.norm_def, Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff, max_le_iff,
      Real.norm_of_nonneg (inv_nonneg.mpr hN.le)]
    exact ⟨⟨hε.trans (by dsimp [R]; nlinarith), hr₀.trans (by dsimp [R]; linarith)⟩,
      hQ.trans (by dsimp [R]; nlinarith), hV.trans (by dsimp [R]; nlinarith)⟩
  have hw₀ : w₀ ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall, dist_zero_right, show w₀ = ((0, -a), (Q, V)) from rfl,
      Prod.norm_def, Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff, max_le_iff,
      norm_zero, norm_neg, Real.norm_of_nonneg ha.le]
    exact ⟨⟨by dsimp [R]; positivity, by dsimp [R]; nlinarith⟩,
      hQ.trans (by dsimp [R]; nlinarith), hV.trans (by dsimp [R]; nlinarith)⟩
  have hdist : ‖w - w₀‖ ≤ (1 + a ^ 2) / N := by
    simp only [w, w₀, Prod.sub_def, sub_zero, sub_self, Prod.norm_def, norm_zero,
      Real.norm_of_nonneg (inv_nonneg.mpr hN.le), max_le_iff]
    rw [add_div, one_div]
    exact ⟨⟨le_add_of_nonneg_right (by positivity), hr.trans (le_add_of_nonneg_left (by positivity))⟩,
      by positivity⟩
  have hLip := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hSmooth.differentiable one_ne_zero x)
    (fun x hx => (hK x hx).trans (le_max_left K 0)) (convex_closedBall _ _) hw₀ hw
  rw [dual_discrete_drift_eq hh.two_le hN n (hfin n)]
  change ‖f w - (V ^ 2 / 2 - a * V - ((m : ℝ) - 1) ^ 2 * Q)‖ ≤ _
  rw [← dualDiscreteDrift_zero hh.two_le a Q V]
  change ‖f w - f w₀‖ ≤ _
  exact hLip.trans ((mul_le_mul_of_nonneg_left hdist (le_max_right _ _)).trans_eq (by ring))

private theorem dual_survival_uniform {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {u v : ℝ} (hu : 0 < u) :
    TendstoUniformlyOn (fun (N : ℝ) (t : ℝ) =>
      N ^ 2 * survival m Y (dualParameter m Y N) ⌊N * t⌋₊)
      (fun t => dualAmplitude (kappa m Y) t / ((m : ℝ) - 1) ^ 2) atTop (Icc u v) := by
  let κ := kappa m Y
  let β := (m : ℝ) - 1
  have hβ : β ≠ 0 := sub_ne_zero.mpr
    (by exact_mod_cast (show m ≠ 1 by have := hh.two_le; omega))
  have h := signed_survival_limit_proof hh (fun _ => -1) (-1) tendsto_const_nhds
  have h' := h.mono (show Icc u v ⊆ {t | Admissible (kappa m Y ^ 2 * -1) t} from by
    intro t ht
    rw [show kappa m Y ^ 2 * -1 = -(κ ^ 2) by ring]
    exact dual_admissible κ (hu.trans_le ht.1))
  have hp (N : ℝ) : criticalParameter m Y + -1 / N ^ 2 = dualParameter m Y N := by
    unfold dualParameter
    ring
  simp only [hp, show kappa m Y ^ 2 * -1 = -(κ ^ 2) by ring] at h'
  have he : (fun t => 4 / (β ^ 2 * signedSine (-(κ ^ 2)) t ^ 2)) =
      (fun t => dualAmplitude κ t / β ^ 2) := by
    funext t
    rw [dualAmplitude]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [he] at h'
  exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp h'

private theorem dualTimeDomain_of_le {κ a u v : ℝ} (hv : v ∈ dualTimeDomain κ a)
    (hu : 0 < u) (huv : u ≤ v) : u ∈ dualTimeDomain κ a :=
  ⟨hu, hv.2.trans_le ((dualSlope_strictAntiOn κ).antitoneOn hu hv.1 huv)⟩

private theorem dual_scalar_uniformOn_Icc {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {s₀ a u v : ℝ} (hms : (m : ℝ) < s₀)
    (hY : Summable fun k : ℕ => s₀ ^ k * (Y k).toReal)
    (ha : 0 < a) (hu : 0 < u) (huv : u ≤ v) (hv : v ∈ dualTimeDomain (kappa m Y) a) :
    TendstoUniformlyOn (fun (N : ℝ) (t : ℝ) => dualScalar m Y a N ⌊N * t⌋₊)
      (dualReference (kappa m Y) a) atTop (Icc u v) := by
  let κ := kappa m Y
  let β := (m : ℝ) - 1
  let z := dualReference κ a
  let A := dualAmplitude κ
  let Q := fun t => A t / β ^ 2
  let F := fun t x => x ^ 2 / 2 - a * x - A t
  let a' := a + 1
  have haa' : a < a' := lt_add_one _
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by have := hh.two_le; omega)
  have hβ : 0 < β := sub_pos.mpr (by exact_mod_cast (show 1 < m from hh.two_le))
  have hma' : 0 < (m : ℝ) * a' := mul_pos hm (ha.trans haa')
  obtain ⟨ω, hω, hspare⟩ := dual_entrance_spare_exponent hh hms hY
  let d := min u (ω / ((m : ℝ) * a'))
  have hd : 0 < d := lt_min hu (div_pos hω hma')
  have hsv : ∀ᶠ t in 𝓝[>] (0 : ℝ), a' < dualSlope κ t :=
    (dualSlope_tendsto_zero_right κ).eventually (eventually_gt_atTop a')
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 d := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hd]
    exact self_mem_nhdsWithin
  obtain ⟨r, hr, hra'⟩ := (hnear.and hsv).exists
  have hr₀ : 0 < r := hr.1
  have hru : r < u := hr.2.trans_le (min_le_left _ _)
  have hrω : (m : ℝ) * a' * r < ω := by
    have h := (lt_div_iff₀ hma').mp (hr.2.trans_le (min_le_right _ _))
    simpa only [mul_comm] using h
  obtain ⟨C₀, _, hsp⟩ := hspare ha haa' hr₀ hrω
  have hrestart := dual_transform_at_restart hh hms hY ha haa' hr₀ hra' hsp
  let l := r / 2
  have hl : 0 < l := half_pos hr₀
  have hlr : l < r := half_lt_self hr₀
  have hlu : l < u := hlr.trans hru
  have hlv : l ≤ v := hlu.le.trans huv
  have hI (t : ℝ) (ht : t ∈ Icc l v) : t ∈ dualTimeDomain κ a :=
    dualTimeDomain_of_le hv (hl.trans_le ht.1) ht.2
  have hz : ContinuousOn z (Icc l v) := fun t ht =>
    (dual_reference_drift (hI t ht)).continuousAt.continuousWithinAt
  have hA : ContinuousOn A (Icc l v) := fun t ht =>
    (dualAmplitude_hasDerivAt (κ := κ) (hl.trans_le ht.1)).continuousAt.continuousWithinAt
  have hQ : ContinuousOn Q (Icc l v) := hA.div_const _
  have hF : ContinuousOn (fun t => F t (z t)) (Icc l v) :=
    ((hz.pow 2).div_const 2 |>.sub (hz.const_mul a)).sub hA
  have hDeriv (t : ℝ) (ht : t ∈ Icc l v) :
      HasDerivWithinAt z (F t (z t)) (Icc l v) t :=
    (dual_reference_drift (hI t ht)).hasDerivWithinAt
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hQ
  let M := max M₀ 0 + 1
  let B := max B₀ 0 + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let K := M + a
  have hK : 0 ≤ K := add_nonneg hM ha.le
  have hzBound {t : ℝ} (ht : t ∈ Icc l v) : ‖z t‖ ≤ max M₀ 0 :=
    (hM₀ t ht).trans (le_max_left _ _)
  have hTube {t x : ℝ} (ht : t ∈ Icc l v) (hx : ‖x - z t‖ ≤ 1) : ‖x‖ ≤ M := by
    calc
      ‖x‖ = ‖(x - z t) + z t‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - z t‖ + ‖z t‖ := norm_add_le _ _
      _ ≤ 1 + max M₀ 0 := add_le_add hx (hzBound ht)
      _ = M := add_comm _ _
  have hLip {t x : ℝ} (ht : t ∈ Icc l v) (hx : ‖x - z t‖ ≤ 1) :
      ‖F t x - F t (z t)‖ ≤ K * ‖x - z t‖ := by
    have he : F t x - F t (z t) = ((x + z t) / 2 - a) * (x - z t) := by dsimp [F]; ring
    rw [he, norm_mul]
    refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    rw [norm_div, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Real.norm_of_nonneg ha.le]
    have hzM : ‖z t‖ ≤ M := (hzBound ht).trans (le_add_of_nonneg_right zero_le_one)
    have hsum := (norm_add_le x (z t)).trans (add_le_add (hTube ht hx) hzM)
    have hhalf : ‖x + z t‖ / 2 ≤ M := (div_le_iff₀ (by norm_num)).2
      (hsum.trans_eq (by ring))
    exact add_le_add_left hhalf a
  obtain ⟨C₁, hC₁, hEuler⟩ := dual_euler_local_defect hh hms hY ha hM hB
  have hSurv := dual_survival_uniform hh (v := v) hl
  let n₀ := fun N : ℝ => ⌊N * r⌋₊
  let n₁ := fun N : ℝ => ⌊N * v⌋₊
  let steps := fun N : ℝ => n₁ N - n₀ N
  let τ := fun N : ℝ => (n₀ N : ℝ) / N
  let mesh := fun (N : ℝ) (j : ℕ) => τ N + (j : ℝ) * N⁻¹
  let y := fun N j => dualScalar m Y a N (n₀ N + j)
  have hτ : Tendsto τ atTop (𝓝 r) :=
    dual_floor_div (N := id) tendsto_id tendsto_const_nhds (Eventually.of_forall fun _ => hr₀.le)
  change Tendsto (fun N : ℝ => dualScalar m Y a N ⌊N * r⌋₊) atTop (𝓝 (z r)) at hrestart
  have hzInit : Tendsto (fun N => z (τ N)) atTop (𝓝 (z r)) := (dual_reference_drift (show r ∈ dualTimeDomain κ a from
    ⟨hr₀, haa'.trans hra'⟩)).continuousAt.tendsto.comp hτ
  have hInit : Tendsto (fun N : ℝ => ‖y N 0 - z (τ N)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self, norm_zero, y, Nat.add_zero, n₀] using
      (hrestart.sub hzInit).norm
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let T := v - l
  have hT : 0 ≤ T := sub_nonneg.mpr hlv
  let E := Real.exp (K * T)
  have hE : 0 < E := Real.exp_pos _
  let η := min (ε / 2) 1 / (4 * (E * (T + 1)))
  have hmin : 0 < min (ε / 2) 1 := lt_min (half_pos hε) zero_lt_one
  have hη : 0 < η := div_pos hmin (by positivity)
  have hSmall : E * (η + T * (η + η)) < min (ε / 2) 1 := by
    dsimp [η]
    have he : 0 < 4 * (E * (T + 1)) := by positivity
    field_simp [he.ne']
    nlinarith [mul_pos hE hmin, mul_nonneg hT (mul_nonneg hE.le hmin.le)]
  obtain ⟨σ, hσ, hMod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hF) η hη
  obtain ⟨γ, hγ, hGridMod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hz) (ε / 2) (half_pos hε)
  let δ := min 1 (η / (2 * β ^ 2))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hDef := (tendsto_inv_atTop_zero.const_mul C₁).eventually
    (gt_mem_nhds (show C₁ * 0 < η / 2 by simpa using half_pos hη))
  have hInv := tendsto_inv_atTop_zero (𝕜 := ℝ)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hτ.eventually (le_mem_nhds hlr),
    hInit.eventually (ge_mem_nhds hη), hEuler, hDef,
    Metric.tendstoUniformlyOn_iff.mp hSurv δ hδ,
    hInv.eventually (ge_mem_nhds (half_pos hσ)), hInv.eventually (gt_mem_nhds hγ)]
    with N hN hτN h0 hEl hDefN hSN hσN hγN
  have hεN : 0 < N⁻¹ := inv_pos.mpr hN
  have hgen {t : ℝ} (ht : t ∈ Icc u v) : n₀ N ≤ ⌊N * t⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (hru.le.trans ht.1) hN.le)
  have hn : n₀ N ≤ n₁ N := hgen ⟨huv, le_rfl⟩
  have hmesh_eq (j : ℕ) : mesh N j = ((n₀ N + j : ℕ) : ℝ) / N := by
    simp only [mesh, τ, Nat.cast_add, div_eq_mul_inv, add_mul]
  have hEnd : mesh N (steps N) ≤ v := by
    rw [hmesh_eq, show n₀ N + steps N = n₁ N by dsimp [steps]; omega]
    exact (div_le_iff₀ hN).2 (by
      rw [mul_comm]
      exact Nat.floor_le (mul_nonneg hN.le (hu.trans_le huv).le))
  have hmesh {j : ℕ} (hj : j ≤ steps N) : mesh N j ∈ Icc l v := by
    refine ⟨hτN.trans (le_add_of_nonneg_right (by positivity)), ?_⟩
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hεN.le) _).trans hEnd
  have hDef' : C₁ / N ≤ η / 2 := by simpa only [div_eq_mul_inv] using hDefN.le
  have hStep (j : ℕ) (hj : j < steps N) (htube : ‖y N j - z (mesh N j)‖ ≤ 1) :
      ‖y N (j + 1) - y N j - N⁻¹ • F (mesh N j) (y N j)‖ ≤ N⁻¹ * η := by
    let t := mesh N j
    have ht : t ∈ Icc l v := hmesh hj.le
    have hgrid : ⌊N * t⌋₊ = n₀ N + j := by
      dsimp only [t]
      rw [hmesh_eq, show N * (↑(n₀ N + j) / N) = (↑(n₀ N + j) : ℝ) by field_simp,
        Nat.floor_natCast]
    let q := N ^ 2 * survival m Y (dualParameter m Y N) (n₀ N + j)
    have hQerr : ‖q - Q t‖ < δ := by
      have h := hSN t ht
      rw [dist_comm, Real.dist_eq, hgrid] at h
      simpa only [Real.norm_eq_abs] using h
    have hq : ‖q‖ ≤ B := by
      have hbnd := (hB₀ t ht).trans (le_max_left B₀ 0)
      calc
        ‖q‖ = ‖(q - Q t) + Q t‖ := by rw [sub_add_cancel]
        _ ≤ ‖q - Q t‖ + ‖Q t‖ := norm_add_le _ _
        _ ≤ 1 + max B₀ 0 := add_le_add (hQerr.le.trans (min_le_left _ _)) hbnd
        _ = B := add_comm _ _
    have hy := (hEl (n₀ N + j) (hTube ht htube) hq).trans hDef'
    have hforcing : ‖β ^ 2 * q - A t‖ ≤ η / 2 := by
      have hβQ : β ^ 2 * Q t = A t := by dsimp [Q]; field_simp
      rw [← hβQ, ← mul_sub, norm_mul, Real.norm_of_nonneg (sq_nonneg β)]
      exact (mul_le_mul_of_nonneg_left (hQerr.le.trans (min_le_right _ _)) (sq_nonneg β)).trans_eq
        (by field_simp)
    have he : N * (y N (j + 1) - y N j) - F t (y N j) =
        (N * (y N (j + 1) - y N j) - (y N j ^ 2 / 2 - a * y N j - β ^ 2 * q)) -
        (β ^ 2 * q - A t) := by dsimp [F]; ring
    have hy' : ‖N * (y N (j + 1) - y N j) - F t (y N j)‖ ≤ η := by
      rw [he]
      exact (norm_sub_le _ _).trans (by
        have hyy : ‖N * (y N (j + 1) - y N j) -
            (y N j ^ 2 / 2 - a * y N j - β ^ 2 * q)‖ ≤ η / 2 := by
          simpa only [y, Nat.add_assoc] using hy
        linarith only [hyy, hforcing])
    rw [smul_eq_mul, show y N (j + 1) - y N j - N⁻¹ * F t (y N j) =
      N⁻¹ * (N * (y N (j + 1) - y N j) - F t (y N j)) by field_simp,
      norm_mul, Real.norm_of_nonneg hεN.le]
    exact mul_le_mul_of_nonneg_left hy' hεN.le
  have hZ (j : ℕ) (hj : j < steps N) :
      ‖z (mesh N (j + 1)) - z (mesh N j) - N⁻¹ • F (mesh N j) (z (mesh N j))‖ ≤ N⁻¹ * η := by
    have he : mesh N (j + 1) = mesh N j + N⁻¹ := by simp only [mesh, Nat.cast_succ]; ring
    rw [he]
    exact reference_step_defect hDeriv (fun s hs s' hs' hss' => by
      rw [← dist_eq_norm]
      exact (hMod s hs s' hs' (by rw [Real.dist_eq]; exact hss'.trans_lt (half_lt_self hσ))).le)
      hεN.le hσN (hmesh hj.le).1 (he ▸ (hmesh hj).2)
  have hLen : (steps N : ℝ) * N⁻¹ ≤ T := by
    dsimp [T]
    have h := hEnd
    dsimp [mesh] at h
    linarith only [h, hτN]
  have hBound : Real.exp (K * ((steps N : ℝ) * N⁻¹)) *
      (η + (steps N : ℝ) * N⁻¹ * (η + η)) ≤ E * (η + T * (η + η)) := by
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hLen hK))
      (by linarith only [mul_le_mul_of_nonneg_right hLen (add_nonneg hη.le hη.le)])
      (by positivity) hE.le
  have hStop := stopped_euler hεN hK hη.le hη.le
    (fun j hj => by simpa only [mesh, Nat.cast_succ] using hZ j hj)
    (fun j hj x hx => hLip (hmesh hj.le) hx) hStep (by simpa using h0)
    (hBound.trans_lt (hSmall.trans_le (min_le_right _ _)))
  intro t ht
  let j := ⌊N * t⌋₊ - n₀ N
  have hj : j ≤ steps N :=
    Nat.sub_le_sub_right (Nat.floor_mono (mul_le_mul_of_nonneg_left ht.2 hN.le)) _
  have hsite : n₀ N + j = ⌊N * t⌋₊ := by dsimp [j]; have := hgen ht; omega
  have hgap : dist (mesh N j) t ≤ N⁻¹ := by
    rw [hmesh_eq, hsite, Real.dist_eq, show (↑⌊N * t⌋₊ / N : ℝ) - t =
      (↑⌊N * t⌋₊ - N * t) / N by field_simp, abs_div, abs_of_pos hN, ← one_div]
    exact div_le_div_of_nonneg_right
      (Nat.abs_floor_sub_le (mul_nonneg hN.le (hu.trans_le ht.1).le)) hN.le
  have hgridZ := hGridMod _ (hmesh hj) _ ⟨hlu.le.trans ht.1, ht.2⟩ (hgap.trans_lt hγN)
  have hstopZ : dist (z (mesh N j)) (y N j) < ε / 2 := by
    rw [dist_comm, dist_eq_norm]
    exact (hStop j hj).trans_lt (hBound.trans_lt (hSmall.trans_le (min_le_left _ _)))
  change dist (z t) (dualScalar m Y a N ⌊N * t⌋₊) < ε
  rw [← hsite]
  exact (dist_triangle (z t) (z (mesh N j)) (y N j)).trans_lt (by
    rw [dist_comm (z t)]
    linarith only [hgridZ, hstopZ])

/-- The subcritical scalar transform converges locally uniformly before its pole. -/
theorem dual_scalar_locally_uniform {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {s₀ a : ℝ} (hms : (m : ℝ) < s₀)
    (hY : Summable fun k : ℕ => s₀ ^ k * (Y k).toReal) (ha : 0 < a) :
    TendstoLocallyUniformlyOn (fun (N : ℝ) (t : ℝ) => dualScalar m Y a N ⌊N * t⌋₊)
      (dualReference (kappa m Y) a) atTop (dualTimeDomain (kappa m Y) a) := by
  let κ := kappa m Y
  have hOpen : IsOpen (dualTimeDomain κ a) := by
    rw [show dualTimeDomain κ a = Ioi 0 ∩ (dualSlope κ) ⁻¹' Ioi a from rfl]
    exact ContinuousOn.isOpen_inter_preimage
      (fun t ht => (dualSlope_hasDerivAt (κ := κ) ht).continuousAt.continuousWithinAt)
      isOpen_Ioi isOpen_Ioi
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hOpen]
  intro L hsub hL
  by_cases hne : L.Nonempty
  · obtain ⟨u, hu, hmin⟩ := hL.exists_isMinOn hne (f := id) continuousOn_id
    obtain ⟨v, hv, hmax⟩ := hL.exists_isMaxOn hne (f := id) continuousOn_id
    exact (dual_scalar_uniformOn_Icc hh hms hY ha (hsub hu).1 (hmin hv) (hsub hv)).mono
      (fun t ht => ⟨hmin ht, hmax ht⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact tendstoUniformlyOn_empty


end

end DerridaRetaux
