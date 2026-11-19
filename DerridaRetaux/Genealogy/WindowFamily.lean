module

public import DerridaRetaux.Window.Continuation
public import DerridaRetaux.Genealogy.Terminal
public import DerridaRetaux.Genealogy.CellSystem
public import DerridaRetaux.Genealogy.LocalLimitInterface
public import DerridaRetaux.Model.Moments
public import DerridaRetaux.Model.FiniteTree

/-! The signed Derrida–Retaux window as a local-limit family for genealogical transfer. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace DerridaRetaux

variable {m : ℕ} {Y : PMF ℕ} {N ℓ : ℕ → ℝ} {lam h : ℝ}

local notation "c" => kappa m Y ^ 2 * lam
local notation "p" => fun i => criticalParameter m Y + ℓ i / N i ^ 2
local notation "H" => fun i => ⌊N i * h⌋₊

private theorem window_uniform_of_moving {α : Type*} [TopologicalSpace α]
    {D : Set α} {F : ℕ → α → ℝ} {P : α → ℝ}
    (hD : IsCompact D) (hP : ContinuousOn P D)
    (hmoving : ∀ z ∈ D, Tendsto (fun q : ℕ × α => F q.1 q.2)
      (atTop ×ˢ 𝓝[D] z) (𝓝 (P z))) :
    TendstoUniformlyOn F P atTop D := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hD).mp
  rw [tendstoLocallyUniformlyOn_iff_filter]
  intro z hz
  apply Metric.tendstoUniformlyOnFilter_iff.mpr
  have hDiff := ((hP z hz).tendsto.comp (tendsto_snd (f := atTop))).sub (hmoving z hz)
  have hAbs := hDiff.abs
  simp only [sub_self, abs_zero] at hAbs
  intro ε hε
  simpa only [Real.dist_eq, Function.comp_apply] using hAbs.eventually (gt_mem_nhds hε)

private theorem window_grid_time {s h η : ℝ} (hs : 0 < s) (hh : 0 < h) {n : ℕ}
    (hn : η * s ≤ n) (hnh : n ≤ ⌊s * h⌋₊) : (n : ℝ) / s ∈ Icc η h :=
  ⟨(le_div_iff₀ hs).2 hn, (div_le_iff₀ hs).2 (by
    simpa only [mul_comm h s] using (Nat.cast_le.mpr hnh).trans
      (Nat.floor_le (mul_nonneg hs.le hh.le)))⟩

private theorem window_grid_site {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 1 ≤ k) :
    1 + ⌊s * max 0 ((k : ℝ) / s - s⁻¹)⌋₊ = k := by
  have he : (k : ℝ) / s - s⁻¹ = ((k - 1 : ℕ) : ℝ) / s := by
    rw [Nat.cast_sub hk, Nat.cast_one, sub_div, one_div]
  rw [he, max_eq_right (div_nonneg (Nat.cast_nonneg _) hs.le),
    mul_div_cancel₀ _ hs.ne', Nat.floor_natCast, Nat.add_comm, Nat.sub_add_cancel hk]

/-- The signed window gives the uniform coefficient half of the local-limit interface. -/
theorem window_coefficients_give_LocalLimitFamily (hs : StandingHyp m Y)
    (hN : Tendsto N atTop atTop) (hℓ : Tendsto ℓ atTop (𝓝 lam)) (hh : Admissible c h)
    {η R ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ n k : ℕ, η * N i ≤ n → n ≤ H i →
      1 ≤ k → (k : ℝ) ≤ R * N i →
      |N i ^ 2 * recursionCoeff m (initLaw Y (p i)) n k -
        profile c (n / N i) (k / N i)| ≤ ε := by
  let D : Set (ℝ × ℝ) := Icc η h ×ˢ Icc 0 R
  let F (i : ℕ) (z : ℝ × ℝ) := N i ^ 2 * coeff m Y (p i)
    ⌊N i * z.1⌋₊ (1 + ⌊N i * max 0 (z.2 - (N i)⁻¹)⌋₊)
  let P (z : ℝ × ℝ) := profile c z.1 z.2
  have hu : TendstoUniformlyOn F P atTop D := by
    apply window_uniform_of_moving (isCompact_Icc.prod isCompact_Icc)
      ((Genealogy.transferProfile_signed hh).continuousOn.mono
        (fun _ hz => ⟨⟨hη.trans_le hz.1.1, hz.1.2⟩, hz.2.1⟩))
    intro z hz
    let l : Filter (ℕ × (ℝ × ℝ)) := atTop ×ˢ 𝓝[D] z
    have : NeBot (𝓝[D] z) := nhdsWithin_neBot_of_mem hz
    have hNi : Tendsto (N ∘ Prod.fst) l atTop := hN.comp tendsto_fst
    have hz' : Tendsto Prod.snd l (𝓝 z) := tendsto_snd.mono_right nhdsWithin_le_nhds
    have ht := continuous_fst.continuousAt.tendsto.comp hz'
    have hx := (continuous_snd.continuousAt.tendsto.comp hz').sub
      (tendsto_inv_atTop_zero.comp hNi)
    have hx0 : 0 ≤ z.2 := hz.2.1
    have hx' : Tendsto (fun q : ℕ × (ℝ × ℝ) => max 0 (q.2.2 - (N q.1)⁻¹)) l
        (𝓝 z.2) := by
      simpa only [Function.comp_apply, sub_zero, max_eq_right hx0] using
        (tendsto_const_nhds (x := (0 : ℝ))).max hx
    exact signed_local_limit_moving hs hNi (hℓ.comp tendsto_fst) ht hx'
      (Genealogy.admissible_of_mem_Ioc hh ⟨hη.trans_le hz.1.1, hz.1.2⟩) hx0
      (Eventually.of_forall fun _ => le_max_left _ _)
  filter_upwards [hN.eventually (eventually_gt_atTop (0 : ℝ)),
    Metric.tendstoUniformlyOn_iff.mp hu ε hε] with i hi hU n k hn hn' hk hk'
  have hz : ((n : ℝ) / N i, (k : ℝ) / N i) ∈ D :=
    ⟨window_grid_time hi hh.1 hn hn',
      ⟨div_nonneg (Nat.cast_nonneg _) hi.le, (div_le_iff₀ hi).2 hk'⟩⟩
  have he := hU _ hz
  rw [Real.dist_eq, abs_sub_comm] at he
  simpa only [F, P, mul_div_cancel₀ _ hi.ne', Nat.floor_natCast, window_grid_site hi hk,
    recursionCoeff_initLaw] using he.le

/-- The zero masses of the signed window converge to one uniformly on each interior time grid. -/
theorem window_survival_gives_zero_to_one (hs : StandingHyp m Y)
    (hN : Tendsto N atTop atTop) (hℓ : Tendsto ℓ atTop (𝓝 lam)) (hh : Admissible c h)
    {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ n : ℕ, η * N i ≤ n → n ≤ H i →
      |recursionZero m (initLaw Y (p i)) n - 1| ≤ ε := by
  let D := Icc η h
  let F (i : ℕ) (t : ℝ) := survival m Y (p i) ⌊N i * t⌋₊
  have hu : TendstoUniformlyOn F (fun _ => 0) atTop D := by
    apply window_uniform_of_moving isCompact_Icc continuousOn_const
    intro t ht
    let l : Filter (ℕ × ℝ) := atTop ×ˢ 𝓝[D] t
    have : NeBot (𝓝[D] t) := nhdsWithin_neBot_of_mem ht
    have hNi : Tendsto (N ∘ Prod.fst) l atTop := hN.comp tendsto_fst
    have ht' : Tendsto Prod.snd l (𝓝 t) := tendsto_snd.mono_right nhdsWithin_le_nhds
    have hS := (signed_ordinary_limits_moving hs hNi (hℓ.comp tendsto_fst) ht'
      (Genealogy.admissible_of_mem_Ioc hh ⟨hη.trans_le ht.1, ht.2⟩)).1
    have hLim := ((tendsto_inv_atTop_zero.comp hNi).pow 2).mul hS
    simp only [zero_pow (by decide : 2 ≠ 0), zero_mul] at hLim
    refine hLim.congr' ?_
    filter_upwards [hNi.eventually (eventually_gt_atTop (0 : ℝ))] with q hq
    change 0 < N q.1 at hq
    change (N q.1)⁻¹ ^ 2 * (N q.1 ^ 2 * F q.1 q.2) = _
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hq.ne', one_pow, one_mul]
  filter_upwards [hN.eventually (eventually_gt_atTop (0 : ℝ)),
    Metric.tendstoUniformlyOn_iff.mp hu ε hε] with i hi hU n hn hn'
  have he := hU _ (window_grid_time hi hh.1 hn hn')
  simpa only [Real.dist_eq, F, mul_div_cancel₀ _ hi.ne', Nat.floor_natCast, survival, zero_sub,
    neg_sub, recursionZero_initLaw] using he.le

/-- The signed window has the actual initial laws `initLaw Y (p_c + ℓᵢ/Nᵢ²)` in each row. -/
def window_LocalLimitFamily (hs : StandingHyp m Y)
    (hN : Tendsto N atTop atTop) (hℓ : Tendsto ℓ atTop (𝓝 lam)) (hh : Admissible c h) :
    LocalLimitFamily m h (profile c) where
  scale := N
  init i := initLaw Y (p i)
  two_le := hs.two_le
  h_pos := hh.1
  tendsto_scale := hN
  profile_pos := (Genealogy.transferProfile_signed hh).pos
  profile_continuousOn := (Genealogy.transferProfile_signed hh).continuousOn
  coeff_tendsto _ hη _ _ hε := window_coefficients_give_LocalLimitFamily hs hN hℓ hh hη hε
  zero_tendsto _ hη _ hε := window_survival_gives_zero_to_one hs hN hℓ hh hη hε

/-- Survival at the window horizon has positive probability eventually. -/
theorem window_survival_eventually_pos (hs : StandingHyp m Y)
    (hN : Tendsto N atTop atTop) (hℓ : Tendsto ℓ atTop (𝓝 lam)) (hh : Admissible c h) :
    ∀ᶠ i in atTop, 0 < survival m Y (p i) (H i) := by
  have hm : (1 : ℝ) < m := by exact_mod_cast (show 1 < m from hs.two_le)
  have hu := signedSine_pos_of_admissible hh
  have hS := (signed_ordinary_limits_moving hs hN hℓ tendsto_const_nhds hh).1
  filter_upwards [hS.eventually (lt_mem_nhds (show
    0 < 4 / (((m : ℝ) - 1) ^ 2 * signedSine c h ^ 2) by positivity))] with i hi
  exact pos_of_mul_pos_right hi (sq_nonneg (N i))

/-- Exact positive roots with a finite scaled limit, including zero, and survival
are eventually valid conditioning events in the signed window. -/
theorem window_LocalLimitFamily_and_root_positivity (hs : StandingHyp m Y)
    (hN : Tendsto N atTop atTop) (hℓ : Tendsto ℓ atTop (𝓝 lam)) (hh : Admissible c h)
    {k : ℕ → ℕ} {x : ℝ} (hx : 0 ≤ x) (hk : ∀ᶠ i in atTop, 1 ≤ k i)
    (hkx : Tendsto (fun i => (k i : ℝ) / N i) atTop (𝓝 x)) :
    ∀ᶠ i in atTop, 0 < prob m Y (p i) (H i) (k i) ∧ 0 < survival m Y (p i) (H i) := by
  have hx' : Tendsto (fun i => max 0 ((k i : ℝ) / N i - (N i)⁻¹)) atTop (𝓝 x) := by
    simpa only [Function.comp_apply, sub_zero, max_eq_right hx] using
      (tendsto_const_nhds (x := (0 : ℝ))).max (hkx.sub (tendsto_inv_atTop_zero.comp hN))
  have hlim := signed_local_limit_moving hs hN hℓ tendsto_const_nhds hx' hh hx
    (Eventually.of_forall fun _ => le_max_left _ _)
  have hm : (1 : ℝ) < m := by exact_mod_cast (show 1 < m from hs.two_le)
  filter_upwards [hlim.eventually (lt_mem_nhds (profile_pos_of_admissible hh x)),
    hN.eventually (eventually_gt_atTop (0 : ℝ)), hk, window_survival_eventually_pos hs hN hℓ hh]
    with i hi hNi hki hsurv
  change 0 < N i ^ 2 * coeff m Y (p i) (H i)
    (1 + ⌊N i * max 0 ((k i : ℝ) / N i - (N i)⁻¹)⌋₊) at hi
  rw [window_grid_site hNi hki, coeff] at hi
  exact ⟨pos_of_mul_pos_right (pos_of_mul_pos_right hi (sq_nonneg _))
    (by positivity), hsurv⟩

private theorem window_parameter_eventually_mem (hs : StandingHyp m Y)
    (hN : Tendsto N atTop atTop) (hℓ : Tendsto ℓ atTop (𝓝 lam)) :
    ∀ᶠ i in atTop, p i ∈ Icc (0 : ℝ) 1 := by
  have hp := (hℓ.mul ((tendsto_inv_atTop_zero.comp hN).pow 2)).const_add
    (criticalParameter m Y)
  simp only [Function.comp_apply, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hp
  exact (hp.eventually (Ioo_mem_nhds (criticalParameter_pos hs) hs.criticalParameter_lt_one)).mono
    fun i hi => Ioo_subset_Icc_self (by simpa only [mem_Ioo, div_eq_mul_inv, inv_pow] using hi)

/-- Law of the root mass at generation `n`, conditioned on survival. -/
def survivalRootMeasure (m : ℕ) (Y : PMF ℕ) (q : ℝ) (n : ℕ) : Measure ℕ :=
  ProbabilityTheory.cond (law m Y q n).toMeasure (Ioi 0)

private theorem window_survival_measure (m : ℕ) (Y : PMF ℕ) (q : ℝ) (n : ℕ) :
    ((law m Y q n).toMeasure (Ioi 0)).toReal = survival m Y q n := by
  rw [show Ioi (0 : ℕ) = ({0}ᶜ) by ext k; simp [Nat.pos_iff_ne_zero]]
  rw [measure_compl (MeasurableSet.singleton 0) (by simp),
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton 0),
    measure_univ, ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) (by simp)]
  rfl

private theorem window_conditional_mean_eq (hs : StandingHyp m Y) {q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    Integrable (fun k : ℕ => (k : ℝ)) (survivalRootMeasure m Y q n) ∧
      (∫ k : ℕ, (k : ℝ) ∂survivalRootMeasure m Y q n) =
        mean m Y q n / survival m Y q n := by
  let μ := (law m Y q n).toMeasure
  have hsum : Summable (pmfMeanTerm (law m Y q n)) := summable_mean hs hq.1 hq.2 n
  have hi : Integrable (fun k : ℕ => (k : ℝ)) μ :=
    (integrable_natCast_pmf_iff _).2 hsum
  have hmain : (∫ k : ℕ, (k : ℝ) ∂μ) = mean m Y q n :=
    integral_natCast_pmf _ hsum
  have he : (Ioi (0 : ℕ)).indicator (fun k : ℕ => (k : ℝ)) = fun k : ℕ => (k : ℝ) := by
    funext k
    cases k <;> simp
  constructor
  · change Integrable _ ((μ (Ioi 0))⁻¹ • μ.restrict (Ioi 0))
    by_cases hz : μ (Ioi 0) = 0
    · simp [hz, Measure.restrict_eq_zero.mpr hz]
    · exact (hi.mono_measure Measure.restrict_le_self).smul_measure (ENNReal.inv_ne_top.mpr hz)
  · change (∫ k : ℕ, (k : ℝ) ∂(μ (Ioi 0))⁻¹ • μ.restrict (Ioi 0)) = _
    rw [integral_smul_measure, ← integral_indicator measurableSet_Ioi, he, hmain,
      ENNReal.toReal_inv, window_survival_measure]
    rw [smul_eq_mul, div_eq_inv_mul]

/-- The expected root mass under survival converges to `m / (m - 1)`. -/
theorem critical_conditional_mean_limit (hs : StandingHyp m Y)
    (hN : Tendsto N atTop atTop) (hℓ : Tendsto ℓ atTop (𝓝 lam)) (hh : Admissible c h) :
    Tendsto (fun i => ∫ k : ℕ, (k : ℝ) ∂survivalRootMeasure m Y (p i) (H i))
      atTop (𝓝 ((m : ℝ) / ((m : ℝ) - 1))) := by
  obtain ⟨hS, hM⟩ := signed_ordinary_limits_moving hs hN hℓ tendsto_const_nhds hh
  let β := (m : ℝ) - 1
  have hβ : 0 < β := sub_pos.mpr (by exact_mod_cast (show 1 < m from hs.two_le))
  have hu := signedSine_pos_of_admissible hh
  have hQ := hM.div hS (show 4 / (β ^ 2 * signedSine c h ^ 2) ≠ 0 by positivity)
  have he : (4 * (m : ℝ) / (β ^ 3 * signedSine c h ^ 2)) /
      (4 / (β ^ 2 * signedSine c h ^ 2)) = (m : ℝ) / β := by
    field_simp
  change Tendsto _ _ (𝓝 ((m : ℝ) / β))
  rw [← he]
  refine hQ.congr' ?_
  filter_upwards [window_parameter_eventually_mem hs hN hℓ,
    hN.eventually (eventually_gt_atTop (0 : ℝ))] with i hpi hi
  rw [(window_conditional_mean_eq hs hpi (H i)).2]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hi.ne')

/-- Under the survival-conditioned root measure, the rescaled mass converges in probability
to zero along the window scales. -/
theorem critical_small_root_under_survival (hs : StandingHyp m Y)
    (hN : Tendsto N atTop atTop) (hℓ : Tendsto ℓ atTop (𝓝 lam)) (hh : Admissible c h)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun i => (survivalRootMeasure m Y (p i) (H i)).real
      {k : ℕ | δ ≤ (k : ℝ) / N i}) atTop (𝓝 0) := by
  have hlim := ((critical_conditional_mean_limit hs hN hℓ hh).mul
    (tendsto_inv_atTop_zero.comp hN)).const_mul δ⁻¹
  simp only [mul_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) _ hlim
  filter_upwards [window_parameter_eventually_mem hs hN hℓ,
    hN.eventually (eventually_gt_atTop (0 : ℝ))] with i hpi hi
  let μ := survivalRootMeasure m Y (p i) (H i)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Eventually.of_forall (fun k : ℕ => Nat.cast_nonneg (α := ℝ) k))
    (window_conditional_mean_eq hs hpi (H i)).1 (δ * N i)
  have hset : {k : ℕ | δ ≤ (k : ℝ) / N i} = {k : ℕ | δ * N i ≤ (k : ℝ)} := by
    ext k
    exact le_div_iff₀ hi
  rw [hset]
  calc
    μ.real {k : ℕ | δ * N i ≤ (k : ℝ)} ≤ (∫ k : ℕ, (k : ℝ) ∂μ) / (δ * N i) :=
      (le_div_iff₀ (mul_pos hδ hi)).2 (by rwa [mul_comm])
    _ = _ := by
      change _ = δ⁻¹ * ((∫ k : ℕ, (k : ℝ) ∂μ) * (N i)⁻¹)
      rw [div_eq_mul_inv, mul_inv_rev]
      ring

namespace Genealogy

open TransferProfile

/-- On the common seed space, the signed window's general sample is the public continuum
sample driven by the two retained uniforms, including at root mass zero. -/
theorem signed_limit_is_public_continuum (hh : Admissible c h) {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ ω ∂generalSeedMeasure,
      (generalExperiment h (profile c) x).sample ω = (continuum c h x).sample ω.1 := by
  filter_upwards [generalCells_ae_eq_limitCells hh hx] with ω hω
  exact congrArg (fun cells : Word → Option Cell => (⟨cells, none⟩ : SampleTree)) hω

/-- The signed window has a constant split kernel on each parent-mass interval. -/
theorem signed_window_kernel_uniform (hh : Admissible c h) {s z y : ℝ} (hs : s ∈ Ico 0 h) :
    TransferProfile.theta h (profile c) s z y = 2 / signedSine c (h - s) ^ 2 := by
  simpa only [add_zero, zero_add] using
    shifted_profile_kernel_uniform (a := 0) (z := z) (y := y) le_rfl
      (by rwa [zero_add]) hs

/-- The public cells, restricted to births and divisions through `T`, with first-daughter
mass read from the public proportional split. -/
def publicWindowTruncatedSkeleton (d h x T : ℝ) (ω : Seeds) (u : Word) :
    ReducedCellEvent × ReducedCellEvent :=
  let cell := (continuum d h x).sample ω |>.cells u
  (cell.elim (.inr PUnit.unit) fun v =>
      if v.birth ≤ T then .inl (v.birth, v.mass) else .inr PUnit.unit,
   cell.elim (.inr PUnit.unit) fun v =>
      v.division.elim (.inr PUnit.unit) fun t =>
        if t ≤ T then .inl (t, (ω (u, true) : ℝ) * (v.mass + t - v.birth))
        else .inr PUnit.unit)

private theorem window_skeleton_ae_eq (hh : Admissible c h) {x T : ℝ}
    (hx : 0 ≤ x) (hT : 0 ≤ T) :
    (truncatedSkeletonFromEvents x ∘ generalGenerationEvents h (profile c) x T)
      =ᵐ[generalSeedMeasure] publicWindowTruncatedSkeleton c h x T ∘ Prod.fst := by
  filter_upwards [generalCells_ae_eq_limitCells hh hx, ae_general_interior] with ω hcells hω
  funext u
  change truncatedSkeletonFromEvents x (generalGenerationEvents h (profile c) x T ω) u =
    publicWindowTruncatedSkeleton c h x T ω.1 u
  rw [truncatedSkeletonFromEvents_eq_generalCells (transferProfile_signed hh) hx hT]
  simp only [publicWindowTruncatedSkeleton, continuum, ← hcells, cellReducedEvent]
  cases hv : generalCells h (profile c) x ω u with
  | none => rfl
  | some v =>
    cases hd : v.division with
    | none => simp only [Option.elim_some, hd, Option.elim_none]
    | some t =>
      have hvalid := generalCells_valid hh.1 hx (profile c) ω u v hv
      have ht := hvalid.2.2.2 t hd
      have htime := admissible_of_mem_Ioc hh
        ⟨sub_pos.mpr ht.2, sub_le_self _ (hvalid.1.trans ht.1)⟩
      have hy : 0 ≤ v.mass + t - v.birth := by linarith [hvalid.2.2.1, ht.1]
      simp only [Option.elim_some, hd, splitQuantile_signed_nonneg htime hy (hω u true).1
        (hω u true).2]

private theorem window_map_public_seeds {B : Type*} [MeasurableSpace B] (g : Seeds → B) :
    generalSeedMeasure.map (g ∘ Prod.fst) = seedMeasure.map g := by
  by_cases hg : AEMeasurable g seedMeasure
  · have hg' : AEMeasurable g (generalSeedMeasure.map Prod.fst) := by
      rw [map_fst_generalSeedMeasure]
      exact hg
    rw [← hg'.map_map_of_aemeasurable measurePreserving_fst.aemeasurable,
      map_fst_generalSeedMeasure]
  · have hcomp : ¬ AEMeasurable (g ∘ Prod.fst) generalSeedMeasure := by
      intro ha
      have hswap : ∀ᵐ ω ∂seedMeasure.prod seedMeasure, g ω.2 = ha.mk (g ∘ Prod.fst) (ω.2, ω.1) := by
        have hs := Measure.measurePreserving_swap (μ := seedMeasure) (ν := seedMeasure)
        exact hs.quasiMeasurePreserving.ae ha.ae_eq_mk
      obtain ⟨v, hv⟩ := (Measure.ae_ae_of_ae_prod hswap).exists
      exact hg ⟨fun u => ha.mk (g ∘ Prod.fst) (u, v),
        ha.measurable_mk.comp measurable_prodMk_right, hv⟩
    rw [Measure.map_of_not_aemeasurable_of_ne_zero hcomp (NeZero.ne _),
      Measure.map_of_not_aemeasurable_of_ne_zero hg (NeZero.ne _)]

/-- The generation recursion of the limiting cell system uniquely determines the law of the public truncated skeleton. -/
theorem signed_window_truncated_skeleton_law_unique (hh : Admissible c h) {x T : ℝ}
    (hx : 0 ≤ x) (hT : 0 ≤ T)
    (ν : Measure (∀ q, GenerationLabel q → ReducedCellEvent)) [IsProbabilityMeasure ν]
    (hν : ∀ q, ν.map (generationPrefix (q + 1)) =
      truncatedGenerationStep h (profile c) x T q (ν.map (generationPrefix q))) :
    ν.map (truncatedSkeletonFromEvents x) =
      (continuum c h x).measure.map (publicWindowTruncatedSkeleton c h x T) := by
  rw [generalTruncatedSkeleton_law_unique (transferProfile_signed hh) hx hT ν hν,
    Measure.map_congr (window_skeleton_ae_eq hh hx hT)]
  exact window_map_public_seeds _

end Genealogy
end DerridaRetaux
