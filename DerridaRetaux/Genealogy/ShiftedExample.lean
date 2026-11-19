module

public import DerridaRetaux.Genealogy.Terminal
public import DerridaRetaux.Genealogy.LocalLimitInterface
public import DerridaRetaux.Window.Continuation

/-! The triangular family obtained by starting each row at a positive critical time. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace DerridaRetaux

/-- Shifting the initial law adds the same shift to every generation. -/
theorem shifted_recursion_law (m : ℕ) (Y : PMF ℕ) (a N : ℝ) (n : ℕ) :
    recursionLaw m (law m Y (criticalParameter m Y) ⌊N * a⌋₊) n =
      law m Y (criticalParameter m Y) (n + ⌊N * a⌋₊) := by
  simp only [recursionLaw, law, Function.iterate_add_apply]

private theorem critical_admissible {t : ℝ} (ht : 0 < t) : Admissible 0 t :=
  ⟨ht, Or.inl le_rfl⟩

private theorem critical_profile_eq (t x : ℝ) :
    profile 0 t x = 4 / t ^ 2 * Real.exp (-2 * (1 / t) * x) := by
  simp [profile, signedSine_zero, signedCos_zero]

/-- The shifted profile is positive and continuous even at time zero. -/
theorem shifted_profile_continuity_positivity {a : ℝ} (ha : 0 < a) :
    (∀ t ≥ 0, ∀ x, 0 < profile 0 (t + a) x) ∧
      ContinuousOn (Function.uncurry (fun t => profile 0 (t + a))) (Ici 0 ×ˢ (Ici 0)) := by
  refine ⟨fun t ht x => profile_pos_of_admissible (critical_admissible (by linarith)) x, ?_⟩
  intro p hp
  have ht : p.1 + a ≠ 0 := (add_pos_of_nonneg_of_pos hp.1 ha).ne'
  change ContinuousWithinAt (fun q : ℝ × ℝ => profile 0 (q.1 + a) q.2) _ p
  simp only [critical_profile_eq]
  have ht' : ContinuousWithinAt (fun q : ℝ × ℝ => q.1 + a) (Ici 0 ×ˢ Ici 0) p :=
    (continuous_fst.add continuous_const).continuousWithinAt
  exact (continuousWithinAt_const.div (ht'.pow 2) (pow_ne_zero _ ht)).mul
    ((((continuousWithinAt_const.div ht' ht).const_mul (-2)).mul
      continuous_snd.continuousWithinAt).rexp)

private theorem uniform_of_moving {ι α : Type*} [TopologicalSpace α]
    {l : Filter ι} {D : Set α} {F : ι → α → ℝ} {P : α → ℝ}
    (hD : IsCompact D) (hP : ContinuousOn P D)
    (h : ∀ z ∈ D, Tendsto (fun q : ι × α => F q.1 q.2) (l ×ˢ 𝓝[D] z) (𝓝 (P z))) :
    TendstoUniformlyOn F P l D := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hD).mp
  rw [tendstoLocallyUniformlyOn_iff_filter]
  intro z hz
  apply Metric.tendstoUniformlyOnFilter_iff.mpr
  have hDiff := ((hP z hz).tendsto.comp (tendsto_snd (f := l))).sub (h z hz)
  have hAbs := hDiff.abs
  simp only [sub_self, abs_zero] at hAbs
  intro ε hε
  simpa only [Real.dist_eq, Function.comp_apply] using hAbs.eventually (gt_mem_nhds hε)

private theorem tendsto_rounded_shift {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun N : ℝ => (⌊N * a⌋₊ : ℝ) / N) atTop (𝓝 a) := by
  have ho : Tendsto (fun N : ℝ => ((⌊N * a⌋₊ : ℝ) / N - a)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun N : ℝ => N⁻¹)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
      have he : (⌊N * a⌋₊ : ℝ) / N - a = ((⌊N * a⌋₊ : ℝ) - N * a) / N := by
        field_simp
      rw [Real.norm_eq_abs, he, abs_div, abs_of_pos hN, ← one_div]
      exact div_le_div_of_nonneg_right (Nat.abs_floor_sub_le (mul_nonneg hN.le ha)) hN.le
    · exact tendsto_inv_atTop_zero
  simpa only [sub_add_cancel, zero_add] using ho.add tendsto_const_nhds (b := a)

private theorem shifted_time_floor {a N : ℝ} (hN : 0 < N) (n : ℕ) :
    ⌊N * ((n : ℝ) / N + (⌊N * a⌋₊ : ℝ) / N)⌋₊ = n + ⌊N * a⌋₊ := by
  rw [mul_add, mul_div_cancel₀ _ hN.ne', mul_div_cancel₀ _ hN.ne', ← Nat.cast_add,
    Nat.floor_natCast]

private theorem grid_mass_floor {N : ℝ} (hN : 0 < N) {k : ℕ} (hk : 1 ≤ k) :
    1 + ⌊N * max 0 ((k : ℝ) / N - N⁻¹)⌋₊ = k := by
  have he : (k : ℝ) / N - N⁻¹ = ((k - 1 : ℕ) : ℝ) / N := by
    rw [Nat.cast_sub hk, Nat.cast_one, sub_div, one_div]
  rw [he, max_eq_right (div_nonneg (Nat.cast_nonneg _) hN.le),
    mul_div_cancel₀ _ hN.ne', Nat.floor_natCast, Nat.add_comm, Nat.sub_add_cancel hk]

private theorem grid_time_mem {N h η : ℝ} (hN : 0 < N) (hη : 0 < η) {n : ℕ}
    (hn : η * N ≤ n) (hnh : n ≤ ⌊N * h⌋₊) : (n : ℝ) / N ∈ Icc η h := by
  have hn0 : 0 < n := by exact_mod_cast (mul_pos hη hN).trans_le hn
  have hh : 0 ≤ N * h := zero_le_one.trans (Nat.floor_pos.mp (hn0.trans_le hnh))
  refine ⟨(le_div_iff₀ hN).2 hn, (div_le_iff₀ hN).2 ?_⟩
  simpa only [mul_comm h N] using (Nat.cast_le.mpr hnh).trans (Nat.floor_le hh)

/-- The shifted critical coefficients converge uniformly over the time and mass grid. -/
theorem shifted_coefficient_llt {m : ℕ} {Y : PMF ℕ} (H : StandingHyp m Y)
    {a h η R ε : ℝ} (ha : 0 < a) (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ n k : ℕ, η * N ≤ n → n ≤ ⌊N * h⌋₊ →
      1 ≤ k → (k : ℝ) ≤ R * N →
      |N ^ 2 * recursionCoeff m (law m Y (criticalParameter m Y) ⌊N * a⌋₊) n k -
        profile 0 (n / N + a) (k / N)| ≤ ε := by
  let D : Set (ℝ × ℝ) := Icc η h ×ˢ Icc 0 R
  -- Off the grid, clipping the mass keeps the moving-window argument nonnegative.
  let F (N : ℝ) (z : ℝ × ℝ) :=
    N ^ 2 * coeff m Y (criticalParameter m Y)
      ⌊N * (z.1 + (⌊N * a⌋₊ : ℝ) / N)⌋₊ (1 + ⌊N * max 0 (z.2 - N⁻¹)⌋₊)
  let P (z : ℝ × ℝ) := profile 0 (z.1 + a) z.2
  have hP : ContinuousOn P D :=
    (shifted_profile_continuity_positivity ha).2.mono
      (fun _ hz => ⟨hη.le.trans hz.1.1, hz.2.1⟩)
  have hu : TendstoUniformlyOn F P atTop D := by
    apply uniform_of_moving (isCompact_Icc.prod isCompact_Icc) hP
    intro z hz
    let l : Filter (ℝ × (ℝ × ℝ)) := atTop ×ˢ 𝓝[D] z
    have : NeBot (𝓝[D] z) := nhdsWithin_neBot_of_mem hz
    have hN : Tendsto Prod.fst l atTop := tendsto_fst
    have hz' : Tendsto Prod.snd l (𝓝 z) := tendsto_snd.mono_right nhdsWithin_le_nhds
    have hT := (continuous_fst.continuousAt.tendsto.comp hz').add
      ((tendsto_rounded_shift ha.le).comp hN)
    have hX := (continuous_snd.continuousAt.tendsto.comp hz').sub
      (tendsto_inv_atTop_zero.comp hN)
    have hx : 0 ≤ z.2 := hz.2.1
    have hX' : Tendsto (fun q : ℝ × (ℝ × ℝ) => max 0 (q.2.2 - q.1⁻¹)) l (𝓝 z.2) := by
      simpa only [Function.comp_apply, sub_zero, max_eq_right hx] using (tendsto_const_nhds (x := (0 : ℝ))).max hX
    have ht : Admissible (kappa m Y ^ 2 * (0 : ℝ)) (z.1 + a) := by
      rw [mul_zero]
      exact critical_admissible (add_pos (hη.trans_le hz.1.1) ha)
    simpa only [F, P, mul_zero, zero_div, add_zero, Function.comp_apply] using
      signed_local_limit_moving H hN (tendsto_const_nhds (x := (0 : ℝ))) hT hX' ht hx
        (Eventually.of_forall fun _ => le_max_left _ _)
  filter_upwards [eventually_gt_atTop (0 : ℝ), Metric.tendstoUniformlyOn_iff.mp hu ε hε]
    with N hN hU n k hn hn' hk hk'
  have hz : ((n : ℝ) / N, (k : ℝ) / N) ∈ D :=
    ⟨grid_time_mem hN hη hn hn',
      ⟨div_nonneg (Nat.cast_nonneg _) hN.le, (div_le_iff₀ hN).2 hk'⟩⟩
  have he := hU _ hz
  rw [Real.dist_eq, abs_sub_comm] at he
  simpa only [F, P, shifted_time_floor hN, grid_mass_floor hN hk, recursionCoeff,
    shifted_recursion_law, coeff, prob] using he.le

/-- The zero mass converges to one uniformly over the shifted time grid. -/
theorem shifted_zero_llt {m : ℕ} {Y : PMF ℕ} (H : StandingHyp m Y)
    {a h η ε : ℝ} (ha : 0 < a) (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ n : ℕ, η * N ≤ n → n ≤ ⌊N * h⌋₊ →
      |recursionZero m (law m Y (criticalParameter m Y) ⌊N * a⌋₊) n - 1| ≤ ε := by
  let D := Icc η h
  let F (N t : ℝ) :=
    survival m Y (criticalParameter m Y) ⌊N * (t + (⌊N * a⌋₊ : ℝ) / N)⌋₊
  have hu : TendstoUniformlyOn F (fun _ => 0) atTop D := by
    apply uniform_of_moving isCompact_Icc continuousOn_const
    intro t ht
    let l : Filter (ℝ × ℝ) := atTop ×ˢ 𝓝[D] t
    have : NeBot (𝓝[D] t) := nhdsWithin_neBot_of_mem ht
    have hN : Tendsto Prod.fst l atTop := tendsto_fst
    have ht' : Tendsto Prod.snd l (𝓝 t) := tendsto_snd.mono_right nhdsWithin_le_nhds
    have hT := ht'.add ((tendsto_rounded_shift ha.le).comp hN)
    have hAdm : Admissible (kappa m Y ^ 2 * (0 : ℝ)) (t + a) := by
      rw [mul_zero]
      exact critical_admissible (add_pos (hη.trans_le ht.1) ha)
    have hS := (signed_ordinary_limits_moving H hN
      (tendsto_const_nhds (x := (0 : ℝ))) hT hAdm).1
    simp only [zero_div, add_zero, mul_zero, Function.comp_apply] at hS
    have hLim := ((tendsto_inv_atTop_zero.comp hN).pow 2).mul hS
    simp only [zero_pow (by decide : 2 ≠ 0), zero_mul] at hLim
    refine hLim.congr' ?_
    filter_upwards [hN.eventually (eventually_gt_atTop (0 : ℝ))] with q hq
    change q.1⁻¹ ^ 2 * (q.1 ^ 2 * F q.1 q.2) = _
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hq.ne', one_pow, one_mul]
  filter_upwards [eventually_gt_atTop (0 : ℝ), Metric.tendstoUniformlyOn_iff.mp hu ε hε]
    with N hN hU n hn hn'
  have he := hU _ (grid_time_mem hN hη hn hn')
  simpa only [Real.dist_eq, F, shifted_time_floor hN, survival, zero_sub, neg_sub,
    recursionZero, shifted_recursion_law, prob] using he.le

/-- Every real scale sequence tending to infinity gives a shifted critical transfer family. -/
def shifted_LocalLimitFamily {m : ℕ} {Y : PMF ℕ} (H : StandingHyp m Y)
    {h a : ℝ} (hh : 0 < h) (ha : 0 < a) (N : ℕ → ℝ) (hN : Tendsto N atTop atTop) :
    LocalLimitFamily m h (fun t => profile 0 (t + a)) where
  scale := N
  init i := law m Y (criticalParameter m Y) ⌊N i * a⌋₊
  two_le := H.two_le
  h_pos := hh
  tendsto_scale := hN
  profile_pos t ht x _ := (shifted_profile_continuity_positivity ha).1 t ht.1.le x
  profile_continuousOn := (shifted_profile_continuity_positivity ha).2.mono
    (fun _ hp => ⟨hp.1.1.le, hp.2⟩)
  coeff_tendsto _ hη _ _ hε := hN.eventually (shifted_coefficient_llt H ha hη hε)
  zero_tendsto _ hη _ hε := hN.eventually (shifted_zero_llt H ha hη hε)

namespace Genealogy

open TransferProfile

/-- The shifted critical division rate is uniformly bounded up to the terminal time. -/
theorem shifted_global_rate_bound {h a x s y : ℝ}
    (ha : 0 < a) (hs : s ∈ Ico 0 h) (hy : 0 ≤ y) (hy' : y ≤ x + h) :
    TransferProfile.rate h (fun t => profile 0 (t + a)) s y ≤ 2 * (x + h) / a ^ 2 := by
  have hc := critical_admissible (show 0 < a + h by linarith [hs.1, hs.2])
  rw [shifted_profile_rate ha.le hc hs, signedSine_zero]
  have hden : a ^ 2 ≤ (a + h - s) ^ 2 :=
    pow_le_pow_left₀ ha.le (by linarith [hs.2]) _
  exact (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ha) hden).trans
    (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))

private theorem dominating_birth_expectation {L h : ℝ} (hL : 0 < L) (hh : 0 ≤ h) :
    (∫⁻ ω, ∑' q : ℕ, ∑ u ∈ (binaryWords q).toFinset,
      ({ω' | dominatingBirth L ω' u ≤ h} : Set GeneralSeeds).indicator
        (fun _ => (1 : ℝ≥0∞)) ω ∂generalSeedMeasure) ≤
      ENNReal.ofReal (Real.exp (2 * L * h)) := by
  classical
  let E (u : Word) : Set GeneralSeeds := {ω | dominatingBirth L ω u ≤ h}
  have hE (u : Word) : MeasurableSet (E u) :=
    measurableSet_le (measurable_dominatingBirth L u) measurable_const
  have hm (u : Word) : Measurable ((E u).indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator (hE u)
  change (∫⁻ ω, ∑' q : ℕ, ∑ u ∈ (binaryWords q).toFinset,
    (E u).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂generalSeedMeasure) ≤ _
  rw [lintegral_tsum (fun q => (Finset.measurable_sum _ fun u _ => hm u).aemeasurable)]
  simp_rw [lintegral_finsetSum _ (fun u _ => hm u), lintegral_indicator_const (hE _), one_mul]
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div,
    ENNReal.ofReal_tsum_of_nonneg (fun q => by positivity) (Real.summable_pow_div_factorial _)]
  apply ENNReal.tsum_le_tsum
  intro q
  have hmeasure : ∀ u ∈ (binaryWords q).toFinset,
      generalSeedMeasure (E u) ≤ ENNReal.ofReal ((L * h) ^ q / Nat.factorial q) := by
    intro u hu
    have hlen := (mem_binaryWords (List.mem_toFinset.mp hu)).1
    rw [← ofReal_measureReal (measure_ne_top generalSeedMeasure (E u)), ← hlen]
    exact ENNReal.ofReal_le_ofReal (measureReal_dominatingBirth_le_factorial hL hh u)
  calc
    _ ≤ ∑ _u ∈ (binaryWords q).toFinset, ENNReal.ofReal ((L * h) ^ q / Nat.factorial q) :=
      Finset.sum_le_sum hmeasure
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.sum_const,
        List.toFinset_card_of_nodup (binaryWords_nodup q), binaryWords_length, nsmul_eq_mul]
      rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_div_assoc, ← mul_pow, mul_assoc]

/-- The expected total number of births before the top is bounded by `exp (2 * L * h)`,
where `L = 2 * (x + h) / a²`. In particular there are almost surely finitely many births. -/
theorem finite_expected_births_before_h {h a x : ℝ} (hh : 0 < h) (ha : 0 < a) (hx : 0 ≤ x) :
    let f := fun t => profile 0 (t + a)
    let L := 2 * (x + h) / a ^ 2
    (∫⁻ ω, ∑' q : ℕ, ∑ u ∈ (binaryWords q).toFinset,
      ({ω' | ∃ v, generalCells h f x ω' u = some v} : Set GeneralSeeds).indicator
        (fun _ => (1 : ℝ≥0∞)) ω ∂generalSeedMeasure) ≤ ENNReal.ofReal (Real.exp (2 * L * h)) ∧
    ∀ᵐ ω ∂generalSeedMeasure, {u | ∃ v, generalCells h f x ω u = some v}.Finite := by
  dsimp only
  let f := fun t => profile 0 (t + a)
  let L := 2 * (x + h) / a ^ 2
  have hL : 0 < L := div_pos (mul_pos two_pos (add_pos_of_nonneg_of_pos hx hh)) (sq_pos_of_pos ha)
  have P : TransferProfile h f :=
    transferProfile_shifted_signed hh ha.le (critical_admissible (add_pos ha hh))
  refine ⟨?_, shifted_critical_finite_births hh ha hx⟩
  -- Each actual birth can be compared at its own time, which lies strictly below h.
  refine le_trans (lintegral_mono_ae ?_) (dominating_birth_expectation hL hh.le)
  filter_upwards [ae_general_interior] with ω hω
  apply ENNReal.tsum_le_tsum
  intro q
  apply Finset.sum_le_sum
  intro u _
  by_cases hu : ∃ v, generalCells h f x ω u = some v
  · obtain ⟨v, hv⟩ := hu
    have hv' := generalCells_valid hh hx f ω u v hv
    have hdom := generalCells_birth_le_T_imp_dominatingBirth_le P hx hv'.1 hv'.2.1 hL
      (fun b y r hb hbr hr hy hy' =>
        shifted_global_rate_bound ha ⟨hb.trans hbr, hr.trans_lt hv'.2.1⟩
          (by linarith) (by linarith [hv'.2.1]))
      ω (fun w => (hω w false).2) hv le_rfl
    rw [Set.indicator_of_mem (a := ω) (s := {ω' | ∃ v, generalCells h f x ω' u = some v})
      ⟨v, hv⟩, Set.indicator_of_mem (a := ω) (s := {ω' | dominatingBirth L ω' u ≤ h})
      (hdom.trans hv'.2.1.le)]
  · rw [Set.indicator_of_notMem (a := ω) (s := {ω' | ∃ v, generalCells h f x ω' u = some v}) hu]
    exact zero_le

end Genealogy
end DerridaRetaux
