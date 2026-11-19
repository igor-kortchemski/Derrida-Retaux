module

public import DerridaRetaux.Genealogy.CellSystem
public import DerridaRetaux.Analysis.SignedSine
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! Terminal behaviour of the signed-profile cell system. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped unitInterval Interval ENNReal NNReal

namespace DerridaRetaux.Genealogy

open TransferProfile

/-! ## Signed profiles and terminal lifetimes -/

/-- The shifted ordered split density is constant on the daughter-mass interval. -/
lemma shifted_profile_kernel_uniform {c h a s z y : ℝ}
    (ha : 0 ≤ a) (hc : Admissible c (a + h)) (hs : s ∈ Ico 0 h) :
    theta h (fun t => profile c (t + a)) s z y =
      2 / signedSine c (a + h - s) ^ 2 := by
  have ht : Admissible c (a + h - s) :=
    admissible_of_mem_Ioc hc ⟨by linarith [hs.2], by linarith [hs.1]⟩
  simpa only [theta, show h - s + a = a + h - s by ring] using
    (theta_signed (h := a + h) (z := z) (y := y) ht)

/-- The total split rate for a shifted signed profile. -/
lemma shifted_profile_rate {c h a s y : ℝ}
    (ha : 0 ≤ a) (hc : Admissible c (a + h)) (hs : s ∈ Ico 0 h) :
    rate h (fun t => profile c (t + a)) s y =
      2 * y / signedSine c (a + h - s) ^ 2 := by
  simp_rw [rate, shifted_profile_kernel_uniform ha hc hs]
  rw [intervalIntegral.integral_const]
  ring

/-- The first daughter is uniform on the parent-mass interval. -/
lemma shifted_profile_splitCDF {c h a s z y : ℝ}
    (ha : 0 ≤ a) (hc : Admissible c (a + h)) (hs : s ∈ Ico 0 h)
    (hy : 0 < y) (hz : z ∈ Icc 0 y) :
    splitCDF h (fun t => profile c (t + a)) s y z = z / y := by
  have ht : Admissible c (a + h - s) :=
    admissible_of_mem_Ioc hc ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rw [splitCDF, min_eq_left hz.2, shifted_profile_rate ha hc hs]
  simp_rw [shifted_profile_kernel_uniform ha hc hs]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [(signedSine_pos_of_admissible ht).ne', hy.ne']

/-- The signed sine is asymptotic to time at zero. -/
lemma signed_sine_terminal_asymptotics (c : ℝ) :
    Tendsto (fun r => signedSine c r / r) (𝓝[≠] 0) (𝓝 1) := by
  have hd := (hasDerivAt_signedSine c 0).tendsto_slope
  have he : slope (signedSine c) 0 = fun r => signedSine c r / r := by
    funext r
    rw [slope_def_field, signedSine_zero_at_zero, sub_zero, sub_zero]
  rwa [he, signedCos_zero_at_zero] at hd

/-- The time change used for the old-mass drift. -/
def terminalClock (c h b t : ℝ) : ℝ :=
  ∫ r in b..t, 2 / signedSine c (h - r) ^ 2

private lemma admissible_remaining {c h r : ℝ} (hc : Admissible c h)
    (hr₀ : 0 ≤ r) (hr : r < h) : Admissible c (h - r) :=
  admissible_of_mem_Ioc hc ⟨sub_pos.mpr hr, sub_le_self _ hr₀⟩

private lemma clock_integrand_continuousOn {c h b t : ℝ} (hc : Admissible c h)
    (hb : 0 ≤ b) (_hbt : b ≤ t) (ht : t < h) :
    ContinuousOn (fun r => 2 / signedSine c (h - r) ^ 2) (Icc b t) := by
  have hu : Continuous (fun r => signedSine c (h - r)) :=
    continuous_signedSine.comp (show Continuous (fun r : ℝ => (c, h - r)) by fun_prop)
  exact continuousOn_const.div (hu.continuousOn.pow 2) fun r hr =>
    pow_ne_zero _ (signedSine_pos_of_admissible
      (admissible_remaining hc (hb.trans hr.1) (hr.2.trans_lt ht))).ne'

/-- The clock can be integrated explicitly through the signed cotangent. -/
lemma terminalClock_eq {c h b t : ℝ} (hc : Admissible c h)
    (hb : 0 ≤ b) (hbt : b ≤ t) (ht : t < h) :
    terminalClock c h b t =
      2 * (signedCos c (h - t) / signedSine c (h - t)) -
      2 * (signedCos c (h - b) / signedSine c (h - b)) := by
  unfold terminalClock
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro r hr
    rw [uIcc_of_le hbt] at hr
    have hu := signedSine_pos_of_admissible
      (admissible_remaining hc (hb.trans hr.1) (hr.2.trans_lt ht))
    have hd : HasDerivAt (fun r : ℝ => h - r) (-1) r := by
      simpa only [id_eq] using (hasDerivAt_id r).const_sub h
    have hv := ((hasDerivAt_signedCos c (h - r)).comp r hd)
    have hs := ((hasDerivAt_signedSine c (h - r)).comp r hd)
    have hd' := (hv.div hs hu.ne').const_mul 2
    convert hd' using 1
    · rfl
    · simp only [Function.comp_apply] at *
      have he := signedCos_sq_add_mul_signedSine_sq c (h - r)
      field_simp [hu.ne']
      ring_nf at he ⊢
      linarith only [he]
  · exact (clock_integrand_continuousOn hc hb hbt ht).intervalIntegrable_of_Icc (μ := volume) hbt

private lemma eventually_between_left {b h : ℝ} (hb : b < h) :
    ∀ᶠ t in 𝓝[<] h, t ∈ Ioo b h := by
  filter_upwards [(lt_mem_nhds hb).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht hth
  exact ⟨ht, hth⟩

/-- The time change diverges as physical time approaches the terminal height. -/
lemma terminalClock_tendsto {c h b : ℝ} (hc : Admissible c h)
    (hb : 0 ≤ b) (hbh : b < h) :
    Tendsto (terminalClock c h b) (𝓝[<] h) atTop := by
  have hle : ∀ᶠ t in 𝓝[<] h, t ∈ Ioo b h :=
    eventually_between_left hbh
  have hcos : Tendsto (fun t => signedCos c (h - t)) (𝓝[<] h) (𝓝 1) := by
    have hcont : Continuous (fun t : ℝ => signedCos c (h - t)) :=
      continuous_signedCos.comp (show Continuous (fun t : ℝ => (c, h - t)) by fun_prop)
    simpa [ContinuousWithinAt, signedCos_zero_at_zero] using (hcont.continuousAt (x := h)).continuousWithinAt (s := Iio h)
  have hsin : Tendsto (fun t => signedSine c (h - t)) (𝓝[<] h) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ => signedSine c (h - t)) :=
      continuous_signedSine.comp (show Continuous (fun t : ℝ => (c, h - t)) by fun_prop)
    simpa [ContinuousWithinAt, signedSine_zero_at_zero] using (hcont.continuousAt (x := h)).continuousWithinAt (s := Iio h)
  refine tendsto_atTop.2 fun A => ?_
  let B := max 1 (A + 2 * (signedCos c (h - b) / signedSine c (h - b)))
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  filter_upwards [hle, hcos.eventually (lt_mem_nhds (show (1 : ℝ) / 2 < 1 by norm_num)),
    hsin.eventually (gt_mem_nhds (show 0 < 1 / B by positivity))] with t ht hct hst
  have hu := signedSine_pos_of_admissible
    (admissible_remaining hc (hb.trans ht.1.le) ht.2)
  have hmul : B * signedSine c (h - t) < 1 := by
    have hl := mul_lt_mul_of_pos_left hst hB
    rwa [mul_comm B (1 / B), div_mul_cancel₀ _ hB.ne'] at hl
  have hquot : B ≤ 2 * (signedCos c (h - t) / signedSine c (h - t)) := by
    rw [← mul_div_assoc, le_div_iff₀ hu]
    linarith
  rw [terminalClock_eq hc hb ht.1.le ht.2]
  dsimp [B] at hquot
  linarith [(le_max_right 1 (A + 2 * (signedCos c (h - b) / signedSine c (h - b)))).trans hquot]

/-- The integrated division rate diverges along any undivided cell born below the top. -/
lemma signed_hazard_tendsto {c h b y : ℝ} (hc : Admissible c h)
    (hb : 0 ≤ b) (hbh : b < h) (hy : 0 ≤ y) :
    Tendsto (hazard h (profile c) b y) (𝓝[<] h) atTop := by
  let m := (b + h) / 2
  have hbm : b < m := by dsimp [m]; linarith
  have hmh : m < h := by dsimp [m]; linarith
  have hm₀ := hb.trans hbm.le
  have hpos := sub_pos.mpr hbm
  refine tendsto_atTop.2 fun A => ?_
  have hnear : ∀ᶠ t in 𝓝[<] h, t ∈ Ioo m h :=
    eventually_between_left hmh
  filter_upwards [hnear, (tendsto_atTop.1 (terminalClock_tendsto hc hm₀ hmh)) (A / (m - b))]
    with t ht hclock
  have hcont : ∀ {d : ℝ}, 0 ≤ d → d ≤ t →
      ContinuousOn (fun r => rate h (profile c) r (y + r - b)) (Icc d t) := by
    intro d hd hdt
    apply (((clock_integrand_continuousOn hc hd hdt ht.2).mul
      (show ContinuousOn (fun r : ℝ => y + r - b) (Icc d t) by fun_prop))).congr
    intro r hr
    change rate h (profile c) r (y + r - b) =
      (2 / signedSine c (h - r) ^ 2) * (y + r - b)
    rw [rate_signed (admissible_remaining hc (hd.trans hr.1) (hr.2.trans_lt ht.2))]
    ring
  have hbₜ := hbm.le.trans ht.1.le
  have hi₁ := ((hcont hb hbₜ).mono (Icc_subset_Icc_right ht.1.le)).intervalIntegrable_of_Icc (μ := volume) hbm.le
  have hi₂ := (hcont hm₀ ht.1.le).intervalIntegrable_of_Icc (μ := volume) ht.1.le
  have hnon : 0 ≤ ∫ r in b..m, rate h (profile c) r (y + r - b) := by
    apply intervalIntegral.integral_nonneg hbm.le
    intro r hr
    rw [rate_signed (admissible_remaining hc (hb.trans hr.1) (hr.2.trans_lt hmh))]
    exact div_nonneg (by linarith [hr.1]) (sq_nonneg _)
  have hlower : (m - b) * terminalClock c h m t ≤
      ∫ r in m..t, rate h (profile c) r (y + r - b) := by
    rw [terminalClock, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on ht.1.le
      (((clock_integrand_continuousOn hc hm₀ ht.1.le ht.2).intervalIntegrable_of_Icc
        ht.1.le).const_mul _) hi₂
    intro r hr
    rw [rate_signed (admissible_remaining hc (hm₀.trans hr.1) (hr.2.trans_lt ht.2))]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [hr.1]) (sq_nonneg _)
  have hA := (div_le_iff₀ hpos).mp hclock
  unfold hazard
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
  linarith [mul_comm (m - b) (terminalClock c h m t)]

/-- An interior lifetime seed gives a division strictly before the terminal height. -/
lemma signed_divisionTimeReal_some {c h b y : ℝ} (hc : Admissible c h)
    (hb : 0 ≤ b) (hbh : b < h) (hy : 0 ≤ y)
    (U : unitInterval) (hU : (U : ℝ) < 1) :
    ∃ t < h, divisionTimeReal h (profile c) b y U = some t := by
  have hsurv : Tendsto (fun t => Real.exp (-hazard h (profile c) b y t)) (𝓝[<] h) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot).comp (signed_hazard_tendsto hc hb hbh hy))
  have hnear : ∀ᶠ t in 𝓝[<] h, t ∈ Ioo b h :=
    eventually_between_left hbh
  have hev := hnear.and (hsurv.eventually (gt_mem_nhds (sub_pos.mpr hU)))
  obtain ⟨r, ⟨hbr, hrh⟩, hr⟩ := hev.exists
  classical
  let H := divisionHits h (profile c) b y U
  have hrH : r ∈ H := by
    refine ⟨hbr, hrh, ?_⟩
    rw [TransferProfile.survival, ite_eq_left hbr.le]
    linarith
  have hH : H.Nonempty := ⟨r, hrH⟩
  refine ⟨sInf H, (csInf_le ⟨b, fun t ht => ht.1.le⟩ hrH).trans_lt hrh, ?_⟩
  change (if H.Nonempty then some (sInf H) else none) = some (sInf H)
  rw [ite_eq_left hH]

/-- Almost surely, every realized cell divides strictly before the terminal height. -/
theorem every_cell_divides_before_h {c h x : ℝ} (hc : Admissible c h) (hx : 0 ≤ x) :
    ∀ᵐ ω ∂generalSeedMeasure, ∀ u v, generalCells h (profile c) x ω u = some v →
      ∃ t < h, v.division = some t := by
  filter_upwards [ae_general_interior] with ω hω u v hv
  have hv' := generalCells_valid hc.1 hx (profile c) ω u v hv
  rw [generalCells_division_eq ω u v hv]
  change ∃ t < h, divisionTimeReal h (profile c) v.birth v.mass (ω.1 (u, false)) = some t
  exact signed_divisionTimeReal_some hc hv'.1 hv'.2.1 hv'.2.2.1 _ (hω u false).2

/-! ## Population growth -/

/-- Labels alive at a time, with the right-continuous convention at division. -/
def livingLabels (A : Cells) (s : ℝ) : Set Word :=
  {u | ∃ v, A u = some v ∧ alive v s}

private lemma child_birth {h x : ℝ} {f : ℝ → ℝ → ℝ} {ω : GeneralSeeds}
    {u : Word} {v : Cell} {t : ℝ} (hv : generalCells h f x ω u = some v)
    (ht : v.division = some t) {i : ℕ} (hi : i < 2) :
    ∃ w, generalCells h f x ω (i :: u) = some w ∧ w.birth = t := by
  simp [generalCells, hi.not_ge, hv, ht]

private lemma finite_living_descendant {h x s : ℝ} {f : ℝ → ℝ → ℝ} {ω : GeneralSeeds}
    (hfinite : {u | ∃ v, generalCells h f x ω u = some v ∧ v.birth ≤ s}.Finite)
    {u : Word} {v : Cell} (hv : generalCells h f x ω u = some v) (hvs : v.birth ≤ s) :
    ∃ w ∈ livingLabels (generalCells h f x ω) s, ∃ p : Word, w = p ++ u := by
  classical
  let D := {w | (∃ p : Word, w = p ++ u) ∧
    ∃ z, generalCells h f x ω w = some z ∧ z.birth ≤ s}
  have hD : D.Finite := hfinite.subset fun w hw => hw.2
  have hu : u ∈ D := ⟨⟨[], rfl⟩, v, hv, hvs⟩
  have hu' : u ∈ hD.toFinset := hD.mem_toFinset.mpr hu
  obtain ⟨w, hw, hmax⟩ := hD.toFinset.exists_max_image List.length ⟨u, hu'⟩
  obtain ⟨⟨p, hp⟩, z, hz, hzs⟩ := hD.mem_toFinset.mp hw
  refine ⟨w, ⟨z, hz, hzs, fun t ht => ?_⟩, p, hp⟩
  by_contra! hts
  obtain ⟨d, hd, hdt⟩ := child_birth hz ht (by decide : 0 < 2)
  have hmem : 0 :: w ∈ D := ⟨⟨0 :: p, by simp [hp]⟩, d, hd, hdt ▸ hts⟩
  have hn := hmax (0 :: w) (hD.mem_toFinset.mpr hmem)
  simp at hn

private lemma eventually_generation_born {h x : ℝ} {f : ℝ → ℝ → ℝ} {ω : GeneralSeeds}
    (hdiv : ∀ u v, generalCells h f x ω u = some v → ∃ t < h, v.division = some t)
    (q : ℕ) :
    ∀ᶠ s in 𝓝[<] h, ∀ u ∈ binaryWords q,
      ∃ v, generalCells h f x ω u = some v ∧ v.birth ≤ s := by
  have hall : ∀ (q : ℕ) (u : Word), u ∈ binaryWords q →
      ∃ v, generalCells h f x ω u = some v ∧ v.birth < h := by
    intro n
    induction n with
    | zero =>
      intro u hu
      have hu' : u = [] := by simpa [binaryWords] using hu
      subst u
      exact ⟨_, rfl, by
        have hr := hdiv [] _ rfl
        obtain ⟨t, hth, ht⟩ := hr
        exact (divisionTimeReal_bounds _ ht).1.trans_lt hth⟩
    | succ n ih =>
      intro u hu
      simp only [binaryWords, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hu
      obtain ⟨w, hw, hu | hu⟩ := hu
      · subst u
        obtain ⟨v, hv, _⟩ := ih w hw
        obtain ⟨t, ht, hd⟩ := hdiv w v hv
        obtain ⟨z, hz, hb⟩ := child_birth hv hd (by decide : 0 < 2)
        exact ⟨z, hz, hb ▸ ht⟩
      · subst u
        obtain ⟨v, hv, _⟩ := ih w hw
        obtain ⟨t, ht, hd⟩ := hdiv w v hv
        obtain ⟨z, hz, hb⟩ := child_birth hv hd (by decide : 1 < 2)
        exact ⟨z, hz, hb ▸ ht⟩
  classical
  have he : ∀ u ∈ (binaryWords q).toFinset, ∀ᶠ s in 𝓝[<] h,
      ∃ v, generalCells h f x ω u = some v ∧ v.birth ≤ s := by
    intro u hu
    obtain ⟨v, hv, hvt⟩ := hall q u (List.mem_toFinset.mp hu)
    filter_upwards [eventually_between_left hvt] with s hs
    exact ⟨v, hv, hs.1.le⟩
  simpa only [List.mem_toFinset] using ((Filter.eventually_all_finset (binaryWords q).toFinset).2 he)

private lemma ae_finite_births_all {h x : ℝ} {f : ℝ → ℝ → ℝ} (P : TransferProfile h f)
    (hx : 0 ≤ x) :
    ∀ᵐ ω ∂generalSeedMeasure, ∀ s ∈ Ico 0 h,
      {u | ∃ v, generalCells h f x ω u = some v ∧ v.birth ≤ s}.Finite := by
  have hr : ∀ q : ℚ, ∀ᵐ ω ∂generalSeedMeasure, (q : ℝ) ∈ Ico 0 h →
      {u | ∃ v, generalCells h f x ω u = some v ∧ v.birth ≤ (q : ℝ)}.Finite := by
    intro q
    by_cases hq : (q : ℝ) ∈ Ico 0 h
    · filter_upwards [ae_generalCells_finite_births P hx hq.1 hq.2] with ω hω _
      exact hω
    · exact ae_of_all _ fun _ h => (hq h).elim
  filter_upwards [ae_all_iff.2 hr] with ω hω s hs
  obtain ⟨q, hsq, hqh⟩ := exists_rat_btwn hs.2
  exact (hω q ⟨hs.1.trans hsq.le, hqh⟩).subset
    (fun _ ⟨v, hv, hvs⟩ => ⟨v, hv, hvs.trans hsq.le⟩)

/-- The living population of the unshifted signed system tends to infinity almost surely. -/
theorem population_tends_to_infinity {c h x : ℝ} (hc : Admissible c h) (hx : 0 ≤ x) :
    ∀ᵐ ω ∂generalSeedMeasure,
      Tendsto (fun s => (livingLabels (generalCells h (profile c) x ω) s).ncard)
        (𝓝[<] h) atTop := by
  filter_upwards [every_cell_divides_before_h hc hx,
    ae_finite_births_all (transferProfile_signed hc) hx] with ω hdiv hfinite
  refine tendsto_atTop.2 fun n => ?_
  obtain ⟨q, hq⟩ := pow_unbounded_of_one_lt n (by decide : (1 : ℕ) < 2)
  filter_upwards [eventually_generation_born hdiv q, eventually_between_left hc.1]
    with s hs hs'
  have hf := hfinite s ⟨hs'.1.le, hs'.2⟩
  let A := generalCells h (profile c) x ω
  let L := livingLabels A s
  have hL : L.Finite := hf.subset fun _ ⟨v, hv, hvs⟩ => ⟨v, hv, hvs.1⟩
  let g : Word → Word := fun w => w.drop (w.length - q)
  have hsub : ((binaryWords q).toFinset : Set Word) ⊆ g '' L := by
    intro u hu
    have hu' : u ∈ binaryWords q := List.mem_toFinset.mp hu
    obtain ⟨v, hv, hvs⟩ := hs u hu'
    obtain ⟨w, hw, p, hp⟩ := finite_living_descendant hf hv hvs
    refine ⟨w, hw, ?_⟩
    have hlen := (mem_binaryWords hu').1
    simp [g, hp, hlen]
  have hqL := (Set.ncard_le_ncard hsub (hL.image g)).trans (Set.ncard_image_le hL)
  rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup (binaryWords_nodup q),
    binaryWords_length] at hqL
  exact hq.le.trans hqL

/-- Terminal division and population growth for the public continuum experiment. -/
theorem terminal_behaviour_limitCells {c h x : ℝ} (hc : Admissible c h) (hx : 0 ≤ x) :
    ∀ᵐ ω ∂seedMeasure,
      (∀ u v, limitCells c h x ω u = some v → ∃ t < h, v.division = some t) ∧
      Tendsto (fun s => (livingLabels (limitCells c h x ω) s).ncard) (𝓝[<] h) atTop := by
  have he : ∀ᵐ ω ∂seedMeasure.prod seedMeasure,
      (∀ u v, limitCells c h x ω.1 u = some v → ∃ t < h, v.division = some t) ∧
      Tendsto (fun s => (livingLabels (limitCells c h x ω.1) s).ncard) (𝓝[<] h) atTop := by
    change ∀ᵐ ω ∂generalSeedMeasure, _
    filter_upwards [every_cell_divides_before_h hc hx, population_tends_to_infinity hc hx,
      generalCells_ae_eq_limitCells hc hx] with ω hd hp he
    exact he ▸ And.intro hd hp
  filter_upwards [Measure.ae_ae_of_ae_prod he] with ω hω
  exact hω.exists.choose_spec

/-! ## Old masses and finite-window balances -/

/-- The fraction of the parent's mass inherited by a daughter of the ordered split. -/
def daughterFraction (ω : Seeds) (u : Word) (i : ℕ) : ℝ :=
  if i = 0 then (ω (u, true) : ℝ) else 1 - (ω (u, true) : ℝ)

private lemma daughterFraction_mem_Icc (ω : Seeds) (u : Word) (i : ℕ) :
    daughterFraction ω u i ∈ Icc 0 1 := by
  have h := (ω (u, true)).property
  change 0 ≤ (ω (u, true) : ℝ) ∧ (ω (u, true) : ℝ) ≤ 1 at h
  unfold daughterFraction
  split <;> constructor <;> linarith [h.1, h.2]

private lemma limitCells_child_data {c h x : ℝ} {ω : Seeds}
    {i : ℕ} {u : Word} {v : Cell} (hv : limitCells c h x ω (i :: u) = some v) :
    ∃ w, limitCells c h x ω u = some w ∧ w.division = some v.birth ∧
      v.mass = daughterFraction ω u i * (w.mass + v.birth - w.birth) := by
  simp only [limitCells] at hv
  by_cases hi : 2 ≤ i
  · simp [hi] at hv
  cases hw : limitCells c h x ω u with
  | none => simp [hi, hw] at hv
  | some w =>
    cases ht : w.division with
    | none => simp [hi, hw, ht] at hv
    | some t =>
      simp [hi, hw, ht] at hv
      subst v
      refine ⟨w, rfl, ht, ?_⟩
      by_cases hi₀ : i = 0 <;> simp [daughterFraction, hi₀]

private lemma limitCells_valid_interior {c h x : ℝ} {ω : Seeds}
    (hc : Admissible c h) (hx : 0 ≤ x)
    (hω : ∀ u b, 0 < (ω (u, b) : ℝ) ∧ (ω (u, b) : ℝ) < 1)
    {u : Word} {v : Cell} (hv : limitCells c h x ω u = some v) : ValidCell h v := by
  have he := generalCells_eq_limitCells hc hx (ω, ω) hω u
  exact generalCells_valid hc.1 hx (profile c) (ω, ω) u v (he.trans hv)

private lemma limitCells_division_gt_birth_interior {c h x : ℝ} {ω : Seeds}
    (hc : Admissible c h) (hx : 0 ≤ x)
    (hω : ∀ u b, 0 < (ω (u, b) : ℝ) ∧ (ω (u, b) : ℝ) < 1)
    {u : Word} {v : Cell} (hv : limitCells c h x ω u = some v)
    {t : ℝ} (ht : v.division = some t) : v.birth < t := by
  have he := generalCells_eq_limitCells hc hx (ω, ω) hω u
  exact generalCells_division_gt_birth (transferProfile_signed hc) hx (ω, ω)
    (fun w => (hω w false).1) u v t (he.trans hv) ht

/-- At every positive time below the top, all living actual masses are positive almost surely. -/
lemma positive_masses_at_positive_times {c h x : ℝ} (hc : Admissible c h) (hx : 0 ≤ x) :
    ∀ᵐ ω ∂seedMeasure, ∀ s ∈ Ioo 0 h, ∀ u v, limitCells c h x ω u = some v →
      alive v s → 0 < v.mass + s - v.birth := by
  filter_upwards [ae_interior_seeds] with ω hω s hs u v hv halive
  have hseed (w : Word) (b : Bool) :
      0 < (ω (w, b) : ℝ) ∧ (ω (w, b) : ℝ) < 1 := hω (w, b)
  cases u with
  | nil =>
    simp only [limitCells, Option.some.injEq] at hv
    subst v
    change 0 < x + s - 0
    linarith [hs.1]
  | cons i u =>
    obtain ⟨w, hw, hd, hm⟩ := limitCells_child_data hv
    have hw' := limitCells_valid_interior hc hx hseed hw
    have ht := limitCells_division_gt_birth_interior hc hx hseed hw hd
    have hf : 0 < daughterFraction ω u i := by
      unfold daughterFraction
      split
      · exact (hseed u true).1
      · exact sub_pos.mpr (hseed u true).2
    have hp : 0 < v.mass := by
      rw [hm]
      exact mul_pos hf (by linarith [hw'.2.2.1])
    linarith [halive.1]

/-- Old mass is initialized at the cutoff and follows later daughter fractions without growth. -/
def oldMass (A : Cells) (ω : Seeds) (t₀ : ℝ) : Word → ℝ
  | [] => match A [] with
    | none => 0
    | some v => v.mass + t₀ - v.birth
  | i :: u => match A (i :: u) with
    | none => 0
    | some v =>
      if v.birth ≤ t₀ then v.mass + t₀ - v.birth
      else daughterFraction ω u i * oldMass A ω t₀ u

/-- The old mass of a daughter born after the cutoff is its fraction of the parent's old mass. -/
lemma old_mass_lineage_recursion {A : Cells} {ω : Seeds} {t₀ : ℝ} {i : ℕ} {u : Word}
    {v : Cell} (hv : A (i :: u) = some v) (ht : t₀ < v.birth) :
    oldMass A ω t₀ (i :: u) = daughterFraction ω u i * oldMass A ω t₀ u := by
  simp [oldMass, hv, ht.not_ge]

/-- The old mass is nonnegative and the mass added since the cutoff is at most elapsed time. -/
lemma old_mass_age_bounds {c h x t₀ : ℝ} {ω : Seeds}
    (hc : Admissible c h) (hx : 0 ≤ x) (ht₀ : 0 ≤ t₀)
    (hω : ∀ u b, 0 < (ω (u, b) : ℝ) ∧ (ω (u, b) : ℝ) < 1) :
    ∀ {u v s}, limitCells c h x ω u = some v → t₀ ≤ s → v.birth ≤ s →
      let o := oldMass (limitCells c h x ω) ω t₀ u
      0 ≤ o ∧ 0 ≤ v.mass + s - v.birth - o ∧ v.mass + s - v.birth - o ≤ s - t₀ := by
  intro u
  induction u with
  | nil =>
    intro v s hv hs _
    simp only [limitCells, Option.some.injEq] at hv
    subst v
    change 0 ≤ x + t₀ - 0 ∧ 0 ≤ x + s - 0 - (x + t₀ - 0) ∧
      x + s - 0 - (x + t₀ - 0) ≤ s - t₀
    exact ⟨by linarith, by linarith, by linarith⟩
  | cons i u ih =>
    intro v s hv hs hvs
    have hv' := limitCells_valid_interior hc hx hω hv
    by_cases ht : v.birth ≤ t₀
    · simp only [oldMass, hv, ht, ↓reduceIte]
      exact ⟨by linarith [hv'.2.2.1], by linarith, by linarith⟩
    · obtain ⟨w, hw, hd, hm⟩ := limitCells_child_data hv
      have hw' := limitCells_valid_interior hc hx hω hw
      have hb := (hw'.2.2.2 _ hd).1
      obtain ⟨h₁, h₂, h₃⟩ := ih hw (le_of_not_ge ht) hb
      let o := oldMass (limitCells c h x ω) ω t₀ u
      let a := w.mass + v.birth - w.birth - o
      let z := daughterFraction ω u i
      have hz := daughterFraction_mem_Icc ω u i
      have ha₀ : 0 ≤ a := h₂
      have ha : a ≤ v.birth - t₀ := h₃
      have hz₀ : 0 ≤ z := hz.1
      have hz₁ : z ≤ 1 := hz.2
      have ho : 0 ≤ z * o := mul_nonneg hz₀ h₁
      have hlo : 0 ≤ z * a := mul_nonneg hz₀ ha₀
      have hhi : z * a ≤ v.birth - t₀ :=
        (mul_le_of_le_one_left ha₀ hz₁).trans ha
      simp only [oldMass, hv, ht, ↓reduceIte]
      change 0 ≤ z * o ∧ 0 ≤ v.mass + s - v.birth - z * o ∧
        v.mass + s - v.birth - z * o ≤ s - t₀
      have he : v.mass + s - v.birth - z * o = z * a + (s - v.birth) := by
        rw [hm]
        dsimp [z, a, o]
        ring
      rw [he]
      exact ⟨ho, by linarith, by linarith⟩

/-- The sum of the two daughter squares is the parent square minus the split drop. -/
lemma old_square_split_drop (o U : ℝ) :
    o ^ 2 - ((U * o) ^ 2 + ((1 - U) * o) ^ 2) = 2 * U * (1 - U) * o ^ 2 := by
  ring

/-- The mean square-mass drop under a uniform split of old mass. -/
lemma old_square_split_mean (o : ℝ) :
    (∫ U : unitInterval, 2 * (U : ℝ) * (1 - (U : ℝ)) * o ^ 2) = o ^ 2 / 3 := by
  rw [integral_subtype measurableSet_Icc (fun U : ℝ => 2 * U * (1 - U) * o ^ 2),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hf : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun U : ℝ => (U ^ 2 - 2 * U ^ 3 / 3) * o ^ 2)
        (2 * t * (1 - t) * o ^ 2) t := by
    intro t _
    have hd := (hasDerivAt_pow 2 t).sub (((hasDerivAt_pow 3 t).const_mul 2).div_const 3)
    apply (hd.mul_const (o ^ 2)).congr_deriv
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf]
  · ring
  · have hcont : Continuous (fun U : ℝ => 2 * U * (1 - U) * o ^ 2) := by fun_prop
    exact hcont.intervalIntegrable _ _

/-- The square sum controls each individual old mass. -/
lemma old_mass_le_sqrt_sum_sq {ι : Type*} {S : Finset ι} {o : ι → ℝ} {i : ι}
    (hi : i ∈ S) :
    o i ≤ Real.sqrt (∑ j ∈ S, (o j) ^ 2) := by
  have h := Finset.single_le_sum (f := fun j => (o j) ^ 2)
    (fun j _ => sq_nonneg (o j)) hi
  exact (le_abs_self (o i)).trans (by simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt h)

/-- Labels born by a physical time. -/
def bornLabels (A : Cells) (s : ℝ) : Set Word :=
  {u | ∃ v, A u = some v ∧ v.birth ≤ s}

/-- Labels whose division has occurred by a physical time. -/
def dividedLabels (A : Cells) (s : ℝ) : Set Word :=
  {u | ∃ v t, A u = some v ∧ v.division = some t ∧ t ≤ s}

/-- Finite sum over a set of labels. Local finiteness supplies the domain in applications. -/
def labelSum (B : Set Word) (g : Word → ℝ) : ℝ := by
  classical
  exact if h : B.Finite then ∑ u ∈ h.toFinset, g u else 0

private lemma labelSum_eq {B : Set Word} (h : B.Finite) (g : Word → ℝ) :
    labelSum B g = ∑ u ∈ h.toFinset, g u := by
  classical
  exact dite_eq_left h

private lemma labelSum_union {B D : Set Word} (hB : B.Finite) (hD : D.Finite)
    (h : Disjoint B D) (g : Word → ℝ) :
    labelSum (B ∪ D) g = labelSum B g + labelSum D g := by
  classical
  rw [labelSum_eq (hB.union hD), labelSum_eq hB, labelSum_eq hD, Set.Finite.toFinset_union hB hD]
  apply Finset.sum_union
  exact Finset.disjoint_left.mpr fun u hu hv =>
    Set.disjoint_left.mp h (hB.mem_toFinset.mp hu) (hD.mem_toFinset.mp hv)

private lemma born_iff_living_or_divided {A : Cells} {s : ℝ}
    (hv : ∀ u v, A u = some v → ∀ t, v.division = some t → v.birth ≤ t) :
    bornLabels A s = livingLabels A s ∪ dividedLabels A s := by
  ext u
  constructor
  · rintro ⟨v, h, hb⟩
    by_cases ha : alive v s
    · exact Or.inl ⟨v, h, ha⟩
    · right
      simp only [alive, hb, true_and, not_forall, not_lt] at ha
      obtain ⟨t, ht, hts⟩ := ha
      exact ⟨v, t, h, ht, hts⟩
  · rintro (⟨v, h, ha⟩ | ⟨v, t, h, ht, hts⟩)
    · exact ⟨v, h, ha.1⟩
    · exact ⟨v, h, (hv u v h t ht).trans hts⟩

private lemma disjoint_living_divided (A : Cells) (s : ℝ) :
    Disjoint (livingLabels A s) (dividedLabels A s) := by
  refine Set.disjoint_left.2 ?_
  rintro u ⟨v, hv, hvs⟩ ⟨w, t, hw, ht, hts⟩
  have he : v = w := Option.some.inj (hv.symm.trans hw)
  subst w
  exact (hvs.2 t ht).not_ge hts

private lemma limitCells_cons_born {c h x s : ℝ} {ω : Seeds} {u : Word} {i : ℕ} :
    i :: u ∈ bornLabels (limitCells c h x ω) s ↔
      i < 2 ∧ u ∈ dividedLabels (limitCells c h x ω) s := by
  by_cases hi : i < 2
  · cases hparent : limitCells c h x ω u with
    | none => simp [bornLabels, dividedLabels, limitCells, hi.not_ge, hparent]
    | some w =>
      cases ht : w.division with
      | none => simp [bornLabels, dividedLabels, limitCells, hi.not_ge, hparent, ht]
      | some t => simp [bornLabels, dividedLabels, limitCells, hi.not_ge, hparent, ht, hi]
  · simp [bornLabels, limitCells, not_lt.mp hi, hi]

private lemma born_sdiff_eq {c h x t₀ s : ℝ} {ω : Seeds} (ht₀ : 0 ≤ t₀) :
    let A := limitCells c h x ω
    let D := dividedLabels A s \ dividedLabels A t₀
    bornLabels A s \ bornLabels A t₀ =
      (List.cons 0 '' D) ∪ (List.cons 1 '' D) := by
  dsimp only
  ext u
  cases u with
  | nil =>
    have hr : [] ∈ bornLabels (limitCells c h x ω) t₀ := ⟨_, rfl, ht₀⟩
    simp [hr]
  | cons i u =>
    simp only [Set.mem_sdiff, limitCells_cons_born, Set.mem_union, Set.mem_image, List.cons.injEq]
    constructor
    · rintro ⟨⟨hi, hu⟩, hn⟩
      have hnu := fun h => hn ⟨hi, h⟩
      have hi' : i = 0 ∨ i = 1 := by omega
      rcases hi' with rfl | rfl
      · exact Or.inl ⟨u, ⟨hu, hnu⟩, rfl, rfl⟩
      · exact Or.inr ⟨u, ⟨hu, hnu⟩, rfl, rfl⟩
    · rintro (⟨w, hw, rfl, rfl⟩ | ⟨w, hw, rfl, rfl⟩)
      · exact ⟨⟨by decide, hw.1⟩, fun ha => hw.2 ha.2⟩
      · exact ⟨⟨by decide, hw.1⟩, fun ha => hw.2 ha.2⟩

private lemma labelSum_cons_image {B : Set Word} (hB : B.Finite) (i : ℕ) (g : Word → ℝ) :
    labelSum (List.cons i '' B) g = labelSum B (fun u => g (i :: u)) := by
  classical
  let e : Word ↪ Word := ⟨List.cons i, fun _ _ he => (List.cons.inj he).2⟩
  rw [labelSum_eq (hB.image _), labelSum_eq hB]
  have he : (hB.image (List.cons i)).toFinset = hB.toFinset.map e := by
    ext u
    simp only [Set.Finite.mem_toFinset, Set.mem_image, Finset.mem_map]
    rfl
  rw [he, Finset.sum_map]
  rfl

private lemma labelSum_sdiff_add {B D : Set Word} (hD : D.Finite) (hsub : B ⊆ D)
    (g : Word → ℝ) :
    labelSum (D \ B) g + labelSum B g = labelSum D g := by
  rw [← labelSum_union (hD.subset sdiff_subset) (hD.subset hsub) disjoint_sdiff_self_left,
    sdiff_union_of_subset hsub]

/-- On a finite time window, the change of a sum over living cells is the sum of its
daughter-minus-parent changes over the intervening divisions. Simultaneous divisions are allowed. -/
lemma living_sum_event_balance {c h x t₀ s : ℝ} {ω : Seeds}
    (hc : Admissible c h) (hx : 0 ≤ x) (ht₀ : 0 ≤ t₀) (hst : t₀ ≤ s)
    (hω : ∀ u b, 0 < (ω (u, b) : ℝ) ∧ (ω (u, b) : ℝ) < 1)
    (hf : (bornLabels (limitCells c h x ω) s).Finite) (g : Word → ℝ) :
    let A := limitCells c h x ω
    labelSum (livingLabels A s) g - labelSum (livingLabels A t₀) g =
      labelSum (dividedLabels A s \ dividedLabels A t₀)
        (fun u => g (0 :: u) + g (1 :: u) - g u) := by
  classical
  let A := limitCells c h x ω
  let D := dividedLabels A s \ dividedLabels A t₀
  change labelSum (livingLabels A s) g - labelSum (livingLabels A t₀) g = _
  have hborn : bornLabels A t₀ ⊆ bornLabels A s := fun _ ⟨v, hv, h⟩ => ⟨v, hv, h.trans hst⟩
  have hdiv : dividedLabels A t₀ ⊆ dividedLabels A s :=
    fun _ ⟨v, t, hv, ht, h⟩ => ⟨v, t, hv, ht, h.trans hst⟩
  have hv : ∀ u v, A u = some v → ∀ t, v.division = some t → v.birth ≤ t :=
    fun _ _ h t ht => (limitCells_valid_interior hc hx hω h).2.2.2 t ht |>.1
  have hp (r : ℝ) (h : (bornLabels A r).Finite) :
      (dividedLabels A r).Finite ∧
        labelSum (bornLabels A r) g = labelSum (livingLabels A r) g +
          labelSum (dividedLabels A r) g := by
    rw [born_iff_living_or_divided hv] at h ⊢
    have hl := h.subset Set.subset_union_left
    have hd := h.subset Set.subset_union_right
    exact ⟨hd, labelSum_union hl hd (disjoint_living_divided A r) g⟩
  obtain ⟨hd₀, hp₀⟩ := hp t₀ (hf.subset hborn)
  obtain ⟨hd₁, hp₁⟩ := hp s hf
  have hd : D.Finite := hd₁.subset Set.sdiff_subset
  have heB := labelSum_sdiff_add hf hborn g
  have heD := labelSum_sdiff_add hd₁ hdiv g
  have hdis : Disjoint (List.cons 0 '' D) (List.cons 1 '' D) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨u, _, rfl⟩ ⟨v, _, he⟩
    exact (by decide : (1 : ℕ) ≠ 0) (List.cons.inj he).1
  rw [born_sdiff_eq ht₀, labelSum_union (hd.image _) (hd.image _) hdis,
    labelSum_cons_image hd, labelSum_cons_image hd] at heB
  change _ = labelSum D _
  rw [labelSum_eq hd, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← labelSum_eq hd, ← labelSum_eq hd, ← labelSum_eq hd]
  linarith

private lemma oldMass_child_of_division {c h x t₀ : ℝ} {ω : Seeds} {u : Word} {i : ℕ}
    {v : Cell} {t : ℝ} (hv : limitCells c h x ω u = some v)
    (hd : v.division = some t) (ht : t₀ < t) (hi : i < 2) :
    oldMass (limitCells c h x ω) ω t₀ (i :: u) =
      daughterFraction ω u i * oldMass (limitCells c h x ω) ω t₀ u := by
  have hborn : i :: u ∈ bornLabels (limitCells c h x ω) t :=
    limitCells_cons_born.2 ⟨hi, v, t, hv, hd, le_rfl⟩
  obtain ⟨w, hw, _⟩ := hborn
  obtain ⟨z, hz, ht', _⟩ := limitCells_child_data hw
  have he : z = v := Option.some.inj (hz.symm.trans hv)
  subst z
  have hb : w.birth = t := Option.some.inj (ht'.symm.trans hd)
  exact old_mass_lineage_recursion hw (hb ▸ ht)

private lemma after_cutoff_division {A : Cells} {u : Word} {t₀ s : ℝ}
    (hu : u ∈ dividedLabels A s \ dividedLabels A t₀) :
    ∃ v t, A u = some v ∧ v.division = some t ∧ t₀ < t ∧ t ≤ s := by
  obtain ⟨⟨v, t, hv, ht, hts⟩, hn⟩ := hu
  exact ⟨v, t, hv, ht, lt_of_not_ge (fun h => hn ⟨v, t, hv, ht, h⟩), hts⟩

/-- Sum of old masses alive at a physical time. -/
def oldMassTotal (A : Cells) (ω : Seeds) (t₀ s : ℝ) : ℝ :=
  labelSum (livingLabels A s) (oldMass A ω t₀)

/-- Sum of the squares of old masses alive at a physical time. -/
def oldMassSquares (A : Cells) (ω : Seeds) (t₀ s : ℝ) : ℝ :=
  labelSum (livingLabels A s) (fun u => (oldMass A ω t₀ u) ^ 2)

/-- The loss at a division with the given old mass and split fraction. -/
def oldMassLoss (o U : ℝ) : ℝ := 2 * U * (1 - U) * o ^ 2

/-- Splits conserve the sum of old masses over every finite subterminal window. -/
theorem old_mass_conserved {c h x t₀ s : ℝ} {ω : Seeds}
    (hc : Admissible c h) (hx : 0 ≤ x) (ht₀ : 0 ≤ t₀) (hst : t₀ ≤ s)
    (hω : ∀ u b, 0 < (ω (u, b) : ℝ) ∧ (ω (u, b) : ℝ) < 1)
    (hf : (bornLabels (limitCells c h x ω) s).Finite) :
    let A := limitCells c h x ω
    oldMassTotal A ω t₀ s = oldMassTotal A ω t₀ t₀ := by
  classical
  let A := limitCells c h x ω
  let o := oldMass A ω t₀
  let D := dividedLabels A s \ dividedLabels A t₀
  have he := living_sum_event_balance hc hx ht₀ hst hω hf o
  change labelSum (livingLabels A s) o - labelSum (livingLabels A t₀) o =
    labelSum D _ at he
  have hd : D.Finite := hf.subset fun u hu => by
    obtain ⟨v, t, hv, ht, _, hts⟩ := after_cutoff_division hu
    exact ⟨v, hv, ((limitCells_valid_interior hc hx hω hv).2.2.2 t ht).1.trans hts⟩
  rw [labelSum_eq hd, Finset.sum_eq_zero] at he
  · exact sub_eq_zero.mp he
  · intro u hu
    obtain ⟨v, t, hv, ht, hpost, _⟩ := after_cutoff_division (hd.mem_toFinset.mp hu)
    change o (0 :: u) + o (1 :: u) - o u = 0
    rw [show o (0 :: u) = _ from oldMass_child_of_division hv ht hpost (by decide : 0 < 2),
      show o (1 :: u) = _ from oldMass_child_of_division hv ht hpost (by decide : 1 < 2)]
    simp [daughterFraction, ← add_mul, o, A]

/-- The cumulative square-mass loss is exactly the sum over the intervening divisions. -/
theorem old_mass_squares_event_balance {c h x t₀ s : ℝ} {ω : Seeds}
    (hc : Admissible c h) (hx : 0 ≤ x) (ht₀ : 0 ≤ t₀) (hst : t₀ ≤ s)
    (hω : ∀ u b, 0 < (ω (u, b) : ℝ) ∧ (ω (u, b) : ℝ) < 1)
    (hf : (bornLabels (limitCells c h x ω) s).Finite) :
    let A := limitCells c h x ω
    oldMassSquares A ω t₀ t₀ - oldMassSquares A ω t₀ s =
      labelSum (dividedLabels A s \ dividedLabels A t₀)
        (fun u => oldMassLoss (oldMass A ω t₀ u) (ω (u, true))) := by
  classical
  let A := limitCells c h x ω
  let o := oldMass A ω t₀
  let D := dividedLabels A s \ dividedLabels A t₀
  have he := living_sum_event_balance hc hx ht₀ hst hω hf (fun u => (o u) ^ 2)
  change oldMassSquares A ω t₀ s - oldMassSquares A ω t₀ t₀ =
    labelSum D _ at he
  have hd : D.Finite := hf.subset fun u hu => by
    obtain ⟨v, t, hv, ht, _, hts⟩ := after_cutoff_division hu
    exact ⟨v, hv, ((limitCells_valid_interior hc hx hω hv).2.2.2 t ht).1.trans hts⟩
  have he' : labelSum D (fun u => (o (0 :: u)) ^ 2 + (o (1 :: u)) ^ 2 - (o u) ^ 2) =
      -labelSum D (fun u => oldMassLoss (o u) (ω (u, true))) := by
    simp only [labelSum_eq hd, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    obtain ⟨v, t, hv, ht, hpost, _⟩ := after_cutoff_division (hd.mem_toFinset.mp hu)
    rw [show o (0 :: u) = _ from oldMass_child_of_division hv ht hpost (by decide : 0 < 2),
      show o (1 :: u) = _ from oldMass_child_of_division hv ht hpost (by decide : 1 < 2)]
    simp only [daughterFraction, ite_true, one_ne_zero, ite_false, oldMassLoss]
    linarith only [old_square_split_drop (o u) (ω (u, true))]
  rw [he'] at he
  change _ = labelSum D _
  linarith

/-- Every living mass is bounded by the square root of the old-square sum plus elapsed time. -/
theorem living_mass_le_old_squares {c h x t₀ s : ℝ} {ω : Seeds} {u : Word} {v : Cell}
    (hc : Admissible c h) (hx : 0 ≤ x) (ht₀ : 0 ≤ t₀) (hst : t₀ ≤ s)
    (hω : ∀ u b, 0 < (ω (u, b) : ℝ) ∧ (ω (u, b) : ℝ) < 1)
    (hf : (bornLabels (limitCells c h x ω) s).Finite)
    (hv : limitCells c h x ω u = some v) (ha : alive v s) :
    v.mass + s - v.birth ≤
      Real.sqrt (oldMassSquares (limitCells c h x ω) ω t₀ s) + (s - t₀) := by
  let A := limitCells c h x ω
  let o := oldMass A ω t₀
  have hL : (livingLabels A s).Finite := hf.subset fun _ ⟨w, hw, ha⟩ => ⟨w, hw, ha.1⟩
  have hu : u ∈ hL.toFinset := hL.mem_toFinset.mpr ⟨v, hv, ha⟩
  have h := old_mass_le_sqrt_sum_sq (o := o) hu
  have hb := (old_mass_age_bounds hc hx ht₀ hω hv hst ha.1).2.2
  rw [oldMassSquares, labelSum_eq hL]
  linarith


/-- Almost every public cell table has finitely many births on every subterminal window. -/
lemma ae_limitCells_finite_births {c h x : ℝ} (hc : Admissible c h) (hx : 0 ≤ x) :
    ∀ᵐ ω ∂seedMeasure, ∀ s ∈ Ico 0 h, (bornLabels (limitCells c h x ω) s).Finite := by
  have he : ∀ᵐ ω ∂seedMeasure.prod seedMeasure,
      ∀ s ∈ Ico 0 h, (bornLabels (limitCells c h x ω.1) s).Finite := by
    change ∀ᵐ ω ∂generalSeedMeasure, _
    filter_upwards [ae_finite_births_all (transferProfile_signed hc) hx,
      generalCells_ae_eq_limitCells hc hx] with ω hf he
    rw [← he]
    exact hf
  filter_upwards [Measure.ae_ae_of_ae_prod he] with ω hω
  exact hω.exists.choose_spec

private lemma labelSum_nonneg {B : Set Word} (h : B.Finite) {g : Word → ℝ}
    (hg : ∀ u ∈ B, 0 ≤ g u) : 0 ≤ labelSum B g := by
  rw [labelSum_eq h]
  exact Finset.sum_nonneg fun u hu => hg u (h.mem_toFinset.mp hu)

private lemma finite_after_cutoff_division {c h x t₀ s : ℝ} {ω : Seeds}
    (hc : Admissible c h) (hx : 0 ≤ x)
    (hω : ∀ u b, 0 < (ω (u, b) : ℝ) ∧ (ω (u, b) : ℝ) < 1)
    (hf : (bornLabels (limitCells c h x ω) s).Finite) :
    (dividedLabels (limitCells c h x ω) s \ dividedLabels (limitCells c h x ω) t₀).Finite :=
  hf.subset fun _ hu => by
    obtain ⟨v, t, hv, ht, _, hts⟩ := after_cutoff_division hu
    exact ⟨v, hv, ((limitCells_valid_interior hc hx hω hv).2.2.2 t ht).1.trans hts⟩

/-- The old-square sum cannot increase between two subterminal times. -/
theorem old_mass_squares_nonincreasing {c h x t₀ s r : ℝ} {ω : Seeds}
    (hc : Admissible c h) (hx : 0 ≤ x) (ht₀ : 0 ≤ t₀) (hts : t₀ ≤ s) (hsr : s ≤ r)
    (hω : ∀ u b, 0 < (ω (u, b) : ℝ) ∧ (ω (u, b) : ℝ) < 1)
    (hf : (bornLabels (limitCells c h x ω) r).Finite) :
    let A := limitCells c h x ω
    oldMassSquares A ω t₀ r ≤ oldMassSquares A ω t₀ s := by
  let A := limitCells c h x ω
  let o := oldMass A ω t₀
  let D (t : ℝ) := dividedLabels A t \ dividedLabels A t₀
  let loss (u : Word) := oldMassLoss (o u) (ω (u, true))
  have hDr : (D r).Finite := finite_after_cutoff_division hc hx hω hf
  have hDs : D s ⊆ D r := fun _ ⟨⟨v, t, hv, ht, hts⟩, hn⟩ =>
    ⟨⟨v, t, hv, ht, hts.trans hsr⟩, hn⟩
  have hfs : (bornLabels A s).Finite :=
    hf.subset fun _ ⟨v, hv, hvs⟩ => ⟨v, hv, hvs.trans hsr⟩
  have her := old_mass_squares_event_balance hc hx ht₀ (hts.trans hsr) hω hf
  have hes := old_mass_squares_event_balance hc hx ht₀ hts hω hfs
  change oldMassSquares A ω t₀ t₀ - oldMassSquares A ω t₀ r = labelSum (D r) loss at her
  change oldMassSquares A ω t₀ t₀ - oldMassSquares A ω t₀ s = labelSum (D s) loss at hes
  have hmono : labelSum (D s) loss ≤ labelSum (D r) loss := by
    have he := labelSum_sdiff_add hDr hDs loss
    have hn := labelSum_nonneg (hDr.subset (sdiff_subset : D r \ D s ⊆ D r))
      (g := loss) fun u _ => by
        have hu := (ω (u, true)).2
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hu.1) (sub_nonneg.mpr hu.2))
          (sq_nonneg _)
    linarith
  linarith

/-- The initial old-square sum is bounded by initial old mass times the uniform mass bound. -/
theorem old_mass_initial_squares_bound {c h x t₀ : ℝ} {ω : Seeds}
    (hc : Admissible c h) (hx : 0 ≤ x) (ht₀ : 0 ≤ t₀)
    (hω : ∀ u b, 0 < (ω (u, b) : ℝ) ∧ (ω (u, b) : ℝ) < 1)
    (hf : (bornLabels (limitCells c h x ω) t₀).Finite) :
    let A := limitCells c h x ω
    oldMassSquares A ω t₀ t₀ ≤ (x + t₀) * oldMassTotal A ω t₀ t₀ := by
  let A := limitCells c h x ω
  let o := oldMass A ω t₀
  have hL : (livingLabels A t₀).Finite := hf.subset fun _ ⟨v, hv, ha⟩ => ⟨v, hv, ha.1⟩
  change labelSum (livingLabels A t₀) (fun u => (o u) ^ 2) ≤
    (x + t₀) * labelSum (livingLabels A t₀) o
  rw [labelSum_eq hL, labelSum_eq hL, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u hu
  obtain ⟨v, hv, ha⟩ := hL.mem_toFinset.mp hu
  obtain ⟨ho, ha₁, ha₂⟩ := old_mass_age_bounds hc hx ht₀ hω hv le_rfl ha.1
  have he := generalCells_eq_limitCells hc hx (ω, ω) hω u
  have hm := generalCells_birth_mass_le hc.1 hx (profile c) (ω, ω) u v (he.trans hv)
  have hb : o u ≤ x + t₀ := by
    change 0 ≤ v.mass + t₀ - v.birth - o u at ha₁
    linarith
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right hb ho

/-- Both total old mass and the initial square sum are positive almost surely. -/
theorem ae_old_mass_initial_pos {c h x t₀ : ℝ} (hc : Admissible c h) (hx : 0 ≤ x)
    (ht₀ : t₀ ∈ Ioo 0 h) :
    ∀ᵐ ω ∂seedMeasure,
      let A := limitCells c h x ω
      0 < oldMassTotal A ω t₀ t₀ ∧ 0 < oldMassSquares A ω t₀ t₀ := by
  filter_upwards [ae_limitCells_finite_births hc hx, positive_masses_at_positive_times hc hx,
    ae_interior_seeds] with ω hω hp hseed
  let A := limitCells c h x ω
  let o := oldMass A ω t₀
  have hseed' : ∀ u b, 0 < (ω (u, b) : ℝ) ∧ (ω (u, b) : ℝ) < 1 :=
    fun u b => hseed (u, b)
  have hf := hω t₀ ⟨ht₀.1.le, ht₀.2⟩
  have he : generalCells h (profile c) x (ω, ω) = A :=
    funext (generalCells_eq_limitCells hc hx (ω, ω) hseed')
  have hf' : (bornLabels (generalCells h (profile c) x (ω, ω)) t₀).Finite := he.symm ▸ hf
  obtain ⟨u, hu, _⟩ := finite_living_descendant hf' (u := []) rfl ht₀.1.le
  rw [he] at hu
  have hL : (livingLabels A t₀).Finite := hf.subset fun _ ⟨v, hv, ha⟩ => ⟨v, hv, ha.1⟩
  obtain ⟨v, hv, ha⟩ := hu
  have hmem : u ∈ hL.toFinset := hL.mem_toFinset.mpr ⟨v, hv, ha⟩
  have hbounds (u : Word) (hu : u ∈ hL.toFinset) : 0 ≤ o u := by
    obtain ⟨v, hv, ha⟩ := hL.mem_toFinset.mp hu
    exact (old_mass_age_bounds hc hx ht₀.1.le hseed' hv le_rfl ha.1).1
  obtain ⟨_, hlo, hhi⟩ := old_mass_age_bounds hc hx ht₀.1.le hseed' hv le_rfl ha.1
  have hpos : 0 < o u := by
    have hp' := hp t₀ ht₀ u v hv ha
    change v.mass + t₀ - v.birth - o u ≤ t₀ - t₀ at hhi
    linarith
  change 0 < labelSum (livingLabels A t₀) o ∧
    0 < labelSum (livingLabels A t₀) (fun i => (o i) ^ 2)
  rw [labelSum_eq hL, labelSum_eq hL]
  exact ⟨hpos.trans_le (Finset.single_le_sum hbounds hmem),
    (sq_pos_of_pos hpos).trans_le (Finset.single_le_sum (fun i _ => sq_nonneg (o i)) hmem)⟩

/-- The physical-time derivative of the time change is the rate per unit mass. -/
theorem terminalClock_hasDerivAt {c h b t : ℝ} (hc : Admissible c h)
    (hb : 0 ≤ b) (hbt : b ≤ t) (ht : t < h) :
    HasDerivAt (terminalClock c h b) (2 / signedSine c (h - t) ^ 2) t := by
  let f : ℝ → ℝ := fun r => 2 / signedSine c (h - r) ^ 2
  have hu : Continuous (fun r : ℝ => signedSine c (h - r)) :=
    continuous_signedSine.comp (show Continuous (fun r : ℝ => (c, h - r)) by fun_prop)
  have hm : Measurable f := (measurable_const (a := (2 : ℝ))).div (hu.measurable.pow_const 2)
  have hcont : ContinuousAt f t := continuousAt_const.div (hu.continuousAt.pow 2)
    (pow_ne_zero _ (signedSine_pos_of_admissible (admissible_remaining hc (hb.trans hbt) ht)).ne')
  exact intervalIntegral.integral_hasDerivAt_right
    ((clock_integrand_continuousOn hc hb hbt ht).intervalIntegrable_of_Icc hbt)
    hm.aestronglyMeasurable.stronglyMeasurableAtFilter hcont

/-- On a subterminal window the time change substitutes for the rate per unit mass. -/
theorem terminalClock_integral_substitution {c h t₀ b t : ℝ} (hc : Admissible c h)
    (ht₀ : 0 ≤ t₀) (hb : t₀ ≤ b) (hbt : b ≤ t) (ht : t < h)
    {g : ℝ → ℝ} (hg : ContinuousOn g (terminalClock c h t₀ '' Icc b t)) :
    (∫ r in b..t, g (terminalClock c h t₀ r) * (2 / signedSine c (h - r) ^ 2)) =
      ∫ θ in terminalClock c h t₀ b..terminalClock c h t₀ t, g θ := by
  apply intervalIntegral.integral_comp_mul_deriv'
  · rw [uIcc_of_le hbt]
    intro r hr
    exact terminalClock_hasDerivAt hc ht₀ (hb.trans hr.1) (hr.2.trans_lt ht)
  · rw [uIcc_of_le hbt]
    exact clock_integrand_continuousOn hc (ht₀.trans hb) hbt ht
  · simpa [uIcc_of_le hbt] using hg


/-! ## The distribution of one division time -/

private lemma terminal_divisionTimeReal_le_iff {h : ℝ} {f : ℝ → ℝ → ℝ} (P : TransferProfile h f)
    {b y s : ℝ} (hb : 0 ≤ b) (hy : 0 ≤ y) (hbs : b < s) (hs : s < h) (U : unitInterval) :
    (∃ t ≤ s, divisionTimeReal h f b y U = some t) ↔
      (U : ℝ) ≤ 1 - TransferProfile.survival h f b y s := by
  constructor
  · rintro ⟨t, hts, ht⟩
    rw [divisionTimeReal_threshold P hb hy U ht]
    rcases hts.eq_or_lt with rfl | hs'
    · rfl
    · exact (one_sub_survival_strict P hb hbs.le hs hy
        (divisionTimeReal_bounds U ht).1 hs' le_rfl).le
  · intro hu
    classical
    let H := divisionHits h f b y U
    have hmem : s ∈ H := ⟨hbs, hs, hu⟩
    have hne : H.Nonempty := ⟨s, hmem⟩
    refine ⟨sInf H, csInf_le ⟨b, fun _ hr => hr.1.le⟩ hmem, ?_⟩
    change (if H.Nonempty then some (sInf H) else none) = some (sInf H)
    rw [ite_eq_left hne]

/-- The probability of a division by a subterminal time is one minus the survival function. -/
theorem divisionTimeReal_cdf {h : ℝ} {f : ℝ → ℝ → ℝ} (P : TransferProfile h f)
    {b y s : ℝ} (hb : 0 ≤ b) (hy : 0 ≤ y) (hbs : b ≤ s) (hs : s < h) :
    (volume : Measure unitInterval).real {U | ∃ t ≤ s, divisionTimeReal h f b y U = some t} =
      1 - TransferProfile.survival h f b y s := by
  rcases hbs.eq_or_lt with rfl | hbs
  · rw [survival_self, sub_self, measureReal_def]
    have hz : {U | ∃ t ≤ b, divisionTimeReal h f b y U = some t} ⊆
        ({0} : Set unitInterval) := by
      rintro U ⟨t, htb, ht⟩
      have he : t = b := htb.antisymm (divisionTimeReal_bounds U ht).1
      subst t
      have hu := divisionTimeReal_threshold P hb hy U ht
      rw [survival_self, sub_self] at hu
      exact Set.mem_singleton_iff.2 (Subtype.ext hu)
    simp [measure_mono_null hz (measure_singleton _)]
  · let m := 1 - TransferProfile.survival h f b y s
    have hm : m ∈ Icc 0 1 := by
      constructor
      · have h := survival_strict P hb hbs.le hs hy le_rfl hbs le_rfl
        rw [survival_self] at h
        exact sub_nonneg.mpr h.le
      · have h : 0 ≤ TransferProfile.survival h f b y s := by
          rw [TransferProfile.survival, ite_eq_left hbs.le]
          exact (Real.exp_pos _).le
        dsimp [m]
        linarith
    let z : unitInterval := ⟨m, hm⟩
    have he : {U | ∃ t ≤ s, divisionTimeReal h f b y U = some t} = Iic z := by
      ext U
      exact terminal_divisionTimeReal_le_iff P hb hy hbs hs U
    rw [he, measureReal_def, unitInterval.volume_Iic, ENNReal.toReal_ofReal hm.1]

private def signedLineRate (c h b y r : ℝ) : ℝ :=
  (2 / signedSine c (h - r) ^ 2) * (y + r - b)

private lemma signedLineRate_eq_rate {c h b y r : ℝ} (hc : Admissible c h)
    (hr₀ : 0 ≤ r) (hr : r < h) :
    signedLineRate c h b y r = rate h (profile c) r (y + r - b) := by
  rw [signedLineRate, rate_signed (admissible_remaining hc hr₀ hr)]
  ring

private lemma signedLineHazard_eq {c h b y t : ℝ} (hc : Admissible c h)
    (hb : 0 ≤ b) (hbt : b ≤ t) (ht : t < h) :
    (∫ r in b..t, signedLineRate c h b y r) = hazard h (profile c) b y t := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hbt]
  intro r hr
  exact signedLineRate_eq_rate hc (hb.trans hr.1) (hr.2.trans_lt ht)

private lemma signedLineRate_continuousOn {c h b y t : ℝ} (hc : Admissible c h)
    (hb : 0 ≤ b) (hbt : b ≤ t) (ht : t < h) :
    ContinuousOn (signedLineRate c h b y) (Icc b t) := by
  unfold signedLineRate
  exact (clock_integrand_continuousOn hc hb hbt ht).mul
    (show Continuous (fun r : ℝ => y + r - b) by fun_prop).continuousOn

private lemma signedLineHazard_hasDerivAt {c h b y t : ℝ} (hc : Admissible c h)
    (hb : 0 ≤ b) (hbt : b ≤ t) (ht : t < h) :
    HasDerivAt (fun t => ∫ r in b..t, signedLineRate c h b y r)
      (signedLineRate c h b y t) t := by
  have hu : Continuous (fun r : ℝ => signedSine c (h - r)) :=
    continuous_signedSine.comp (show Continuous (fun r : ℝ => (c, h - r)) by fun_prop)
  have hm : Measurable (signedLineRate c h b y) := by
    unfold signedLineRate
    exact ((measurable_const (a := (2 : ℝ))).div (hu.measurable.pow_const 2)).mul (by fun_prop)
  have hcont : ContinuousAt (signedLineRate c h b y) t := by
    unfold signedLineRate
    exact (continuousAt_const.div (hu.continuousAt.pow 2)
      (pow_ne_zero _ (signedSine_pos_of_admissible (admissible_remaining hc (hb.trans hbt) ht)).ne')).mul
      (show Continuous (fun r : ℝ => y + r - b) by fun_prop).continuousAt
  exact intervalIntegral.integral_hasDerivAt_right
    ((signedLineRate_continuousOn hc hb hbt ht).intervalIntegrable_of_Icc hbt)
    hm.aestronglyMeasurable.stronglyMeasurableAtFilter hcont

/-- The one-cell expected integrated rate while it survives equals the probability
of a division in the window, before any random birth history is mixed in. -/
theorem signed_division_window_probability {c h b y a s : ℝ} (hc : Admissible c h)
    (hb : 0 ≤ b) (hy : 0 ≤ y) (hba : b ≤ a) (has : a ≤ s) (hs : s < h) :
    (volume : Measure unitInterval).real {U | ∃ t ≤ s, divisionTimeReal h (profile c) b y U = some t} -
      (volume : Measure unitInterval).real {U | ∃ t ≤ a, divisionTimeReal h (profile c) b y U = some t} =
      ∫ r in a..s, rate h (profile c) r (y + r - b) *
        TransferProfile.survival h (profile c) b y r := by
  rw [divisionTimeReal_cdf (transferProfile_signed hc) hb hy (hba.trans has) hs,
    divisionTimeReal_cdf (transferProfile_signed hc) hb hy hba (has.trans_lt hs)]
  let G : ℝ → ℝ := fun t => Real.exp (-(∫ r in b..t, signedLineRate c h b y r))
  have hG (t : ℝ) (hbt : b ≤ t) (hth : t < h) :
      G t = TransferProfile.survival h (profile c) b y t := by
    dsimp [G]
    rw [signedLineHazard_eq hc hb hbt hth, TransferProfile.survival, ite_eq_left hbt]
  have hderiv : ∀ t ∈ Icc a s,
      HasDerivAt (fun t => 1 - G t) (signedLineRate c h b y t * G t) t := by
    intro t ht'
    have hd := (signedLineHazard_hasDerivAt (y := y) hc hb (hba.trans ht'.1)
      (ht'.2.trans_lt hs)).neg.exp
    have hd' := hd.const_sub 1
    apply hd'.congr_deriv
    change -(G t * -signedLineRate c h b y t) = _
    ring
  have hGcont : ContinuousOn G (Icc a s) := by
    intro t ht'
    exact ((signedLineHazard_hasDerivAt (y := y) hc hb (hba.trans ht'.1)
      (ht'.2.trans_lt hs)).neg.exp.continuousAt).continuousWithinAt
  have hi := (((signedLineRate_continuousOn (y := y) hc hb (hba.trans has) hs).mono
    (Icc_subset_Icc_left hba)).mul hGcont).intervalIntegrable_of_Icc (μ := volume) has
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht' => hderiv t (by rwa [uIcc_of_le has] at ht')) hi
  calc
    _ = (1 - G s) - (1 - G a) := by rw [hG s (hba.trans has) hs, hG a hba (has.trans_lt hs)]
    _ = ∫ r in a..s, signedLineRate c h b y r * G r := hFTC.symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le has]
      intro r hr
      change signedLineRate c h b y r * G r =
        rate h (profile c) r (y + r - b) * TransferProfile.survival h (profile c) b y r
      rw [hG r (hba.trans hr.1) (hr.2.trans_lt hs),
        signedLineRate_eq_rate hc (hb.trans (hba.trans hr.1)) (hr.2.trans_lt hs)]


/-! ## Measurable birth histories and independent lifetime and split seeds -/

private def clockClamp (K r : ℝ) : ℝ := max 0 (min r K)

private lemma clockClamp_mem {K : ℝ} (hK : 0 ≤ K) (r : ℝ) :
    clockClamp K r ∈ Icc 0 K :=
  ⟨le_max_left _ _, max_le hK (min_le_right _ _)⟩

private lemma clockClamp_eq {K r : ℝ} (hr : r ∈ Icc 0 K) :
    clockClamp K r = r := by
  rw [clockClamp, min_eq_left hr.2, max_eq_right hr.1]

private def cappedDivision (c h R : ℝ) (p : (ℝ × ℝ) × unitInterval) : ℝ :=
  (divisionTimeTop h (profile c) (clockClamp h p.1.1) (clockClamp R p.1.2)
    (p.2 : ℝ)).untopD h

private lemma measurable_cappedDivision {c h R : ℝ} (hc : Admissible c h) (hR : 0 ≤ R) :
    Measurable (cappedDivision c h R) := by
  let g : (ℝ × ℝ) × unitInterval → ClockInput h R := fun p =>
    ⟨((clockClamp h p.1.1, clockClamp R p.1.2), p.2),
      clockClamp_mem hc.1.le _, clockClamp_mem hR _⟩
  have hg : Measurable g := by
    apply Measurable.subtype_mk
    unfold clockClamp
    fun_prop
  exact ((measurable_divisionTimeTop (transferProfile_signed hc)).comp hg).untopD h

private lemma cappedDivision_eq_getD {c h R b y : ℝ} (hc : Admissible c h)
    (hb : b ∈ Icc 0 h) (hy : y ∈ Icc 0 R) (U : unitInterval) :
    cappedDivision c h R ((b, y), U) = (divisionTime c h b y U).getD h := by
  change (divisionTimeTop h (profile c) (clockClamp h b) (clockClamp R y)
    (U : ℝ)).untopD h = _
  rw [clockClamp_eq hb, clockClamp_eq hy,
    ← divisionTimeGeneral_signed hc hb.1 U]
  change (divisionTimeTop h (profile c) b y (U : ℝ)).untopD h =
    (divisionTimeReal h (profile c) b y U).getD h
  rw [← divisionTimeTop_eq_real (transferProfile_signed hc) hb.1 hy.1 U]
  generalize divisionTimeTop h (profile c) b y (U : ℝ) = t
  cases t <;> rfl

private abbrev OldBirthData := ℝ × ℝ × ℝ

private def oldBirthData (c h x t₀ : ℝ) (ω : Seeds) : Word → OldBirthData
  | [] => (0, x, x + t₀)
  | i :: u =>
    let (b, y, o) := oldBirthData c h x t₀ ω u
    let t := cappedDivision c h (x + h) ((b, y), ω (u, false))
    let z := daughterFraction ω u i
    let m := z * (y + t - b)
    if i < 2 ∧ t < h then (t, m, if t ≤ t₀ then m + t₀ - t else z * o)
    else (h, 0, 0)

private lemma measurable_oldBirthData {c h x t₀ : ℝ} (hc : Admissible c h) (hx : 0 ≤ x)
    (u : Word) : Measurable (fun ω : Seeds => oldBirthData c h x t₀ ω u) := by
  induction u with
  | nil => exact measurable_const
  | cons i u ih =>
    let b (ω : Seeds) := (oldBirthData c h x t₀ ω u).1
    let y (ω : Seeds) := (oldBirthData c h x t₀ ω u).2.1
    let o (ω : Seeds) := (oldBirthData c h x t₀ ω u).2.2
    let t (ω : Seeds) := cappedDivision c h (x + h) ((b ω, y ω), ω (u, false))
    let z (ω : Seeds) := daughterFraction ω u i
    let m (ω : Seeds) := z ω * (y ω + t ω - b ω)
    have hb : Measurable b := ih.fst
    have hy : Measurable y := ih.snd.fst
    have ho : Measurable o := ih.snd.snd
    have ht : Measurable t :=
      (measurable_cappedDivision hc (add_nonneg hx hc.1.le)).comp
        ((hb.prodMk hy).prodMk (measurable_pi_apply _))
    have hz : Measurable z := by
      unfold z daughterFraction
      split
      · exact measurable_subtype_coe.comp (measurable_pi_apply _)
      · exact measurable_const.sub (measurable_subtype_coe.comp (measurable_pi_apply _))
    have hm : Measurable m := hz.mul ((hy.add ht).sub hb)
    classical
    change Measurable (fun ω =>
      if i < 2 ∧ t ω < h then (t ω, m ω, if t ω ≤ t₀ then m ω + t₀ - t ω else z ω * o ω)
      else (h, 0, 0))
    exact (ht.prodMk (hm.prodMk
      (Measurable.ite (measurableSet_le ht measurable_const)
        ((hm.add_const t₀).sub ht) (hz.mul ho)))).ite
      ((MeasurableSet.const (i < 2)).inter (measurableSet_lt ht measurable_const))
      measurable_const

private def lineageHistoryIndices : Word → Finset (Word × Bool)
  | [] => ∅
  | _ :: u => insert (u, false) (insert (u, true) (lineageHistoryIndices u))

private lemma lineageHistoryIndices_length {u : Word} {j : Word × Bool}
    (hj : j ∈ lineageHistoryIndices u) : j.1.length < u.length := by
  induction u with
  | nil => simp [lineageHistoryIndices] at hj
  | cons i u ih =>
    simp only [lineageHistoryIndices, Finset.mem_insert] at hj
    rcases hj with rfl | rfl | hj
    · simp
    · simp
    · exact (ih hj).trans (by simp)

private lemma oldBirthData_eq_of_eqOn {c h x t₀ : ℝ} {ω η : Seeds} {u : Word}
    (he : ∀ j ∈ lineageHistoryIndices u, ω j = η j) :
    oldBirthData c h x t₀ ω u = oldBirthData c h x t₀ η u := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    have hb := ih (fun j hj => he j (by simp [lineageHistoryIndices, hj]))
    have hf := he (u, false) (by simp [lineageHistoryIndices])
    have ht := he (u, true) (by simp [lineageHistoryIndices])
    simp only [oldBirthData, hb, hf, daughterFraction, ht]

private lemma oldBirthData_eq_limitCells {c h x t₀ : ℝ} (hc : Admissible c h) (hx : 0 ≤ x)
    {ω : Seeds} (hω : ∀ u b, 0 < (ω (u, b) : ℝ) ∧ (ω (u, b) : ℝ) < 1) (u : Word) :
    oldBirthData c h x t₀ ω u =
      match limitCells c h x ω u with
      | none => (h, 0, 0)
      | some v => (v.birth, v.mass, oldMass (limitCells c h x ω) ω t₀ u) := by
  induction u with
  | nil => simp [oldBirthData, limitCells, oldMass]
  | cons i u ih =>
    rw [oldBirthData, ih]
    by_cases hi : i < 2
    · cases hv : limitCells c h x ω u with
      | none =>
        have hnone : divisionTime c h h 0 (ω (u, false)) = none := by
          cases hd : divisionTime c h h 0 (ω (u, false)) with
          | none => rfl
          | some t =>
            have he := divisionTimeGeneral_signed (b := h) (y := 0) hc hc.1.le (ω (u, false))
            rw [← he] at hd
            change divisionTimeReal h (profile c) h 0 (ω (u, false)) = some t at hd
            exact ((divisionTimeReal_bounds _ hd).2.not_ge (divisionTimeReal_bounds _ hd).1).elim
        have hcap := cappedDivision_eq_getD (R := x + h) hc
          ⟨hc.1.le, le_rfl⟩ ⟨le_rfl, add_nonneg hx hc.1.le⟩ (ω (u, false))
        simp [hi, hv, hcap, hnone, limitCells, hi.not_ge]
      | some v =>
        have hv' := limitCells_valid_interior hc hx hω hv
        have he := generalCells_eq_limitCells hc hx (ω, ω) hω u
        have hy := (generalCells_birth_mass_le hc.1 hx (profile c) (ω, ω) u v (he.trans hv)).trans
          (add_le_add_right hv'.2.1.le x)
        have hcap := cappedDivision_eq_getD hc ⟨hv'.1, hv'.2.1.le⟩
          ⟨hv'.2.2.1, hy⟩ (ω (u, false))
        have hown : v.division = divisionTime c h v.birth v.mass (ω (u, false)) := by
          rw [← divisionTimeGeneral_signed hc hv'.1]
          exact generalCells_division_eq (ω, ω) u v (he.trans hv)
        cases hd : v.division with
        | none =>
          simp [limitCells, hv, hi.not_ge, hd, hcap, ← hown]
        | some t =>
          have hth := (hv'.2.2.2 t hd).2
          simp [limitCells, oldMass, daughterFraction, hv, hi, hi.not_ge, hd, hcap, ← hown, hth]
    · simp [limitCells, hi, not_lt.mp hi]


private lemma iIndepFun_seedMeasure :
    iIndepFun (fun i (ω : Seeds) => ω i) seedMeasure := by
  exact iIndepFun_infinitePi (X := fun _ (v : unitInterval) => v) (fun _ => measurable_id)

private abbrev OwnSeeds := unitInterval × unitInterval

private def ownSeeds (u : Word) (ω : Seeds) : OwnSeeds :=
  (ω (u, false), ω (u, true))

private lemma measurable_ownSeeds (u : Word) : Measurable (ownSeeds u) :=
  (measurable_pi_apply _).prodMk (measurable_pi_apply _)

private lemma ownSeeds_law (u : Word) :
    seedMeasure.map (ownSeeds u) =
      (volume : Measure unitInterval).prod (volume : Measure unitInterval) := by
  have he := iIndepFun_seedMeasure.indepFun (i := (u, false)) (j := (u, true)) (by simp)
  unfold ownSeeds
  rw [he.map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable
    (measurable_pi_apply _).aemeasurable,
    seedMeasure_map_eval, seedMeasure_map_eval]

private lemma oldBirthData_indepFun_ownSeeds {c h x t₀ : ℝ}
    (hc : Admissible c h) (hx : 0 ≤ x) (u : Word) :
    IndepFun (fun ω : Seeds => oldBirthData c h x t₀ ω u) (ownSeeds u) seedMeasure := by
  classical
  let S := lineageHistoryIndices u
  let T : Finset (Word × Bool) := {(u, false), (u, true)}
  have hdis : Disjoint S T := by
    apply Finset.disjoint_left.2
    intro j hj hjT
    have hl := lineageHistoryIndices_length hj
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hjT
    rcases hjT with rfl | rfl <;> exact (lt_irrefl _ hl)
  let ext : (S → unitInterval) → Seeds := fun ω j =>
    if h : j ∈ S then ω ⟨j, h⟩ else 0
  have hext : Measurable ext := by
    apply Measurable.of_eval
    intro j
    unfold ext
    split
    · exact measurable_pi_apply _
    · exact measurable_const
  let F : (S → unitInterval) → OldBirthData := fun ω => oldBirthData c h x t₀ (ext ω) u
  have hF : Measurable F := (measurable_oldBirthData hc hx u).comp hext
  let G : (T → unitInterval) → OwnSeeds := fun ω =>
    (ω ⟨(u, false), by simp [T]⟩, ω ⟨(u, true), by simp [T]⟩)
  have hG : Measurable G := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hind := (iIndepFun_seedMeasure.indepFun_finset S T hdis
    (fun j => measurable_pi_apply j)).comp hF hG
  have he : (fun ω : Seeds => oldBirthData c h x t₀ ω u) =
      F ∘ (fun ω (j : S) => ω j) := by
    funext ω
    apply oldBirthData_eq_of_eqOn
    intro j hj
    have hS : j ∈ S := hj
    simp [ext, hS]
  rw [he]
  exact hind

/-- The joint law of a cell's old birth data and its own seeds factors into the
ancestor-data law and two independent uniform laws. -/
private lemma oldBirthData_ownSeeds_law {c h x t₀ : ℝ}
    (hc : Admissible c h) (hx : 0 ≤ x) (u : Word) :
    seedMeasure.map (fun ω => (oldBirthData c h x t₀ ω u, ownSeeds u ω)) =
      (seedMeasure.map (fun ω => oldBirthData c h x t₀ ω u)).prod
        ((volume : Measure unitInterval).prod (volume : Measure unitInterval)) := by
  rw [(oldBirthData_indepFun_ownSeeds (t₀ := t₀) hc hx u).map_prod_eq_prod_map_map
    (measurable_oldBirthData hc hx u).aemeasurable (measurable_ownSeeds u).aemeasurable,
    ownSeeds_law]


private abbrev uniformPair : Measure OwnSeeds :=
  (volume : Measure unitInterval).prod (volume : Measure unitInterval)

private lemma cappedDivision_cdf {c h R b y s : ℝ} (hc : Admissible c h)
    (hb : b ∈ Icc 0 h) (hy : y ∈ Icc 0 R) (hs : s < h) :
    (volume : Measure unitInterval).real {U | cappedDivision c h R ((b, y), U) ≤ s} =
      1 - TransferProfile.survival h (profile c) b y s := by
  have he : {U | cappedDivision c h R ((b, y), U) ≤ s} =
      {U | ∃ t ≤ s, divisionTimeReal h (profile c) b y U = some t} := by
    ext U
    change cappedDivision c h R ((b, y), U) ≤ s ↔ _
    rw [cappedDivision_eq_getD hc hb hy U, ← divisionTimeGeneral_signed hc hb.1 U]
    change (divisionTimeReal h (profile c) b y U).getD h ≤ s ↔ _
    cases ht : divisionTimeReal h (profile c) b y U with
    | none => simp [hs.not_ge, ht]
    | some t => simp [ht]
  rw [he]
  by_cases hbs : b ≤ s
  · exact divisionTimeReal_cdf (transferProfile_signed hc) hb.1 hy.1 hbs hs
  · have hz : {U | ∃ t ≤ s, divisionTimeReal h (profile c) b y U = some t} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      rintro U ⟨t, hts, ht⟩
      exact hbs ((divisionTimeReal_bounds U ht).1.trans hts)
    simp [hz, TransferProfile.survival, hbs]

private def lineageLoss (c h R t₀ s : ℝ) (p : OldBirthData × OwnSeeds) : ℝ :=
  let t := cappedDivision c h R ((p.1.1, p.1.2.1), p.2.1)
  if t₀ < t ∧ t ≤ s then oldMassLoss p.1.2.2 p.2.2 else 0

private def lineageDrift (c h R r : ℝ) (p : OldBirthData × OwnSeeds) : ℝ :=
  let t := cappedDivision c h R ((p.1.1, p.1.2.1), p.2.1)
  if p.1.1 ≤ r ∧ r < t then signedLineRate c h p.1.1 p.1.2.1 r * p.1.2.2 ^ 2 / 3 else 0

private lemma lineageLoss_integral_uniform {c h R t₀ s : ℝ} (hc : Admissible c h) (hR : 0 ≤ R)
    (ht : t₀ ≤ s) (hs : s < h) (B : OldBirthData)
    (hb : B.1 ∈ Icc 0 h) (hy : B.2.1 ∈ Icc 0 R) :
    (∫ z, lineageLoss c h R t₀ s (B, z) ∂uniformPair) =
      (TransferProfile.survival h (profile c) B.1 B.2.1 t₀ -
        TransferProfile.survival h (profile c) B.1 B.2.1 s) * (B.2.2 ^ 2 / 3) := by
  let d (U : unitInterval) := cappedDivision c h R ((B.1, B.2.1), U)
  let E (r : ℝ) := {U | d U ≤ r}
  have hd : Measurable d := (measurable_cappedDivision hc hR).comp (by fun_prop)
  have hE (r : ℝ) : MeasurableSet (E r) := measurableSet_le hd measurable_const
  have he : (fun z => lineageLoss c h R t₀ s (B, z)) =
      fun z : OwnSeeds => (E s \ E t₀).indicator (fun _ => (1 : ℝ)) z.1 *
        oldMassLoss B.2.2 z.2 := by
    classical
    funext z
    by_cases h₁ : t₀ < d z.1 <;> by_cases h₂ : d z.1 ≤ s <;>
      simp [lineageLoss, E, d, h₁, h₂, not_le.mpr, not_lt.mp]
  have hsub : E t₀ ⊆ E s := fun _ h => h.trans ht
  rw [he, integral_prod_mul ((E s \ E t₀).indicator (fun _ => (1 : ℝ)))
    (fun z : unitInterval => oldMassLoss B.2.2 z), integral_indicator_const (1 : ℝ) ((hE s).diff (hE t₀)), smul_eq_mul, mul_one,
    measureReal_sdiff hsub (hE t₀),
    cappedDivision_cdf hc hb hy hs, cappedDivision_cdf hc hb hy (ht.trans_lt hs)]
  have hmean := old_square_split_mean B.2.2
  change (1 - TransferProfile.survival h (profile c) B.1 B.2.1 s -
      (1 - TransferProfile.survival h (profile c) B.1 B.2.1 t₀)) *
      (∫ U : unitInterval, 2 * (U : ℝ) * (1 - (U : ℝ)) * B.2.2 ^ 2) = _
  rw [hmean]
  ring

private lemma lineageDrift_integral_uniform {c h R r : ℝ} (hc : Admissible c h) (hR : 0 ≤ R)
    (hr : r < h) (B : OldBirthData) (hb : B.1 ∈ Icc 0 h) (hy : B.2.1 ∈ Icc 0 R) :
    (∫ z, lineageDrift c h R r (B, z) ∂uniformPair) =
      if B.1 ≤ r then
        (signedLineRate c h B.1 B.2.1 r * TransferProfile.survival h (profile c) B.1 B.2.1 r) *
          (B.2.2 ^ 2 / 3)
      else 0 := by
  by_cases hbr : B.1 ≤ r
  · let d (U : unitInterval) := cappedDivision c h R ((B.1, B.2.1), U)
    let E := {U | d U ≤ r}
    have hd : Measurable d := (measurable_cappedDivision hc hR).comp (by fun_prop)
    have hE : MeasurableSet E := measurableSet_le hd measurable_const
    have he : (fun z => lineageDrift c h R r (B, z)) =
        fun z : OwnSeeds => Eᶜ.indicator
          (fun _ => signedLineRate c h B.1 B.2.1 r * B.2.2 ^ 2 / 3) z.1 * 1 := by
      classical
      funext z
      by_cases hz : r < d z.1
      · have hn : ¬ d z.1 ≤ r := not_le.mpr hz
        simp [lineageDrift, d, E, hbr, hz, hn]
      · simp [lineageDrift, d, E, hbr, hz, not_lt.mp hz]
    rw [ite_eq_left hbr, he, integral_prod_mul
      (Eᶜ.indicator (fun _ => signedLineRate c h B.1 B.2.1 r * B.2.2 ^ 2 / 3))
      (fun _ : unitInterval => (1 : ℝ)), integral_indicator_const _ hE.compl,
      measureReal_compl hE, cappedDivision_cdf hc hb hy hr]
    simp only [integral_const, probReal_univ, mul_one, smul_eq_mul]
    ring
  · simp [lineageDrift, hbr]


private lemma lineage_compensator_fixed_data {c h R t₀ s : ℝ} (hc : Admissible c h)
    (hR : 0 ≤ R) (ht : t₀ ≤ s) (hs : s < h) (B : OldBirthData)
    (hb : B.1 ∈ Icc 0 h) (hy : B.2.1 ∈ Icc 0 R) :
    (∫ z, lineageLoss c h R t₀ s (B, z) ∂uniformPair) =
      ∫ r in t₀..s, ∫ z, lineageDrift c h R r (B, z) ∂uniformPair := by
  rw [lineageLoss_integral_uniform hc hR ht hs B hb hy]
  let f := fun r => ∫ z, lineageDrift c h R r (B, z) ∂uniformPair
  change _ = ∫ r in t₀..s, f r
  by_cases hbs : B.1 ≤ s
  · let a := max t₀ B.1
    have hta : t₀ ≤ a := le_max_left _ _
    have hba : B.1 ≤ a := le_max_right _ _
    have has : a ≤ s := max_le ht hbs
    have hs₀ : TransferProfile.survival h (profile c) B.1 B.2.1 t₀ =
        TransferProfile.survival h (profile c) B.1 B.2.1 a := by
      rcases le_or_gt B.1 t₀ with hb₀ | hb₀
      · rw [show a = t₀ from max_eq_left hb₀]
      · rw [show a = B.1 from max_eq_right hb₀.le, survival_self,
          TransferProfile.survival, ite_eq_right hb₀.not_ge]
    have hz : f =ᵐ[volume.restrict (Ι t₀ a)] fun _ => 0 := by
      rw [uIoc_of_le hta]
      rcases le_or_gt B.1 t₀ with hb₀ | hb₀
      · rw [show a = t₀ from max_eq_left hb₀, Ioc_self, Measure.restrict_empty, ae_zero]
        exact Filter.eventually_bot
      · change ∀ᵐ r ∂volume.restrict (Ioc t₀ a), f r = 0
        rw [ae_restrict_iff' measurableSet_Ioc]
        have hae : ∀ᵐ r ∂(volume : Measure ℝ), r ∉ ({B.1} : Set ℝ) :=
          measure_eq_zero_iff_ae_notMem.mp (measure_singleton _)
        filter_upwards [hae] with r hr hr₀
        have hra : r ≤ B.1 := by simpa [a, max_eq_right hb₀.le] using hr₀.2
        rw [show f r = _ from lineageDrift_integral_uniform hc hR (hra.trans_lt (hbs.trans_lt hs))
          B hb hy, ite_eq_right (lt_of_le_of_ne hra (fun h => hr (mem_singleton_iff.2 h))).not_ge]
    have hi₁ : IntervalIntegrable f volume t₀ a := (intervalIntegrable_const (c := (0 : ℝ))).congr_ae hz.symm
    have hG (r : ℝ) (hr : r ∈ Icc a s) :
        f r = (signedLineRate c h B.1 B.2.1 r *
          Real.exp (-(∫ v in B.1..r, signedLineRate c h B.1 B.2.1 v))) * (B.2.2 ^ 2 / 3) := by
      have hbr := hba.trans hr.1
      have hrh := hr.2.trans_lt hs
      rw [show f r = _ from lineageDrift_integral_uniform hc hR hrh B hb hy,
        ite_eq_left hbr, signedLineHazard_eq hc hb.1 hbr hrh,
        TransferProfile.survival, ite_eq_left hbr]
    have hGcont : ContinuousOn (fun r =>
        (signedLineRate c h B.1 B.2.1 r *
          Real.exp (-(∫ v in B.1..r, signedLineRate c h B.1 B.2.1 v))) * (B.2.2 ^ 2 / 3))
        (Icc a s) := by
      apply ContinuousOn.mul _ continuousOn_const
      apply ContinuousOn.mul ((signedLineRate_continuousOn hc hb.1 hbs hs).mono (Icc_subset_Icc_left hba))
      intro r hr
      exact ((signedLineHazard_hasDerivAt (y := B.2.1) hc hb.1 (hba.trans hr.1)
        (hr.2.trans_lt hs)).neg.exp.continuousAt).continuousWithinAt
    have hi₂ : IntervalIntegrable f volume a s :=
      (hGcont.congr hG).intervalIntegrable_of_Icc has
    have hz₀ : (∫ r in t₀..a, f r) = 0 :=
      (intervalIntegral.integral_congr_ae_restrict hz).trans intervalIntegral.integral_zero
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, hz₀, zero_add, hs₀]
    have he := signed_division_window_probability hc hb.1 hy.1 hba has hs
    rw [divisionTimeReal_cdf (transferProfile_signed hc) hb.1 hy.1 hbs hs,
      divisionTimeReal_cdf (transferProfile_signed hc) hb.1 hy.1 hba (has.trans_lt hs)] at he
    have he' : TransferProfile.survival h (profile c) B.1 B.2.1 a -
        TransferProfile.survival h (profile c) B.1 B.2.1 s =
        ∫ r in a..s, rate h (profile c) r (B.2.1 + r - B.1) *
          TransferProfile.survival h (profile c) B.1 B.2.1 r := by linarith only [he]
    rw [he', ← intervalIntegral.integral_mul_const]
    symm
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le has]
    intro r hr
    rw [show f r = _ from lineageDrift_integral_uniform hc hR (hr.2.trans_lt hs) B hb hy,
      ite_eq_left (hba.trans hr.1),
      signedLineRate_eq_rate hc (hb.1.trans (hba.trans hr.1)) (hr.2.trans_lt hs)]
  · have hbt := fun r (hr : r ≤ s) => not_le.mpr (hr.trans_lt (lt_of_not_ge hbs))
    rw [TransferProfile.survival, ite_eq_right (hbt t₀ ht),
      TransferProfile.survival, ite_eq_right hbs, sub_self, zero_mul]
    symm
    apply intervalIntegral.integral_zero_ae
    filter_upwards with r hr
    rw [uIoc_of_le ht] at hr
    rw [show f r = _ from lineageDrift_integral_uniform hc hR (hr.2.trans_lt hs) B hb hy,
      ite_eq_right (hbt r hr.2)]


private lemma measurable_lineageLoss {c h R t₀ s : ℝ} (hc : Admissible c h) (hR : 0 ≤ R) :
    Measurable (lineageLoss c h R t₀ s) := by
  let F (p : OldBirthData × OwnSeeds) :=
    cappedDivision c h R ((p.1.1, p.1.2.1), p.2.1)
  have hF : Measurable F := (measurable_cappedDivision hc hR).comp (by fun_prop)
  exact Measurable.ite ((measurableSet_lt measurable_const hF).inter
    (measurableSet_le hF measurable_const)) (by unfold oldMassLoss; fun_prop) measurable_const

private lemma measurable_lineageDrift {c h R : ℝ} (hc : Admissible c h) (hR : 0 ≤ R) :
    Measurable (fun p : ℝ × (OldBirthData × OwnSeeds) => lineageDrift c h R p.1 p.2) := by
  let F (p : ℝ × (OldBirthData × OwnSeeds)) :=
    cappedDivision c h R ((p.2.1.1, p.2.1.2.1), p.2.2.1)
  have hF : Measurable F := (measurable_cappedDivision hc hR).comp (by fun_prop)
  have hu : Measurable (fun p : ℝ × (OldBirthData × OwnSeeds) => signedSine c (h - p.1)) :=
    continuous_signedSine.measurable.comp
      (show Measurable (fun p : ℝ × (OldBirthData × OwnSeeds) => (c, h - p.1)) by fun_prop)
  change Measurable (fun p : ℝ × (OldBirthData × OwnSeeds) =>
    if p.2.1.1 ≤ p.1 ∧ p.1 < F p then
      signedLineRate c h p.2.1.1 p.2.1.2.1 p.1 * p.2.1.2.2 ^ 2 / 3 else 0)
  apply Measurable.ite
    ((measurableSet_le (by fun_prop) measurable_fst).inter (measurableSet_lt measurable_fst hF))
  · unfold signedLineRate
    exact (((measurable_const.div (hu.pow_const 2)).mul (by fun_prop)).mul
      (by fun_prop)).div_const 3
  · exact measurable_const

private lemma ae_oldBirthData_bounds {c h x t₀ : ℝ} (hc : Admissible c h) (hx : 0 ≤ x)
    (ht₀ : t₀ ∈ Ico 0 h) (u : Word) :
    ∀ᵐ ω ∂seedMeasure,
      let B := oldBirthData c h x t₀ ω u
      B.1 ∈ Icc 0 h ∧ B.2.1 ∈ Icc 0 (x + h) ∧ B.2.2 ∈ Icc 0 (x + h) := by
  filter_upwards [ae_interior_seeds] with ω hω
  have hseed : ∀ u b, 0 < (ω (u, b) : ℝ) ∧ (ω (u, b) : ℝ) < 1 := fun v b => hω (v, b)
  dsimp only
  rw [oldBirthData_eq_limitCells hc hx hseed]
  cases hv : limitCells c h x ω u with
  | none => exact ⟨⟨hc.1.le, le_rfl⟩, ⟨le_rfl, add_nonneg hx hc.1.le⟩, ⟨le_rfl, add_nonneg hx hc.1.le⟩⟩
  | some v =>
    have hv' := limitCells_valid_interior hc hx hseed hv
    have he := generalCells_eq_limitCells hc hx (ω, ω) hseed u
    have hm := generalCells_birth_mass_le hc.1 hx (profile c) (ω, ω) u v (he.trans hv)
    have hmax : max t₀ v.birth ≤ h := max_le ht₀.2.le hv'.2.1.le
    have ho := old_mass_age_bounds hc hx ht₀.1 hseed hv (le_max_left _ _) (le_max_right _ _)
    exact ⟨⟨hv'.1, hv'.2.1.le⟩, ⟨hv'.2.2.1, by linarith [hv'.2.1]⟩,
      ⟨ho.1, by linarith [ho.2.1]⟩⟩

private lemma lineageLoss_bound {c h R t₀ s : ℝ} {B : OldBirthData} (ho : B.2.2 ∈ Icc 0 R)
    (z : OwnSeeds) :
    ‖lineageLoss c h R t₀ s (B, z)‖ ≤ 2 * R ^ 2 := by
  have hU : 0 ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 1 := z.2.2
  have hV : 0 ≤ 1 - (z.2 : ℝ) := sub_nonneg.mpr hU.2
  have ho₂ : B.2.2 ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ ho.1 ho.2 _
  simp only [lineageLoss]
  split
  · rw [oldMassLoss, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hU.1) hV) (sq_nonneg _))]
    have h : 2 * (z.2 : ℝ) * (1 - (z.2 : ℝ)) ≤ 2 := by
      nlinarith [mul_nonneg hU.1 hU.1]
    exact mul_le_mul h ho₂ (sq_nonneg _) (by norm_num)
  · simp [sq_nonneg R]

private lemma clockRate_bound {c h t₀ s : ℝ} (hc : Admissible c h)
    (ht₀ : 0 ≤ t₀) (hts : t₀ ≤ s) (hs : s < h) :
    ∃ K ≥ 0, ∀ r ∈ Icc t₀ s, 2 / signedSine c (h - r) ^ 2 ≤ K := by
  obtain ⟨r, hr, hK⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hts)
    (clock_integrand_continuousOn hc ht₀ hts hs)
  exact ⟨_, div_nonneg (by norm_num) (sq_nonneg _), hK⟩

private lemma lineageDrift_nonneg {c h R r : ℝ} {B : OldBirthData} (hy : 0 ≤ B.2.1)
    (z : OwnSeeds) : 0 ≤ lineageDrift c h R r (B, z) := by
  simp only [lineageDrift]
  split
  · rename_i h
    unfold signedLineRate
    have hm : 0 ≤ B.2.1 + r - B.1 := by linarith [h.1]
    positivity
  · exact le_rfl

private lemma lineageDrift_bound {c h R r s K : ℝ} {B : OldBirthData}
    (hb : 0 ≤ B.1) (hy : B.2.1 ∈ Icc 0 R) (ho : B.2.2 ∈ Icc 0 R)
    (hrs : r ≤ s) (hs : 0 ≤ s) (hK : 0 ≤ K)
    (hKr : 2 / signedSine c (h - r) ^ 2 ≤ K) (z : OwnSeeds) :
    ‖lineageDrift c h R r (B, z)‖ ≤ K * (R + s) * R ^ 2 / 3 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (lineageDrift_nonneg hy.1 z)]
  simp only [lineageDrift]
  split
  · rename_i h
    unfold signedLineRate
    have hm : 0 ≤ B.2.1 + r - B.1 := by linarith [hy.1, h.1]
    have hu : B.2.1 + r - B.1 ≤ R + s := by linarith [hy.2]
    have ho₂ : B.2.2 ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ ho.1 ho.2 _
    have hKpos : 0 ≤ K * (R + s) := mul_nonneg hK (add_nonneg (hy.1.trans hy.2) hs)
    gcongr
  · have hR := ho.1.trans ho.2
    positivity

private lemma lineage_conditional_integral {c h x t₀ : ℝ} (hc : Admissible c h) (hx : 0 ≤ x)
    (u : Word) {G : OldBirthData × OwnSeeds → ℝ} (hG : Measurable G)
    (hi : Integrable (fun ω => G (oldBirthData c h x t₀ ω u, ownSeeds u ω)) seedMeasure) :
    (∫ ω, G (oldBirthData c h x t₀ ω u, ownSeeds u ω) ∂seedMeasure) =
      ∫ ω, ∫ z, G (oldBirthData c h x t₀ ω u, z) ∂uniformPair ∂seedMeasure := by
  let B (ω : Seeds) := oldBirthData c h x t₀ ω u
  have hB : Measurable B := measurable_oldBirthData hc hx u
  have hZ := hB.prodMk (measurable_ownSeeds u)
  have hp := oldBirthData_ownSeeds_law (t₀ := t₀) hc hx u
  have hi' := (integrable_map_measure hG.aestronglyMeasurable hZ.aemeasurable).2 hi
  rw [hp] at hi'
  calc
    _ = ∫ z, G z ∂(seedMeasure.map B).prod uniformPair := by
      rw [← hp, integral_map hZ.aemeasurable hG.aestronglyMeasurable]
    _ = ∫ b, ∫ z, G (b, z) ∂uniformPair ∂seedMeasure.map B := integral_prod G hi'
    _ = _ := integral_map hB.aemeasurable
      hG.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable

/-- On a finite time window, integrating first over a single cell's own lifetime and
split seeds gives its compensating drift, with the ancestral birth history integrated out. -/
private lemma lineage_compensator {c h x t₀ s : ℝ} (hc : Admissible c h) (hx : 0 ≤ x)
    (ht₀ : 0 ≤ t₀) (hts : t₀ ≤ s) (hs : s < h) (u : Word) :
    let p := fun ω : Seeds => (oldBirthData c h x t₀ ω u, ownSeeds u ω)
    (∫ ω, lineageLoss c h (x + h) t₀ s (p ω) ∂seedMeasure) =
      ∫ r in t₀..s, ∫ ω, lineageDrift c h (x + h) r (p ω) ∂seedMeasure := by
  let R := x + h
  let B (ω : Seeds) := oldBirthData c h x t₀ ω u
  let p (ω : Seeds) := (B ω, ownSeeds u ω)
  have hR : 0 ≤ R := add_nonneg hx hc.1.le
  have hg := ae_oldBirthData_bounds hc hx ⟨ht₀, hts.trans_lt hs⟩ u
  have hp : Measurable p := (measurable_oldBirthData hc hx u).prodMk (measurable_ownSeeds u)
  have hm := measurable_lineageLoss (t₀ := t₀) (s := s) hc hR
  have hi : Integrable (fun ω => lineageLoss c h R t₀ s (p ω)) seedMeasure :=
    Integrable.of_bound (hm.comp hp).aestronglyMeasurable _ (hg.mono fun ω h => lineageLoss_bound h.2.2 _)
  obtain ⟨K, hK, hKbound⟩ := clockRate_bound hc ht₀ hts hs
  let C := K * (R + s) * R ^ 2 / 3
  have hs₀ := ht₀.trans hts
  let F (r : ℝ) (ω : Seeds) := ∫ z, lineageDrift c h R r (B ω, z) ∂uniformPair
  have hF : StronglyMeasurable (Function.uncurry F) := by
    have hm' : Measurable (fun q : (ℝ × Seeds) × OwnSeeds =>
      lineageDrift c h R q.1.1 (B q.1.2, q.2)) :=
      (measurable_lineageDrift hc hR).comp
        (measurable_fst.fst.prodMk (((measurable_oldBirthData hc hx u).comp
          measurable_fst.snd).prodMk measurable_snd))
    exact hm'.stronglyMeasurable.integral_prod_right'
  have hbF : Integrable (Function.uncurry F) ((volume.restrict (Ι t₀ s)).prod seedMeasure) := by
    rw [uIoc_of_le hts]
    let : IsFiniteMeasure (volume.restrict (Ioc t₀ s)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    apply Integrable.of_bound hF.aestronglyMeasurable C
    have hmeas : MeasurableSet {q : ℝ × Seeds | q.1 ∈ Ioc t₀ s ∧
        (B q.2).1 ∈ Icc 0 h ∧ (B q.2).2.1 ∈ Icc 0 R ∧ (B q.2).2.2 ∈ Icc 0 R} := by
      have hB := (measurable_oldBirthData (t₀ := t₀) hc hx u).comp (measurable_snd : Measurable (Prod.snd : ℝ × Seeds → Seeds))
      exact (measurableSet_Ioc.preimage measurable_fst).inter
        ((measurableSet_Icc.preimage hB.fst).inter
          ((measurableSet_Icc.preimage hB.snd.fst).inter (measurableSet_Icc.preimage hB.snd.snd)))
    have hae := (Measure.ae_prod_iff_ae_ae (μ := volume.restrict (Ioc t₀ s)) (ν := seedMeasure) hmeas).2
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hr => hg.mono fun _ hh => ⟨hr, hh⟩)
    filter_upwards [hae] with q hq
    obtain ⟨hr, hb, hy, ho⟩ := hq
    have hb' : ∀ᵐ z ∂uniformPair, ‖lineageDrift c h R q.1 (B q.2, z)‖ ≤ C :=
      ae_of_all _ (lineageDrift_bound hb.1 hy ho hr.2 hs₀ hK (hKbound _ ⟨hr.1.le, hr.2⟩))
    have he := norm_integral_le_of_norm_le_const hb'
    simpa [Function.uncurry, F, integral_const, probReal_univ] using he
  change (∫ ω, lineageLoss c h R t₀ s (p ω) ∂seedMeasure) =
    ∫ r in t₀..s, ∫ ω, lineageDrift c h R r (p ω) ∂seedMeasure
  rw [lineage_conditional_integral hc hx u hm hi]
  calc
    _ = ∫ ω, (∫ r in t₀..s, F r ω) ∂seedMeasure := by
      apply integral_congr_ae
      filter_upwards [hg] with ω hω
      exact lineage_compensator_fixed_data hc hR hts hs (B ω) hω.1 hω.2.1
    _ = ∫ r in t₀..s, ∫ ω, F r ω ∂seedMeasure :=
      (intervalIntegral_integral_swap hbF).symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hts]
      intro r hr
      have hmr : Measurable (lineageDrift c h R r) :=
        (measurable_lineageDrift hc hR).comp
          (show Measurable (fun p : OldBirthData × OwnSeeds => (r, p)) by fun_prop)
      have hir : Integrable (fun ω => lineageDrift c h R r (p ω)) seedMeasure :=
        Integrable.of_bound (hmr.comp hp).aestronglyMeasurable C
          (hg.mono fun ω hh => lineageDrift_bound hh.1.1 hh.2.1 hh.2.2 hr.2 hs₀ hK
            (hKbound r hr) (ownSeeds u ω))
      exact (lineage_conditional_integral hc hx u hmr hir).symm


/-! ## Finite-generation stopping and dominated convergence -/

private def terminalGenerationPrefix (n : ℕ) : Finset Word :=
  (Finset.range n).biUnion fun q => (binaryWords q).toFinset

private lemma mem_generationPrefix {n : ℕ} {u : Word} :
    u ∈ terminalGenerationPrefix n ↔ u.length < n ∧ ∀ i ∈ u, i < 2 := by
  simp only [terminalGenerationPrefix, Finset.mem_biUnion, Finset.mem_range, List.mem_toFinset]
  constructor
  · rintro ⟨q, hq, hu⟩
    obtain ⟨hl, hb⟩ := mem_binaryWords hu
    exact ⟨hl ▸ hq, hb⟩
  · rintro ⟨hl, hb⟩
    exact ⟨u.length, hl, mem_binaryWords_of_length rfl hb⟩

private lemma finite_subset_generationPrefix {B : Set Word} (hB : B.Finite)
    (hbin : ∀ u ∈ B, ∀ i ∈ u, i < 2) :
    ∀ᶠ n in atTop, hB.toFinset ⊆ terminalGenerationPrefix n := by
  refine (Filter.eventually_all_finset hB.toFinset).2 fun u hu => ?_
  filter_upwards [eventually_gt_atTop u.length] with n hn
  exact mem_generationPrefix.2 ⟨hn, hbin u (hB.mem_toFinset.mp hu)⟩

private lemma generationPrefix_sum_eventually_eq {B : Set Word} (hB : B.Finite)
    (hbin : ∀ u ∈ B, ∀ i ∈ u, i < 2) (f : Word → ℝ) (hf : ∀ u ∉ B, f u = 0) :
    ∀ᶠ n in atTop, (∑ u ∈ terminalGenerationPrefix n, f u) = labelSum B f := by
  filter_upwards [finite_subset_generationPrefix hB hbin] with n hn
  rw [labelSum_eq hB, ← Finset.sum_subset hn]
  intro u _ hu
  exact hf u (fun h => hu (hB.mem_toFinset.mpr h))

private lemma limitCells_binary {c h x : ℝ} (hc : Admissible c h) (hx : 0 ≤ x) {ω : Seeds}
    (hω : ∀ u b, 0 < (ω (u, b) : ℝ) ∧ (ω (u, b) : ℝ) < 1)
    {u : Word} {v : Cell} (hv : limitCells c h x ω u = some v) :
    ∀ i ∈ u, i < 2 := by
  have he := generalCells_eq_limitCells hc hx (ω, ω) hω u
  exact generalCells_some_binary (ω, ω) u v (he.trans hv)

private lemma measure_born_by {c h x T : ℝ} (hc : Admissible c h) (hx : 0 ≤ x)
    (hT : T < h) (u : Word) :
    seedMeasure {ω | (oldBirthData c h x T ω u).1 ≤ T} =
      generalSeedMeasure {ω | u ∈ bornLabels (generalCells h (profile c) x ω) T} := by
  have hm : MeasurableSet {ω : Seeds | (oldBirthData c h x T ω u).1 ≤ T} :=
    measurableSet_le (measurable_oldBirthData hc hx u).fst measurable_const
  rw [← map_fst_generalSeedMeasure, Measure.map_apply measurable_fst hm]
  apply measure_congr
  filter_upwards [ae_general_interior] with ω hω
  apply propext
  change (oldBirthData c h x T ω.1 u).1 ≤ T ↔
    ∃ v, generalCells h (profile c) x ω u = some v ∧ v.birth ≤ T
  rw [oldBirthData_eq_limitCells hc hx hω, generalCells_eq_limitCells hc hx ω hω]
  cases hv : limitCells c h x ω.1 u <;> simp [hT.not_ge]

private def birthCountBound (c h x T : ℝ) (ω : Seeds) : ℝ :=
  (∑' q : ℕ, ∑ u ∈ (binaryWords q).toFinset,
    if (oldBirthData c h x T ω u).1 ≤ T then (1 : ℝ≥0∞) else 0).toReal

private lemma birthCountBound_estimate {c h x T L : ℝ} (hc : Admissible c h) (hx : 0 ≤ x)
    (hT : T ∈ Ico 0 h) (hL : 0 < L)
    (hrate : ∀ b y r, 0 ≤ b → b ≤ r → r ≤ T → 0 ≤ y → y ≤ x + b →
      rate h (profile c) r (y + r - b) ≤ L) :
    Integrable (birthCountBound c h x T) seedMeasure ∧
      (∫ ω, birthCountBound c h x T ω ∂seedMeasure) ≤ Real.exp (2 * L * T) := by
  let F (q : ℕ) (ω : Seeds) := ∑ u ∈ (binaryWords q).toFinset,
    if (oldBirthData c h x T ω u).1 ≤ T then (1 : ℝ≥0∞) else 0
  have hm (q : ℕ) : Measurable (F q) := by
    apply Finset.measurable_sum
    intro u _
    exact Measurable.ite
      (measurableSet_le (measurable_oldBirthData hc hx u).fst measurable_const)
      measurable_const measurable_const
  let a (q : ℕ) := (2 * L * T) ^ q / (Nat.factorial q : ℝ)
  have ha (q : ℕ) : 0 ≤ a q := by
    dsimp [a]
    exact div_nonneg (pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL.le) hT.1) _) (by positivity)
  have hsum : Summable a := Real.summable_pow_div_factorial _
  have htot : (∫⁻ ω, ∑' q, F q ω ∂seedMeasure) ≤ ENNReal.ofReal (∑' q, a q) := by
    rw [lintegral_tsum (fun q => (hm q).aemeasurable)]
    rw [ENNReal.ofReal_tsum_of_nonneg ha hsum]
    apply ENNReal.tsum_le_tsum
    intro q
    have he : (∫⁻ ω, F q ω ∂seedMeasure) =
        ∑ u ∈ (binaryWords q).toFinset,
          generalSeedMeasure {ω | u ∈ bornLabels (generalCells h (profile c) x ω) T} := by
      unfold F
      rw [lintegral_finsetSum]
      · apply Finset.sum_congr rfl
        intro u _
        let E := {ω : Seeds | (oldBirthData c h x T ω u).1 ≤ T}
        have hE : MeasurableSet E :=
          measurableSet_le (measurable_oldBirthData hc hx u).fst measurable_const
        classical
        have he' : (fun ω => if (oldBirthData c h x T ω u).1 ≤ T then (1 : ℝ≥0∞) else 0) =
            E.indicator (fun _ => 1) := by
          funext ω
          by_cases hh : (oldBirthData c h x T ω u).1 ≤ T <;> simp [E, hh]
        rw [he', lintegral_indicator_const hE, one_mul, measure_born_by hc hx hT.2]
      · intro u _
        exact Measurable.ite
          (measurableSet_le (measurable_oldBirthData hc hx u).fst measurable_const)
          measurable_const measurable_const
    let E (u : Word) := {ω | u ∈ bornLabels (generalCells h (profile c) x ω) T}
    rw [he]
    change (∑ u ∈ (binaryWords q).toFinset, generalSeedMeasure (E u)) ≤ ENNReal.ofReal (a q)
    calc
      _ = ∑ u ∈ (binaryWords q).toFinset, ENNReal.ofReal (generalSeedMeasure.real (E u)) := by
        apply Finset.sum_congr rfl
        intro u _
        simp [measureReal_def, ENNReal.ofReal_toReal, measure_ne_top]
      _ ≤ _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ => measureReal_nonneg (μ := generalSeedMeasure))]
        exact ENNReal.ofReal_le_ofReal
          (generation_expectation_bound (transferProfile_signed hc) q hx hT.1 hT.2 hL hrate)

  have hm' : AEMeasurable (fun ω => ∑' q, F q ω) seedMeasure :=
    (Measurable.tsum hm).aemeasurable
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top htot
  refine ⟨integrable_toReal_of_lintegral_ne_top hm' hfin, ?_⟩
  change (∫ ω, (∑' q, F q ω).toReal ∂seedMeasure) ≤ _
  rw [integral_toReal hm' (ae_lt_top' hm' hfin)]
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot
  rw [ENNReal.toReal_ofReal (tsum_nonneg ha)] at he
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact he

private lemma birthCountBound_integrable {c h x T : ℝ} (hc : Admissible c h) (hx : 0 ≤ x)
    (hT : T ∈ Ico 0 h) : Integrable (birthCountBound c h x T) seedMeasure := by
  obtain ⟨L, hL, hrate⟩ := exists_generalCell_rate_bound (transferProfile_signed hc) hx hT.1 hT.2
  exact (birthCountBound_estimate hc hx hT hL hrate).1

private lemma birthCountBound_eq_ncard {c h x T : ℝ} (hc : Admissible c h) (hx : 0 ≤ x)
    (hT : T < h) {ω : Seeds}
    (hω : ∀ u b, 0 < (ω (u, b) : ℝ) ∧ (ω (u, b) : ℝ) < 1)
    (hf : (bornLabels (limitCells c h x ω) T).Finite) :
    birthCountBound c h x T ω = ((bornLabels (limitCells c h x ω) T).ncard : ℝ) := by
  classical
  let B := bornLabels (limitCells c h x ω) T
  have hbin (u : Word) (hu : u ∈ B) : ∀ i ∈ u, i < 2 := by
    obtain ⟨v, hv, _⟩ := hu
    exact limitCells_binary hc hx hω hv
  have he (u : Word) : (oldBirthData c h x T ω u).1 ≤ T ↔ u ∈ B := by
    rw [oldBirthData_eq_limitCells hc hx hω]
    unfold B bornLabels
    cases hv : limitCells c h x ω u <;> simp [hv, hT.not_ge]
  obtain ⟨n, hn⟩ := (finite_subset_generationPrefix hf hbin).exists
  let f (u : Word) : ℝ≥0∞ := if (oldBirthData c h x T ω u).1 ≤ T then 1 else 0
  have hs : ∀ q ∉ Finset.range n, (∑ u ∈ (binaryWords q).toFinset, f u) = 0 := by
    intro q hq
    apply Finset.sum_eq_zero
    intro u hu
    by_contra hnon
    have hborn : u ∈ B := (he u).1 (by simpa [f] using hnon)
    have hul := (mem_generationPrefix.1 (hn (hf.mem_toFinset.2 hborn))).1
    rw [(mem_binaryWords (List.mem_toFinset.1 hu)).1] at hul
    exact hq (Finset.mem_range.2 hul)
  have hdis : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint
      (fun q => (binaryWords q).toFinset) := by
    intro q _ k _ hq
    apply Finset.disjoint_left.2
    intro u hu hv
    exact hq ((mem_binaryWords (List.mem_toFinset.1 hu)).1.symm.trans
      (mem_binaryWords (List.mem_toFinset.1 hv)).1)
  change (∑' q : ℕ, ∑ u ∈ (binaryWords q).toFinset, f u).toReal = _
  rw [tsum_eq_sum hs, ← Finset.sum_biUnion hdis]
  change (∑ u ∈ terminalGenerationPrefix n, f u).toReal = _
  rw [← Finset.sum_subset hn (fun u _ hu => by
    have h : u ∉ B := fun h => hu (hf.mem_toFinset.2 h)
    simp [f, he u, h])]
  have h1 (u : Word) (hu : u ∈ hf.toFinset) : f u = 1 := ite_eq_left ((he u).2 (hf.mem_toFinset.1 hu))
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_one, ENNReal.toReal_natCast,
    Set.ncard_eq_toFinset_card _ hf]

private lemma generationPrefix_sum_norm_bound {B : Set Word} (hB : B.Finite)
    {C : ℝ} (hC : 0 ≤ C) (f : Word → ℝ) (hf : ∀ u ∉ B, f u = 0)
    (hbound : ∀ u ∈ B, ‖f u‖ ≤ C) (n : ℕ) :
    ‖∑ u ∈ terminalGenerationPrefix n, f u‖ ≤ C * (B.ncard : ℝ) := by
  classical
  rw [← Finset.sum_subset (Finset.inter_subset_left :
    terminalGenerationPrefix n ∩ hB.toFinset ⊆ terminalGenerationPrefix n)
    (fun u hu hnu => hf u fun hb => hnu (Finset.mem_inter.2 ⟨hu, hB.mem_toFinset.2 hb⟩))]
  apply (norm_sum_le _ _).trans
  calc
    (∑ u ∈ terminalGenerationPrefix n ∩ hB.toFinset, ‖f u‖) ≤
        ∑ _u ∈ terminalGenerationPrefix n ∩ hB.toFinset, C := by
      apply Finset.sum_le_sum
      intro u hu
      exact hbound u (hB.mem_toFinset.1 (Finset.mem_inter.1 hu).2)
    _ ≤ ∑ _u ∈ hB.toFinset, C :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (by intros; exact hC)
    _ = C * (B.ncard : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ hB, mul_comm]

private lemma generationPrefix_integral_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Word → Ω → ℝ} {B : Ω → Set Word} {N : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ u, Measurable (F u)) (hi : Integrable N μ)
    (hgood : ∀ᵐ ω ∂μ, (B ω).Finite ∧ (∀ u ∈ B ω, ∀ i ∈ u, i < 2) ∧
      (∀ u ∉ B ω, F u ω = 0) ∧ (∀ u ∈ B ω, ‖F u ω‖ ≤ C) ∧ (B ω).ncard ≤ N ω) :
    let A := fun ω => labelSum (B ω) (fun u => F u ω)
    Integrable A μ ∧
      Tendsto (fun n => ∫ ω, ∑ u ∈ terminalGenerationPrefix n, F u ω ∂μ) atTop
        (𝓝 (∫ ω, A ω ∂μ)) := by
  let A := fun ω => labelSum (B ω) (fun u => F u ω)
  let G (n : ℕ) (ω : Ω) := ∑ u ∈ terminalGenerationPrefix n, F u ω
  have hG (n : ℕ) : Measurable (G n) := Finset.measurable_sum _ (fun u _ => hm u)
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => G n ω) atTop (𝓝 (A ω)) := by
    filter_upwards [hgood] with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [generationPrefix_sum_eventually_eq hω.1 hω.2.1
      (fun u => F u ω) hω.2.2.1] with n hn
    exact hn.symm
  have hbnd (n : ℕ) : ∀ᵐ ω ∂μ, ‖G n ω‖ ≤ C * N ω := by
    filter_upwards [hgood] with ω hω
    exact (generationPrefix_sum_norm_bound hω.1 hC _ hω.2.2.1 hω.2.2.2.1 n).trans
      (mul_le_mul_of_nonneg_left hω.2.2.2.2 hC)
  have hA : AEMeasurable A μ :=
    aemeasurable_of_tendsto_metrizable_ae' (fun n => (hG n).aemeasurable) hlim
  have hbound : ∀ᵐ ω ∂μ, ‖A ω‖ ≤ C * N ω := by
    filter_upwards [ae_all_iff.2 hbnd, hlim] with ω hω hω'
    exact le_of_tendsto hω'.norm (Filter.Eventually.of_forall hω)
  exact ⟨(hi.const_mul C).mono' hA.aestronglyMeasurable hbound,
    tendsto_integral_of_dominated_convergence (fun ω => C * N ω)
      (fun n => (hG n).aestronglyMeasurable) (hi.const_mul C) hbnd hlim⟩


private abbrev lineageData (c h x t₀ : ℝ) (u : Word) (ω : Seeds) :
    OldBirthData × OwnSeeds := (oldBirthData c h x t₀ ω u, ownSeeds u ω)

private lemma measurable_lineageData {c h x t₀ : ℝ} (hc : Admissible c h) (hx : 0 ≤ x)
    (u : Word) : Measurable (lineageData c h x t₀ u) :=
  (measurable_oldBirthData hc hx u).prodMk (measurable_ownSeeds u)

private lemma cappedDivision_eq_cell {c h x : ℝ} (hc : Admissible c h) (hx : 0 ≤ x)
    {ω : Seeds} (hω : ∀ u b, 0 < (ω (u, b) : ℝ) ∧ (ω (u, b) : ℝ) < 1)
    {u : Word} {v : Cell} (hv : limitCells c h x ω u = some v) :
    cappedDivision c h (x + h) ((v.birth, v.mass), ω (u, false)) = v.division.getD h := by
  have he := generalCells_eq_limitCells hc hx (ω, ω) hω u
  have hv' := limitCells_valid_interior hc hx hω hv
  have hm := generalCells_birth_mass_le hc.1 hx (profile c) (ω, ω) u v (he.trans hv)
  have hown : v.division = divisionTime c h v.birth v.mass (ω (u, false)) := by
    rw [← divisionTimeGeneral_signed hc hv'.1]
    exact generalCells_division_eq (ω, ω) u v (he.trans hv)
  rw [cappedDivision_eq_getD hc ⟨hv'.1, hv'.2.1.le⟩ ⟨hv'.2.2.1, by linarith [hv'.2.1]⟩,
    ← hown]

private lemma lineage_alive_iff {c h x t₀ r : ℝ} (hc : Admissible c h) (hx : 0 ≤ x)
    (hr : r < h) {ω : Seeds} (hω : ∀ u b, 0 < (ω (u, b) : ℝ) ∧ (ω (u, b) : ℝ) < 1)
    (u : Word) :
    let p := lineageData c h x t₀ u ω
    (p.1.1 ≤ r ∧ r < cappedDivision c h (x + h) ((p.1.1, p.1.2.1), p.2.1)) ↔
      u ∈ livingLabels (limitCells c h x ω) r := by
  change ((oldBirthData c h x t₀ ω u).1 ≤ r ∧ r < cappedDivision c h (x + h)
    (((oldBirthData c h x t₀ ω u).1, (oldBirthData c h x t₀ ω u).2.1), ω (u, false))) ↔ _
  rw [oldBirthData_eq_limitCells hc hx hω]
  unfold livingLabels
  cases hv : limitCells c h x ω u with
  | none => simp [hv, hr.not_ge]
  | some v =>
    simp only [hv, mem_ofPred_eq, Option.some.injEq]
    rw [cappedDivision_eq_cell hc hx hω hv]
    cases ht : v.division <;> simp [alive, ht, hr]

private lemma lineageLoss_path {c h x t₀ s : ℝ} (hc : Admissible c h) (hx : 0 ≤ x)
    (hs : s < h) {ω : Seeds} (hω : ∀ u b, 0 < (ω (u, b) : ℝ) ∧ (ω (u, b) : ℝ) < 1)
    (u : Word) :
    let A := limitCells c h x ω
    let D := dividedLabels A s \ dividedLabels A t₀
    letI := Classical.propDecidable (u ∈ D)
    lineageLoss c h (x + h) t₀ s (lineageData c h x t₀ u ω) =
      if u ∈ D then oldMassLoss (oldMass A ω t₀ u) (ω (u, true)) else 0 := by
  classical
  dsimp only [lineageData, lineageLoss, ownSeeds]
  rw [oldBirthData_eq_limitCells hc hx hω]
  simp only [Set.mem_sdiff, dividedLabels, mem_ofPred_eq]
  cases hv : limitCells c h x ω u with
  | none => simp [oldMassLoss]
  | some v =>
    simp only [Option.some.injEq]
    rw [cappedDivision_eq_cell hc hx hω hv]
    cases ht : v.division with
    | none => simp [ht, hs.not_ge]
    | some t =>
      by_cases h₁ : t ≤ t₀ <;> by_cases h₂ : t ≤ s <;> simp [ht, h₁, h₂, not_lt.mpr, not_le.mp]

private lemma lineageDrift_eq_on_living {c h x t₀ r : ℝ} (hc : Admissible c h) (hx : 0 ≤ x)
    (hr : r < h) {ω : Seeds} (hω : ∀ u b, 0 < (ω (u, b) : ℝ) ∧ (ω (u, b) : ℝ) < 1)
    (u : Word) :
    let A := limitCells c h x ω
    letI := Classical.propDecidable (u ∈ livingLabels A r)
    lineageDrift c h (x + h) r (lineageData c h x t₀ u ω) =
      if u ∈ livingLabels A r then
        signedLineRate c h (cell A u).birth (cell A u).mass r * (oldMass A ω t₀ u) ^ 2 / 3
      else 0 := by
  classical
  have he := lineage_alive_iff (t₀ := t₀) hc hx hr hω u
  by_cases hu : u ∈ livingLabels (limitCells c h x ω) r
  · have hpred := he.2 hu
    simp only [lineageDrift, hpred, hu, ite_true]
    obtain ⟨v, hv, _⟩ := hu
    change signedLineRate c h (oldBirthData c h x t₀ ω u).1
      (oldBirthData c h x t₀ ω u).2.1 r * (oldBirthData c h x t₀ ω u).2.2 ^ 2 / 3 = _
    simp [oldBirthData_eq_limitCells hc hx hω, hv, cell]
  · have hn := he.not.mpr hu
    simp [lineageDrift, hn, hu]

private def oldMassMoment (A : Cells) (ω : Seeds) (t₀ s : ℝ) (k : ℕ) : ℝ :=
  labelSum (livingLabels A s) (fun u => (oldMass A ω t₀ u) ^ k)

private lemma integrable_oldMassMoment {c h x t₀ s : ℝ} (hc : Admissible c h) (hx : 0 ≤ x)
    (ht₀ : 0 ≤ t₀) (hts : t₀ ≤ s) (hs : s < h) (k : ℕ) :
    Integrable (fun ω : Seeds => oldMassMoment (limitCells c h x ω) ω t₀ s k) seedMeasure := by
  let R := x + h
  let B (ω : Seeds) := livingLabels (limitCells c h x ω) s
  classical
  let F (u : Word) (ω : Seeds) :=
    let p := lineageData c h x t₀ u ω
    if p.1.1 ≤ s ∧ s < cappedDivision c h R ((p.1.1, p.1.2.1), p.2.1) then p.1.2.2 ^ k else 0
  have hm (u : Word) : Measurable (F u) := by
    have hp := measurable_lineageData (t₀ := t₀) hc hx u
    have ht : Measurable (fun ω : Seeds => cappedDivision c h R
      (((lineageData c h x t₀ u ω).1.1, (lineageData c h x t₀ u ω).1.2.1),
        (lineageData c h x t₀ u ω).2.1)) :=
      (measurable_cappedDivision hc (add_nonneg hx hc.1.le)).comp
        ((hp.fst.fst.prodMk hp.fst.snd.fst).prodMk hp.snd.fst)
    exact Measurable.ite
      ((measurableSet_le hp.fst.fst measurable_const).inter (measurableSet_lt measurable_const ht))
      (hp.fst.snd.snd.pow_const k) measurable_const
  have hF (ω : Seeds) (hω : ∀ u b, 0 < (ω (u, b) : ℝ) ∧ (ω (u, b) : ℝ) < 1) (u : Word) :
      F u ω = if u ∈ B ω then (oldMass (limitCells c h x ω) ω t₀ u) ^ k else 0 := by
    let p := lineageData c h x t₀ u ω
    change (if p.1.1 ≤ s ∧ s < cappedDivision c h (x + h) ((p.1.1, p.1.2.1), p.2.1) then
      p.1.2.2 ^ k else 0) = _
    have he := lineage_alive_iff (t₀ := t₀) hc hx hs hω u
    dsimp only at he
    by_cases hu : u ∈ B ω
    · rw [ite_eq_left (he.2 hu), ite_eq_left hu]
      obtain ⟨v, hv, _⟩ := hu
      simp [p, oldBirthData_eq_limitCells hc hx hω, hv]
    · rw [ite_eq_right (he.not.mpr hu), ite_eq_right hu]
  have hbounds := ae_all_iff.2 (ae_oldBirthData_bounds hc hx ⟨ht₀, hts.trans_lt hs⟩)
  have hgood : ∀ᵐ ω ∂seedMeasure, (B ω).Finite ∧ (∀ u ∈ B ω, ∀ i ∈ u, i < 2) ∧
      (∀ u ∉ B ω, F u ω = 0) ∧ (∀ u ∈ B ω, ‖F u ω‖ ≤ R ^ k) ∧
      (B ω).ncard ≤ birthCountBound c h x s ω := by
    filter_upwards [ae_interior_seeds, ae_limitCells_finite_births hc hx, hbounds] with ω hω hf hh
    have hseed : ∀ u b, 0 < (ω (u, b) : ℝ) ∧ (ω (u, b) : ℝ) < 1 := fun u b => hω (u, b)
    have hs' := hf s ⟨ht₀.trans hts, hs⟩
    have hsub : B ω ⊆ bornLabels (limitCells c h x ω) s :=
      fun _ ⟨v, hv, ha⟩ => ⟨v, hv, ha.1⟩
    refine ⟨hs'.subset hsub, fun u ⟨v, hv, _⟩ => limitCells_binary hc hx hseed hv,
      fun u hu => by simp [hF ω hseed u, hu], ?_, ?_⟩
    · intro u hu
      have h := (hh u).2.2
      simp only [F]
      split
      · rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h.1 _)]
        exact pow_le_pow_left₀ h.1 h.2 _
      · simpa using pow_nonneg (add_nonneg hx hc.1.le) k
    · rw [birthCountBound_eq_ncard hc hx hs hseed hs']
      exact_mod_cast Set.ncard_le_ncard hsub hs'
  have hi := (generationPrefix_integral_limit (pow_nonneg (add_nonneg hx hc.1.le) k) hm
    (birthCountBound_integrable hc hx ⟨ht₀.trans hts, hs⟩) hgood).1
  apply hi.congr
  filter_upwards [ae_interior_seeds, ae_limitCells_finite_births hc hx] with ω hω hf
  have hseed : ∀ u b, 0 < (ω (u, b) : ℝ) ∧ (ω (u, b) : ℝ) < 1 := fun u b => hω (u, b)
  have hB : (B ω).Finite := (hf s ⟨ht₀.trans hts, hs⟩).subset
    (fun _ ⟨v, hv, ha⟩ => ⟨v, hv, ha.1⟩)
  change labelSum (B ω) (fun u => F u ω) = labelSum (B ω) _
  rw [labelSum_eq hB, labelSum_eq hB]
  exact Finset.sum_congr rfl fun u hu => by simp [hF ω hseed u, hB.mem_toFinset.1 hu]


private lemma labelSum_congr {B : Set Word} (hB : B.Finite) {f g : Word → ℝ}
    (he : ∀ u ∈ B, f u = g u) : labelSum B f = labelSum B g := by
  rw [labelSum_eq hB, labelSum_eq hB]
  exact Finset.sum_congr rfl fun u hu => he u (hB.mem_toFinset.1 hu)

private lemma labelSum_restrict {B D : Set Word} (hB : B.Finite) (hD : D ⊆ B)
    {f : Word → ℝ} (hf : ∀ u ∉ D, f u = 0) : labelSum B f = labelSum D f := by
  rw [labelSum_eq hB, labelSum_eq (hB.subset hD)]
  symm
  apply Finset.sum_subset (Set.Finite.toFinset_mono hD)
  intro u _ hu
  exact hf u fun hh => hu ((hB.subset hD).mem_toFinset.2 hh)

private lemma ae_good_paths {c h x : ℝ} (hc : Admissible c h) (hx : 0 ≤ x) :
    ∀ᵐ ω ∂seedMeasure,
      (∀ u b, 0 < (ω (u, b) : ℝ) ∧ (ω (u, b) : ℝ) < 1) ∧
      ∀ s ∈ Ico 0 h, (bornLabels (limitCells c h x ω) s).Finite := by
  filter_upwards [ae_interior_seeds, ae_limitCells_finite_births hc hx] with ω hw hf
  exact ⟨fun u b => hw (u, b), hf⟩

/-- The sum of actual mass times squared old mass over the living cells. -/
def oldMassDrift (A : Cells) (ω : Seeds) (t₀ r : ℝ) : ℝ :=
  labelSum (livingLabels A r) (fun u =>
    ((cell A u).mass + r - (cell A u).birth) * (oldMass A ω t₀ u) ^ 2)

/-- The expectation of the old-square sum at physical time. -/
def expectedOldSquares (c h x t₀ r : ℝ) : ℝ :=
  ∫ ω, oldMassSquares (limitCells c h x ω) ω t₀ r ∂seedMeasure

/-- The expected drift per unit of the new clock, before multiplication by minus one third. -/
def expectedOldDrift (c h x t₀ r : ℝ) : ℝ :=
  ∫ ω, oldMassDrift (limitCells c h x ω) ω t₀ r ∂seedMeasure

private lemma finite_labels_dct {c h x T : ℝ} (hc : Admissible c h) (hx : 0 ≤ x)
    (hT : T ∈ Ico 0 h) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : Ω → Seeds} (hp : QuasiMeasurePreserving p μ seedMeasure)
    (hi : Integrable (fun z => birthCountBound c h x T (p z)) μ)
    {F : Word → Ω → ℝ} (hm : ∀ u, Measurable (F u)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᵐ z ∂μ, ∀ u, ‖F u z‖ ≤ C)
    (hz : ∀ᵐ z ∂μ, ∀ u ∉ bornLabels (limitCells c h x (p z)) T, F u z = 0) :
    let G := fun z => labelSum (bornLabels (limitCells c h x (p z)) T) (fun u => F u z)
    Integrable G μ ∧ Tendsto (fun n => ∫ z, ∑ u ∈ terminalGenerationPrefix n, F u z ∂μ)
      atTop (𝓝 (∫ z, G z ∂μ)) := by
  apply generationPrefix_integral_limit hC hm hi
  filter_upwards [hp.ae (ae_good_paths hc hx), hb, hz] with z ⟨hseed, hfinite⟩ hbound hzero
  have hf := hfinite T hT
  exact ⟨hf, fun u ⟨v, hv, _⟩ => limitCells_binary hc hx hseed hv, hzero,
    fun u _ => hbound u, (birthCountBound_eq_ncard hc hx hT.2 hseed hf).ge⟩

/-- Expected square-mass loss is the integral of the drift over a physical-time window.
The proof stops division events at a finite generation and passes to the limit by domination. -/
theorem old_mass_compensator_integral {c h x t₀ T : ℝ} (hc : Admissible c h) (hx : 0 ≤ x)
    (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ T) (hT : T < h) :
    let D := fun r => (2 / signedSine c (h - r) ^ 2) * expectedOldDrift c h x t₀ r / 3
    IntervalIntegrable D volume t₀ T ∧
      expectedOldSquares c h x t₀ T =
        expectedOldSquares c h x t₀ t₀ - ∫ r in t₀..T, D r := by
  let R := x + h
  have hR : 0 ≤ R := add_nonneg hx hc.1.le
  let timeMeasure := volume.restrict (Ioc t₀ T)
  let μ := timeMeasure.prod seedMeasure
  let : IsFiniteMeasure timeMeasure :=
    ⟨by dsimp [timeMeasure]; rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let G (u : Word) (ω : Seeds) := lineageLoss c h R t₀ T (lineageData c h x t₀ u ω)
  let F (u : Word) (q : ℝ × Seeds) := lineageDrift c h R q.1 (lineageData c h x t₀ u q.2)
  have hG (u : Word) : Measurable (G u) :=
    (measurable_lineageLoss hc hR).comp (measurable_lineageData hc hx u)
  have hF (u : Word) : Measurable (F u) :=
    (measurable_lineageDrift hc hR).comp
      (measurable_fst.prodMk ((measurable_lineageData hc hx u).comp measurable_snd))
  have hb := ae_all_iff.2 (ae_oldBirthData_bounds hc hx ⟨ht₀, ht.trans_lt hT⟩)
  have hfG : ∀ᵐ ω ∂seedMeasure, ∀ u, ‖G u ω‖ ≤ 2 * R ^ 2 :=
    hb.mono fun ω hw u => lineageLoss_bound (hw u).2.2 (ownSeeds u ω)
  have hzG : ∀ᵐ ω ∂seedMeasure,
      ∀ u ∉ bornLabels (limitCells c h x ω) T, G u ω = 0 := by
    classical
    filter_upwards [ae_good_paths hc hx] with ω ⟨hseed, hf⟩ u hu
    have hd : u ∉ dividedLabels (limitCells c h x ω) T \ dividedLabels (limitCells c h x ω) t₀ := by
      intro hd
      obtain ⟨v, t, hv, hd, _, ht'⟩ := after_cutoff_division hd
      exact hu ⟨v, hv, ((limitCells_valid_interior hc hx hseed hv).2.2.2 t hd).1.trans ht'⟩
    have he := lineageLoss_path (t₀ := t₀) hc hx hT hseed u
    dsimp only at he
    exact he.trans (ite_eq_right hd)
  have hcN := birthCountBound_integrable hc hx ⟨ht₀.trans ht, hT⟩
  have hDG := finite_labels_dct hc hx ⟨ht₀.trans ht, hT⟩
    (QuasiMeasurePreserving.id seedMeasure)
    hcN hG (by positivity) hfG hzG
  obtain ⟨K, hK, hKb⟩ := clockRate_bound hc ht₀ ht hT
  let C := K * (R + T) * R ^ 2 / 3
  have hC : 0 ≤ C := by
    exact div_nonneg (mul_nonneg (mul_nonneg hK (add_nonneg hR (ht₀.trans ht))) (sq_nonneg _)) (by norm_num)
  have heR : ∀ᵐ q ∂μ, q.1 ∈ Ioc t₀ T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ := volume) measurableSet_Ioc)
  have hfF : ∀ᵐ q ∂μ, ∀ u, ‖F u q‖ ≤ C := by
    filter_upwards [heR, (Measure.quasiMeasurePreserving_snd (μ := timeMeasure)).ae hb] with q hr hq u
    obtain ⟨hB, hy, ho⟩ := hq u
    exact lineageDrift_bound hB.1 hy ho hr.2 (ht₀.trans ht) hK (hKb _ ⟨hr.1.le, hr.2⟩) _
  have hzF : ∀ᵐ q ∂μ, ∀ u ∉ bornLabels (limitCells c h x q.2) T, F u q = 0 := by
    classical
    filter_upwards [heR, (Measure.quasiMeasurePreserving_snd (μ := timeMeasure)).ae (ae_good_paths hc hx)]
      with q hr ⟨hseed, _⟩ u hu
    have hn : u ∉ livingLabels (limitCells c h x q.2) q.1 := by
      rintro ⟨v, hv, ha⟩
      exact hu ⟨v, hv, ha.1.trans hr.2⟩
    have he := lineageDrift_eq_on_living (t₀ := t₀) hc hx (hr.2.trans_lt hT) hseed u
    dsimp only at he
    exact he.trans (ite_eq_right hn)
  have hDF := finite_labels_dct hc hx ⟨ht₀.trans ht, hT⟩ Measure.quasiMeasurePreserving_snd
    ((integrable_const (μ := timeMeasure) (1 : ℝ)).mul_prod hcN |>.congr
      (ae_of_all _ fun _ => one_mul _)) hF hC hfF hzF
  have hiG (u : Word) : Integrable (G u) seedMeasure :=
    Integrable.of_bound (hG u).aestronglyMeasurable _ (hfG.mono fun _ h => h u)
  have hiF (u : Word) : Integrable (F u) μ :=
    Integrable.of_bound (hF u).aestronglyMeasurable C (hfF.mono fun _ hh => hh u)
  have hstep (u : Word) : (∫ ω, G u ω ∂seedMeasure) = ∫ q, F u q ∂μ := by
    rw [show (∫ q, F u q ∂μ) = ∫ r, ∫ ω, F u (r, ω) ∂seedMeasure ∂timeMeasure from
      integral_prod (F u) (hiF u), ← intervalIntegral.integral_of_le ht]
    exact lineage_compensator hc hx ht₀ ht hT u
  -- Each label gives at most one division. Finite induction adds one possible event at a time.
  have stopped_compensator_identity (labels : Finset Word) :
      (∫ ω, ∑ u ∈ labels, G u ω ∂seedMeasure) = ∫ q, ∑ u ∈ labels, F u q ∂μ := by
    classical
    induction labels using Finset.induction_on with
    | empty => simp
    | insert u labels hu ih =>
      simp only [Finset.sum_insert hu]
      rw [integral_add (hiG u) (integrable_finsetSum labels fun v _ => hiG v),
        integral_add (hiF u) (integrable_finsetSum labels fun v _ => hiF v), hstep u, ih]
  have he := tendsto_nhds_unique
    (hDG.2.congr' (Filter.Eventually.of_forall fun n => stopped_compensator_identity (terminalGenerationPrefix n)))
    hDF.2
  let J (q : ℝ × Seeds) :=
    (2 / signedSine c (h - q.1) ^ 2) * oldMassDrift (limitCells c h x q.2) q.2 t₀ q.1 / 3
  have hJ : (fun q => labelSum (bornLabels (limitCells c h x q.2) T) (fun u => F u q)) =ᵐ[μ] J := by
    classical
    filter_upwards [heR, (Measure.quasiMeasurePreserving_snd (μ := timeMeasure)).ae (ae_good_paths hc hx)]
      with q hr ⟨hseed, hf⟩
    let A := limitCells c h x q.2
    have hB := hf T ⟨ht₀.trans ht, hT⟩
    have hsub : livingLabels A q.1 ⊆ bornLabels A T :=
      fun _ ⟨v, hv, ha⟩ => ⟨v, hv, ha.1.trans hr.2⟩
    have hL := hB.subset hsub
    have hEval (u : Word) : F u q = if u ∈ livingLabels A q.1 then
        signedLineRate c h (cell A u).birth (cell A u).mass q.1 * (oldMass A q.2 t₀ u) ^ 2 / 3
      else 0 := lineageDrift_eq_on_living hc hx (hr.2.trans_lt hT) hseed u
    rw [labelSum_restrict hB hsub (fun u hu => (hEval u).trans (ite_eq_right hu))]
    rw [labelSum_congr hL (fun u hu => (hEval u).trans (ite_eq_left hu))]
    change labelSum (livingLabels A q.1) _ = _
    rw [labelSum_eq hL]
    unfold J oldMassDrift
    rw [labelSum_eq hL, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro u _
    dsimp [A, signedLineRate]
    ring
  have hiJ : Integrable J μ := hDF.1.congr hJ
  let D (r : ℝ) := (2 / signedSine c (h - r) ^ 2) * expectedOldDrift c h x t₀ r / 3
  have hJD (r : ℝ) : (∫ ω, J (r, ω) ∂seedMeasure) = D r := by
    dsimp [J, D, expectedOldDrift]
    rw [integral_div, integral_const_mul]
  have hDI : IntervalIntegrable D volume t₀ T := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).2
    exact hiJ.integral_prod_left.congr (ae_of_all _ hJD)
  have hSquares : (fun ω => labelSum (bornLabels (limitCells c h x ω) T) (fun u => G u ω)) =ᵐ[seedMeasure]
      fun ω => oldMassSquares (limitCells c h x ω) ω t₀ t₀ -
        oldMassSquares (limitCells c h x ω) ω t₀ T := by
    classical
    filter_upwards [ae_good_paths hc hx] with ω ⟨hseed, hf⟩
    let A := limitCells c h x ω
    let W := dividedLabels A T \ dividedLabels A t₀
    have hB := hf T ⟨ht₀.trans ht, hT⟩
    have hsub : W ⊆ bornLabels A T := fun u hu => by
      obtain ⟨v, t, hv, hd, _, ht'⟩ := after_cutoff_division hu
      exact ⟨v, hv, ((limitCells_valid_interior hc hx hseed hv).2.2.2 t hd).1.trans ht'⟩
    have hEval (u : Word) : G u ω =
        if u ∈ W then oldMassLoss (oldMass A ω t₀ u) (ω (u, true)) else 0 := by
      have he := lineageLoss_path (t₀ := t₀) hc hx hT hseed u
      dsimp only at he
      by_cases hmem : u ∈ W
      · rw [ite_eq_left hmem] at he ⊢
        exact he
      · rw [ite_eq_right hmem] at he ⊢
        exact he
    rw [labelSum_restrict hB hsub (fun u hu => (hEval u).trans (ite_eq_right hu))]
    rw [labelSum_congr (hB.subset hsub) (fun u hu => (hEval u).trans (ite_eq_left hu))]
    exact (old_mass_squares_event_balance hc hx ht₀ ht hseed hB).symm
  have hi₀ : Integrable (fun ω => oldMassSquares (limitCells c h x ω) ω t₀ t₀) seedMeasure :=
    integrable_oldMassMoment hc hx ht₀ le_rfl (ht.trans_lt hT) 2
  have hi₁ : Integrable (fun ω => oldMassSquares (limitCells c h x ω) ω t₀ T) seedMeasure :=
    integrable_oldMassMoment hc hx ht₀ ht hT 2
  have he' := (integral_congr_ae hSquares).symm.trans (he.trans (integral_congr_ae hJ))
  rw [integral_sub hi₀ hi₁, integral_prod J hiJ] at he'
  change expectedOldSquares c h x t₀ t₀ - expectedOldSquares c h x t₀ T =
    ∫ r, ∫ ω, J (r, ω) ∂seedMeasure ∂timeMeasure at he'
  simp_rw [hJD] at he'
  rw [show (∫ r, D r ∂timeMeasure) = ∫ r in t₀..T, D r from (intervalIntegral.integral_of_le ht).symm] at he'
  exact ⟨hDI, by linarith⟩


/-! ## The compensator in clock time -/

/-- The time change is strictly increasing on the physical half-open interval. -/
theorem terminalClock_strictMonoOn {c h t₀ : ℝ} (hc : Admissible c h) (ht₀ : 0 ≤ t₀) :
    StrictMonoOn (terminalClock c h t₀) (Ico t₀ h) := by
  apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
  · intro r hr
    exact (terminalClock_hasDerivAt hc ht₀ hr.1 hr.2).continuousAt.continuousWithinAt
  · intro r hr
    have hr' := interior_subset hr
    rw [(terminalClock_hasDerivAt hc ht₀ hr'.1 hr'.2).deriv]
    exact div_pos (by norm_num) (sq_pos_of_pos
      (signedSine_pos_of_admissible (admissible_remaining hc (ht₀.trans hr'.1) hr'.2)))

private lemma terminalClock_surjOn {c h t₀ : ℝ} (hc : Admissible c h) (ht₀ : t₀ ∈ Ico 0 h) :
    SurjOn (terminalClock c h t₀) (Ico t₀ h) (Ici 0) := by
  intro θ hθ
  obtain ⟨T, hT, hθT⟩ := ((eventually_between_left ht₀.2).and
    ((tendsto_atTop.1 (terminalClock_tendsto hc ht₀.1 ht₀.2)) θ)).exists
  have hcont : ContinuousOn (terminalClock c h t₀) (Icc t₀ T) := by
    intro r hr
    exact (terminalClock_hasDerivAt hc ht₀.1 hr.1 (hr.2.trans_lt hT.2)).continuousAt.continuousWithinAt
  have hzero : terminalClock c h t₀ t₀ = 0 := intervalIntegral.integral_same
  have hx := intermediate_value_Icc hT.1.le hcont ⟨hzero.symm ▸ hθ, hθT⟩
  obtain ⟨r, hr, he⟩ := hx
  exact ⟨r, ⟨hr.1, hr.2.trans_lt hT.2⟩, he⟩

/-- Physical time as a function of the clock, on the nonnegative clock half-line. -/
def terminalClockInverse (c h t₀ : ℝ) : ℝ → ℝ :=
  Function.invFunOn (terminalClock c h t₀) (Ico t₀ h)

private lemma terminalClockInverse_left {c h t₀ r : ℝ} (hc : Admissible c h) (ht₀ : 0 ≤ t₀)
    (hr : r ∈ Ico t₀ h) :
    terminalClockInverse c h t₀ (terminalClock c h t₀ r) = r :=
  (terminalClock_strictMonoOn hc ht₀).injOn.leftInvOn_invFunOn hr

/-- The clock inverse gives a subterminal physical time with the prescribed clock value. -/
theorem terminalClockInverse_spec {c h t₀ θ : ℝ} (hc : Admissible c h) (ht₀ : t₀ ∈ Ico 0 h)
    (hθ : 0 ≤ θ) :
    terminalClockInverse c h t₀ θ ∈ Ico t₀ h ∧
      terminalClock c h t₀ (terminalClockInverse c h t₀ θ) = θ := by
  have hn := terminalClock_surjOn hc ht₀ hθ
  exact ⟨Function.invFunOn_mem hn, Function.invFunOn_eq hn⟩

/-- Expected old-square mass in the time changed coordinate. -/
def clockExpectedOldSquares (c h x t₀ θ : ℝ) : ℝ :=
  expectedOldSquares c h x t₀ (terminalClockInverse c h t₀ θ)

/-- Expected old-square mass satisfies the integrated compensator in the new clock. -/
theorem clock_compensator_integral {c h x t₀ B : ℝ} (hc : Admissible c h) (hx : 0 ≤ x)
    (ht₀ : t₀ ∈ Ico 0 h) (hB : 0 ≤ B) :
    let g := fun θ => expectedOldDrift c h x t₀ (terminalClockInverse c h t₀ θ) / 3
    IntervalIntegrable g volume 0 B ∧
      clockExpectedOldSquares c h x t₀ B =
        clockExpectedOldSquares c h x t₀ 0 - ∫ θ in 0..B, g θ := by
  dsimp only
  let T := terminalClockInverse c h t₀ B
  have hT := terminalClockInverse_spec hc ht₀ hB
  obtain ⟨hDI, hV⟩ := old_mass_compensator_integral hc hx ht₀.1 hT.1.1 hT.1.2
  let f := terminalClock c h t₀
  let k := fun r => 2 / signedSine c (h - r) ^ 2
  let g := fun θ => expectedOldDrift c h x t₀ (terminalClockInverse c h t₀ θ) / 3
  have hA : f t₀ = 0 := intervalIntegral.integral_same
  have hZ : f T = B := hT.2
  have hcont : ContinuousOn f (uIcc t₀ T) := by
    rw [uIcc_of_le hT.1.1]
    intro r hr
    exact (terminalClock_hasDerivAt hc ht₀.1 hr.1 (hr.2.trans_lt hT.1.2)).continuousAt.continuousWithinAt
  have hderiv (r : ℝ) (hr : r ∈ Ioo (min t₀ T) (max t₀ T)) : HasDerivAt f (k r) r := by
    rw [min_eq_left hT.1.1, max_eq_right hT.1.1] at hr
    exact terminalClock_hasDerivAt hc ht₀.1 hr.1.le (hr.2.trans hT.1.2)
  have hpos (r : ℝ) (_ : r ∈ Ioo (min t₀ T) (max t₀ T)) : 0 ≤ k r :=
    div_nonneg (by norm_num) (sq_nonneg _)
  have he (r : ℝ) (hr : r ∈ uIcc t₀ T) :
      (g ∘ f) r * k r = k r * expectedOldDrift c h x t₀ r / 3 := by
    rw [uIcc_of_le hT.1.1] at hr
    dsimp [g, f]
    rw [terminalClockInverse_left hc ht₀.1 ⟨hr.1, hr.2.trans_lt hT.1.2⟩]
    ring
  have hi : IntervalIntegrable (fun r => (g ∘ f) r * k r) volume t₀ T :=
    hDI.congr_ae (by
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
      exact (he r (uIoc_subset_uIcc hr)).symm)
  have hi' := (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg (g := g)
    hcont hderiv hpos).1 hi
  have he' := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g) hcont hderiv hpos
  rw [hA, hZ] at hi' he'
  have hzero : terminalClockInverse c h t₀ 0 = t₀ := by
    rw [← hA]
    exact terminalClockInverse_left hc ht₀.1 ⟨le_rfl, ht₀.2⟩
  refine ⟨hi', ?_⟩
  unfold clockExpectedOldSquares
  rw [hzero, ← he']
  exact hV.trans (congrArg (fun z => expectedOldSquares c h x t₀ t₀ - z)
    (intervalIntegral.integral_congr fun r hr => (he r hr).symm))

/-- In the new clock, the expected old-square mass is locally absolutely continuous
and its derivative is minus one third of the expected old-mass drift almost everywhere. -/
theorem tree_max_compensator {c h x t₀ B : ℝ} (hc : Admissible c h) (hx : 0 ≤ x)
    (ht₀ : t₀ ∈ Ico 0 h) (hB : 0 ≤ B) :
    AbsolutelyContinuousOnInterval (clockExpectedOldSquares c h x t₀) 0 B ∧
      ∀ᵐ θ ∂volume.restrict (Ioo 0 B),
        HasDerivAt (clockExpectedOldSquares c h x t₀)
          (-(expectedOldDrift c h x t₀ (terminalClockInverse c h t₀ θ) / 3)) θ := by
  let v := clockExpectedOldSquares c h x t₀
  let g := fun θ => expectedOldDrift c h x t₀ (terminalClockInverse c h t₀ θ) / 3
  obtain ⟨hi, _⟩ := clock_compensator_integral hc hx ht₀ hB
  have he (z : ℝ) (hz : 0 ≤ z) : v z = v 0 - ∫ θ in 0..z, g θ :=
    (clock_compensator_integral hc hx ht₀ hz).2
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => v 0) 0 B :=
    (LipschitzWith.const (v 0)).lipschitzOnWith.absolutelyContinuousOnInterval
  have h0 : (0 : ℝ) ∈ uIcc 0 B := by rw [uIcc_of_le hB]; exact ⟨le_rfl, hB⟩
  refine ⟨(hconst.sub (hi.absolutelyContinuousOnInterval_intervalIntegral h0)).congr ?_, ?_⟩
  · intro θ hθ
    rw [uIcc_of_le hB] at hθ
    exact (he θ hθ.1).symm
  · rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hi.ae_hasDerivAt_integral] with θ hd hθ
    have hθ' : θ ∈ uIcc (0 : ℝ) B := by rw [uIcc_of_le hB]; exact ⟨hθ.1.le, hθ.2.le⟩
    have hd' := (hd hθ' 0 h0).const_sub (v 0)
    apply hd'.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hθ.1] with z hz
    exact he z hz.le


/-! ## Drift inequalities and decay -/

/-- The mean total old mass, initialized at the cutoff time. -/
def expectedOldTotal (c h x t₀ : ℝ) : ℝ :=
  ∫ ω, oldMassTotal (limitCells c h x ω) ω t₀ t₀ ∂seedMeasure

private lemma integrable_oldMassTotal {c h x t₀ : ℝ} (hc : Admissible c h) (hx : 0 ≤ x)
    (ht₀ : t₀ ∈ Ico 0 h) :
    Integrable (fun ω => oldMassTotal (limitCells c h x ω) ω t₀ t₀) seedMeasure := by
  simpa [oldMassMoment, oldMassTotal] using
    integrable_oldMassMoment hc hx ht₀.1 le_rfl ht₀.2 1

private lemma expectedOldTotal_pos {c h x t₀ : ℝ} (hc : Admissible c h) (hx : 0 ≤ x)
    (ht₀ : t₀ ∈ Ioo 0 h) : 0 < expectedOldTotal c h x t₀ := by
  let O (ω : Seeds) := oldMassTotal (limitCells c h x ω) ω t₀ t₀
  have hp : ∀ᵐ ω ∂seedMeasure, 0 < O ω :=
    (ae_old_mass_initial_pos hc hx ht₀).mono fun _ h => h.1
  have hne : ∀ᵐ ω ∂seedMeasure, O ω ≠ 0 := hp.mono fun _ h => h.ne'
  have hμ : seedMeasure (Function.support O) = 1 := by
    rw [← measure_univ (μ := seedMeasure)]
    apply measure_congr
    filter_upwards [hne] with ω hω
    simp [Function.mem_support, hω]
  exact (integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ h => h.le)
    (integrable_oldMassTotal hc hx ⟨ht₀.1.le, ht₀.2⟩)).2 (by rw [hμ]; exact zero_lt_one)

/-- Pointwise Cauchy–Schwarz bounds squared old-square mass by conserved old mass times drift. -/
theorem old_mass_pointwise_inequality {c h x t₀ s : ℝ} (hc : Admissible c h) (hx : 0 ≤ x)
    (ht₀ : 0 ≤ t₀) (hts : t₀ ≤ s) {ω : Seeds}
    (hω : ∀ u b, 0 < (ω (u, b) : ℝ) ∧ (ω (u, b) : ℝ) < 1)
    (hf : (bornLabels (limitCells c h x ω) s).Finite) :
    let A := limitCells c h x ω
    (oldMassSquares A ω t₀ s) ^ 2 ≤ oldMassTotal A ω t₀ t₀ * oldMassDrift A ω t₀ s := by
  let A := limitCells c h x ω
  let o := oldMass A ω t₀
  let y := fun u => (cell A u).mass + s - (cell A u).birth
  have hL : (livingLabels A s).Finite := hf.subset fun _ ⟨v, hv, ha⟩ => ⟨v, hv, ha.1⟩
  have hO := old_mass_conserved hc hx ht₀ hts hω hf
  change (oldMassSquares A ω t₀ s) ^ 2 ≤ oldMassTotal A ω t₀ t₀ * oldMassDrift A ω t₀ s
  rw [← hO, oldMassSquares, oldMassTotal, oldMassDrift,
    labelSum_eq hL, labelSum_eq hL, labelSum_eq hL]
  change (∑ u ∈ hL.toFinset, o u ^ 2) ^ 2 ≤
    (∑ u ∈ hL.toFinset, o u) * ∑ u ∈ hL.toFinset, y u * o u ^ 2
  have hb (u : Word) (hu : u ∈ hL.toFinset) : 0 ≤ o u ∧ o u ≤ y u := by
    obtain ⟨v, hv, ha⟩ := hL.mem_toFinset.1 hu
    obtain ⟨ho, hy, _⟩ := old_mass_age_bounds hc hx ht₀ hω hv hts ha.1
    exact ⟨ho, by simpa [y, cell, hv, sub_nonneg] using hy⟩
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun u hu => (hb u hu).1
  · exact fun u hu => mul_nonneg ((hb u hu).1.trans (hb u hu).2) (sq_nonneg _)
  · intro u hu
    have hi := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb u hu).2 (hb u hu).1)
      (sq_nonneg (o u))
    nlinarith only [hi]


private lemma integrable_oldMassDrift {c h x t₀ s : ℝ} (hc : Admissible c h) (hx : 0 ≤ x)
    (ht₀ : 0 ≤ t₀) (hts : t₀ ≤ s) (hs : s < h) :
    Integrable (fun ω => oldMassDrift (limitCells c h x ω) ω t₀ s) seedMeasure := by
  let R := x + h
  let k := 2 / signedSine c (h - s) ^ 2
  let F (u : Word) (ω : Seeds) := lineageDrift c h R s (lineageData c h x t₀ u ω)
  have hR : 0 ≤ R := add_nonneg hx hc.1.le
  have hk : 0 < k := div_pos (by norm_num) (sq_pos_of_pos (signedSine_pos_of_admissible
    (admissible_remaining hc (ht₀.trans hts) hs)))
  have hm (u : Word) : Measurable (F u) :=
    (measurable_lineageDrift hc hR).comp
      (measurable_const.prodMk (measurable_lineageData hc hx u))
  have hb := ae_all_iff.2 (ae_oldBirthData_bounds hc hx ⟨ht₀, hts.trans_lt hs⟩)
  let C := k * (R + s) * R ^ 2 / 3
  have hC : 0 ≤ C := div_nonneg
    (mul_nonneg (mul_nonneg hk.le (add_nonneg hR (ht₀.trans hts))) (sq_nonneg _)) (by norm_num)
  have hbound : ∀ᵐ ω ∂seedMeasure, ∀ u, ‖F u ω‖ ≤ C :=
    hb.mono fun ω h u => lineageDrift_bound (h u).1.1 (h u).2.1 (h u).2.2 le_rfl
      (ht₀.trans hts) hk.le le_rfl (ownSeeds u ω)
  have hz : ∀ᵐ ω ∂seedMeasure, ∀ u ∉ bornLabels (limitCells c h x ω) s, F u ω = 0 := by
    filter_upwards [ae_good_paths hc hx] with ω ⟨hseed, _⟩ u hu
    have hnl : u ∉ livingLabels (limitCells c h x ω) s := by
      rintro ⟨v, hv, ha⟩
      exact hu ⟨v, hv, ha.1⟩
    have he := lineageDrift_eq_on_living (t₀ := t₀) hc hx hs hseed u
    dsimp only at he
    exact he.trans (ite_eq_right hnl)
  have hi := (finite_labels_dct hc hx ⟨ht₀.trans hts, hs⟩ (QuasiMeasurePreserving.id seedMeasure)
    (birthCountBound_integrable hc hx ⟨ht₀.trans hts, hs⟩) hm hC hbound hz).1
  apply (hi.const_mul (3 / k)).congr
  filter_upwards [ae_good_paths hc hx] with ω ⟨hseed, hf⟩
  classical
  let A := limitCells c h x ω
  have hB := hf s ⟨ht₀.trans hts, hs⟩
  have hsub : livingLabels A s ⊆ bornLabels A s := fun _ ⟨v, hv, ha⟩ => ⟨v, hv, ha.1⟩
  have hL := hB.subset hsub
  have hEval (u : Word) : F u ω = if u ∈ livingLabels A s then
      signedLineRate c h (cell A u).birth (cell A u).mass s * (oldMass A ω t₀ u) ^ 2 / 3
    else 0 := lineageDrift_eq_on_living hc hx hs hseed u
  change (3 / k) * labelSum (bornLabels A s) (fun u => F u ω) = oldMassDrift A ω t₀ s
  rw [labelSum_restrict hB hsub (fun u hu => (hEval u).trans (ite_eq_right hu)),
    labelSum_congr hL (fun u hu => (hEval u).trans (ite_eq_left hu))]
  rw [oldMassDrift, labelSum_eq hL, labelSum_eq hL, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  change 3 / k * (k * ((cell A u).mass + s - (cell A u).birth) * oldMass A ω t₀ u ^ 2 / 3) = _
  field_simp [hk.ne']

/-- The expected ratio of squared old-square mass to conserved old mass. -/
def expectedOldQuotient (c h x t₀ s : ℝ) : ℝ :=
  ∫ ω, (oldMassSquares (limitCells c h x ω) ω t₀ s) ^ 2 /
    oldMassTotal (limitCells c h x ω) ω t₀ t₀ ∂seedMeasure

/-- Both Cauchy–Schwarz bounds in the compensator calculation. -/
theorem expected_old_drift_bounds {c h x t₀ s : ℝ} (hc : Admissible c h) (hx : 0 ≤ x)
    (ht₀ : t₀ ∈ Ioo 0 h) (hts : t₀ ≤ s) (hs : s < h) :
    (expectedOldSquares c h x t₀ s) ^ 2 / expectedOldTotal c h x t₀ ≤
      expectedOldQuotient c h x t₀ s ∧
    expectedOldQuotient c h x t₀ s ≤ expectedOldDrift c h x t₀ s := by
  let O (ω : Seeds) := oldMassTotal (limitCells c h x ω) ω t₀ t₀
  let Q (ω : Seeds) := oldMassSquares (limitCells c h x ω) ω t₀ s
  let D (ω : Seeds) := oldMassDrift (limitCells c h x ω) ω t₀ s
  let W (ω : Seeds) := Q ω ^ 2 / O ω
  have hO : Integrable O seedMeasure := integrable_oldMassTotal hc hx ⟨ht₀.1.le, ht₀.2⟩
  have hQ : Integrable Q seedMeasure := integrable_oldMassMoment hc hx ht₀.1.le hts hs 2
  have hD : Integrable D seedMeasure := integrable_oldMassDrift hc hx ht₀.1.le hts hs
  have hW : ∀ᵐ ω ∂seedMeasure, 0 < O ω ∧ W ω ≤ D ω := by
    filter_upwards [ae_good_paths hc hx, ae_old_mass_initial_pos hc hx ht₀]
      with ω ⟨hseed, hf⟩ ⟨hpos, _⟩
    refine ⟨hpos, (div_le_iff₀ hpos).2 ?_⟩
    rw [mul_comm]
    exact old_mass_pointwise_inequality hc hx ht₀.1.le hts hseed (hf s ⟨ht₀.1.le.trans hts, hs⟩)
  have hWi : Integrable W seedMeasure := by
    apply hD.mono' ((hQ.aemeasurable.pow_const 2).div hO.aemeasurable).aestronglyMeasurable
    filter_upwards [hW] with ω ⟨hpos, hle⟩
    change ‖Q ω ^ 2 / O ω‖ ≤ D ω
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg (Q ω)) hpos.le)]
    exact hle
  refine ⟨?_, integral_mono_ae hWi hD (hW.mono fun _ h => h.2)⟩
  let A := expectedOldTotal c h x t₀
  let v := expectedOldSquares c h x t₀ s
  let α := v / A
  have hA : 0 < A := expectedOldTotal_pos hc hx ht₀
  have hpt : (fun ω => 2 * α * Q ω - α ^ 2 * O ω) ≤ᵐ[seedMeasure] W := by
    filter_upwards [hW] with ω ⟨ho, _⟩
    apply (le_div_iff₀ ho).2
    nlinarith only [sq_nonneg (Q ω - α * O ω)]
  have he := integral_mono_ae ((hQ.const_mul (2 * α)).sub (hO.const_mul (α ^ 2))) hWi hpt
  change (∫ ω, 2 * α * Q ω - α ^ 2 * O ω ∂seedMeasure) ≤ _ at he
  rw [integral_sub (hQ.const_mul _) (hO.const_mul _), integral_const_mul, integral_const_mul] at he
  change 2 * α * v - α ^ 2 * A ≤ expectedOldQuotient c h x t₀ s at he
  change v ^ 2 / A ≤ _
  convert he using 1
  dsimp [α]
  field_simp [hA.ne']
  ring

/-- The clock derivative satisfies the displayed compensator identity and both differential bounds. -/
theorem tree_max_compensator_inequalities {c h x t₀ B : ℝ} (hc : Admissible c h) (hx : 0 ≤ x)
    (ht₀ : t₀ ∈ Ioo 0 h) (hB : 0 ≤ B) :
    let v := clockExpectedOldSquares c h x t₀
    ∀ᵐ θ ∂volume.restrict (Ioo 0 B),
      let s := terminalClockInverse c h t₀ θ
      HasDerivAt v (-expectedOldDrift c h x t₀ s / 3) θ ∧
      -expectedOldDrift c h x t₀ s / 3 ≤ -expectedOldQuotient c h x t₀ s / 3 ∧
      -expectedOldQuotient c h x t₀ s / 3 ≤ -(v θ) ^ 2 / (3 * expectedOldTotal c h x t₀) := by
  have he := (tree_max_compensator hc hx ⟨ht₀.1.le, ht₀.2⟩ hB).2
  filter_upwards [he, ae_restrict_mem measurableSet_Ioo] with θ hθ hm
  let s := terminalClockInverse c h t₀ θ
  have hs := (terminalClockInverse_spec hc ⟨ht₀.1.le, ht₀.2⟩ hm.1.le).1
  obtain ⟨h₁, h₂⟩ := expected_old_drift_bounds hc hx ht₀ hs.1 hs.2
  refine ⟨hθ.congr_deriv (by ring), by linarith, ?_⟩
  change -expectedOldQuotient c h x t₀ s / 3 ≤
    -(expectedOldSquares c h x t₀ s) ^ 2 / (3 * expectedOldTotal c h x t₀)
  calc
    _ = -(expectedOldQuotient c h x t₀ s / 3) := by ring
    _ ≤ -((expectedOldSquares c h x t₀ s) ^ 2 / expectedOldTotal c h x t₀ / 3) :=
      neg_le_neg (div_le_div_of_nonneg_right h₁ (by norm_num))
    _ = _ := by ring


private lemma oldMassSquares_nonneg (A : Cells) (ω : Seeds) (t₀ s : ℝ) :
    0 ≤ oldMassSquares A ω t₀ s := by
  classical
  unfold oldMassSquares labelSum
  split
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · exact le_rfl

private lemma expectedOldSquares_antitoneOn {c h x t₀ : ℝ} (hc : Admissible c h)
    (hx : 0 ≤ x) (ht₀ : 0 ≤ t₀) :
    AntitoneOn (expectedOldSquares c h x t₀) (Ico t₀ h) := by
  intro s hs r hr hsr
  apply integral_mono_ae (integrable_oldMassMoment hc hx ht₀ hr.1 hr.2 2)
    (integrable_oldMassMoment hc hx ht₀ hs.1 hs.2 2)
  filter_upwards [ae_good_paths hc hx] with ω ⟨hseed, hf⟩
  exact old_mass_squares_nonincreasing hc hx ht₀ hs.1 hsr hseed (hf r ⟨ht₀.trans hr.1, hr.2⟩)

private lemma clockExpectedOldSquares_antitoneOn {c h x t₀ : ℝ} (hc : Admissible c h)
    (hx : 0 ≤ x) (ht₀ : t₀ ∈ Ico 0 h) :
    AntitoneOn (clockExpectedOldSquares c h x t₀) (Ici 0) := by
  intro a ha b hb hab
  have ha' := terminalClockInverse_spec hc ht₀ ha
  have hb' := terminalClockInverse_spec hc ht₀ hb
  apply expectedOldSquares_antitoneOn hc hx ht₀.1 ha'.1 hb'.1
  by_contra! hn
  have h := terminalClock_strictMonoOn hc ht₀.1 hb'.1 ha'.1 hn
  rw [ha'.2, hb'.2] at h
  exact h.not_ge hab

private lemma inv_lipschitzOn_Ici {a : ℝ} (ha : 0 < a) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun x : ℝ => x⁻¹) (Ici a) := by
  refine ⟨⟨1 / a ^ 2, by positivity⟩, lipschitzOnWith_iff_dist_le_mul.2 ?_⟩
  intro x hx y hy
  have hxp : 0 < x := ha.trans_le hx
  have hyp : 0 < y := ha.trans_le hy
  have hxy : 0 < x * y := mul_pos hxp hyp
  have hale : a ^ 2 ≤ x * y := by
    rw [pow_two]
    exact mul_le_mul hx hy ha.le hxp.le
  rw [Real.dist_eq, Real.dist_eq]
  calc
    |x⁻¹ - y⁻¹| = |x - y| / (x * y) := by
      rw [show x⁻¹ - y⁻¹ = (y - x) / (x * y) by
        field_simp [hxp.ne', hyp.ne'], abs_div, abs_of_pos hxy, abs_sub_comm]
    _ ≤ |x - y| / a ^ 2 := div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos ha) hale
    _ = _ := by change _ = 1 / a ^ 2 * |x - y|; ring

/-- Scalar reciprocal comparison for a nonnegative absolutely continuous solution. -/
private lemma reciprocal_comparison {v : ℝ → ℝ} {B A : ℝ} (hB : 0 ≤ B) (hA : 0 < A)
    (hn : ∀ θ ∈ Icc 0 B, 0 ≤ v θ) (hm : AntitoneOn v (Icc 0 B))
    (hAC : AbsolutelyContinuousOnInterval v 0 B)
    (hd : ∀ᵐ θ ∂volume.restrict (Ioo 0 B), ∃ d, HasDerivAt v d θ ∧ d ≤ -(v θ) ^ 2 / A) :
    v B ≤ ((v 0)⁻¹ + B / A)⁻¹ := by
  have hB₀ : B ∈ Icc (0 : ℝ) B := ⟨hB, le_rfl⟩
  have h₀ : (0 : ℝ) ∈ Icc 0 B := ⟨le_rfl, hB⟩
  rcases (hn B hB₀).eq_or_lt with hzero | hpos
  · rw [← hzero]
    exact inv_nonneg.mpr (add_nonneg (inv_nonneg.mpr (hn 0 h₀)) (div_nonneg hB hA.le))
  have hv₀ := hpos.trans_le (hm h₀ hB₀ hB)
  have hpos' (θ : ℝ) (hθ : θ ∈ Icc 0 B) : 0 < v θ :=
    hpos.trans_le (hm hθ hB₀ hθ.2)
  obtain ⟨K, hK⟩ := inv_lipschitzOn_Ici hpos
  have hmaps : MapsTo v (uIcc 0 B) (Ici (v B)) := by
    rw [uIcc_of_le hB]
    exact fun θ hθ => hm hθ hB₀ hθ.2
  let w : ℝ → ℝ := fun θ => (v θ)⁻¹
  have hW : AbsolutelyContinuousOnInterval w 0 B := hK.comp_absolutelyContinuousOnInterval hmaps hAC
  have hder : (fun _ : ℝ => A⁻¹) ≤ᵐ[volume.restrict (Icc 0 B)] deriv w := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [hd, ae_restrict_mem measurableSet_Ioo] with θ ⟨d, hd', hle⟩ hθ
    have hp := hpos' θ ⟨hθ.1.le, hθ.2.le⟩
    have he := (hd'.inv hp.ne').deriv
    change A⁻¹ ≤ deriv v⁻¹ θ
    rw [he]
    apply (le_div_iff₀ (sq_pos_of_pos hp)).2
    calc
      A⁻¹ * v θ ^ 2 = v θ ^ 2 / A := by ring
      _ = -(-(v θ) ^ 2 / A) := by ring
      _ ≤ -d := neg_le_neg hle
  have he := intervalIntegral.integral_mono_ae_restrict hB
    (intervalIntegrable_const (c := A⁻¹)) hW.intervalIntegrable_deriv hder
  rw [hW.integral_deriv_eq_sub, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at he
  have hrec : (v 0)⁻¹ + B / A ≤ (v B)⁻¹ := by
    change B * A⁻¹ ≤ (v B)⁻¹ - (v 0)⁻¹ at he
    rw [← div_eq_mul_inv] at he
    linarith
  have hposD : 0 < (v 0)⁻¹ + B / A :=
    add_pos_of_pos_of_nonneg (inv_pos.mpr hv₀) (div_nonneg hB hA.le)
  exact (le_inv_comm₀ hposD hpos).1 hrec

/-- The expected old-square mass obeys the reciprocal upper bound in the new clock. -/
theorem clock_expected_old_squares_bound {c h x t₀ B : ℝ} (hc : Admissible c h) (hx : 0 ≤ x)
    (ht₀ : t₀ ∈ Ioo 0 h) (hB : 0 ≤ B) :
    let v := clockExpectedOldSquares c h x t₀
    v B ≤ ((v 0)⁻¹ + B / (3 * expectedOldTotal c h x t₀))⁻¹ := by
  have hA := expectedOldTotal_pos hc hx ht₀
  have hm := clockExpectedOldSquares_antitoneOn hc hx ⟨ht₀.1.le, ht₀.2⟩
  have hAC := (tree_max_compensator hc hx ⟨ht₀.1.le, ht₀.2⟩ hB).1
  have hD := tree_max_compensator_inequalities hc hx ht₀ hB
  dsimp only at hD ⊢
  refine reciprocal_comparison hB (mul_pos (by norm_num) hA) ?_ (hm.mono Icc_subset_Ici_self) hAC ?_
  · intro θ _
    exact integral_nonneg (fun ω => oldMassSquares_nonneg _ ω _ _)
  · filter_upwards [hD] with θ ⟨hd, h₁, h₂⟩
    exact ⟨_, hd, h₁.trans h₂⟩

/-- The expected old-square sum tends to zero at the top. -/
theorem expected_old_squares_tendsto_zero {c h x t₀ : ℝ} (hc : Admissible c h) (hx : 0 ≤ x)
    (ht₀ : t₀ ∈ Ioo 0 h) :
    Tendsto (expectedOldSquares c h x t₀) (𝓝[<] h) (𝓝 0) := by
  let v := clockExpectedOldSquares c h x t₀
  let A := 3 * expectedOldTotal c h x t₀
  have hA : 0 < A := mul_pos (by norm_num) (expectedOldTotal_pos hc hx ht₀)
  have hden : Tendsto (fun θ : ℝ => (v 0)⁻¹ + θ / A) atTop atTop := by
    refine tendsto_atTop.2 fun B => ?_
    filter_upwards [eventually_ge_atTop ((B - (v 0)⁻¹) * A)] with θ hθ
    have hh := (le_div_iff₀ hA).2 hθ
    linarith
  have hv : Tendsto v atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun θ =>
      integral_nonneg (fun ω => oldMassSquares_nonneg _ ω _ _)) _
      (tendsto_inv_atTop_zero.comp hden)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with θ hθ
    exact clock_expected_old_squares_bound hc hx ht₀ hθ
  apply (hv.comp (terminalClock_tendsto hc ht₀.1.le ht₀.2)).congr'
  filter_upwards [eventually_between_left ht₀.2] with s hs
  change expectedOldSquares c h x t₀ (terminalClockInverse c h t₀ (terminalClock c h t₀ s)) = _
  rw [terminalClockInverse_left hc ht₀.1.le ⟨hs.1.le, hs.2⟩]


private def terminalApproach (b h : ℝ) (n : ℕ) : ℝ := h - (h - b) / ((n : ℝ) + 2)

private lemma terminalApproach_mem {b h : ℝ} (hb : b < h) (n : ℕ) :
    terminalApproach b h n ∈ Ioo b h := by
  have hden : 1 < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsub := sub_pos.mpr hb
  have hlt := div_lt_self hsub hden
  have hpos := div_pos hsub (zero_lt_one.trans hden)
  exact ⟨by unfold terminalApproach; linarith, by unfold terminalApproach; linarith⟩

private lemma terminalApproach_monotone {b h : ℝ} (hb : b < h) :
    Monotone (terminalApproach b h) := by
  intro m n hmn
  unfold terminalApproach
  apply sub_le_sub_left
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr hb.le) (by positivity) (by linarith)

private lemma terminalApproach_tendsto {b h : ℝ} (hb : b < h) :
    Tendsto (terminalApproach b h) atTop (𝓝[<] h) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have hd : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have he := (tendsto_inv_atTop_zero.comp hd).const_mul (h - b)
    have ht := tendsto_const_nhds (x := h) |>.sub he
    change Tendsto (fun n : ℕ => h - (h - b) / ((n : ℝ) + 2)) atTop (𝓝 h)
    simpa [div_eq_mul_inv, Function.comp_def] using ht
  · exact Eventually.of_forall fun n => (terminalApproach_mem hb n).2

/-- The old-square sum tends to zero almost surely for each fixed positive cutoff. -/
theorem ae_old_squares_tendsto_zero {c h x t₀ : ℝ} (hc : Admissible c h) (hx : 0 ≤ x)
    (ht₀ : t₀ ∈ Ioo 0 h) :
    ∀ᵐ ω ∂seedMeasure,
      Tendsto (oldMassSquares (limitCells c h x ω) ω t₀) (𝓝[<] h) (𝓝 0) := by
  let Q (r : ℝ) (ω : Seeds) := oldMassSquares (limitCells c h x ω) ω t₀ r
  let S := terminalApproach t₀ h
  let L (ω : Seeds) := ⨅ n : ℕ, Q (S n) ω
  have hn (n : ℕ) : S n ∈ Ioo t₀ h := terminalApproach_mem ht₀.2 n
  have hm : ∀ᵐ ω ∂seedMeasure, AntitoneOn (fun r => Q r ω) (Ico t₀ h) := by
    filter_upwards [ae_good_paths hc hx] with ω ⟨hseed, hf⟩ s hs r hr hsr
    exact old_mass_squares_nonincreasing hc hx ht₀.1.le hs.1 hsr hseed (hf r ⟨ht₀.1.le.trans hr.1, hr.2⟩)
  have hlim : ∀ᵐ ω ∂seedMeasure, Tendsto (fun n => Q (S n) ω) atTop (𝓝 (L ω)) := by
    filter_upwards [hm] with ω hω
    apply tendsto_atTop_ciInf
    · intro m n hmn
      exact hω ⟨(hn m).1.le, (hn m).2⟩ ⟨(hn n).1.le, (hn n).2⟩
        (terminalApproach_monotone ht₀.2 hmn)
    · refine ⟨0, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact oldMassSquares_nonneg _ ω _ _
  have hi (n : ℕ) : Integrable (Q (S n)) seedMeasure :=
    integrable_oldMassMoment hc hx ht₀.1.le (hn n).1.le (hn n).2 2
  have hi₀ : Integrable (Q t₀) seedMeasure :=
    integrable_oldMassMoment hc hx ht₀.1.le le_rfl ht₀.2 2
  have hb (n : ℕ) : ∀ᵐ ω ∂seedMeasure, ‖Q (S n) ω‖ ≤ Q t₀ ω := by
    filter_upwards [hm] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (oldMassSquares_nonneg _ _ _ _)]
    exact hω ⟨le_rfl, ht₀.2⟩ ⟨(hn n).1.le, (hn n).2⟩ (hn n).1.le
  have hL₀ : ∀ᵐ ω ∂seedMeasure, 0 ≤ L ω := by
    filter_upwards [hlim] with ω hω
    exact ge_of_tendsto hω (Eventually.of_forall fun n => oldMassSquares_nonneg _ _ _ _)
  have hiL : Integrable L seedMeasure := by
    apply hi₀.mono' (aemeasurable_of_tendsto_metrizable_ae' (fun n => (hi n).aemeasurable)
      hlim).aestronglyMeasurable
    filter_upwards [hlim, ae_all_iff.2 hb] with ω hω hbω
    exact le_of_tendsto hω.norm (Eventually.of_forall hbω)
  have hz := tendsto_integral_of_dominated_convergence (Q t₀) (fun n => (hi n).aestronglyMeasurable)
    hi₀ hb hlim
  have hz' := (expected_old_squares_tendsto_zero hc hx ht₀).comp (terminalApproach_tendsto ht₀.2)
  have hzero : ∫ ω, L ω ∂seedMeasure = 0 := tendsto_nhds_unique hz hz'
  have hae := (integral_eq_zero_iff_of_nonneg_ae hL₀ hiL).1 hzero
  filter_upwards [hae, hm, hlim] with ω hω hmω hlimω
  have hlim₀ : Tendsto (fun n => Q (S n) ω) atTop (𝓝 0) := by
    change L ω = 0 at hω
    rwa [hω] at hlimω
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    exact Eventually.of_forall fun r => ha.trans_le (oldMassSquares_nonneg _ _ _ _)
  · intro a ha
    obtain ⟨n, hn'⟩ := (hlim₀.eventually (gt_mem_nhds ha)).exists
    filter_upwards [eventually_between_left (hn n).2] with r hr
    exact (hmω ⟨(hn n).1.le, (hn n).2⟩ ⟨(hn n).1.le.trans hr.1.le, hr.2⟩ hr.1.le).trans_lt hn'

/-- Largest living mass, with zero used for an empty living population. -/
def maximumLivingMass (A : Cells) (s : ℝ) : ℝ :=
  sSup (insert 0 {m | ∃ u v, A u = some v ∧ alive v s ∧ m = v.mass + s - v.birth})

private lemma maximumLivingMass_bound {c h x t₀ s : ℝ} (hc : Admissible c h) (hx : 0 ≤ x)
    (ht₀ : 0 ≤ t₀) (hts : t₀ ≤ s) {ω : Seeds}
    (hω : ∀ u b, 0 < (ω (u, b) : ℝ) ∧ (ω (u, b) : ℝ) < 1)
    (hf : (bornLabels (limitCells c h x ω) s).Finite) :
    let A := limitCells c h x ω
    0 ≤ maximumLivingMass A s ∧
      maximumLivingMass A s ≤ Real.sqrt (oldMassSquares A ω t₀ s) + (s - t₀) := by
  let A := limitCells c h x ω
  let L : Set ℝ := insert 0 {m | ∃ u v, A u = some v ∧ alive v s ∧ m = v.mass + s - v.birth}
  let R := Real.sqrt (oldMassSquares A ω t₀ s) + (s - t₀)
  have hzero : (0 : ℝ) ∈ L := mem_insert _ _
  have hB : ∀ y ∈ L, y ≤ R := by
    intro y hy
    rcases mem_insert_iff.1 hy with rfl | ⟨u, v, hv, ha, rfl⟩
    · exact add_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hts)
    · exact living_mass_le_old_squares hc hx ht₀ hts hω hf hv ha
  exact ⟨le_csSup ⟨R, hB⟩ hzero, csSup_le ⟨0, hzero⟩ hB⟩

/-- The maximum living mass of the public signed-profile cell system vanishes almost surely
as physical time approaches the terminal height from below. -/
theorem tree_max {c h x : ℝ} (hc : Admissible c h) (hx : 0 ≤ x) :
    ∀ᵐ ω ∂seedMeasure, Tendsto (maximumLivingMass (limitCells c h x ω)) (𝓝[<] h) (𝓝 0) := by
  let T := terminalApproach 0 h
  have hT (n : ℕ) : T n ∈ Ioo 0 h := terminalApproach_mem hc.1 n
  have hQ := ae_all_iff.2 (fun n => ae_old_squares_tendsto_zero hc hx (hT n))
  filter_upwards [ae_good_paths hc hx, hQ] with ω ⟨hseed, hf⟩ hω
  let A := limitCells c h x ω
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [eventually_between_left (hT 0).2] with s hs
    have hF := hf s ⟨(hT 0).1.le.trans hs.1.le, hs.2⟩
    exact ha.trans_le (maximumLivingMass_bound hc hx (hT 0).1.le hs.1.le hseed hF).1
  · intro ε hε
    have hTlim := tendsto_nhds_of_tendsto_nhdsWithin (terminalApproach_tendsto hc.1)
    obtain ⟨n, hn⟩ := (hTlim.eventually (lt_mem_nhds (show h - ε / 2 < h by linarith))).exists
    have hS : Tendsto (fun s => Real.sqrt (oldMassSquares A ω (T n) s)) (𝓝[<] h) (𝓝 0) := by
      change Tendsto (Real.sqrt ∘ oldMassSquares (limitCells c h x ω) ω (T n)) (𝓝[<] h) (𝓝 0)
      simpa only [Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp (hω n)
    filter_upwards [eventually_between_left (hT n).2,
      hS.eventually (gt_mem_nhds (show 0 < ε / 2 by linarith))] with s hs hsmall
    have hF := hf s ⟨(hT n).1.le.trans hs.1.le, hs.2⟩
    have hM := (maximumLivingMass_bound hc hx (hT n).1.le hs.1.le hseed hF).2
    linarith [hs.2]


/-- The drift is bounded by the conserved old mass times the two deterministic mass bounds. -/
theorem old_mass_drift_bound {c h x t₀ s : ℝ} (hc : Admissible c h) (hx : 0 ≤ x)
    (ht₀ : 0 ≤ t₀) (hts : t₀ ≤ s) (hs : s < h) {ω : Seeds}
    (hω : ∀ u b, 0 < (ω (u, b) : ℝ) ∧ (ω (u, b) : ℝ) < 1)
    (hf : (bornLabels (limitCells c h x ω) s).Finite) :
    let A := limitCells c h x ω
    oldMassDrift A ω t₀ s ≤ (x + h) * ((x + t₀) * oldMassTotal A ω t₀ t₀) := by
  let A := limitCells c h x ω
  have hL : (livingLabels A s).Finite := hf.subset fun _ ⟨v, hv, ha⟩ => ⟨v, hv, ha.1⟩
  have hinitial : (bornLabels A t₀).Finite :=
    hf.subset fun _ ⟨v, hv, hb⟩ => ⟨v, hv, hb.trans hts⟩
  have hfirst : oldMassDrift A ω t₀ s ≤ (x + h) * oldMassSquares A ω t₀ s := by
    rw [oldMassDrift, oldMassSquares, labelSum_eq hL, labelSum_eq hL, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro u hu
    obtain ⟨v, hv, ha⟩ := hL.mem_toFinset.1 hu
    have he := generalCells_eq_limitCells hc hx (ω, ω) hω u
    have hm := generalCells_birth_mass_le hc.1 hx (profile c) (ω, ω) u v (he.trans hv)
    have hy : (cell A u).mass + s - (cell A u).birth ≤ x + h := by
      simp only [cell, hv, Option.getD_some]
      linarith
    exact mul_le_mul_of_nonneg_right hy (sq_nonneg _)
  have hQ := (old_mass_squares_nonincreasing hc hx ht₀ le_rfl hts hω hf).trans
    (old_mass_initial_squares_bound hc hx ht₀ hω hinitial)
  exact hfirst.trans (mul_le_mul_of_nonneg_left hQ (add_nonneg hx hc.1.le))

/-- A division rate bound up to the cutoff gives the exponential upper bound on mean total old mass. -/
theorem expected_old_total_le {c h x t₀ L : ℝ} (hc : Admissible c h) (hx : 0 ≤ x)
    (ht₀ : t₀ ∈ Ico 0 h) (hL : 0 < L)
    (hrate : ∀ b y r, 0 ≤ b → b ≤ r → r ≤ t₀ → 0 ≤ y → y ≤ x + b →
      rate h (profile c) r (y + r - b) ≤ L) :
    expectedOldTotal c h x t₀ ≤ (x + t₀) * Real.exp (2 * L * t₀) := by
  obtain ⟨hi, hm⟩ := birthCountBound_estimate hc hx ht₀ hL hrate
  have he : (fun ω => oldMassTotal (limitCells c h x ω) ω t₀ t₀) ≤ᵐ[seedMeasure]
      fun ω => (x + t₀) * birthCountBound c h x t₀ ω := by
    filter_upwards [ae_good_paths hc hx] with ω ⟨hseed, hf⟩
    let A := limitCells c h x ω
    have hB := hf t₀ ht₀
    have hsub : livingLabels A t₀ ⊆ bornLabels A t₀ := fun _ ⟨v, hv, ha⟩ => ⟨v, hv, ha.1⟩
    have hF := hB.subset hsub
    change oldMassTotal A ω t₀ t₀ ≤ _
    rw [oldMassTotal, labelSum_eq hF, birthCountBound_eq_ncard hc hx ht₀.2 hseed hB]
    calc
      _ ≤ ∑ _u ∈ hF.toFinset, (x + t₀) := by
        apply Finset.sum_le_sum
        intro u hu
        obtain ⟨v, hv, ha⟩ := hF.mem_toFinset.1 hu
        have he := generalCells_eq_limitCells hc hx (ω, ω) hseed u
        have hm := generalCells_birth_mass_le hc.1 hx (profile c) (ω, ω) u v (he.trans hv)
        have ho := (old_mass_age_bounds hc hx ht₀.1 hseed hv le_rfl ha.1).2.1
        change 0 ≤ v.mass + t₀ - v.birth - oldMass A ω t₀ u at ho
        linarith
      _ = (x + t₀) * ((livingLabels A t₀).ncard : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ hF, mul_comm]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (add_nonneg hx ht₀.1)
        exact_mod_cast Set.ncard_le_ncard hsub hB
  have hE := integral_mono_ae (integrable_oldMassTotal hc hx ht₀) (hi.const_mul _) he
  rw [integral_const_mul] at hE
  exact hE.trans (mul_le_mul_of_nonneg_left hm (add_nonneg hx ht₀.1))

/-! ## Shifted critical behaviour -/

/-- A signed profile shifted by a nonnegative time still satisfies the transfer hypotheses. -/
theorem transferProfile_shifted_signed {c h a : ℝ} (hh : 0 < h) (ha : 0 ≤ a)
    (hc : Admissible c (a + h)) : TransferProfile h (fun t => profile c (t + a)) where
  h_pos := hh
  pos := fun t ht y _ => profile_pos_of_admissible
    (admissible_of_mem_Ioc hc ⟨by linarith [ht.1], by linarith [ht.2]⟩) y
  continuousOn := by
    let D : Set (ℝ × ℝ) := Ioc 0 h ×ˢ Ici 0
    let E : Set (ℝ × ℝ) := Ioc 0 (a + h) ×ˢ Ici 0
    let g : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + a, p.2)
    have hg : Continuous g := by unfold g; fun_prop
    have hm : MapsTo g D E := by
      rintro ⟨t, y⟩ ⟨ht, hy⟩
      change t + a ∈ Ioc 0 (a + h) ∧ 0 ≤ y
      exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hy⟩
    have hp : ContinuousOn (fun p : ℝ × ℝ => profile c p.1 p.2) E :=
      (transferProfile_signed hc).continuousOn
    change ContinuousOn ((fun p : ℝ × ℝ => profile c p.1 p.2) ∘ g) D
    exact hp.comp hg.continuousOn hm

private lemma ae_generalCells_finite_of_global_rate {h x L : ℝ} {f : ℝ → ℝ → ℝ}
    (P : TransferProfile h f) (hx : 0 ≤ x) (hL : 0 < L)
    (hR : ∀ b y r, 0 ≤ b → b ≤ r → r < h → 0 ≤ y → y ≤ x + b →
      rate h f r (y + r - b) ≤ L) :
    ∀ᵐ ω ∂generalSeedMeasure, {u | ∃ v, generalCells h f x ω u = some v}.Finite := by
  filter_upwards [finite_dominating_generations hL P.h_pos.le, ae_general_interior] with ω hg hω
  obtain ⟨N, hN⟩ := hg.bddAbove
  apply (terminalGenerationPrefix (N + 1)).finite_toSet.subset
  rintro u ⟨v, hv⟩
  have hbin := generalCells_some_binary ω u v hv
  have hv' := generalCells_valid P.h_pos hx f ω u v hv
  have hdom := generalCells_birth_le_T_imp_dominatingBirth_le P hx hv'.1 hv'.2.1 hL
    (fun b y r hb hbr hr hy hy' => hR b y r hb hbr (hr.trans_lt hv'.2.1) hy hy')
    ω (fun u => (hω u false).2) hv le_rfl
  have hle : u.length ≤ N := hN ⟨u, mem_binaryWords_of_length rfl hbin, hdom.trans hv'.2.1.le⟩
  exact mem_generationPrefix.2 ⟨Nat.lt_succ_of_le hle, hbin⟩

/-- A positive shift of the critical profile has only finitely many births before the top. -/
theorem shifted_critical_finite_births {h a x : ℝ} (hh : 0 < h) (ha : 0 < a) (hx : 0 ≤ x) :
    ∀ᵐ ω ∂generalSeedMeasure,
      {u | ∃ v, generalCells h (fun t => profile 0 (t + a)) x ω u = some v}.Finite := by
  have hc : Admissible 0 (a + h) := ⟨add_pos ha hh, Or.inl le_rfl⟩
  let L := 2 * (x + h) / a ^ 2
  have hL : 0 < L := div_pos (mul_pos two_pos (add_pos_of_nonneg_of_pos hx hh)) (sq_pos_of_pos ha)
  apply ae_generalCells_finite_of_global_rate (transferProfile_shifted_signed hh ha.le hc) hx hL
  intro b y r hb hbr hr hy hy'
  rw [shifted_profile_rate ha.le hc ⟨hb.trans hbr, hr⟩, signedSine_zero]
  have hm : 0 ≤ 2 * (y + r - b) := by linarith
  have ha' : a ≤ a + h - r := by linarith
  exact (div_le_div_of_nonneg_left hm (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le ha' _)).trans
    (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))


end DerridaRetaux.Genealogy
