module

public import DerridaRetaux.Genealogy.Assembly
public import DerridaRetaux.Genealogy.FiniteTransfer
public import DerridaRetaux.Genealogy.TransferTools

/-!
# Local-limit transfer for a general profile

In `TransferProfile.generalExperiment`, a cell born at time `b` with mass `y` has mass
`y + s - b` at time `s` until division. See `edgeValue` and `TransferProfile.hazard`.
The independent uniform coordinates of `TransferProfile.seedMeasure` drive the cell clocks
and splits in `TransferProfile.generalCells`.
The division kernel has density `f (h - s) z * f (h - s) (y - z) / (2 * f (h - s) y)`
on `0 < z < y`, given by `TransferProfile.theta h f s z y`.
Its total rate is `TransferProfile.rate`, and the normalized first-daughter CDF is
`TransferProfile.splitCDF`. The density and the no-division atom of the truncated event
law are given by `TransferProfile.reducedEventDensity` and
`TransferProfile.reducedEventLaw_eq`.

The family is indexed by natural-number rows. The public statements use the row
`⌊N⌋₊` at real index `N` to express the conclusions in the frozen `Weak` and
`FiniteConclusions` interfaces. The physical scale of that row is still `F.scale ⌊N⌋₊`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace DerridaRetaux.Genealogy

open TransferProfile

private theorem observationLaw_unique {B : Type*} [TopologicalSpace B]
    {a : Experiment} {R : SampleTree → B → Prop}
    (hR : ∀ r b d, R r b → R r d → b = d)
    {μ ν : @ProbabilityMeasure B (borel B)} (hμ : LawOf a R μ) (hν : LawOf a R ν) :
    μ = ν := by
  let : MeasurableSpace B := borel B
  obtain ⟨F, _, hF, hmF⟩ := hμ
  obtain ⟨G, _, hG, hmG⟩ := hν
  exact Subtype.ext (hmF.symm.trans ((Measure.map_congr
    ((hF.and hG).mono fun _ h => hR _ _ _ h.1 h.2)).trans hmG))

private theorem red_root_of_pos {m H : ℕ} {a : Leaves m H}
    (ha : 0 < vertexMass a []) : Red a [] := by
  refine ⟨by simp, by simp, fun v hv => ?_⟩
  simpa only [List.eq_nil_of_suffix_nil hv] using ha

private theorem skeleton_injective {T : ℝ} :
    Function.Injective (Skeleton.data (T := T)) := by
  intro A B h
  have hn : A.nodes = B.nodes := by
    ext u
    rw [← A.support_eq, ← B.support_eq, h]
  cases A
  cases B
  cases hn
  cases h
  rfl

private theorem edges_unique {T : ℝ} {r : SampleTree} {A B : EdgeSkeleton T}
    (hA : IsEdges T r A) (hB : IsEdges T r B) : A = B := by
  obtain ⟨Ad, Ap, Ab⟩ := A
  obtain ⟨Bd, Bp, Bb⟩ := B
  obtain ⟨hAd, hAp⟩ := hA
  obtain ⟨hBd, hBp⟩ := hB
  have hd : Ad = Bd := skeleton_injective (hAd.trans hBd.symm)
  subst Bd
  have hp : Ap = Bp := funext fun u => funext fun q => (hAp u q).trans (hBp u q).symm
  subst Bp
  rfl

private theorem path_unique {T : ℝ} {r : SampleTree} {p q : MassPath T}
    (hp : IsPath T r p) (hq : IsPath T r q) : p = q := by
  obtain ⟨A, hA, hp⟩ := hp
  obtain ⟨B, hB, hq⟩ := hq
  have he : A = B := skeleton_injective (hA.trans hB.symm)
  subst B
  cases p with
  | mk p hp' =>
    cases q with
    | mk q hq' =>
      have hv : p = q := funext fun t => (hp t).trans (hq t).symm
      subst q
      rfl

private theorem grid_full_realizes {m : ℕ} {h N : ℝ} (hh : 0 ≤ h) (hN : 0 < N)
    (fallback : TreeClass false) {a : Leaves m ⌊N * h⌋₊} (hr : Red a []) :
    IsCompletion false h ⟨discreteCells N a, some N⟩ (discreteFullClass hh hN fallback a) := by
  have he : discreteFullClass hh hN fallback a = (Quot.mk (Same false)
      (discreteRep (discreteSkeletonOf hh hN hr) (discreteSkeletonOf_data hh hN hr) hh hN) :
        TreeClass false) := by
    unfold discreteFullClass
    exact dite_eq_left hr
  rw [he]
  exact discreteSkeletonOf_isCompletion hh hN hr false

private theorem coupling_division_error {T : ℝ} {A B : Skeleton T}
    (hshape : A.nodes = B.nodes) {u : Word} (hu : u ∈ A.nodes) :
    |(cell A.data u).division.getD T - (cell B.data u).division.getD T| ≤
      skeletonCouplingError T B.nodes A.data B.data := by
  have hnonneg : 0 ≤ skeletonCouplingError T B.nodes A.data B.data :=
    add_nonneg ((Finset.le_fold_max 0).mpr (Or.inl le_rfl))
      ((Finset.le_fold_max 0).mpr (Or.inl le_rfl))
  have huB : u ∈ B.nodes := hshape ▸ hu
  by_cases hb : (cell B.data u).division.isSome
  · have hmem : u ∈ B.nodes.filter (fun v => ((B.data v).bind Cell.division).isSome) := by
      have hv := (B.support_eq u).mpr huB
      cases he : B.data u with
      | none => simp [he] at hv
      | some v => simpa [he, cell, huB] using hb
    have he : |(cell A.data u).division.getD T - (cell B.data u).division.getD T| ≤
        (B.nodes.filter fun v => ((B.data v).bind Cell.division).isSome).fold max 0
          (fun v => |(cell A.data v).division.getD T - (cell B.data v).division.getD T|) :=
      (Finset.le_fold_max _).mpr (Or.inr ⟨u, hmem, le_rfl⟩)
    exact he.trans (le_add_of_nonneg_left ((Finset.le_fold_max 0).mpr (Or.inl le_rfl)))
  · have hB : (cell B.data u).division = none := Option.not_isSome_iff_eq_none.mp hb
    have hA : (cell A.data u).division = none := by
      apply Option.not_isSome_iff_eq_none.mp
      intro ha
      exact hb ((B.internal u huB).2 (hshape ▸ (A.internal u hu).1 ha))
    simpa only [hA, hB, Option.getD_none, sub_self, abs_zero] using hnonneg

private theorem coupling_error_nonneg (T : ℝ) (W : Finset Word) (a b : Cells) :
    0 ≤ skeletonCouplingError T W a b :=
  add_nonneg ((Finset.le_fold_max 0).mpr (Or.inl le_rfl))
    ((Finset.le_fold_max 0).mpr (Or.inl le_rfl))

private theorem ae_exact_root_red {m : ℕ} {h N p : ℝ} (Y : PMF ℕ)
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ a ∂rootConditioned m ⌊N * h⌋₊ Y p k, Red a [] := by
  filter_upwards [ae_cond_mem (μ := leafLaw m ⌊N * h⌋₊ Y p)
    (Set.to_countable {a : Leaves m ⌊N * h⌋₊ | vertexMass a [] = k}).measurableSet]
    with a ha
  exact red_root_of_pos ((show vertexMass a [] = k from ha).symm ▸ hk)

set_option maxHeartbeats 1000000 in
/-- At a fixed cutoff, compare the full discrete observations to the continuum cut on
the seeded array coupling. The mesh and skeleton errors vanish along the rows. -/
private theorem coupled_full_to_cut {m : ℕ} {h x : ℝ} {f : ℝ → ℝ → ℝ}
    (F : LocalLimitFamily m h f) (hx : 0 ≤ x) (Y : ℕ → PMF ℕ) (p : ℕ → ℝ)
    (hY : ∀ q, initLaw (Y q) (p q) = F.init q)
    (k : ℕ → ℕ) (hk : ∀ n, 1 ≤ k n)
    (hkx : Tendsto (fun n => (k n : ℝ) / F.scale n) atTop (𝓝 x))
    (fallback : TreeClass false) :
    let := borel (TreeClass false)
    ∀ (μ : ℕ → ProbabilityMeasure (TreeClass false)),
    (∀ᶠ n in atTop, LawOf (discrete m (Y n) (p n) (F.scale n) h (· = k n))
      (IsCompletion false h) (μ n)) →
    ∀ (G : GeneralSeeds → TreeClass false), Measurable G →
    (∀ᵐ ω ∂generalSeedMeasure, IsCompletion false h
      ⟨TransferProfile.generalCells h f x ω, none⟩ (G ω)) →
    ∀ {T : ℝ} (_hT : 0 ≤ T) (_hTh : T < h),
    let := borel (Skeleton T)
    ∀ S : GeneralSeeds → Skeleton T, Measurable S →
    (∀ᵐ ω ∂generalSeedMeasure, (S ω).data = truncate (TransferProfile.generalCells h f x ω) T) →
    ∀ r > 3 * (h - T), ∀ ε : ℝ≥0, 0 < ε →
      ∀ᶠ n in atTop, ∀ C : Set (TreeClass false), IsClosed C →
        (μ n).toMeasure C ≤
          (generalSeedMeasure.map (continuumCutClass ∘ S)) (Metric.cthickening r C) + ε := by
  classical
  dsimp only
  let : MeasurableSpace (TreeClass false) := borel _
  let : BorelSpace (TreeClass false) := ⟨rfl⟩
  intro μ hμ G hG hGrel T hT hTh
  let : MeasurableSpace (Skeleton T) := borel _
  let : BorelSpace (Skeleton T) := ⟨rfl⟩
  intro S hS hSrel r hr ε hε
  let P : TransferProfile h f := ⟨F.h_pos, F.profile_pos, F.profile_continuousOn⟩
  obtain ⟨q, η, hη, hfst, _, hrows, hc⟩ :=
    seeded_coupling_complete_arrays F hT hTh hk hkx Y p hY
  let : IsProbabilityMeasure η := hη
  let N n := F.scale (n + q)
  let E n := discrete m (Y (n + q)) (p (n + q)) (N n) h (· = k (n + q))
  let O (n : ℕ) (a : Leaves m ⌊N n * h⌋₊) :=
    if hn : 0 < N n then discreteFullClass F.h_pos.le hn fallback a else fallback
  let Ω := GeneralSeeds × ((n : ℕ) → Leaves m ⌊N n * h⌋₊)
  let X n := fun z : Ω => O n (z.2 n)
  let Z := continuumCutClass ∘ S
  have hO (n : ℕ) : Measurable (O n) := measurable_of_countable _
  have hX (n : ℕ) : Measurable (X n) := (hO n).comp ((measurable_pi_apply n).comp measurable_snd)
  have hZ : Measurable Z := (continuous_continuumCutClass T).measurable.comp hS
  have hN : Tendsto N atTop atTop := F.tendsto_scale.comp (tendsto_add_atTop_nat q)
  have hNp : ∀ᶠ n in atTop, 0 < N n := hN.eventually (eventually_gt_atTop 0)
  have hmesh : Tendsto (fun n => 1 / N n) atTop (𝓝 0) := by
    rw [show (fun n => 1 / N n) = (fun u : ℝ => u⁻¹) ∘ N from
      funext fun n => one_div (N n)]
    exact tendsto_inv_atTop_zero.comp hN
  have liftSeed {P : GeneralSeeds → Prop} (he : ∀ᵐ ω ∂generalSeedMeasure, P ω) :
      ∀ᵐ z ∂η, P z.1 := by
    rw [← hfst] at he
    exact ae_of_ae_map measurable_fst.aemeasurable he
  have hred : ∀ᵐ z ∂η, ∀ n, Red (z.2 n) [] := by
    apply ae_all_iff.mpr
    intro n
    have he := ae_exact_root_red (Y (n + q)) (m := m) (h := h)
      (N := N n) (p := p (n + q)) (hk (n + q))
    rw [← hrows n] at he
    exact ae_of_ae_map ((measurable_pi_apply n).comp measurable_snd).aemeasurable he
  have hbound : ∀ᵐ z ∂η, ∀ᶠ n in atTop, dist (X n z) (Z z.1) ≤ r := by
    filter_upwards [hc, hred, liftSeed hSrel, liftSeed hGrel,
      liftSeed (ae_generalCells_locallyFiniteContinuum P hx)] with z hz hredz hSz hGz hlocal
    obtain ⟨W, hW, hshape, herr⟩ := hz
    let b := TransferProfile.generalCells h f x z.1
    let D n := truncate (discreteCells (N n) (z.2 n)) T
    let Δ n := skeletonCouplingError T W (D n) (truncate b T)
    have hW' : W = (S z.1).nodes := by
      ext u
      exact (hW u).symm.trans (hSz ▸ (S z.1).support_eq u)
    obtain ⟨v, hv, hcut⟩ := continuum_unmarked_truncation_bound F.h_pos hlocal
    have hGcut : dist (G z.1) (Z z.1) ≤ h - T := by
      change classDist (G z.1) (continuumCutClass (S z.1)) ≤ h - T
      rw [completion_relation_unique hGz hv]
      exact hcut hT hTh _ hSz
    have hlim : Tendsto (fun n => 2 * Δ n + 3 * (1 / N n)) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using (herr.const_mul 2).add (hmesh.const_mul 3)
    filter_upwards [hNp, hshape, hlim.eventually (gt_mem_nhds (sub_pos.mpr hr))] with n hn hs he
    have hnodes : (discreteSkeletonOf hT hn (hredz n)).nodes = (S z.1).nodes := by
      ext u
      rw [← hW', ← (discreteSkeletonOf hT hn (hredz n)).support_eq u,
        discreteSkeletonOf_data hT hn (hredz n)]
      exact (hs u).1
    have hΔ : 0 ≤ Δ n := coupling_error_nonneg _ _ _ _
    have hdiv (u : Word) (hu : u ∈ (discreteSkeletonOf hT hn (hredz n)).nodes) :
        |(cell (discreteSkeletonOf hT hn (hredz n)).data u).division.getD T -
          (cell (S z.1).data u).division.getD T| ≤ Δ n := by
      change _ ≤ skeletonCouplingError T W (D n) (truncate b T)
      have hd : D n = (discreteSkeletonOf hT hn (hredz n)).data :=
        (discreteSkeletonOf_data hT hn (hredz n)).symm
      have hSdata : (S z.1).data = truncate b T := hSz
      rw [hd, ← hSdata, hW']
      exact coupling_division_error hnodes hu
    have hd : IsCompletion false h ⟨discreteCells (N n) (z.2 n), some (N n)⟩ (X n z) := by
      have hXeq : X n z = discreteFullClass F.h_pos.le hn fallback (z.2 n) := dite_eq_left hn
      rw [hXeq]
      exact grid_full_realizes F.h_pos.le hn fallback (hredz n)
    have hb := discrete_continuum_full_bound hT hTh hn hΔ (hredz n) hlocal
      (S z.1) hSz (G z.1) (X n z) hGz hd hnodes hdiv
    have htriangle := (dist_triangle (X n z) (G z.1) (Z z.1)).trans (add_le_add hb hGcut)
    have he' : 2 * Δ n + 3 / N n < r - 3 * (h - T) := by
      simpa only [mul_one_div] using he
    linarith only [he', htriangle]
  let bad (n : ℕ) := {z | r < dist (X n z) (Z z.1)}
  have hbad_meas (n : ℕ) : MeasurableSet (bad n) := by
    have he : bad n = ⋃ a : Leaves m ⌊N n * h⌋₊,
        {z | z.2 n = a ∧ r < dist (O n a) (Z z.1)} := by
      ext z
      simp [bad, X]
    rw [he]
    apply MeasurableSet.iUnion
    intro a
    have hproj : Measurable (fun z : Ω => z.2 n) :=
      (measurable_pi_apply n).comp measurable_snd
    exact (hproj (measurableSet_singleton a)).inter
      (measurableSet_lt measurable_const
        (((continuous_const.dist continuous_id).measurable).comp (hZ.comp measurable_fst)))
  let tail (n : ℕ) := ⋃ i ≥ n, bad i
  have htail_meas (n : ℕ) : MeasurableSet (tail n) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ : n ≤ i => hbad_meas i
  have htail_anti : Antitone tail := by
    intro n j hnj z hz
    simp only [tail, mem_iUnion] at hz ⊢
    obtain ⟨i, hi, hzi⟩ := hz
    exact ⟨i, hnj.trans hi, hzi⟩
  have htail_zero : η (⋂ n, tail n) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hbound] with z hz
    obtain ⟨n, hn⟩ := eventually_atTop.mp hz
    intro hit
    have hin := mem_iInter.mp hit n
    simp only [tail, mem_iUnion] at hin
    obtain ⟨i, hi, hi'⟩ := hin
    exact (not_lt_of_ge (hn i hi)) hi'
  have htail_lim := tendsto_measure_iInter_atTop (μ := η)
    (fun n => (htail_meas n).nullMeasurableSet) htail_anti ⟨0, measure_ne_top _ _⟩
  rw [htail_zero] at htail_lim
  have hbad : Tendsto (fun n => η (bad n)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.squeeze' htail_lim (Eventually.of_forall fun _ => bot_le)
    exact Eventually.of_forall fun n => measure_mono
      (subset_iUnion_of_subset n (subset_iUnion_of_subset le_rfl subset_rfl))
  have hshift : ∀ᶠ n in atTop, ∀ C : Set (TreeClass false), IsClosed C →
      (μ (n + q)).toMeasure C ≤ (generalSeedMeasure.map Z) (Metric.cthickening r C) + ε := by
    filter_upwards [(tendsto_add_atTop_nat q).eventually hμ, hNp,
      hbad.eventually (gt_mem_nhds (ENNReal.coe_pos.mpr hε))] with n hl hn hbadn C hC
    obtain ⟨U, _, hU, hmap⟩ := hl
    have hrel : ∀ᵐ a ∂(E n).measure,
        IsCompletion false h ((E n).sample a) (O n a) := by
      filter_upwards [ae_exact_root_red (Y (n + q)) (p := p (n + q)) (N := N n)
        (h := h) (m := m) (hk (n + q))] with a ha
      change IsCompletion false h ⟨discreteCells (N n) a, some (N n)⟩ (O n a)
      have hOeq : O n a = discreteFullClass F.h_pos.le hn fallback a := dite_eq_left hn
      rw [hOeq]
      exact grid_full_realizes F.h_pos.le hn fallback ha
    have hobs : (E n).measure.map (O n) = (μ (n + q)).toMeasure :=
      (Measure.map_congr ((hrel.and hU).mono fun _ ha =>
        completion_relation_unique ha.1 ha.2)).trans hmap
    have hleft : η.map (X n) = (μ (n + q)).toMeasure := by
      change η.map (O n ∘ (fun z => z.2 n)) = _
      rw [← Measure.map_map (hO n) ((measurable_pi_apply n).comp measurable_snd), hrows n]
      exact hobs
    have hright : η.map (Z ∘ Prod.fst) = generalSeedMeasure.map Z := by
      rw [← Measure.map_map hZ measurable_fst, ← Measure.fst, hfst]
    have he := event_le_thickening η hC (hX n).aemeasurable (hZ.comp measurable_fst).aemeasurable r
    rw [hleft, hright] at he
    exact he.trans (add_le_add le_rfl hbadn.le)
  rw [← map_add_atTop_eq_nat q]
  exact hshift

private theorem initLaw_one (Y : PMF ℕ) : initLaw Y 1 = Y := by
  ext j
  cases j with
  | zero => simp [initLaw_apply_zero]
  | succ j => simp [initLaw_apply_succ]

private theorem sequentialLaw_to_weak {B : Type*} [TopologicalSpace B]
    {a : ℕ → Experiment} {b : Experiment} {R : SampleTree → B → Prop}
    (hs : SequentialLaw a b R) : Weak (fun N : ℝ => a ⌊N⌋₊) b R := by
  let : MeasurableSpace B := borel B
  let : BorelSpace B := ⟨rfl⟩
  obtain ⟨μ, ν, hμ, hν, hlim⟩ := hs
  exact ⟨fun N => μ ⌊N⌋₊, ν, tendsto_nat_floor_atTop.eventually hμ, hν,
    hlim.comp tendsto_nat_floor_atTop⟩

set_option maxHeartbeats 1000000 in
private theorem root_unmarked_sequence {m : ℕ} {h x : ℝ} {f : ℝ → ℝ → ℝ}
    (F : LocalLimitFamily m h f) (hx : 0 ≤ x) (k : ℕ → ℕ) (hk : ∀ q, 0 < k q)
    (hlim : Tendsto (fun q => (k q : ℝ) / F.scale q) atTop (𝓝 x)) :
    SequentialLaw (fun q => discrete m (F.init q) 1 (F.scale q) h (· = k q))
      (generalExperiment h f x) (IsCompletion false h) := by
  classical
  let : MeasurableSpace (TreeClass false) := borel _
  let : BorelSpace (TreeClass false) := ⟨rfl⟩
  let A q := discrete m (F.init q) 1 (F.scale q) h (· = k q)
  let P : TransferProfile h f := ⟨F.h_pos, F.profile_pos, F.profile_continuousOn⟩
  obtain ⟨_, ν, _, _, _, _, hν⟩ := continuum_full_completion_law P hx ∅ countable_empty
  let fallback := ν.nonempty.some
  have hμ : ∀ᶠ q in atTop, ∃ μ : ProbabilityMeasure (TreeClass false),
      LawOf (A q) (IsCompletion false h) μ := by
    filter_upwards [exact_root_eventually_positive F k hk hlim,
      F.tendsto_scale.eventually (eventually_gt_atTop (0 : ℝ))] with q hp hN
    let H := ⌊F.scale q * h⌋₊
    have hE : leafLaw m H (F.init q) 1 {a | vertexMass a [] = k q} ≠ 0 := by
      intro hz
      have he := discrete_root_mass_probability m H (one_le_two.trans F.two_le)
        (F.init q) 1 (k q)
      rw [hz, ENNReal.toReal_zero, prob, ← recursionLaw_initLaw, initLaw_one] at he
      exact (ENNReal.toReal_pos hp.ne' (PMF.apply_ne_top _ _)).ne' he.symm
    obtain ⟨μ, hμ, _⟩ := discrete_full_completion_law (F.init q) F.h_pos.le hN fallback
      (· = k q) (fun _ he => he ▸ hk q) hE
    exact ⟨μ, hμ⟩
  let μ (q : ℕ) : ProbabilityMeasure (TreeClass false) :=
    if he : ∃ ρ, LawOf (A q) (IsCompletion false h) ρ then he.choose else ν
  have hμlaw : ∀ᶠ q in atTop, LawOf (A q) (IsCompletion false h) (μ q) := by
    filter_upwards [hμ] with q hq
    simpa only [μ, dite_eq_left hq] using hq.choose_spec
  refine ⟨μ, ν, hμlaw, hν, ?_⟩
  obtain ⟨G₀, hG₀, hG₀rel, hG₀map⟩ := hν
  change AEMeasurable (G₀ : GeneralSeeds → TreeClass false) generalSeedMeasure at hG₀
  change ∀ᵐ ω ∂generalSeedMeasure, IsCompletion false h
    ⟨generalCells h f x ω, none⟩ (G₀ ω) at hG₀rel
  change generalSeedMeasure.map G₀ = ν.toMeasure at hG₀map
  let G := hG₀.mk G₀
  have hG : Measurable G := hG₀.measurable_mk
  have hGrel : ∀ᵐ ω ∂generalSeedMeasure,
      IsCompletion false h ⟨TransferProfile.generalCells h f x ω, none⟩ (G ω) := by
    filter_upwards [hG₀rel, hG₀.ae_eq_mk] with ω hrel he
    change G₀ ω = G ω at he
    rwa [← he]
  have hGmap : generalSeedMeasure.map G = ν.toMeasure :=
    (Measure.map_congr hG₀.ae_eq_mk.symm).trans hG₀map
  let Cuts := { T : ℝ // 0 ≤ T ∧ T < h }
  choose S hS hSrel using fun T : Cuts => general_cells_measurable_cut P hx T.2.1 T.2.2
  let Z (T : Cuts) := continuumCutClass ∘ S T
  have hZ (T : Cuts) : Measurable (Z T) := by
    let : MeasurableSpace (Skeleton (T : ℝ)) := borel _
    let : BorelSpace (Skeleton (T : ℝ)) := ⟨rfl⟩
    exact (continuous_continuumCutClass T).measurable.comp (hS T)
  let νcut (T : Cuts) : ProbabilityMeasure (TreeClass false) :=
    ⟨generalSeedMeasure.map (Z T), (Measure.isProbabilityMeasure_map_iff
      (hZ T).aemeasurable).2 inferInstance⟩
  -- For each cutoff the array coupling already compares full rows to the limiting cut.
  apply two_truncation_approximation_in_distribution
    (μcut := fun T _ => νcut T) (νcut := νcut) (fun _ => tendsto_const_nhds)
  intro r hr ε hε
  let d := min (h / 2) (r / 6)
  have hd : 0 < d := lt_min (by linarith [F.h_pos]) (by positivity)
  have hd₁ : d ≤ h / 2 := min_le_left _ _
  have hd₂ : d ≤ r / 6 := min_le_right _ _
  let T : Cuts := ⟨h - d, by constructor <;> linarith [F.h_pos]⟩
  have hnear : 3 * (h - (T : ℝ)) < r := by
    change 3 * (h - (h - d)) < r
    linarith
  refine ⟨T, ?_, ?_⟩
  · exact coupled_full_to_cut F hx F.init (fun _ => 1) (fun q => initLaw_one (F.init q))
      k hk hlim fallback μ hμlaw
      G hG hGrel T.2.1 T.2.2 (S T) (hS T) (hSrel T) r hnear ε hε
  · intro C hC
    have hz : generalSeedMeasure {ω | r < dist (Z T ω) (G ω)} = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hGrel, hSrel T, ae_generalCells_locallyFiniteContinuum P hx]
        with ω hg hs ha
      obtain ⟨v, hv, hcut⟩ := continuum_unmarked_truncation_bound F.h_pos ha
      have he : dist (G ω) (Z T ω) ≤ h - (T : ℝ) := by
        change classDist (G ω) (continuumCutClass (S T ω)) ≤ _
        rw [completion_relation_unique hg hv]
        exact hcut T.2.1 T.2.2 _ hs
      change ¬ r < dist (Z T ω) (G ω)
      rw [dist_comm]
      linarith
    have he := event_le_thickening generalSeedMeasure hC (hZ T).aemeasurable hG.aemeasurable r
    calc
      (νcut T).toMeasure C ≤ (generalSeedMeasure.map G) (Metric.cthickening r C) +
          generalSeedMeasure {ω | r < dist (Z T ω) (G ω)} := he
      _ = ν.toMeasure (Metric.cthickening r C) := by
        rw [hz, add_zero]
        exact congrArg (fun ρ : Measure (TreeClass false) => ρ (Metric.cthickening r C)) hGmap
      _ ≤ _ := le_add_of_nonneg_right bot_le

/-- The division kernel has zero total rate at zero mass. -/
theorem tree_transfer_rate_zero (h : ℝ) (f : ℝ → ℝ → ℝ) (s : ℝ) :
    rate h f s 0 = 0 := by
  simp [rate]

/-- Exact-root conditioning transfers the finite observations and the full unmarked
completion to the general cell system, including at zero limiting root mass. -/
theorem tree_transfer_root {m : ℕ} {h x : ℝ} {f : ℝ → ℝ → ℝ}
    (F : LocalLimitFamily m h f) (hx : 0 ≤ x) (k : ℕ → ℕ) (hk : ∀ q, 0 < k q)
    (hlim : Tendsto (fun q => (k q : ℝ) / F.scale q) atTop (𝓝 x)) :
    let a (N : ℝ) := discrete m (F.init ⌊N⌋₊) 1 (F.scale ⌊N⌋₊) h (· = k ⌊N⌋₊)
    (∀ᶠ q in atTop, 0 < recursionLaw m (F.init q) ⌊F.scale q * h⌋₊ (k q)) ∧
      FiniteConclusions a (generalExperiment h f x) h ∧
      Weak a (generalExperiment h f x) (IsCompletion false h) := by
  dsimp only
  have hfinite {T : ℝ} (hT : 0 ≤ T) (hTh : T < h) :=
    finite_transfer_sequence F hT hTh hx F.init (fun _ => 1) (fun q => initLaw_one (F.init q))
      k hk hlim
  refine ⟨exact_root_eventually_positive F k hk hlim, ⟨?_, ?_, ?_⟩,
    sequentialLaw_to_weak (root_unmarked_sequence F hx k hk hlim)⟩
  · intro T hT hTh
    exact sequentialLaw_to_weak (hfinite hT hTh).2.2
  · intro T hT hTh
    exact sequentialLaw_to_weak (hfinite hT hTh).1
  · intro T hT hTh
    exact sequentialLaw_to_weak (hfinite hT hTh).2.1

private theorem survival_conditioning_eventually_probability {m : ℕ} {h : ℝ}
    {f : ℝ → ℝ → ℝ} (F : LocalLimitFamily m h f) :
    ∀ᶠ q in atTop, IsProbabilityMeasure (discrete m (F.init q) 1 (F.scale q) h (0 < ·)).measure := by
  exact (exact_root_and_survival_conditioning F (fun _ => 1) (fun _ => Nat.one_pos)
    (by simpa only [Nat.cast_one, one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp F.tendsto_scale)).mono fun _ hq => hq.2

private theorem survival_tail_on_arrays {m : ℕ} {h : ℝ} {f : ℝ → ℝ → ℝ}
    (F : LocalLimitFamily m h f)
    (htail : ∀ δ > (0 : ℝ), Tendsto (fun q =>
      (cond (recursionLaw m (F.init q) ⌊F.scale q * h⌋₊).toMeasure (Ioi 0)).real
        {j | δ * F.scale q < (j : ℝ)}) atTop (𝓝 0)) :
    ∀ δ > (0 : ℝ), Tendsto (fun q =>
      (discrete m (F.init q) 1 (F.scale q) h (0 < ·)).measure.real
        {a | δ * F.scale q < (vertexMass a [] : ℝ)}) atTop (𝓝 0) := by
  intro δ hδ
  apply (htail δ hδ).congr
  intro q
  let H := ⌊F.scale q * h⌋₊
  let root := fun a : Leaves m H => vertexMass a []
  let μ := leafLaw m H (F.init q) 1
  let ν := (recursionLaw m (F.init q) H).toMeasure
  let S : Set ℕ := Ioi 0
  let C : Set ℕ := {j | δ * F.scale q < (j : ℝ)}
  have hr : Measurable root := measurable_of_countable _
  have hmap : μ.map root = ν := by
    dsimp only [μ, ν, root]
    rw [vertexMass_root_law m H (one_le_two.trans F.two_le), ← recursionLaw_initLaw,
      initLaw_one]
  have hpre (D : Set ℕ) : μ (root ⁻¹' D) = ν D := by
    rw [← hmap, Measure.map_apply hr (Set.to_countable D).measurableSet]
  change (cond ν S).real C = (cond μ (root ⁻¹' S)).real (root ⁻¹' C)
  simp only [measureReal_def, cond_apply (Set.to_countable S).measurableSet,
    cond_apply ((Set.to_countable S).measurableSet.preimage hr), ← preimage_inter, hpre]

set_option maxHeartbeats 1000000 in
private theorem survival_sequence {m : ℕ} {h : ℝ} {f : ℝ → ℝ → ℝ}
    (F : LocalLimitFamily m h f)
    (htail : ∀ δ > (0 : ℝ), Tendsto (fun q =>
      (discrete m (F.init q) 1 (F.scale q) h (0 < ·)).measure.real
        {a | δ * F.scale q < (vertexMass a [] : ℝ)}) atTop (𝓝 0))
    {B : Type*} [TopologicalSpace B] {R : SampleTree → B → Prop}
    (hR : ∀ a b d, R a b → R a d → b = d)
    (hobs : ∀ {N : ℝ}, 0 < N → ∀ a : Leaves m ⌊N * h⌋₊, Red a [] →
      ∃ b, R ⟨discreteCells N a, some N⟩ b)
    (hexact : ∀ k : ℕ → ℕ, (∀ q, 0 < k q) →
      Tendsto (fun q => (k q : ℝ) / F.scale q) atTop (𝓝 0) →
      SequentialLaw (fun q => discrete m (F.init q) 1 (F.scale q) h (· = k q))
        (generalExperiment h f 0) R) :
    SequentialLaw (fun q => discrete m (F.init q) 1 (F.scale q) h (0 < ·))
      (generalExperiment h f 0) R := by
  classical
  let : MeasurableSpace B := borel B
  let : BorelSpace B := ⟨rfl⟩
  obtain ⟨_, ν, _, hν, _⟩ := hexact (fun _ => 1) (fun _ => Nat.one_pos) (by
    simpa only [Nat.cast_one, one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp F.tendsto_scale)
  let b₀ := ν.nonempty.some
  let H q := ⌊F.scale q * h⌋₊
  let A q e := discrete m (F.init q) 1 (F.scale q) h e
  let O (q : ℕ) (a : Leaves m (H q)) : B :=
    if ha : ∃ b, R ⟨discreteCells (F.scale q) a, some (F.scale q)⟩ b then ha.choose else b₀
  have hO (q : ℕ) : Measurable (O q) := measurable_of_countable _
  let W (q : ℕ) (e : ℕ → Prop) := cond (leafLaw m (H q) (F.init q) 1) {a | e (vertexMass a [])}
  let μ (q : ℕ) (e : ℕ → Prop) : ProbabilityMeasure B :=
    if he : IsProbabilityMeasure ((W q e).map (O q)) then ⟨_, he⟩ else ν
  have hrow {q : ℕ} (hq : 0 < F.scale q) {e : ℕ → Prop} (he : ∀ j, e j → 0 < j) :
      ∀ᵐ a ∂(A q e).measure, R ((A q e).sample a) (O q a) := by
    change ∀ᵐ a ∂W q e, R ⟨discreteCells (F.scale q) a, some (F.scale q)⟩ (O q a)
    filter_upwards [ae_cond_mem (μ := leafLaw m (H q) (F.init q) 1)
      (Set.to_countable {a : Leaves m (H q) | e (vertexMass a [])}).measurableSet] with a ha
    have hb := hobs hq a (red_root_of_pos (he _ ha))
    simpa only [O, dite_eq_left hb] using hb.choose_spec
  have hmap {q : ℕ} {e : ℕ → Prop} (he : IsProbabilityMeasure (A q e).measure) :
      (μ q e).toMeasure = (A q e).measure.map (O q) := by
    have hp : IsProbabilityMeasure ((W q e).map (O q)) :=
      (Measure.isProbabilityMeasure_map_iff (hO q).aemeasurable).2 he
    change (μ q e).toMeasure = (W q e).map (O q)
    have heq : μ q e = ⟨(W q e).map (O q), hp⟩ := dite_eq_left hp
    exact congrArg ProbabilityMeasure.toMeasure heq
  have hpos := survival_conditioning_eventually_probability F
  have hscale := F.tendsto_scale.eventually (eventually_gt_atTop (0 : ℝ))
  refine ⟨fun q => μ q (0 < ·), ν, ?_, hν, ?_⟩
  · filter_upwards [hscale, hpos] with q hq hp
    exact ⟨O q, (hO q).aemeasurable, hrow hq (fun _ hj => hj), (hmap hp).symm⟩
  · apply survival_conditioned_weak
      (fun q => leafLaw m (H q) (F.init q) 1) (fun _ a => vertexMass a [])
      (fun _ => measurable_of_countable _) O hO F.tendsto_scale
      (fun q j => μ q (· = j)) (fun q => μ q (0 < ·)) ν
    · exact hpos.mono fun _ hq => hmap hq
    · exact htail
    · intro k hk hsmall
      obtain ⟨ρ, ν', hρ, hν', hlim⟩ := hexact k hk hsmall
      rw [observationLaw_unique hR hν' hν] at hlim
      have heq : ∀ᶠ q in atTop,
          (μ q (· = k q)).toMeasure = (A q (· = k q)).measure.map (O q) ∧
          ρ q = μ q (· = k q) := by
        filter_upwards [hρ, hscale] with q hq hN
        obtain ⟨G, hG, hrel, hGmap⟩ := hq
        have hp : IsProbabilityMeasure (A q (· = k q)).measure :=
          (Measure.isProbabilityMeasure_map_iff hG).1 (hGmap ▸ inferInstance)
        have he := hmap hp
        exact ⟨he, observationLaw_unique hR ⟨G, hG, hrel, hGmap⟩
          ⟨O q, (hO q).aemeasurable, hrow hN (fun j hj => hj ▸ hk q), he.symm⟩⟩
      exact ⟨heq.mono fun _ hq => hq.1, hlim.congr' (heq.mono fun _ hq => hq.2)⟩

/-- If the rescaled root mass converges to zero in probability given survival, the
survival event is eventually positive and all the transfer conclusions hold at root mass zero.
The hypothesis is expressed by the upper tails `δ * F.scale q < X_{H_q}`. -/
theorem tree_transfer_survival {m : ℕ} {h : ℝ} {f : ℝ → ℝ → ℝ}
    (F : LocalLimitFamily m h f)
    (htail : ∀ δ > (0 : ℝ), Tendsto (fun q =>
      (cond (recursionLaw m (F.init q) ⌊F.scale q * h⌋₊).toMeasure (Ioi 0)).real
        {j | δ * F.scale q < (j : ℝ)}) atTop (𝓝 0)) :
    let a (N : ℝ) := discrete m (F.init ⌊N⌋₊) 1 (F.scale ⌊N⌋₊) h (0 < ·)
    (∀ᶠ q in atTop, 0 < (recursionLaw m (F.init q) ⌊F.scale q * h⌋₊).toMeasure (Ioi 0)) ∧
      FiniteConclusions a (generalExperiment h f 0) h ∧
      Weak a (generalExperiment h f 0) (IsCompletion false h) := by
  dsimp only
  have hfinite {T : ℝ} (hT : 0 ≤ T) (hTh : T < h) k hk hlim :=
    finite_transfer_sequence F hT hTh le_rfl F.init (fun _ => 1)
      (fun q => initLaw_one (F.init q)) k hk hlim
  have harray := survival_tail_on_arrays F htail
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · have hone : Tendsto (fun q => (1 : ℝ) / F.scale q) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp F.tendsto_scale
    filter_upwards [exact_root_eventually_positive F (fun _ => 1) (fun _ => Nat.one_pos)
      (by simpa only [Nat.cast_one] using hone)] with q hq
    refine measure_pos_of_superset (singleton_subset_iff.mpr Nat.one_pos) ?_
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton 1)]
    exact hq.ne'
  · intro T hT hTh
    apply sequentialLaw_to_weak
      (a := fun q => discrete m (F.init q) 1 (F.scale q) h (0 < ·))
    refine survival_sequence F harray (fun _ _ _ => path_unique) ?_
      (fun k hk hlim => (hfinite hT hTh k hk hlim).2.2)
    intro N hN a hr
    let S := discreteSkeletonOf hT hN hr
    exact ⟨reconstructGridPopulation hN S, S, discreteSkeletonOf_data hT hN hr, fun _ => rfl⟩
  · intro T hT hTh
    apply sequentialLaw_to_weak
      (a := fun q => discrete m (F.init q) 1 (F.scale q) h (0 < ·))
    refine survival_sequence F harray
      (fun _ _ _ ha hb => skeleton_injective (ha.trans hb.symm)) ?_
      (fun k hk hlim => (hfinite hT hTh k hk hlim).1)
    intro N hN a hr
    exact ⟨discreteSkeletonOf hT hN hr, discreteSkeletonOf_data hT hN hr⟩
  · intro T hT hTh
    apply sequentialLaw_to_weak
      (a := fun q => discrete m (F.init q) 1 (F.scale q) h (0 < ·))
    refine survival_sequence F harray (fun _ _ _ => edges_unique) ?_
      (fun k hk hlim => (hfinite hT hTh k hk hlim).2.1)
    intro N hN a hr
    exact ⟨gridEdges hN (discreteSkeletonOf hT hN hr), discreteSkeletonOf_data hT hN hr,
      fun _ _ => rfl⟩
  · apply sequentialLaw_to_weak
      (a := fun q => discrete m (F.init q) 1 (F.scale q) h (0 < ·))
    refine survival_sequence F harray (fun _ _ _ => completion_relation_unique) ?_
      (fun k hk hlim => root_unmarked_sequence F le_rfl k hk hlim)
    intro N hN a hr
    exact ⟨_, discreteSkeletonOf_isCompletion F.h_pos.le hN hr false⟩

end DerridaRetaux.Genealogy
