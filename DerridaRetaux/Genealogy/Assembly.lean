module

public import DerridaRetaux.Genealogy.FiniteTransfer
public import DerridaRetaux.Genealogy.WindowFamily
public import DerridaRetaux.Genealogy.TransferTools

/-! Assembly of the finite and unmarked stages of Theorem 1.4. -/

@[expose] public section

noncomputable section
open MeasureTheory Filter Set Topology ProbabilityTheory
open scoped ENNReal NNReal lp

namespace DerridaRetaux.Genealogy

theorem genealogies_root_finite_proof {m : ℕ} {Y : PMF ℕ} (hm : StandingHyp m Y)
    (lam : ℝ → ℝ) (l h x : ℝ) (hl : Tendsto lam atTop (𝓝 l))
    (hh : Admissible (kappa m Y ^ 2 * l) h) (hx : 0 ≤ x)
    (k : ℝ → ℕ) (hk : ∀ N, 1 ≤ k N) (hkx : Tendsto (fun N => (k N : ℝ)/N) atTop (𝓝 x)) :
    (∀ᶠ N in atTop, 0 < prob m Y (criticalParameter m Y + lam N / N ^ 2) ⌊N*h⌋₊ (k N)) ∧
    FiniteConclusions (fun N => discrete m Y (criticalParameter m Y + lam N / N ^ 2) N h (· = k N))
      (continuum (kappa m Y ^ 2 * l) h x) h := by
  constructor
  · apply eventually_iff_seq_eventually.mpr
    intro N hN
    exact (window_LocalLimitFamily_and_root_positivity hm hN (hl.comp hN) hh hx
      (Eventually.of_forall fun n => hk (N n)) (hkx.comp hN)).mono fun _ hn => hn.1
  · apply finite_transfer_continuum (fun _ => Y) _ k hh hx hk hkx
    intro N hN
    exact ⟨window_LocalLimitFamily hm hN (hl.comp hN) hh, rfl, rfl⟩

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

private theorem extend_small_root {N : ℕ → ℝ}
    (hmono : StrictMono N) (k : ℕ → ℕ) (hk : ∀ n, 0 < k n)
    (hsmall : Tendsto (fun n => (k n : ℝ) / N n) atTop (𝓝 0)) :
    ∃ K : ℝ → ℕ, (∀ N, 1 ≤ K N) ∧ K ∘ N = k ∧
      Tendsto (fun t => (K t : ℝ) / t) atTop (𝓝 0) := by
  classical
  let K := Function.extend N k (fun _ => 1)
  have he (n : ℕ) : K (N n) = k n := hmono.injective.extend_apply _ _ _
  refine ⟨K, fun t => ?_, funext he, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  · by_cases ht : t ∈ range N
    · obtain ⟨n, rfl⟩ := ht
      rw [he]
      exact hk n
    · rw [show K t = 1 from Function.extend_apply' _ _ _ ht]
  · obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hsmall ε hε)
    have hout : Tendsto (fun t : ℝ => (1 : ℝ) / t) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_inv_atTop_zero
    filter_upwards [eventually_ge_atTop (N n₀), Metric.tendsto_nhds.mp hout ε hε] with t ht ho
    by_cases hr : t ∈ range N
    · obtain ⟨n, rfl⟩ := hr
      rw [he]
      exact hn₀ n (hmono.le_iff_le.mp ht)
    · rwa [show K t = 1 from Function.extend_apply' _ _ _ hr, Nat.cast_one]

private theorem survival_array_tail {m : ℕ} {Y : PMF ℕ} (hm : StandingHyp m Y)
    {lam N : ℕ → ℝ} {l h : ℝ} (hN : Tendsto N atTop atTop)
    (hl : Tendsto lam atTop (𝓝 l)) (hh : Admissible (kappa m Y ^ 2 * l) h)
    {δ : ℝ} (hδ : 0 < δ) :
    let p n := criticalParameter m Y + lam n / N n ^ 2
    let H n := ⌊N n * h⌋₊
    Tendsto (fun n => (cond (leafLaw m (H n) Y (p n)) {a | 0 < vertexMass a []}).real
      {a | δ * N n < (vertexMass a [] : ℝ)}) atTop (𝓝 0) := by
  dsimp only
  apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) _
    (critical_small_root_under_survival hm hN hl hh hδ)
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
  let H := ⌊N n * h⌋₊
  let p := criticalParameter m Y + lam n / N n ^ 2
  let root := fun a : Leaves m H => vertexMass a []
  let μ := leafLaw m H Y p
  let S : Set ℕ := Ioi 0
  let A : Set ℕ := {k | δ ≤ (k : ℝ) / N n}
  have hr : Measurable root := measurable_of_countable _
  have hmap : μ.map root = (law m Y p H).toMeasure :=
    vertexMass_root_law m H (one_le_two.trans hm.two_le) Y p
  have hpre : ∀ C : Set ℕ, μ (root ⁻¹' C) = (law m Y p H).toMeasure C := by
    intro C
    rw [← hmap, Measure.map_apply hr (Set.to_countable C).measurableSet]
  change (cond μ (root ⁻¹' S)).real _ ≤ (cond (law m Y p H).toMeasure S).real A
  calc
    _ ≤ (cond μ (root ⁻¹' S)).real (root ⁻¹' A) :=
      measureReal_mono fun a ha => (le_div_iff₀ hn).2 (le_of_lt ha)
    _ = _ := by
      simp only [measureReal_def, cond_apply ((Set.to_countable S).measurableSet.preimage hr),
        cond_apply (Set.to_countable S).measurableSet, ← preimage_inter, hpre]

set_option maxHeartbeats 1000000 in
/-- Transfer an observation law from positive exact roots to survival conditioning.
Both conditional laws use the same measurable map on each leaf array. -/
private theorem window_survival_weak {m : ℕ} {Y : PMF ℕ} (hm : StandingHyp m Y)
    (lam : ℝ → ℝ) {l h : ℝ} (hl : Tendsto lam atTop (𝓝 l))
    (hh : Admissible (kappa m Y ^ 2 * l) h)
    {B : Type*} [TopologicalSpace B] {R : SampleTree → B → Prop}
    (hR : ∀ a b d, R a b → R a d → b = d)
    (hobs : ∀ {N : ℝ} (_hN : 0 < N) (a : Leaves m ⌊N * h⌋₊), Red a [] →
      ∃ b, R ⟨discreteCells N a, some N⟩ b)
    (hexact : ∀ k : ℝ → ℕ, (∀ N, 1 ≤ k N) →
      Tendsto (fun N => (k N : ℝ) / N) atTop (𝓝 0) →
      Weak (fun N => discrete m Y (criticalParameter m Y + lam N / N ^ 2) N h (· = k N))
        (continuum (kappa m Y ^ 2 * l) h 0) R) :
    Weak (fun N => discrete m Y (criticalParameter m Y + lam N / N ^ 2) N h (0 < ·))
      (continuum (kappa m Y ^ 2 * l) h 0) R := by
  classical
  let : MeasurableSpace B := borel B
  let : BorelSpace B := ⟨rfl⟩
  obtain ⟨_, ν, _, hν, _⟩ := hexact (fun _ => 1) (fun _ => le_rfl) (by
    simpa only [Nat.cast_one, one_div] using tendsto_inv_atTop_zero)
  let b₀ := ν.nonempty.some
  let p N := criticalParameter m Y + lam N / N ^ 2
  let A N e := discrete m Y (p N) N h e
  let O (N : ℝ) (a : Leaves m ⌊N * h⌋₊) : B :=
    if ha : ∃ b, R ⟨discreteCells N a, some N⟩ b then ha.choose else b₀
  have hO (N : ℝ) : Measurable (O N) := measurable_of_countable _
  let W (N : ℝ) (e : ℕ → Prop) :=
    cond (leafLaw m ⌊N * h⌋₊ Y (p N)) {a | e (vertexMass a [])}
  let μ (N : ℝ) (e : ℕ → Prop) : ProbabilityMeasure B :=
    if he : IsProbabilityMeasure ((W N e).map (O N)) then
      ⟨_, he⟩ else ν
  have hrow {N : ℝ} (hN : 0 < N) {e : ℕ → Prop} (he : ∀ k, e k → 0 < k) :
      ∀ᵐ a ∂(A N e).measure, R ((A N e).sample a) (O N a) := by
    change ∀ᵐ a ∂cond (leafLaw m ⌊N * h⌋₊ Y (p N)) {a | e (vertexMass a [])},
      R ⟨discreteCells N a, some N⟩ (O N a)
    filter_upwards [ae_cond_mem (μ := leafLaw m ⌊N * h⌋₊ Y (p N))
      (Set.to_countable {a : Leaves m ⌊N * h⌋₊ | e (vertexMass a [])}).measurableSet] with a ha
    have hb := hobs hN a (red_root_of_pos (he _ ha))
    simpa only [O, dite_eq_left hb] using hb.choose_spec
  have hmap {N : ℝ} {e : ℕ → Prop} (he : IsProbabilityMeasure (A N e).measure) :
      (μ N e).toMeasure = (A N e).measure.map (O N) := by
    have hp : IsProbabilityMeasure ((W N e).map (O N)) :=
      (Measure.isProbabilityMeasure_map_iff (hO N).aemeasurable).2 he
    change (μ N e).toMeasure = (W N e).map (O N)
    have heq : μ N e = ⟨(W N e).map (O N), hp⟩ := dite_eq_left hp
    exact congrArg ProbabilityMeasure.toMeasure heq
  have hpos : ∀ᶠ N in atTop, IsProbabilityMeasure (A N (0 < ·)).measure := by
    apply eventually_iff_seq_eventually.mpr
    intro N hN
    filter_upwards [window_survival_eventually_pos hm hN (hl.comp hN) hh] with n hn
    apply cond_isProbabilityMeasure (μ := leafLaw m ⌊N n * h⌋₊ Y (p (N n)))
    intro hz
    have hp := discrete_root_positive_probability m ⌊N n * h⌋₊
      (one_le_two.trans hm.two_le) Y (p (N n))
    rw [hz, ENNReal.toReal_zero] at hp
    exact hn.ne' hp.symm
  refine ⟨fun N => μ N (0 < ·), ν, ?_, hν, ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ), hpos] with N hN hp
    exact ⟨O N, (hO N).aemeasurable, hrow hN (fun _ h => h), (hmap hp).symm⟩
  · apply tendsto_of_subseq_tendsto
    intro N hN
    obtain ⟨s, hs, hstrict⟩ := strictMono_subseq_of_tendsto_atTop hN
    refine ⟨s, ?_⟩
    let V := N ∘ s
    have hV := hN.comp hs.tendsto_atTop
    apply survival_conditioned_weak
      (fun n => leafLaw m ⌊V n * h⌋₊ Y (p (V n))) (fun _ a => vertexMass a [])
      (fun _ => measurable_of_countable _) (fun n => O (V n)) (fun n => hO (V n)) hV
      (fun n k => μ (V n) (· = k)) (fun n => μ (V n) (0 < ·)) ν
    · exact (hV.eventually hpos).mono fun _ hn => hmap hn
    · exact fun δ hδ => survival_array_tail hm hV (hl.comp hV) hh hδ
    · intro k hk hsmall
      obtain ⟨K, hK, he, hKsmall⟩ := extend_small_root hstrict k hk hsmall
      obtain ⟨ρ, ν', hρ, hν', hlim⟩ := hexact K hK hKsmall
      rw [observationLaw_unique hR hν' hν] at hlim
      have hm' : ∀ᶠ n in atTop,
          (μ (V n) (· = k n)).toMeasure = (A (V n) (· = k n)).measure.map (O (V n)) ∧
          ρ (V n) = μ (V n) (· = k n) := by
        filter_upwards [hV.eventually hρ, hV.eventually (eventually_gt_atTop (0 : ℝ))]
          with n hn hVn
        have hkn : K (V n) = k n := congrFun he n
        change LawOf (A (V n) (· = K (V n))) R (ρ (V n)) at hn
        rw [hkn] at hn
        obtain ⟨F, hF, hrel, hFmap⟩ := hn
        have hp : IsProbabilityMeasure (A (V n) (· = k n)).measure :=
          (Measure.isProbabilityMeasure_map_iff hF).1 (hFmap ▸ inferInstance)
        have hEq := hmap hp
        exact ⟨hEq, observationLaw_unique hR ⟨F, hF, hrel, hFmap⟩
          ⟨O (V n), (hO _).aemeasurable, hrow hVn (fun j hj => hj ▸ hk n), hEq.symm⟩⟩
      exact ⟨hm'.mono fun _ hn => hn.1, (hlim.comp hV).congr' (hm'.mono fun _ hn => hn.2)⟩

private theorem assembly_skeleton_injective {T : ℝ} :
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

private theorem assembly_edges_unique {T : ℝ} {r : SampleTree} {A B : EdgeSkeleton T}
    (hA : IsEdges T r A) (hB : IsEdges T r B) : A = B := by
  obtain ⟨Ad, Ap, Ab⟩ := A
  obtain ⟨Bd, Bp, Bb⟩ := B
  obtain ⟨hAd, hAp⟩ := hA
  obtain ⟨hBd, hBp⟩ := hB
  have hd : Ad = Bd := assembly_skeleton_injective (hAd.trans hBd.symm)
  subst Bd
  have hp : Ap = Bp := funext fun u => funext fun q => (hAp u q).trans (hBp u q).symm
  subst Bp
  rfl

private theorem assembly_path_unique {T : ℝ} {r : SampleTree} {p q : MassPath T}
    (hp : IsPath T r p) (hq : IsPath T r q) : p = q := by
  obtain ⟨A, hA, hp⟩ := hp
  obtain ⟨B, hB, hq⟩ := hq
  have he : A = B := assembly_skeleton_injective (hA.trans hB.symm)
  subst B
  cases p with
  | mk p hp' =>
    cases q with
    | mk q hq' =>
      have hv : p = q := funext fun t => (hp t).trans (hq t).symm
      subst q
      rfl

set_option maxHeartbeats 1000000 in
theorem genealogies_survival_finite_proof {m : ℕ} {Y : PMF ℕ} (hm : StandingHyp m Y)
    (lam : ℝ → ℝ) (l h : ℝ) (hl : Tendsto lam atTop (𝓝 l))
    (hh : Admissible (kappa m Y ^ 2 * l) h) :
    (∀ᶠ N in atTop, 0 < survival m Y (criticalParameter m Y + lam N / N ^ 2) ⌊N*h⌋₊) ∧
    FiniteConclusions (fun N => discrete m Y (criticalParameter m Y + lam N / N ^ 2) N h (0 < ·))
      (continuum (kappa m Y ^ 2 * l) h 0) h := by
  refine ⟨?_, ?_⟩
  · apply eventually_iff_seq_eventually.mpr
    intro N hN
    exact window_survival_eventually_pos hm hN (hl.comp hN) hh
  have hexact k hk hlim :=
    (genealogies_root_finite_proof hm lam l h 0 hl hh le_rfl k hk hlim).2
  constructor
  · intro T hT hTh
    refine window_survival_weak hm lam hl hh (R := IsPath T)
      (fun _ _ _ => assembly_path_unique) ?_
      (fun k hk hlim => (hexact k hk hlim).path T hT hTh)
    intro N hN a hr
    let S := discreteSkeletonOf hT hN hr
    exact ⟨reconstructGridPopulation hN S, S, discreteSkeletonOf_data hT hN hr, fun _ => rfl⟩
  · intro T hT hTh
    refine window_survival_weak hm lam hl hh
      (R := fun r (S : Skeleton T) => S.data = truncate r.cells T)
      (fun _ _ _ ha hb => assembly_skeleton_injective (ha.trans hb.symm)) ?_
      (fun k hk hlim => (hexact k hk hlim).skeleton T hT hTh)
    intro N hN a hr
    exact ⟨discreteSkeletonOf hT hN hr, discreteSkeletonOf_data hT hN hr⟩
  · intro T hT hTh
    refine window_survival_weak hm lam hl hh (R := IsEdges T)
      (fun _ _ _ => assembly_edges_unique) ?_
      (fun k hk hlim => (hexact k hk hlim).edges T hT hTh)
    intro N hN a hr
    exact ⟨gridEdges hN (discreteSkeletonOf hT hN hr), discreteSkeletonOf_data hT hN hr,
      fun _ _ => rfl⟩

open TransferProfile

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

set_option maxHeartbeats 1000000 in
private theorem signed_completion_law {c h x : ℝ}
    {ν : @ProbabilityMeasure (TreeClass false) (borel _)}
    (hν : LawOf (TransferProfile.generalExperiment h (profile c) x) (IsCompletion false h) ν)
    (hsample : ∀ᵐ ω ∂generalSeedMeasure,
      (generalExperiment h (profile c) x).sample ω = (continuum c h x).sample ω.1) :
    LawOf (continuum c h x) (IsCompletion false h) ν := by
  let : MeasurableSpace (TreeClass false) := borel _
  obtain ⟨F, hF, hrel, hmap⟩ := hν
  change AEMeasurable (F : GeneralSeeds → TreeClass false) generalSeedMeasure at hF
  change ∀ᵐ z ∂generalSeedMeasure,
    IsCompletion false h ((generalExperiment h (profile c) x).sample z) (F z) at hrel
  change generalSeedMeasure.map F = ν.toMeasure at hmap
  let G := hF.mk F
  have hG : Measurable G := hF.measurable_mk
  have he : ∀ᵐ z ∂generalSeedMeasure, IsCompletion false h ((continuum c h x).sample z.1) (G z) := by
    filter_upwards [hsample, hrel, hF.ae_eq_mk] with z hz hr hg
    change F z = G z at hg
    rw [← hg, ← hz]
    exact hr
  have hswap : MeasurePreserving Prod.swap generalSeedMeasure generalSeedMeasure :=
    Measure.measurePreserving_swap
  obtain ⟨s, hs⟩ := (Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae he)).exists
  let A (ω : Seeds) := G (ω, s)
  have hA : Measurable A := hG.comp (measurable_id.prodMk measurable_const)
  have hp : MeasurePreserving Prod.fst generalSeedMeasure seedMeasure := measurePreserving_fst
  have hsame : A ∘ Prod.fst =ᵐ[generalSeedMeasure] F := by
    filter_upwards [hp.quasiMeasurePreserving.ae hs, he, hF.ae_eq_mk] with z ha hg hf
    exact (completion_relation_unique ha hg).trans hf.symm
  refine ⟨A, hA.aemeasurable, hs, ?_⟩
  change seedMeasure.map A = _
  rw [← hp.map_eq, Measure.map_map hA hp.measurable, Measure.map_congr hsame]
  exact hmap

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

set_option maxHeartbeats 1000000 in
theorem genealogies_root_unmarked_proof {m : ℕ} {Y : PMF ℕ} (hm : StandingHyp m Y)
    (lam : ℝ → ℝ) (l h x : ℝ) (hl : Tendsto lam atTop (𝓝 l))
    (hh : Admissible (kappa m Y ^ 2 * l) h) (hx : 0 ≤ x)
    (k : ℝ → ℕ) (hk : ∀ N, 1 ≤ k N) (hkx : Tendsto (fun N => (k N : ℝ)/N) atTop (𝓝 x)) :
    Weak (fun N => discrete m Y (criticalParameter m Y + lam N / N ^ 2) N h (· = k N))
      (continuum (kappa m Y ^ 2 * l) h x) (IsCompletion false h) := by
  classical
  let : MeasurableSpace (TreeClass false) := borel _
  let : BorelSpace (TreeClass false) := ⟨rfl⟩
  let c := kappa m Y ^ 2 * l
  let p N := criticalParameter m Y + lam N / N ^ 2
  let A N := discrete m Y (p N) N h (· = k N)
  let P : TransferProfile h (profile c) := transferProfile_signed hh
  obtain ⟨_, ν, _, _, _, _, hν⟩ := continuum_full_completion_law P hx ∅ countable_empty
  have hpublic := signed_completion_law hν (signed_limit_is_public_continuum (m := m) (Y := Y) hh hx)
  let fallback := ν.nonempty.some
  have hpos := (genealogies_root_finite_proof hm lam l h x hl hh hx k hk hkx).1
  have hμ : ∀ᶠ N in atTop, ∃ μ : ProbabilityMeasure (TreeClass false),
      LawOf (A N) (IsCompletion false h) μ := by
    filter_upwards [hpos, eventually_gt_atTop (0 : ℝ)] with N hp hN
    have hE : leafLaw m ⌊N * h⌋₊ Y (p N) {a | vertexMass a [] = k N} ≠ 0 := by
      intro hz
      have he := discrete_root_mass_probability m ⌊N * h⌋₊
        (one_le_two.trans hm.two_le) Y (p N) (k N)
      rw [hz, ENNReal.toReal_zero] at he
      exact hp.ne' he.symm
    obtain ⟨μ, hμ, _⟩ := discrete_full_completion_law Y hh.1.le hN fallback (· = k N)
      (fun _ he => he ▸ hk N) hE
    exact ⟨μ, hμ⟩
  let μ (N : ℝ) : ProbabilityMeasure (TreeClass false) :=
    if he : ∃ ρ, LawOf (A N) (IsCompletion false h) ρ then he.choose else ν
  have hμlaw : ∀ᶠ N in atTop, LawOf (A N) (IsCompletion false h) (μ N) := by
    filter_upwards [hμ] with N hN
    simpa only [μ, dite_eq_left hN] using hN.choose_spec
  refine ⟨μ, ν, hμlaw, hpublic, tendsto_of_seq_tendsto ?_⟩
  intro N hN
  let F := window_LocalLimitFamily hm hN (hl.comp hN) hh
  obtain ⟨G₀, hG₀, hG₀rel, hG₀map⟩ := hν
  change AEMeasurable (G₀ : GeneralSeeds → TreeClass false) generalSeedMeasure at hG₀
  change ∀ᵐ ω ∂generalSeedMeasure, IsCompletion false h
    ⟨generalCells h (profile c) x ω, none⟩ (G₀ ω) at hG₀rel
  change generalSeedMeasure.map G₀ = ν.toMeasure at hG₀map
  let G := hG₀.mk G₀
  have hG : Measurable G := hG₀.measurable_mk
  have hGrel : ∀ᵐ ω ∂generalSeedMeasure,
      IsCompletion false h ⟨TransferProfile.generalCells h (profile c) x ω, none⟩ (G ω) := by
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
  have hd : 0 < d := lt_min (by linarith [hh.1]) (by positivity)
  have hd₁ : d ≤ h / 2 := min_le_left _ _
  have hd₂ : d ≤ r / 6 := min_le_right _ _
  let T : Cuts := ⟨h - d, by constructor <;> linarith [hh.1]⟩
  have hnear : 3 * (h - (T : ℝ)) < r := by change 3 * (h - (h - d)) < r; linarith
  refine ⟨T, ?_, ?_⟩
  · exact coupled_full_to_cut F hx (fun _ => Y) (p ∘ N) (fun _ => rfl) (k ∘ N)
      (fun n => hk (N n)) (hkx.comp hN) fallback (μ ∘ N) (hN.eventually hμlaw)
      G hG hGrel T.2.1 T.2.2 (S T) (hS T) (hSrel T) r hnear ε hε
  · intro C hC
    have hz : generalSeedMeasure {ω | r < dist (Z T ω) (G ω)} = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hGrel, hSrel T, ae_generalCells_locallyFiniteContinuum P hx]
        with ω hg hs ha
      obtain ⟨v, hv, hcut⟩ := continuum_unmarked_truncation_bound hh.1 ha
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

theorem genealogies_survival_unmarked_proof {m : ℕ} {Y : PMF ℕ} (hm : StandingHyp m Y)
    (lam : ℝ → ℝ) (l h : ℝ) (hl : Tendsto lam atTop (𝓝 l))
    (hh : Admissible (kappa m Y ^ 2 * l) h) :
    Weak (fun N => discrete m Y (criticalParameter m Y + lam N / N ^ 2) N h (0 < ·))
      (continuum (kappa m Y ^ 2 * l) h 0) (IsCompletion false h) := by
  refine window_survival_weak hm lam hl hh (R := IsCompletion false h)
    (fun _ _ _ => completion_relation_unique) ?_
    (fun k hk hlim => genealogies_root_unmarked_proof hm lam l h 0 hl hh le_rfl k hk hlim)
  intro N hN a hr
  exact ⟨_, discreteSkeletonOf_isCompletion hh.1.le hN hr false⟩

end DerridaRetaux.Genealogy
