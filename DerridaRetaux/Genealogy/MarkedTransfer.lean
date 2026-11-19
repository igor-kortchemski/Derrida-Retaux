module

public import DerridaRetaux.Genealogy.TerminalGraph
public import DerridaRetaux.Genealogy.FiniteTransfer
public import DerridaRetaux.Genealogy.WindowFamily
public import DerridaRetaux.Genealogy.TransferTools
import Mathlib.MeasureTheory.Integral.Indicator

/-! # Transfer of completed trees with closed incident-mass graphs -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace DerridaRetaux.Genealogy

open TransferProfile

abbrev markedCut {T : ℝ} (S : Skeleton T) : TreeClass true :=
  Quot.mk (Same true) (continuousRep S)

abbrev gridCut {m H : ℕ} {a : Leaves m H} {N T : ℝ}
    (hN : 0 < N) (hT : 0 ≤ T) (hr : Red a []) : TreeClass true :=
  Quot.mk (Same true) (discreteRep (discreteSkeletonOf hT hN hr)
    (discreteSkeletonOf_data hT hN hr) hT hN)

private theorem offset_gap (A B : Cells) (u : Word) :
    |cellOffset A u - cellOffset B u| ≤
      |(cell A u).birth - (cell B u).birth| + |(cell A u).mass - (cell B u).mass| := by
  rw [show cellOffset A u - cellOffset B u =
    ((cell A u).mass - (cell B u).mass) - ((cell A u).birth - (cell B u).birth) by
      unfold cellOffset
      ring, add_comm]
  exact abs_sub _ _

/-- Matching truncated shapes give the decorated distance bound, including the grid error. -/
theorem decorated_truncated_coupling_bound {m H : ℕ} {a : Leaves m H} {N T Δ : ℝ}
    (hN : 0 < N) (hT : 0 ≤ T) (S D : Skeleton T)
    (hs : S.data = truncate (discreteCells N a) T)
    (hshape : S.nodes = D.nodes) (hΔ : 0 ≤ Δ)
    (hd : ∀ u ∈ S.nodes, |(cell S.data u).division.getD T -
      (cell D.data u).division.getD T| ≤ Δ)
    (ho : ∀ u ∈ S.nodes, |cellOffset S.data u - cellOffset D.data u| ≤ Δ) :
    dist (show TreeClass true from Quot.mk (Same true) (discreteRep S hs hT hN)) (markedCut D) ≤
      4 * Δ + 3 / N := by
  have he := discrete_continuum_endpoint_bound S D hs hT hN hΔ hshape hd
  have hb := Chronology.same_shape_decorated (add_nonneg hΔ (by positivity)) hshape he
    (discrete_markDomain S hs hT hN) (continuousChronology_markDomain D) ho
  change dist (show TreeClass true from Quot.mk (Same true) (discreteRep S hs hT hN)) (markedCut D) ≤ _ at hb
  exact hb.trans (by ring_nf; rfl)

private theorem continuous_markedCut (T : ℝ) : Continuous (markedCut (T := T)) := by
  refine Metric.continuous_iff.2 fun S ε hε => ⟨min 1 (ε / 4),
    lt_min zero_lt_one (by positivity), fun D hDS => ?_⟩
  have hsmall := (lt_min_iff.mp hDS).1
  have hshape : D.nodes = S.nodes := by
    by_contra hn
    exact (lt_irrefl (1 : ℝ)) (skeletonDist_eq_one_of_nodes_ne hn ▸ hsmall)
  let z : D.nodes → ℝ := fun u =>
    |(cell D.data u).division.getD T - (cell S.data u).division.getD T|
  let w : D.nodes → ℝ := fun u =>
    |(cell D.data u).birth - (cell S.data u).birth| +
      |(cell D.data u).mass - (cell S.data u).mass|
  have he : dist D S = min 1 ((⨆ u, w u) + ⨆ u, z u) := by
    change skeletonDist D S = _
    rw [skeletonDist, ite_eq_left hshape]
  have he' : dist D S = (⨆ u, w u) + ⨆ u, z u := by
    rw [he] at hsmall
    rw [he, min_eq_right ((min_lt_iff.mp hsmall).resolve_left (lt_irrefl _)).le]
  have hw : 0 ≤ ⨆ u, w u := Real.iSup_nonneg fun u => by dsimp [w]; positivity
  have hz : 0 ≤ ⨆ u, z u := Real.iSup_nonneg fun u => abs_nonneg _
  have hwd : (⨆ u, w u) ≤ dist D S := by linarith
  have hzd : (⨆ u, z u) ≤ dist D S := by linarith
  have hb := Chronology.same_shape_decorated (ε' := dist D S)
    (dist_nonneg (x := D) (y := S)) hshape
    (fun u hu => by
      rw [continuousChronology_endpoint, continuousChronology_endpoint]
      exact (le_ciSup (Finite.bddAbove_range z) ⟨u, hu⟩).trans hzd)
    (continuousChronology_markDomain D) (continuousChronology_markDomain S)
    (fun u hu => (offset_gap _ _ _).trans
      ((le_ciSup (Finite.bddAbove_range w) ⟨u, hu⟩).trans hwd))
  change dist (markedCut D) (markedCut S) ≤ _ at hb
  linarith [(lt_min_iff.mp hDS).2]

private theorem completion_cut_bound {c h x : ℝ} (hc : Admissible c h) (hx : 0 ≤ x) :
    ∀ᵐ ω ∂seedMeasure, ∀ b, IsCompletion true h ⟨limitCells c h x ω, none⟩ b →
      ∀ T ∈ Ico 0 h, ∀ S : Skeleton T, S.data = truncate (limitCells c h x ω) T →
        dist b (markedCut S) ≤ maximumLivingMass (limitCells c h x ω) T + 2 * (h - T) := by
  filter_upwards [limiting_marked_truncation_bound hc hx] with ω hw
  rintro b ⟨A, f, rfl, _, hf, hr, hg⟩ T hT S hs
  exact hw A f hf hr (hg rfl).2 T hT S hs

private theorem skeleton_eq_of_data {T : ℝ} {S D : Skeleton T} (h : S.data = D.data) : S = D := by
  have hn : S.nodes = D.nodes := by
    ext u
    rw [← S.support_eq, ← D.support_eq, h]
  cases S
  cases D
  cases h
  cases hn
  rfl

private theorem alive_terminal {T : ℝ} (S : Skeleton T) {u : Word} (hu : u ∈ S.nodes) :
    alive (cell S.data u) T ↔ 0 :: u ∉ S.nodes := by
  rw [← S.internal u hu]
  cases h : (cell S.data u).division with
  | none => simp [alive, h, (S.bounds u hu).1.2]
  | some t =>
    simp only [Option.isSome_some, not_true_eq_false, iff_false]
    exact fun ha => (not_lt_of_ge (S.time_bounds u t h).2) (ha.2 t h)

/-- Matched living cells have terminal atom maxima within the intercept and mesh errors. -/
theorem decorated_terminal_max_gap {T N Δ : ℝ} (hN : 0 < N) (hT : 0 ≤ T)
    (S D : Skeleton T) (hshape : S.nodes = D.nodes) (hΔ : 0 ≤ Δ)
    (ho : ∀ u ∈ S.nodes, |cellOffset S.data u - cellOffset D.data u| ≤ Δ) :
    |maxAtom (population ⟨S.data, some N⟩ S T) -
        maxAtom (population ⟨D.data, none⟩ D T)| ≤ Δ + 1 / N := by
  classical
  let w := S.nodes.filter fun u => alive (cell S.data u) T
  have hw : D.nodes.filter (fun u => alive (cell D.data u) T) = w := by
    ext u
    simp only [w, Finset.mem_filter]
    constructor
    · rintro ⟨hu, ha⟩
      have hv : u ∈ S.nodes := hshape.symm ▸ hu
      exact ⟨hv, (alive_terminal S hv).mpr (by rw [hshape]; exact (alive_terminal D hu).mp ha)⟩
    · rintro ⟨hu, ha⟩
      have hv : u ∈ D.nodes := hshape ▸ hu
      exact ⟨hv, (alive_terminal D hv).mpr (by rw [← hshape]; exact (alive_terminal S hu).mp ha)⟩
  let f (u : Word) := (cellOffset S.data u + grid ⟨S.data, some N⟩ T).toNNReal
  let g (u : Word) := (cellOffset D.data u + T).toNNReal
  have hf : (population ⟨S.data, some N⟩ S T).points = w.val.map f := by
    change w.val.map _ = w.val.map f
    congr 1
    funext u
    dsimp [f, cellOffset]
    ring_nf
  have hg : (population ⟨D.data, none⟩ D T).points = w.val.map g := by
    unfold population
    change (Finset.filter (fun u => alive (cell D.data u) T) D.nodes).val.map _ = _
    rw [hw]
    congr 1
    funext u
    dsimp [g, cellOffset, grid]
    ring_nf
  have hgrid := grid_error_le (a := ⟨S.data, some N⟩) (t := T) rfl hN hT
  have hp (u : Word) (hu : u ∈ w) : |(f u : ℝ) - (g u : ℝ)| ≤ Δ + 1 / N := by
    simp only [f, g, Real.coe_toNNReal']
    apply (abs_max_sub_max_le_abs _ _ _).trans
    rw [show cellOffset S.data u + grid ⟨S.data, some N⟩ T - (cellOffset D.data u + T) =
      (cellOffset S.data u - cellOffset D.data u) + (grid ⟨S.data, some N⟩ T - T) by ring]
    exact (abs_add_le _ _).trans (add_le_add (ho u (Finset.mem_filter.mp hu).1) hgrid)
  let A := population ⟨S.data, some N⟩ S T
  let B := population ⟨D.data, none⟩ D T
  have nonneg (C : Atoms) : 0 ≤ maxAtom C := ((maxAtom_le_iff C _).mp le_rfl).1
  apply abs_le.mpr
  constructor
  · have hle : maxAtom B ≤ maxAtom A + (Δ + 1 / N) := by
      apply (maxAtom_le_iff B _).mpr
      refine ⟨by linarith [nonneg A, show 0 ≤ 1 / N by positivity], ?_⟩
      intro y hy
      rw [show B.points = _ from hg] at hy
      obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hy
      have hfu : f u ∈ A.points := by
        rw [show A.points = _ from hf]
        exact Multiset.mem_map.mpr ⟨u, hu, rfl⟩
      linarith [((maxAtom_le_iff A _).mp le_rfl).2 _ hfu, (abs_le.mp (hp u hu)).1]
    linarith
  · have hle : maxAtom A ≤ maxAtom B + (Δ + 1 / N) := by
      apply (maxAtom_le_iff A _).mpr
      refine ⟨by linarith [nonneg B, show 0 ≤ 1 / N by positivity], ?_⟩
      intro y hy
      rw [show A.points = _ from hf] at hy
      obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hy
      have hgu : g u ∈ B.points := by
        rw [show B.points = _ from hg]
        exact Multiset.mem_map.mpr ⟨u, hu, rfl⟩
      linarith [((maxAtom_le_iff B _).mp le_rfl).2 _ hgu, (abs_le.mp (hp u hu)).2]
    linarith

/-- The two truncation errors and the matched-cut error give the full decorated estimate. -/
theorem decorated_full_coupling_error {m : ℕ} {N T h Δ M : ℝ}
    (hN : 0 < N) (hT : 0 ≤ T) (hTh : T ≤ h)
    {a : Leaves m ⌊N * h⌋₊} (hr : Red a []) (D : Skeleton T) (b : TreeClass true)
    (hshape : (discreteSkeletonOf hT hN hr).nodes = D.nodes) (hΔ : 0 ≤ Δ)
    (hd : ∀ u ∈ (discreteSkeletonOf hT hN hr).nodes,
      |(cell (discreteSkeletonOf hT hN hr).data u).division.getD T -
        (cell D.data u).division.getD T| ≤ Δ)
    (ho : ∀ u ∈ (discreteSkeletonOf hT hN hr).nodes,
      |cellOffset (discreteSkeletonOf hT hN hr).data u - cellOffset D.data u| ≤ Δ)
    (hM : maxAtom (population ⟨D.data, none⟩ D T) = M)
    (hb : dist b (markedCut D) ≤ M + 2 * (h - T)) :
    dist (gridCut hN (hT.trans hTh) hr) b ≤ 2 * M + 4 * (h - T) + 5 * Δ + 6 / N := by
  let S := discreteSkeletonOf hT hN hr
  have hs := discreteSkeletonOf_data hT hN hr
  have he := decorated_truncated_coupling_bound hN hT S D hs hshape hΔ hd ho
  have hm := decorated_terminal_max_gap hN hT S D hshape hΔ ho
  have hmass := discreteMaximumMass_eq_population S hs hN ⟨hT, le_rfl⟩
    (Nat.floor_mono (mul_le_mul_of_nonneg_left hTh hN.le))
  change discreteMaximumMass a N T = maxAtom (population ⟨S.data, some N⟩ S T) at hmass
  rw [← hmass, hM] at hm
  have hf := discrete_marked_truncation_bound hN hT hTh hr
  change dist (gridCut hN (hT.trans hTh) hr) (gridCut hN hT hr) ≤ _ at hf
  rw [← dist_comm (markedCut D) b] at hb
  have ht := dist_triangle (gridCut hN (hT.trans hTh) hr) (gridCut hN hT hr) b
  have ht' := dist_triangle (gridCut hN hT hr) (markedCut D) b
  change dist (gridCut hN hT hr) (markedCut D) ≤ _ at he
  have hm' := (abs_le.mp hm).2
  simp only [div_eq_mul_inv, one_mul] at he hf hm' ⊢
  linarith

private theorem matched_coordinate_bounds {T : ℝ} (S D : Skeleton T)
    (hshape : S.nodes = D.nodes) :
    let Δ := skeletonCouplingError T D.nodes S.data D.data
    0 ≤ Δ ∧
    (∀ u ∈ S.nodes, |(cell S.data u).division.getD T - (cell D.data u).division.getD T| ≤ Δ) ∧
    ∀ u ∈ S.nodes, |cellOffset S.data u - cellOffset D.data u| ≤ Δ := by
  classical
  unfold skeletonCouplingError
  have hzero {L : Finset Word} (f : Word → ℝ) : 0 ≤ L.fold max 0 f :=
    (Finset.le_fold_max _).mpr (Or.inl le_rfl)
  refine ⟨add_nonneg (hzero _) (hzero _), ?_, ?_⟩
  · intro u hu
    have hv : u ∈ D.nodes := hshape ▸ hu
    by_cases hd : 0 :: u ∈ D.nodes
    · apply le_add_of_nonneg_of_le (hzero _)
      apply (Finset.le_fold_max _).mpr
      refine Or.inr ⟨u, Finset.mem_filter.mpr ⟨hv, ?_⟩, le_rfl⟩
      obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp ((D.support_eq u).mpr hv)
      simpa [hv', cell] using (D.internal u hv).mpr hd
    · have hnone (A : Skeleton T) (h : A.nodes = D.nodes) (hv : u ∈ A.nodes) :
          (cell A.data u).division = none := by
        cases he : (cell A.data u).division with
        | none => rfl
        | some t => exact (hd (h ▸ (A.internal u hv).mp (by simp [he]))).elim
      rw [hnone D rfl hv, hnone S hshape hu]
      simp only [Option.getD_none, sub_self, abs_zero]
      exact add_nonneg (hzero _) (hzero _)
  · intro u hu
    apply (offset_gap _ _ u).trans
    apply le_add_of_le_of_nonneg _ (hzero _)
    exact (Finset.le_fold_max _).mpr (Or.inr ⟨u, hshape ▸ hu, le_rfl⟩)

private theorem ae_public_marked_completion {c h x : ℝ} (hc : Admissible c h) (hx : 0 ≤ x) :
    ∀ᵐ ω ∂seedMeasure, ∃ q, IsCompletion true h ⟨limitCells c h x ω, none⟩ q := by
  have hloc : ∀ᵐ z ∂generalSeedMeasure, LocallyFiniteContinuum h (limitCells c h x z.1) := by
    filter_upwards [ae_generalCells_locallyFiniteContinuum (transferProfile_signed hc) hx,
      generalCells_ae_eq_limitCells hc hx] with z hz he
    rwa [← he]
  have hlocal : ∀ᵐ ω ∂seedMeasure, LocallyFiniteContinuum h (limitCells c h x ω) :=
    (Measure.ae_ae_of_ae_prod hloc).mono fun _ hω => hω.exists.choose_spec
  filter_upwards [hlocal, terminal_graph_completion hc hx] with ω hl hg
  obtain ⟨q, hq, _⟩ := continuum_unmarked_truncation_bound hc.1 hl
  exact hg q hq

section Observations

local instance markedBorel : MeasurableSpace (TreeClass true) := borel _
local instance markedBorelSpace : BorelSpace (TreeClass true) := ⟨rfl⟩

private theorem marked_completion_observation {c h x : ℝ} (hc : Admissible c h) (hx : 0 ≤ x)
    (T : ℕ → Ico (0 : ℝ) h) (hT : Tendsto (fun j => (T j : ℝ)) atTop (𝓝[<] h))
    (S : ∀ j, Seeds → Skeleton (T j))
    (hm : ∀ j, letI := borel (Skeleton (T j)); AEMeasurable (S j) seedMeasure)
    (hS : ∀ j, ∀ᵐ ω ∂seedMeasure, (S j ω).data = truncate (limitCells c h x ω) (T j))
    (D : Set (TreeClass true)) (hD : D.Countable) :
    ∃ (C : Set (TreeClass true)) (F : Seeds → TreeClass true),
      IsClosed C ∧ TopologicalSpace.IsSeparable C ∧ D ⊆ C ∧ (∀ ω, F ω ∈ C) ∧
      (∀ j ω, markedCut (S j ω) ∈ C) ∧ AEMeasurable F seedMeasure ∧
      (∀ᵐ ω ∂seedMeasure, IsCompletion true h ⟨limitCells c h x ω, none⟩ (F ω)) ∧
      ∀ᵐ ω ∂seedMeasure, Tendsto (fun j => markedCut (S j ω)) atTop (𝓝 (F ω)) := by
  classical
  let B := ⋃ j, range (markedCut (T := T j))
  let C := closure (B ∪ D)
  have hsep : TopologicalSpace.IsSeparable C :=
    ((TopologicalSpace.IsSeparable.iUnion fun j =>
      TopologicalSpace.isSeparable_range (continuous_markedCut (T j))).union hD.isSeparable).closure
  let P (ω : Seeds) (q : TreeClass true) :=
    IsCompletion true h ⟨limitCells c h x ω, none⟩ q ∧
      Tendsto (fun j => markedCut (S j ω)) atTop (𝓝 q)
  have hP : ∀ᵐ ω ∂seedMeasure, ∃ q, P ω q := by
    filter_upwards [ae_public_marked_completion hc hx, completion_cut_bound hc hx,
      ae_all_iff.mpr hS, tree_max hc hx] with ω ⟨q, hq⟩ hb hs hz
    refine ⟨q, hq, tendsto_iff_dist_tendsto_zero.2 ?_⟩
    have hgap := (tendsto_const_nhds (x := h)).sub (hT.mono_right nhdsWithin_le_nhds)
    have hlim := (hz.comp hT).add (hgap.const_mul 2)
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (by simpa using hlim)
    exact Eventually.of_forall fun j => by
      rw [dist_comm]
      exact hb q hq (T j) (T j).property (S j ω) (hs j)
  let F (ω : Seeds) := if hp : ∃ q, P ω q then hp.choose else markedCut (S 0 ω)
  have hg : ∀ᵐ ω ∂seedMeasure, P ω (F ω) :=
    hP.mono fun ω hp => by simpa only [F, dite_eq_left hp] using hp.choose_spec
  have hmem (j : ℕ) (ω : Seeds) : markedCut (S j ω) ∈ C :=
    subset_closure (Or.inl (mem_iUnion.mpr ⟨j, _, rfl⟩))
  refine ⟨C, F, isClosed_closure, hsep, fun _ hw => subset_closure (Or.inr hw), ?_, hmem, ?_,
    hg.mono fun _ hw => hw.1, hg.mono fun _ hw => hw.2⟩
  · intro ω
    by_cases hp : ∃ q, P ω q
    · rw [show F ω = hp.choose from dite_eq_left hp]
      exact isClosed_closure.mem_of_tendsto hp.choose_spec.2 (Eventually.of_forall fun j => hmem j ω)
    · simpa only [F, dite_eq_right hp] using hmem 0 ω
  · apply aemeasurable_of_tendsto_metrizable_ae' (f := fun j ω => markedCut (S j ω))
    · intro j
      let : MeasurableSpace (Skeleton (T j)) := borel _
      let : BorelSpace (Skeleton (T j)) := ⟨rfl⟩
      exact (continuous_markedCut _).measurable.comp_aemeasurable (hm j)
    · exact hg.mono fun _ hw => hw.2

/-- The marked class of a red array at the cutoff, extended by a fallback off its domain. -/
def markedRow {m H : ℕ} (T N : ℝ) (d : TreeClass true) (a : Leaves m H) :
    TreeClass true := by
  classical
  exact if ht : 0 ≤ T then
    if hn : 0 < N then if hr : Red a [] then gridCut hn ht hr else d else d
  else d

private theorem markedRow_eq {m H : ℕ} {T N : ℝ} {a : Leaves m H}
    (d : TreeClass true) (hT : 0 ≤ T) (hN : 0 < N) (hr : Red a []) :
    markedRow T N d a = gridCut hN hT hr := by
  simp only [markedRow, dite_eq_left hT, dite_eq_left hN, dite_eq_left hr]

private theorem ae_red_cond {m H : ℕ} (μ : Measure (Leaves m H)) (E : ℕ → Prop)
    (hE : ∀ k, E k → 0 < k) :
    ∀ᵐ a ∂cond μ {a | E (vertexMass a [])}, Red a [] := by
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem ((Set.to_countable {a | E (vertexMass a [])}).measurableSet)]
    with a ha
  simpa [Red] using hE _ ha

/-- The fixed-cut seeded coupling extends to actual full arrays with the marked error bound. -/
theorem decorated_full_seeded_coupling {m : ℕ} {c h x T : ℝ}
    (hc : Admissible c h) (hx : 0 ≤ x) (hT : 0 ≤ T) (hTh : T < h)
    (F : LocalLimitFamily m h (profile c)) (k : ℕ → ℕ)
    (hk : ∀ n, 1 ≤ k n) (hlim : Tendsto (fun n => (k n : ℝ) / F.scale n) atTop (𝓝 x))
    (Y : ℕ → PMF ℕ) (p : ℕ → ℝ) (hY : ∀ n, initLaw (Y n) (p n) = F.init n) :
    ∃ q₀ : ℕ,
      ∃ η : Measure (GeneralSeeds × ((n : ℕ) → Leaves m ⌊F.scale (n + q₀) * h⌋₊)),
        IsProbabilityMeasure η ∧ η.fst = generalSeedMeasure ∧
        (∀ n, η.map (fun z => z.2 n) =
          rootConditioned m ⌊F.scale (n + q₀) * h⌋₊ (Y (n + q₀)) (p (n + q₀)) (k (n + q₀))) ∧
        ∀ᵐ z ∂η, ∃ (b : TreeClass true) (D : Skeleton T),
          IsCompletion true h ⟨limitCells c h x z.1.1, none⟩ b ∧
          D.data = truncate (limitCells c h x z.1.1) T ∧
          let Δ n := skeletonCouplingError T D.nodes
            (truncate (discreteCells (F.scale (n + q₀)) (z.2 n)) T) D.data
          Tendsto Δ atTop (𝓝 0) ∧
          ∀ᶠ n in atTop,
            ∃ (hN : 0 < F.scale (n + q₀)) (hr : Red (z.2 n) []),
              dist (gridCut hN hc.1.le hr) b ≤
                2 * maximumLivingMass (limitCells c h x z.1.1) T +
                  4 * (h - T) + 5 * Δ n + 6 / F.scale (n + q₀) := by
  obtain ⟨q₀, η, hη, hfst, _, hrows, hconv⟩ :=
    seeded_coupling_complete_arrays F hT hTh hk hlim Y p hY
  refine ⟨q₀, η, hη, hfst, hrows, ?_⟩
  let N n := F.scale (n + q₀)
  let Ω := GeneralSeeds × ((n : ℕ) → Leaves m ⌊N n * h⌋₊)
  have hproj : MeasurePreserving (Prod.fst : Ω → GeneralSeeds) η generalSeedMeasure :=
    ⟨measurable_fst, hfst⟩
  have hpub : MeasurePreserving (Prod.fst : GeneralSeeds → Seeds) generalSeedMeasure seedMeasure :=
    measurePreserving_fst
  have hseed := (hpub.comp hproj).quasiMeasurePreserving
  obtain ⟨D, _, hD⟩ := general_cells_measurable_cut (transferProfile_signed hc) hx hT hTh
  have hred : ∀ᵐ z ∂η, ∀ n, Red (z.2 n) [] := by
    apply ae_all_iff.mpr
    intro n
    have hmap : AEMeasurable (fun z : Ω => z.2 n) η :=
      ((measurable_pi_apply n).comp measurable_snd).aemeasurable
    apply ae_of_ae_map (p := fun a => Red a []) hmap
    rw [hrows n]
    exact ae_red_cond _ (· = k (n + q₀)) (fun _ he => he.symm ▸ hk (n + q₀))
  have hN : ∀ᶠ n in atTop, 0 < N n :=
    (F.tendsto_scale.comp (tendsto_add_atTop_nat q₀)).eventually (eventually_gt_atTop 0)
  filter_upwards [hconv, hproj.quasiMeasurePreserving.ae hD,
    hproj.quasiMeasurePreserving.ae (generalCells_ae_eq_limitCells hc hx),
    hseed.ae (ae_public_marked_completion hc hx),
    hseed.ae (completion_cut_bound hc hx), hseed.ae (maximumLivingMass_eq_population hc hx),
    hred] with z ⟨L, hL, hshape, herr⟩ hDz he ⟨b, hb⟩ hcut hmass hr
  have hD' : (D z.1).data = truncate (limitCells c h x z.1.1) T := by rwa [← he]
  have hL' : L = (D z.1).nodes := by
    ext u
    exact (hL u).symm.trans (hDz ▸ (D z.1).support_eq u)
  refine ⟨b, D z.1, hb, hD', ?_, ?_⟩
  · rwa [← hL', hDz]
  · filter_upwards [hshape, hN] with n hn hp
    let A := discreteSkeletonOf hT hp (hr n)
    have hA := discreteSkeletonOf_data hT hp (hr n)
    have ha : A.nodes = (D z.1).nodes := by
      rw [← hL']
      ext u
      exact ((A.support_eq u).symm.trans (hA ▸ (hn u).1))
    obtain ⟨hΔ, hd, ho⟩ := matched_coordinate_bounds A (D z.1) ha
    have hpM : maxAtom (population ⟨(D z.1).data, none⟩ (D z.1) T) =
        maximumLivingMass (limitCells c h x z.1.1) T := (hmass T _ hD').symm
    refine ⟨hp, hr n, ?_⟩
    have hB := decorated_full_coupling_error hp hT hTh.le (hr n) (D z.1) b
      ha hΔ hd ho hpM (hcut b hb T ⟨hT, hTh⟩ _ hD')
    change A.data = truncate (discreteCells (N n) (z.2 n)) T at hA
    rwa [hA] at hB

private def probMap {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    (μ : Measure Ω) (F : Ω → B) (hm : AEMeasurable F μ) (d : ProbabilityMeasure B) :
    ProbabilityMeasure B :=
  open Classical in
  if hp : IsProbabilityMeasure μ then
    ⟨μ.map F, (Measure.isProbabilityMeasure_map_iff hm).mpr hp⟩
  else d

private theorem probMap_eq {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    {μ : Measure Ω} {F : Ω → B} (hm : AEMeasurable F μ) (d : ProbabilityMeasure B)
    (hp : IsProbabilityMeasure μ) :
    (probMap μ F hm d).toMeasure = μ.map F := by simp [probMap, hp]

private theorem experiment_probability {B : Type*} [TopologicalSpace B]
    {a : Experiment} {R : SampleTree → B → Prop} {ν : @ProbabilityMeasure B (borel B)}
    (hl : LawOf a R ν) : IsProbabilityMeasure a.measure := by
  let : MeasurableSpace B := borel B
  obtain ⟨F, hm, _, hmap⟩ := hl
  exact (Measure.isProbabilityMeasure_map_iff hm).mp
    (hmap.symm ▸ inferInstanceAs (IsProbabilityMeasure ν.toMeasure))

private theorem mesh_tendsto : Tendsto (fun N : ℝ => 1 / N) atTop (𝓝 0) := by
  simpa only [one_div] using tendsto_inv_atTop_zero

private def paddedRows {m : ℕ} (Y : PMF ℕ) (p : ℝ → ℝ) (h : ℝ) (E : ℝ → ℕ → Prop)
    (N : ℝ) : Measure (Leaves m ⌊N * h⌋₊) :=
  open Classical in
  if IsProbabilityMeasure (discrete m Y (p N) N h (E N)).measure
  then (discrete m Y (p N) N h (E N)).measure else Measure.dirac (fun _ => 0)

private instance paddedRows_probability {m : ℕ} (Y : PMF ℕ) (p : ℝ → ℝ) (h : ℝ)
    (E : ℝ → ℕ → Prop) (N : ℝ) : IsProbabilityMeasure (paddedRows (m := m) Y p h E N) := by
  classical
  by_cases hp : IsProbabilityMeasure (discrete m Y (p N) N h (E N)).measure
  · have he : paddedRows (m := m) Y p h E N = (discrete m Y (p N) N h (E N)).measure :=
      ite_eq_left hp
    exact he.symm ▸ hp
  · have he : paddedRows (m := m) Y p h E N = Measure.dirac (fun _ => 0) :=
      ite_eq_right hp
    rw [he]
    infer_instance

private theorem paddedRows_eq {m : ℕ} {Y : PMF ℕ} {p : ℝ → ℝ} {h : ℝ}
    {E : ℝ → ℕ → Prop} {N : ℝ}
    (hp : IsProbabilityMeasure (discrete m Y (p N) N h (E N)).measure) :
    paddedRows (m := m) Y p h E N = (discrete m Y (p N) N h (E N)).measure :=
  ite_eq_left hp

private theorem fixed_maximum_weak {m : ℕ} {c h x : ℝ} (hc : Admissible c h) (hx : 0 ≤ x)
    (Y : PMF ℕ) (p : ℝ → ℝ) (E : ℝ → ℕ → Prop) {T : ℝ} (hT : 0 ≤ T) (hTh : T < h)
    (hw : Weak (fun N => discrete m Y (p N) N h (E N)) (continuum c h x) (IsPath T)) :
    ∃ (νN : ℝ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ),
      (∀ᶠ N in atTop, AEMeasurable (fun a => discreteMaximumMass a N T)
          (paddedRows (m := m) Y p h E N) ∧
        (νN N : Measure ℝ) = (paddedRows (m := m) Y p h E N).map
          (fun a => discreteMaximumMass a N T)) ∧
      AEMeasurable (fun ω => maximumLivingMass (limitCells c h x ω) T) seedMeasure ∧
      (ν : Measure ℝ) = seedMeasure.map (fun ω => maximumLivingMass (limitCells c h x ω) T) ∧
      Tendsto νN atTop (𝓝 ν) := by
  let : MeasurableSpace (MassPath T) := borel _
  let : BorelSpace (MassPath T) := ⟨rfl⟩
  obtain ⟨μ, η, hμ, hη, hlim⟩ := hw
  let g (b : MassPath T) := maxAtom (b.value ⟨T, hT, le_rfl⟩)
  have hg : Continuous g := maxAtom_continuous_fixed_terminal_time hT
  refine ⟨fun N => (μ N).map g, η.map g, ?_, ?_, ?_,
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ η hlim hg⟩
  · filter_upwards [hμ, eventually_gt_atTop (0 : ℝ)] with N hrow hN
    have hp := experiment_probability hrow
    obtain ⟨A, hm, hA, hmap⟩ := hrow
    have he : (g ∘ A) =ᵐ[(discrete m Y (p N) N h (E N)).measure]
        (fun a => discreteMaximumMass a N T) := by
      filter_upwards [hA] with a ha
      obtain ⟨S, hs, hpop⟩ := ha
      change maxAtom ((A a).value ⟨T, hT, le_rfl⟩) = _
      rw [hpop]
      exact (discreteMaximumMass_eq_population S hs hN ⟨hT, le_rfl⟩
        (Nat.floor_mono (mul_le_mul_of_nonneg_left hTh.le hN.le))).symm
    rw [paddedRows_eq hp]
    exact ⟨(hg.measurable.comp_aemeasurable hm).congr he,
      by rw [ProbabilityMeasure.toMeasure_map, ← hmap,
        hg.measurable.aemeasurable.map_map_of_aemeasurable hm]
         exact Measure.map_congr he⟩
  · obtain ⟨A, hm, hA, _⟩ := hη
    apply (hg.measurable.comp_aemeasurable hm).congr
    filter_upwards [hA, maximumLivingMass_eq_population hc hx] with ω hω he
    obtain ⟨S, hs, hpop⟩ := hω
    change maxAtom ((A ω).value ⟨T, hT, le_rfl⟩) = _
    rw [hpop]
    exact (he T S hs).symm
  · obtain ⟨A, hm, hA, hmap⟩ := hη
    rw [ProbabilityMeasure.toMeasure_map, ← hmap,
      hg.measurable.aemeasurable.map_map_of_aemeasurable hm]
    apply Measure.map_congr
    filter_upwards [hA, maximumLivingMass_eq_population hc hx] with ω hω he
    obtain ⟨S, hs, hpop⟩ := hω
    change maxAtom ((A ω).value ⟨T, hT, le_rfl⟩) = _
    rw [hpop]
    exact (he T S hs).symm

private theorem fixed_marked_cut_weak {m : ℕ} {c h x : ℝ} {Y : PMF ℕ} {p : ℝ → ℝ}
    {E : ℝ → ℕ → Prop} (hE : ∀ N k, E N k → 0 < k) {T : ℝ} (hT : 0 ≤ T)
    (d : TreeClass true) (dμ : ProbabilityMeasure (TreeClass true))
    (hw : Weak (fun N => discrete m Y (p N) N h (E N)) (continuum c h x)
      (fun r (S : Skeleton T) => S.data = truncate r.cells T)) :
    letI := borel (Skeleton T)
    letI : BorelSpace (Skeleton T) := ⟨rfl⟩
    ∃ (S : Seeds → Skeleton T) (hm : AEMeasurable S seedMeasure),
      (∀ᵐ ω ∂seedMeasure, (S ω).data = truncate (limitCells c h x ω) T) ∧
      Tendsto (fun N => probMap (paddedRows (m := m) Y p h E N) (markedRow T N d)
        (measurable_of_countable _).aemeasurable dμ) atTop
        (𝓝 (probMap seedMeasure (markedCut ∘ S)
          ((continuous_markedCut T).measurable.comp_aemeasurable hm) dμ)) := by
  let : MeasurableSpace (Skeleton T) := borel _
  let : BorelSpace (Skeleton T) := ⟨rfl⟩
  obtain ⟨μ, ν, hμ, hν, ht⟩ := hw
  obtain ⟨S, hm, hS, hmap⟩ := hν
  refine ⟨S, hm, hS, ?_⟩
  let g := markedCut (T := T)
  have hg := continuous_markedCut T
  have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ ν ht hg
  have hν' : probMap seedMeasure (g ∘ S) (hg.measurable.comp_aemeasurable hm) dμ =
      ν.map g := by
    apply Subtype.ext
    change (probMap seedMeasure (g ∘ S) _ dμ).toMeasure = (ν.map g).toMeasure
    rw [probMap_eq _ _ inferInstance, ProbabilityMeasure.toMeasure_map, ← hmap]
    exact (hg.measurable.aemeasurable.map_map_of_aemeasurable hm).symm
  rw [hν']
  -- The finite law maps to a continuum realization of each skeleton. Its grid
  -- realization has the same table and differs by at most three mesh widths.
  apply two_truncation_approximation_in_distribution (κ := Unit)
    (μcut := fun _ N => (μ N).map g) (νcut := fun _ => ν.map g) (fun _ => hlim)
  intro r hr ε _
  refine ⟨(), ?_, fun F hF => (measure_mono ?_).trans (le_add_right le_rfl)⟩
  · have hmesh := (mesh_tendsto.const_mul 3).eventually
      (gt_mem_nhds (show 3 * (0 : ℝ) < r by simpa using hr))
    filter_upwards [hμ, eventually_gt_atTop (0 : ℝ), hmesh] with N hrow hN hmeshN
    intro F hF
    have hp := experiment_probability hrow
    obtain ⟨A, hA, hrel, hmap⟩ := hrow
    let R := (discrete m Y (p N) N h (E N)).measure
    have ha : ∀ᵐ a ∂R, dist (markedRow T N d a) (g (A a)) ≤ r := by
      filter_upwards [hrel, ae_red_cond (leafLaw m ⌊N * h⌋₊ Y (p N)) (E N) (hE N)] with a ha hr
      rw [markedRow_eq d hT hN hr]
      have he := skeleton_eq_of_data ((discreteSkeletonOf_data hT hN hr).trans ha.symm)
      rw [← he]
      have hb := decorated_truncated_coupling_bound (Δ := 0) hN hT
        (discreteSkeletonOf hT hN hr) (discreteSkeletonOf hT hN hr)
        (discreteSkeletonOf_data hT hN hr) rfl le_rfl (by simp) (by simp)
      exact hb.trans (by simpa [div_eq_mul_inv] using hmeshN.le)
    have hbound := event_le_thickening R hF
      (measurable_of_countable (markedRow T N d)).aemeasurable
      (hg.measurable.comp_aemeasurable hA) r
    have hz : R {a | r < dist (markedRow T N d a) ((g ∘ A) a)} = 0 :=
      measure_mono_null (fun _ hw => not_le.mpr hw) (ae_iff.mp ha)
    rw [hz, add_zero] at hbound
    rw [probMap_eq _ _ inferInstance, paddedRows_eq hp, ProbabilityMeasure.toMeasure_map,
      ← hmap, hg.measurable.aemeasurable.map_map_of_aemeasurable hA]
    exact hbound.trans (le_add_right le_rfl)
  · intro y hy
    exact Metric.mem_cthickening_of_dist_le _ _ _ _ hy (by simpa using hr.le)

private def cutoff {h : ℝ} (hh : 0 < h) (j : ℕ) : Ico (0 : ℝ) h :=
  ⟨h - h / ((j : ℝ) + 1), sub_nonneg.mpr (div_le_self hh.le (by linarith [Nat.cast_nonneg (α := ℝ) j])),
    sub_lt_self _ (div_pos hh (by positivity))⟩

private theorem cutoff_tendsto {h : ℝ} (hh : 0 < h) :
    Tendsto (fun j => (cutoff hh j : ℝ)) atTop (𝓝[<] h) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Eventually.of_forall fun j => (cutoff hh j).property.2⟩
  have hd := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul h
  simpa only [cutoff, mul_zero, sub_zero, mul_one_div] using
    (tendsto_const_nhds (x := h)).sub hd

private theorem measure_large_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (d : ℕ → Ω → ℝ)
    (hd : ∀ j, AEMeasurable (d j) μ)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun j => d j ω) atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun j => μ {ω | r < d j ω}) atTop (𝓝 0) := by
  let C (j : ℕ) := {ω | r < (hd j).mk (d j) ω}
  have heq : ∀ᵐ ω ∂μ, ∀ j, d j ω = (hd j).mk (d j) ω :=
    ae_all_iff.2 fun j => (hd j).ae_eq_mk
  have hc : Tendsto (fun j => μ (C j)) atTop (𝓝 0) := by
    simpa only [measure_empty] using
      tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
        (μ := μ) (As := C) (A := ∅) MeasurableSet.empty
        (fun j => measurableSet_lt measurable_const (hd j).measurable_mk)
        (by
          filter_upwards [hlim, heq] with ω hω he
          filter_upwards [hω.eventually (gt_mem_nhds hr)] with j hj
          simp only [C, mem_ofPred_eq, ← he j, mem_empty_iff_false, iff_false]
          exact not_lt_of_ge hj.le)
  apply hc.congr
  intro j
  apply measure_congr
  filter_upwards [(hd j).ae_eq_mk] with ω hw
  change (r < (hd j).mk (d j) ω) = (r < d j ω)
  rw [← hw]

private theorem marked_row_distance_tail {m : ℕ} {h T r : ℝ} (hT : T ∈ Ico 0 h)
    (hgap : 2 * (h - T) < r / 2)
    (Y : PMF ℕ) (p : ℝ → ℝ) (E : ℝ → ℕ → Prop) (d : TreeClass true)
    (hE : ∀ N k, E N k → 0 < k)
    (hp : ∀ᶠ N in atTop, IsProbabilityMeasure (discrete m Y (p N) N h (E N)).measure) :
    ∀ᶠ N in atTop, paddedRows (m := m) Y p h E N
        {a | r < dist (markedRow h N d a) (markedRow T N d a)} ≤
      paddedRows (m := m) Y p h E N {a |
        r / 2 < sSup (discreteMaximumMass a N '' Icc T ((⌊N * h⌋₊ : ℝ) / N))} := by
  have hm := (mesh_tendsto.const_mul 2).eventually
    (gt_mem_nhds (show 2 * (0 : ℝ) < r / 2 - 2 * (h - T) by linarith))
  have hg := mesh_tendsto.eventually (gt_mem_nhds (sub_pos.mpr hT.2))
  filter_upwards [hp, hm, hg, eventually_gt_atTop (0 : ℝ)] with N hpN hmesh hgrid hN
  rw [paddedRows_eq hpN]
  apply measure_mono_ae
  filter_upwards [ae_red_cond (leafLaw m ⌊N * h⌋₊ Y (p N)) (E N) (hE N)] with a ha
  intro hlarge
  change r < dist (markedRow h N d a) (markedRow T N d a) at hlarge
  rw [markedRow_eq d (hT.1.trans hT.2.le) hN ha, markedRow_eq d hT.1 hN ha] at hlarge
  have hb := discrete_marked_truncation_bound hN hT.1 hT.2.le ha
  change dist (gridCut hN (hT.1.trans hT.2.le) ha) (gridCut hN hT.1 ha) ≤ _ at hb
  have hf := grid_error_le (a := ⟨fun _ => none, some N⟩) (t := h) rfl hN (hT.1.trans hT.2.le)
  change |(⌊N * h⌋₊ : ℝ) / N - h| ≤ 1 / N at hf
  have ht : T ≤ (⌊N * h⌋₊ : ℝ) / N := by linarith [(abs_le.mp hf).1]
  have hsup : discreteMaximumMass a N T ≤
      sSup (discreteMaximumMass a N '' Icc T ((⌊N * h⌋₊ : ℝ) / N)) := by
    apply le_csSup ?_ (Set.mem_image_of_mem _ (show T ∈ Icc T _ from ⟨le_rfl, ht⟩))
    let f (j : Fin (⌊N * h⌋₊ + 1)) :=
      maxAtom ⟨(redSet a j).val.map fun u => ((vertexMass a u : ℝ) / N).toNNReal⟩
    apply (Set.finite_range f).bddAbove.mono
    rintro _ ⟨s, hs, rfl⟩
    have hs' : ⌊N * s⌋₊ ≤ ⌊N * h⌋₊ :=
      Nat.floor_le_of_le (by
        have := (le_div_iff₀ hN).mp hs.2
        simpa only [mul_comm s N] using this)
    exact ⟨⟨⌊N * s⌋₊, Nat.lt_succ_of_le hs'⟩, rfl⟩
  change r / 2 < sSup _
  simp only [div_eq_mul_inv, one_mul] at hb hmesh
  linarith

private theorem marked_row_law {m : ℕ} {Y : PMF ℕ} {p h N : ℝ} {E : ℕ → Prop}
    (hh : 0 ≤ h) (hN : 0 < N) (hE : ∀ k, E k → 0 < k)
    (d : TreeClass true) (ν : ProbabilityMeasure (TreeClass true))
    (hmap : ν.toMeasure = (discrete m Y p N h E).measure.map (markedRow h N d)) :
    LawOf (discrete m Y p N h E) (IsCompletion true h) ν := by
  let A := discrete m Y p N h E
  let : Countable A.Ω := inferInstanceAs (Countable (Leaves m ⌊N * h⌋₊))
  let : MeasurableSingletonClass A.Ω :=
    inferInstanceAs (MeasurableSingletonClass (Leaves m ⌊N * h⌋₊))
  let G : A.Ω → TreeClass true := markedRow h N d
  refine ⟨G, (measurable_of_countable G).aemeasurable, ?_, hmap.symm⟩
  filter_upwards [ae_red_cond (leafLaw m ⌊N * h⌋₊ Y p) E hE] with a ha
  change IsCompletion true h ⟨discreteCells N a, some N⟩ (markedRow h N d a)
  rw [markedRow_eq d hh hN ha]
  exact discreteSkeletonOf_isCompletion hh hN ha true

/-- Along any countable collection of scales, the completed continuum observation and the
full and truncated array observations have a common closed separable range. -/
theorem decorated_completed_random_elements {m : ℕ} {c h x : ℝ}
    (hc : Admissible c h) (hx : 0 ≤ x) (N : ℕ → ℝ) (d : TreeClass true)
    (T : ℕ → Ico (0 : ℝ) h) (hT : Tendsto (fun j => (T j : ℝ)) atTop (𝓝[<] h))
    (S : ∀ j, Seeds → Skeleton (T j))
    (hm : ∀ j, letI := borel (Skeleton (T j)); AEMeasurable (S j) seedMeasure)
    (hS : ∀ j, ∀ᵐ ω ∂seedMeasure, (S j ω).data = truncate (limitCells c h x ω) (T j)) :
    ∃ (C : Set (TreeClass true)) (ν : ProbabilityMeasure (TreeClass true)),
      IsClosed C ∧ TopologicalSpace.IsSeparable C ∧ ν.toMeasure C = 1 ∧
      LawOf (continuum c h x) (IsCompletion true h) ν ∧
      (∀ j ω, markedCut (S j ω) ∈ C) ∧
      (∀ n (a : Leaves m ⌊N n * h⌋₊), markedRow h (N n) d a ∈ C ∧
        ∀ j, markedRow (T j) (N n) d a ∈ C) ∧
      (letI := borel C
       ∃ ρ : ProbabilityMeasure C,
         LawOf (continuum c h x) (fun s q => IsCompletion true h s q.val) ρ ∧
         ρ.toMeasure.map ((↑) : C → TreeClass true) = ν.toMeasure) := by
  let D₁ := ⋃ n, range (markedRow (m := m) (H := ⌊N n * h⌋₊) h (N n) d)
  let D₂ := ⋃ j, ⋃ n, range (markedRow (m := m) (H := ⌊N n * h⌋₊) (T j) (N n) d)
  obtain ⟨C, F, hC, hsep, hD, hFC, hSC, hF, hrel, _⟩ :=
    marked_completion_observation hc hx T hT S hm hS (D₁ ∪ D₂)
      ((countable_iUnion fun n => countable_range _).union
        (countable_iUnion fun j => countable_iUnion fun n => countable_range _))
  let ν := probMap seedMeasure F hF ⟨Measure.dirac d, inferInstance⟩
  have hν : ν.toMeasure = seedMeasure.map F := probMap_eq _ _ inferInstance
  have hνC : ν.toMeasure C = 1 := by
    rw [hν, Measure.map_apply_of_aemeasurable hF hC.measurableSet,
      show F ⁻¹' C = univ from eq_univ_of_forall hFC, measure_univ]
  have hl : LawOf (continuum c h x) (IsCompletion true h) ν := ⟨F, hF, hrel, hν.symm⟩
  refine ⟨C, ν, hC, hsep, hνC, hl, hSC, ?_, lawOf_on_closed_subspace _ _ C hC ν hl hνC⟩
  · intro n a
    exact ⟨hD (Or.inl (mem_iUnion.mpr ⟨n, a, rfl⟩)),
      fun j => hD (Or.inr (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨n, a, rfl⟩⟩))⟩

private theorem marked_weak_of_finite {m : ℕ} {c h x : ℝ} (hc : Admissible c h) (hx : 0 ≤ x)
    (Y : PMF ℕ) (p : ℝ → ℝ) (E : ℝ → ℕ → Prop) (hE : ∀ N k, E N k → 0 < k)
    (hf : FiniteConclusions (fun N => discrete m Y (p N) N h (E N)) (continuum c h x) h)
    (d : TreeClass true) (dμ : ProbabilityMeasure (TreeClass true)) :
    Weak (fun N => discrete m Y (p N) N h (E N)) (continuum c h x) (IsCompletion true h) := by
  let T := cutoff hc.1
  have hT := cutoff_tendsto hc.1
  choose S hm hS hcut using fun j => fixed_marked_cut_weak hE (T j).property.1 d dμ
    (hf.skeleton (T j) (T j).property.1 (T j).property.2)
  obtain ⟨C, F, _, _, _, _, _, hF, hrel, _⟩ :=
    marked_completion_observation hc hx T hT S hm hS ∅ countable_empty
  let μ (N : ℝ) := probMap (paddedRows (m := m) Y p h E N) (markedRow h N d)
    (measurable_of_countable _).aemeasurable dμ
  let ν := probMap seedMeasure F hF dμ
  have hν : ν.toMeasure = seedMeasure.map F := probMap_eq _ _ inferInstance
  obtain ⟨_, _, hp', _, _⟩ := hf.path 0 le_rfl hc.1
  have hp : ∀ᶠ N in atTop, IsProbabilityMeasure (discrete m Y (p N) N h (E N)).measure :=
    hp'.mono fun _ hw => experiment_probability hw
  refine ⟨μ, ν, ?_, ⟨F, hF, hrel, hν.symm⟩, ?_⟩
  · filter_upwards [hp, eventually_gt_atTop (0 : ℝ)] with N hpN hN
    apply marked_row_law hc.1.le hN (hE N) d (μ N)
    exact (probMap_eq _ _ inferInstance).trans (congrArg _ (paddedRows_eq hpN))
  · apply two_truncation_approximation_in_distribution hcut
    intro r hr ε hε
    have hweak (s : ℝ) (hs : s ∈ Ico 0 h) :=
      fixed_maximum_weak hc hx Y p E hs.1 hs.2 (hf.path s hs.1 hs.2)
    have hterm := (uniform_discrete_terminal_marks hc hx (half_pos hr)
      (paddedRows (m := m) Y p h E) hweak).comp hT
    have hgap := ((tendsto_const_nhds (x := h)).sub
      (hT.mono_right nhdsWithin_le_nhds)).const_mul (2 : ℝ)
    have hd (j : ℕ) : AEMeasurable
        (fun ω => maximumLivingMass (limitCells c h x ω) (T j) + 2 * (h - (T j : ℝ)))
        seedMeasure := by
      obtain ⟨_, _, _, hm, _, _⟩ := hweak (T j) (T j).property
      exact hm.add aemeasurable_const
    have hsmall := measure_large_tendsto_zero _ hd
      (by
        filter_upwards [tree_max hc hx] with ω hω
        simpa only [Function.comp_apply, sub_self, mul_zero, add_zero] using (hω.comp hT).add hgap) hr
    have he : (0 : ℝ≥0∞) < ε := ENNReal.coe_pos.mpr hε
    obtain ⟨j, hj, hj', hjgap⟩ := ((hterm.eventually (gt_mem_nhds he)).and
      ((hsmall.eventually (gt_mem_nhds he)).and
        (hgap.eventually (gt_mem_nhds (show 2 * (h - h) < r / 2 by simpa using half_pos hr))))).exists
    refine ⟨j, ?_, ?_⟩
    · have hjtail := eventually_lt_of_limsup_lt hj
      filter_upwards [marked_row_distance_tail (m := m) (T j).property hjgap Y p E d hE hp,
        hjtail] with N hn ht
      intro A hA
      have hb := event_le_thickening (paddedRows (m := m) Y p h E N) hA
        (measurable_of_countable (markedRow h N d)).aemeasurable
        (measurable_of_countable (markedRow (T j) N d)).aemeasurable r
      rw [probMap_eq _ _ inferInstance, probMap_eq _ _ inferInstance]
      exact hb.trans (add_le_add_right (hn.trans ht.le) _)
    · intro A hA
      let : MeasurableSpace (Skeleton (T j)) := borel _
      let : BorelSpace (Skeleton (T j)) := ⟨rfl⟩
      have hM := (continuous_markedCut (T j)).measurable.comp_aemeasurable (hm j)
      have hb := event_le_thickening seedMeasure hA hM hF r
      rw [probMap_eq _ _ inferInstance, hν]
      apply hb.trans
      apply add_le_add_right
      apply le_trans _ hj'.le
      apply measure_mono_ae
      filter_upwards [completion_cut_bound hc hx, hrel, hS j] with ω hω hcomp hs
      intro hw
      change r < dist (markedCut (S j ω)) (F ω) at hw
      rw [dist_comm] at hw
      exact hw.trans_le (hω _ hcomp _ (T j).property _ hs)

/-- Exact positive root masses with a deterministic scaled limit give weak convergence
of the completed trees with their closed incident-mass graphs. -/
theorem marked_root_weak {m : ℕ} {Y : PMF ℕ} (hm : StandingHyp m Y)
    (lam : ℝ → ℝ) (l h x : ℝ) (hl : Tendsto lam atTop (𝓝 l))
    (hh : Admissible (kappa m Y ^ 2 * l) h) (hx : 0 ≤ x)
    (k : ℝ → ℕ) (hk : ∀ N, 1 ≤ k N) (hkx : Tendsto (fun N => (k N : ℝ)/N) atTop (𝓝 x)) :
    Weak (fun N => discrete m Y (criticalParameter m Y + lam N / N ^ 2) N h (· = k N))
      (continuum (kappa m Y ^ 2 * l) h x) (IsCompletion true h) := by
  let p (N : ℝ) := criticalParameter m Y + lam N / N ^ 2
  have hf := finite_transfer_continuum (fun _ => Y) p k hh hx hk hkx
    (fun N hN => ⟨window_LocalLimitFamily hm hN (hl.comp hN) hh, rfl, rfl⟩)
  obtain ⟨_, _, _, hν, _⟩ := hf.skeleton 0 le_rfl hh.1
  obtain ⟨S, _, _, _⟩ := hν
  let d := markedCut (S (show Seeds from fun _ => 0))
  exact marked_weak_of_finite hh hx Y p (fun N j => j = k N)
    (fun N j hj => hj.symm ▸ hk N) hf d ⟨Measure.dirac d, inferInstance⟩

private theorem completion_law_unique {a : Experiment} {h : ℝ}
    {μ ν : ProbabilityMeasure (TreeClass true)}
    (hμ : LawOf a (IsCompletion true h) μ) (hν : LawOf a (IsCompletion true h) ν) :
    μ = ν := by
  obtain ⟨F, _, hF, hmap⟩ := hμ
  obtain ⟨G, _, hG, hmap'⟩ := hν
  have he : F =ᵐ[a.measure] G :=
    (hF.and hG).mono fun _ hw => completion_relation_unique hw.1 hw.2
  exact Subtype.ext (hmap.symm.trans ((Measure.map_congr he).trans hmap'))

private theorem extend_root_sequence {N : ℕ → ℝ}
    (hinj : Function.Injective N) (k : ℕ → ℕ) (hk : ∀ j, 1 ≤ k j)
    (hsmall : Tendsto (fun j => (k j : ℝ) / N j) atTop (𝓝 0)) :
    ∃ K : ℝ → ℕ, (∀ j, K (N j) = k j) ∧ (∀ t, 1 ≤ K t) ∧
      Tendsto (fun t => (K t : ℝ) / t) atTop (𝓝 0) := by
  classical
  let K (t : ℝ) := if ht : ∃ j, N j = t then k ht.choose else 1
  have hK (j : ℕ) : K (N j) = k j := by
    have he : ∃ i, N i = N j := ⟨j, rfl⟩
    exact (dite_eq_left he).trans (congrArg k (hinj he.choose_spec))
  refine ⟨K, hK, fun t => ?_, ?_⟩
  · by_cases ht : ∃ j, N j = t
    · simpa only [K, dite_eq_left ht] using hk ht.choose
    · simp [K, ht]
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hsmall ε hε)
    let R := ((Finset.range J).image N).fold max 0 id
    have hR (j : ℕ) (hj : j < J) : N j ≤ R :=
      (Finset.le_fold_max _).2 (Or.inr ⟨N j, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩, le_rfl⟩)
    filter_upwards [eventually_gt_atTop R, Metric.tendsto_nhds.mp mesh_tendsto ε hε] with t ht hb
    by_cases he : ∃ j, N j = t
    · obtain ⟨j, rfl⟩ := he
      rw [hK]
      exact hJ j (le_of_not_gt fun hj => (not_le_of_gt ht) (hR j hj))
    · simpa only [K, dite_eq_right he, Nat.cast_one] using hb

private theorem leaf_survival_tail {m : ℕ} {Y : PMF ℕ} (hm : StandingHyp m Y)
    {N b : ℕ → ℝ} {l h : ℝ} (hN : Tendsto N atTop atTop) (hb : Tendsto b atTop (𝓝 l))
    (hh : Admissible (kappa m Y ^ 2 * l) h) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun q =>
      (cond (leafLaw m ⌊N q * h⌋₊ Y (criticalParameter m Y + b q / N q ^ 2))
        {a | 0 < vertexMass a []}).real {a | δ * N q < (vertexMass a [] : ℝ)}) atTop (𝓝 0) := by
  let p q := criticalParameter m Y + b q / N q ^ 2
  let μ q := leafLaw m ⌊N q * h⌋₊ Y (p q)
  let root (q : ℕ) (a : Leaves m ⌊N q * h⌋₊) := vertexMass a []
  have hmap (q : ℕ) : (cond (μ q) {a | 0 < root q a}).map (root q) =
      survivalRootMeasure m Y (p q) ⌊N q * h⌋₊ := by
    have hm' : Measurable (root q) := measurable_of_countable _
    unfold survivalRootMeasure
    rw [← vertexMass_root_law m _ ((by decide : 1 ≤ 2).trans hm.two_le) Y (p q)]
    ext A hA
    change ((cond (μ q) (root q ⁻¹' Ioi 0)).map (root q)) A =
      cond ((μ q).map (root q)) (Ioi 0) A
    rw [Measure.map_apply hm' hA, cond_apply (hm' measurableSet_Ioi), cond_apply measurableSet_Ioi,
      Measure.map_apply hm' measurableSet_Ioi, Measure.map_apply hm' (measurableSet_Ioi.inter hA),
      Set.preimage_inter]
  apply squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) _
    (critical_small_root_under_survival hm hN hb hh hδ)
  filter_upwards [hN.eventually (eventually_gt_atTop (0 : ℝ))] with q hq
  let A : Set ℕ := {k | δ ≤ (k : ℝ) / N q}
  let S := cond (μ q) {a | 0 < root q a}
  change (S {a | δ * N q < (root q a : ℝ)}).toReal ≤
    (survivalRootMeasure m Y (p q) ⌊N q * h⌋₊ A).toReal
  rw [← hmap q, Measure.map_apply (measurable_of_countable (root q)) (Set.to_countable A).measurableSet]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono
  intro a ha
  exact (le_div_iff₀ hq).mpr (le_of_lt ha)

/-- Under survival conditioning the marked completed trees converge to the continuum
completion started at zero. -/
theorem marked_survival_weak {m : ℕ} {Y : PMF ℕ} (hm : StandingHyp m Y)
    (lam : ℝ → ℝ) (l h : ℝ) (hl : Tendsto lam atTop (𝓝 l))
    (hh : Admissible (kappa m Y ^ 2 * l) h) :
    Weak (fun N => discrete m Y (criticalParameter m Y + lam N / N ^ 2) N h (0 < ·))
      (continuum (kappa m Y ^ 2 * l) h 0) (IsCompletion true h) := by
  let p (N : ℝ) := criticalParameter m Y + lam N / N ^ 2
  have hbase := marked_root_weak hm lam l h 0 hl hh le_rfl (fun _ => 1) (fun _ => le_rfl)
    (by simpa only [Nat.cast_one] using mesh_tendsto)
  obtain ⟨_, ν, _, hν, _⟩ := hbase
  obtain ⟨F, hF, hrel, hmap⟩ := hν
  let d := F (show Seeds from fun _ => 0)
  let μ (N : ℝ) := leafLaw m ⌊N * h⌋₊ Y (p N)
  let root (N : ℝ) (a : Leaves m ⌊N * h⌋₊) := vertexMass a []
  let obs (N : ℝ) := markedRow (m := m) (H := ⌊N * h⌋₊) h N d
  let surv (N : ℝ) := probMap (cond (μ N) {a | 0 < root N a}) (obs N)
    (measurable_of_countable _).aemeasurable ν
  let exactLaw (N : ℝ) (j : ℕ) := probMap (cond (μ N) {a | root N a = j}) (obs N)
    (measurable_of_countable _).aemeasurable ν
  have hms : 1 ≤ m := (by decide : 1 ≤ 2).trans hm.two_le
  have hpos : ∀ᶠ N in atTop, μ N {a | 0 < root N a} ≠ 0 := by
    apply eventually_iff_seq_eventually.mpr
    intro N hN
    filter_upwards [window_survival_eventually_pos hm hN (hl.comp hN) hh] with q hq
    intro he
    have hb := discrete_root_positive_probability m ⌊N q * h⌋₊ hms Y (p (N q))
    exact hq.ne' (hb.symm.trans (by simpa only [μ, root, ENNReal.toReal_zero] using congrArg ENNReal.toReal he))
  have hs : ∀ᶠ N in atTop, (surv N).toMeasure = (cond (μ N) {a | 0 < root N a}).map (obs N) :=
    hpos.mono fun N hN => probMap_eq _ _ (cond_isProbabilityMeasure hN)
  refine ⟨surv, ν, ?_, ⟨F, hF, hrel, hmap⟩, ?_⟩
  · filter_upwards [hs, eventually_gt_atTop (0 : ℝ)] with N hsN hN
    exact marked_row_law hh.1.le hN (fun _ hj => hj) d (surv N) hsN
  · apply tendsto_of_seq_tendsto
    intro N hN
    apply survival_conditioned_weak (fun q => μ (N q)) (fun q => root (N q))
      (fun _ => measurable_of_countable _) (fun q => obs (N q))
      (fun _ => measurable_of_countable _) hN (fun q j => exactLaw (N q) j)
      (fun q => surv (N q)) ν (hN.eventually hs)
      (fun δ hδ => leaf_survival_tail hm hN (hl.comp hN) hh hδ)
    intro k hk hsmall
    have he : ∀ᶠ q in atTop, (exactLaw (N q) (k q)).toMeasure =
        (cond (μ (N q)) {a | root (N q) a = k q}).map (obs (N q)) := by
      filter_upwards [window_LocalLimitFamily_and_root_positivity hm hN (hl.comp hN) hh
        le_rfl (Eventually.of_forall hk) hsmall] with q hq
      apply probMap_eq _ _
      apply cond_isProbabilityMeasure
      intro hz
      have hb := discrete_root_mass_probability m ⌊N q * h⌋₊ hms Y (p (N q)) (k q)
      exact hq.1.ne' (hb.symm.trans (by simpa only [μ, root, ENNReal.toReal_zero] using congrArg ENNReal.toReal hz))
    refine ⟨he, ?_⟩
    -- On an injective subsequence the indexed roots extend to a function of the real scale.
    apply tendsto_of_subseq_tendsto
    intro n hn
    obtain ⟨φ, hφ, hinj⟩ := strictMono_subseq_of_tendsto_atTop (hN.comp hn)
    let i := n ∘ φ
    have hi : Tendsto i atTop atTop := hn.comp hφ.tendsto_atTop
    obtain ⟨K, hK, hKpos, hKlim⟩ := extend_root_sequence
      hinj.injective (k ∘ i) (fun j => hk _) (hsmall.comp hi)
    obtain ⟨ρ, ν', hρ, hν', ht⟩ := marked_root_weak hm lam l h 0 hl hh le_rfl K hKpos hKlim
    rw [completion_law_unique hν' ⟨F, hF, hrel, hmap⟩] at ht
    refine ⟨φ, (ht.comp (hN.comp hi)).congr' ?_⟩
    filter_upwards [(hN.comp hi).eventually hρ, hi.eventually he,
      (hN.comp hi).eventually (eventually_gt_atTop (0 : ℝ))] with j hj hmj hNj
    have hKj : K (N (i j)) = k (i j) := hK j
    change LawOf (discrete m Y (p (N (i j))) (N (i j)) h (· = K (N (i j))))
      (IsCompletion true h) (ρ (N (i j))) at hj
    rw [hKj] at hj
    exact completion_law_unique hj
      (marked_row_law (E := (· = k (i j))) hh.1.le hNj (fun _ hr => hr.symm ▸ hk (i j)) d _ hmj)

end Observations

end DerridaRetaux.Genealogy
