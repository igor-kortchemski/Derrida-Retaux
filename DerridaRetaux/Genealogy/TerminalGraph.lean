module

public import DerridaRetaux.Genealogy.Terminal
public import DerridaRetaux.Genealogy.Chronology
public import DerridaRetaux.Genealogy.ClassMetric
public import DerridaRetaux.Genealogy.SkeletonOf
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Terminal incident graphs and truncation bounds

The closed graph of the signed continuum cell system is the closure of its incident edge
marks in the compact chronological completion. The continuum and grid truncation estimates
use the same ancestor comparison in the decorated class metric. The terminal probability
estimate uses weak convergence of the cutoff mass at each fixed cutoff.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace DerridaRetaux.Genealogy

/-- Largest atom, with zero for the empty counting measure. -/
def maxAtom (a : Atoms) : ℝ :=
  (List.map (fun y : ℝ≥0 => (y : ℝ)) a.points.sort).foldr max 0

private theorem foldr_max_bounds (l : List ℝ) (r : ℝ) :
    l.foldr max 0 ≤ r ↔ 0 ≤ r ∧ ∀ y ∈ l, y ≤ r := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldr_cons, max_le_iff, ih, List.mem_cons]
    aesop

theorem maxAtom_le_iff (a : Atoms) (r : ℝ) :
    maxAtom a ≤ r ↔ 0 ≤ r ∧ ∀ y ∈ a.points, (y : ℝ) ≤ r := by
  rw [maxAtom, foldr_max_bounds]
  change (0 ≤ r ∧ ∀ y ∈ List.map (fun z : ℝ≥0 => (z : ℝ)) a.points.sort, y ≤ r) ↔ _
  simp only [List.mem_map, Multiset.mem_sort]
  constructor
  · rintro ⟨hr, hy⟩
    exact ⟨hr, fun y h => hy _ ⟨y, h, rfl⟩⟩
  · rintro ⟨hr, hy⟩
    exact ⟨hr, fun _ ⟨y, h, he⟩ => he ▸ hy y h⟩

private theorem foldr_max_gap (l k : List ℝ≥0) (hlen : l.length = k.length) :
    let m := fun s : List ℝ≥0 => (List.map (fun y : ℝ≥0 => (y : ℝ)) s).foldr max 0
    |m l - m k| ≤ (l.zipWith dist k).foldr max 0 := by
  induction l generalizing k with
  | nil =>
    have : k = [] := List.length_eq_zero_iff.mp hlen.symm
    subst k
    simp
  | cons x l ih =>
    cases k with
    | nil => simp at hlen
    | cons y k =>
      have hi := ih k (by simpa only [List.length_cons, Nat.succ.injEq] using hlen)
      change |max (x : ℝ) ((List.map (fun y : ℝ≥0 => (y : ℝ)) l).foldr max 0) -
        max (y : ℝ) ((List.map (fun y : ℝ≥0 => (y : ℝ)) k).foldr max 0)| ≤
        max (dist x y) ((l.zipWith dist k).foldr max 0)
      exact (abs_max_sub_max_le_max _ _ _ _).trans
        (max_le_max (by rw [NNReal.dist_eq]) hi)

/-- The largest atom is continuous for the weak topology on finite counting measures. -/
theorem continuous_maxAtom : Continuous maxAtom := by
  rw [Metric.continuous_iff]
  intro a ε hε
  refine ⟨min 1 ε, lt_min zero_lt_one hε, fun b hb => ?_⟩
  rw [atomDist_eq_dist] at hb
  rw [Real.dist_eq]
  by_cases hc : b.points.card = a.points.card
  · have hgap := foldr_max_gap b.points.sort a.points.sort (by simpa using hc)
    dsimp at hgap
    rw [atomDist, ite_eq_left hc, List.foldl_eq_foldr] at hb
    have h : (b.points.sort.zipWith dist a.points.sort).foldr max 0 < min 1 ε :=
      (min_lt_iff.mp hb).resolve_left (not_lt_of_ge (min_le_left _ _))
    exact hgap.trans_lt (h.trans_le (min_le_right _ _))
  · rw [atomDist_eq_one_of_card_ne hc] at hb
    exact (not_lt_of_ge (min_le_left _ _) hb).elim

private theorem terminal_timeChange {T : ℝ} (hT : 0 ≤ T) (σ : Time T ≃o Time T) :
    σ ⟨T, hT, le_rfl⟩ = ⟨T, hT, le_rfl⟩ := by
  apply Subtype.ext
  apply le_antisymm (σ _).property.2
  have h : σ.symm ⟨T, hT, le_rfl⟩ ≤ (⟨T, hT, le_rfl⟩ : Time T) :=
    (σ.symm _).property.2
  have hh := σ.monotone h
  rw [σ.apply_symm_apply] at hh
  exact hh

private theorem terminal_eval_dist_le {T : ℝ} (hT : 0 ≤ T) (a b : MassPath T) :
    dist (a.value ⟨T, hT, le_rfl⟩) (b.value ⟨T, hT, le_rfl⟩) ≤ dist a b := by
  let t : Time T := ⟨T, hT, le_rfl⟩
  change dist (a.value t) (b.value t) ≤ j1 a b
  rw [atomDist_eq_dist]
  unfold j1
  apply le_ciInf
  intro σ
  have hb : BddAbove (range fun s => atomDist (a.value s) (b.value (σ s))) :=
    ⟨1, by rintro _ ⟨s, rfl⟩; exact atomDist_le_one _ _⟩
  have ht : σ t = t := terminal_timeChange hT σ
  have hle := le_ciSup hb t
  rw [ht] at hle
  exact hle.trans (le_max_right _ _)

/-- The largest atom at the right endpoint is continuous in the actual J₁ topology. -/
theorem maxAtom_continuous_fixed_terminal_time {T : ℝ} (hT : 0 ≤ T) :
    Continuous (fun a : MassPath T => maxAtom (a.value ⟨T, hT, le_rfl⟩)) :=
  continuous_maxAtom.comp (LipschitzWith.continuous (K := 1)
    (LipschitzWith.of_dist_le_mul fun a b => by simpa using terminal_eval_dist_le hT a b))

/-- A fixed-cut weak limit and an eventual deterministic growth bound imply the iterated
terminal-mark estimate. The probability spaces may vary with the discrete scale. -/
private theorem uniform_terminal_marks_of_growth
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ΩN : ℝ → Type*} [∀ N, MeasurableSpace (ΩN N)]
    (μN : ∀ N, Measure (ΩN N)) [∀ N, IsProbabilityMeasure (μN N)]
    {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (M : ℝ → Ω → ℝ) (MN U : ∀ N, ℝ → ΩN N → ℝ)
    (hzero : ∀ᵐ ω ∂μ, Tendsto (fun T => M T ω) (𝓝[<] h) (𝓝 0))
    (hbound : ∀ T ∈ Ico 0 h, ∀ᶠ N in atTop,
      ∀ᵐ ω ∂μN N, U N T ω ≤ MN N T ω + (h - T) + 1 / N)
    (hweak : ∀ T ∈ Ico 0 h, ∃ (νN : ℝ → ProbabilityMeasure ℝ)
      (ν : ProbabilityMeasure ℝ),
      (∀ᶠ N in atTop, AEMeasurable (MN N T) (μN N) ∧
        (νN N : Measure ℝ) = (μN N).map (MN N T)) ∧
      AEMeasurable (M T) μ ∧ (ν : Measure ℝ) = μ.map (M T) ∧ Tendsto νN atTop (𝓝 ν)) :
    Tendsto (fun T => limsup (fun N => μN N {ω | δ < U N T ω}) atTop)
      (𝓝[<] h) (𝓝 0) := by
  have htails : Tendsto (fun T => μ {ω | δ / 2 ≤ M T ω}) (𝓝[<] h) (𝓝 0) := by
    apply tendsto_iff_seq_tendsto.2
    intro t ht
    have htcut : ∀ᶠ n in atTop, t n ∈ Ico 0 h :=
      ht.eventually ((lt_mem_nhds hh).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (a := h) (s := Iio h))) |>.mono fun _ hn => ⟨hn.1.le, hn.2⟩
    let m (n : ℕ) (ω : Ω) := if t n ∈ Ico 0 h then M (t n) ω else 0
    have hm (n : ℕ) : AEMeasurable (m n) μ := by
      by_cases hn : t n ∈ Ico 0 h
      · obtain ⟨_, _, _, ha, _, _⟩ := hweak (t n) hn
        simpa only [m, ite_eq_left hn] using ha
      · simpa only [m, ite_eq_right hn] using (aemeasurable_const (b := (0 : ℝ)))
    let A (n : ℕ) := {ω | δ / 2 ≤ (hm n).mk (m n) ω}
    have heq : ∀ᵐ ω ∂μ, ∀ n, m n ω = (hm n).mk (m n) ω :=
      ae_all_iff.2 fun n => (hm n).ae_eq_mk
    have hlim : Tendsto (fun n => μ (A n)) atTop (𝓝 0) := by
      simpa using tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
        atTop (μ := μ) (As := A) (A := ∅) MeasurableSet.empty
        (fun n => measurableSet_le measurable_const (hm n).measurable_mk)
        (by
          filter_upwards [hzero, heq] with ω hz he
          filter_upwards [htcut, (hz.comp ht).eventually
            (gt_mem_nhds (show 0 < δ / 2 by positivity))] with n hn hsmall
          change M (t n) ω < δ / 2 at hsmall
          have h : m n ω < δ / 2 := by simpa only [m, ite_eq_left hn] using hsmall
          simp [A, ← he n, not_le.mpr h])
    apply hlim.congr'
    filter_upwards [htcut] with n hn
    apply measure_congr
    filter_upwards [(hm n).ae_eq_mk] with ω he
    have hh' : M (t n) ω = (hm n).mk (m n) ω := by
      simpa only [m, ite_eq_left hn] using he
    change (δ / 2 ≤ (hm n).mk (m n) ω) = (δ / 2 ≤ M (t n) ω)
    rw [hh']
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htails
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [(lt_mem_nhds hh).filter_mono nhdsWithin_le_nhds,
    (lt_mem_nhds (show h - δ / 4 < h by linarith)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (a := h) (s := Iio h)] with T hT hgap hTh
  have hcut : T ∈ Ico 0 h := ⟨hT.le, hTh⟩
  obtain ⟨νN, ν, hνN, hM, hν, hlim⟩ := hweak T hcut
  let C := Ici (δ / 2)
  have hmono : ∀ᶠ N in atTop, μN N {ω | δ < U N T ω} ≤ (νN N : Measure ℝ) C := by
    filter_upwards [hbound T hcut, hνN, eventually_ge_atTop (4 / δ)] with N hb hn hN
    have hp : 0 < N := (by positivity : 0 < 4 / δ).trans_le hN
    have he : 1 / N ≤ δ / 4 := by
      rw [div_le_iff₀ hp]
      have := (div_le_iff₀ hδ).mp hN
      nlinarith
    rw [hn.2, Measure.map_apply_of_aemeasurable hn.1 isClosed_Ici.measurableSet]
    apply measure_mono_ae
    filter_upwards [hb] with ω hw hlarge
    change δ < U N T ω at hlarge
    change δ / 2 ≤ MN N T ω
    linarith
  calc
    _ ≤ limsup (fun N => (νN N : Measure ℝ) C) atTop := limsup_le_limsup hmono
    _ ≤ (ν : Measure ℝ) C := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim isClosed_Ici
    _ = _ := by rw [hν, Measure.map_apply_of_aemeasurable hM isClosed_Ici.measurableSet]; rfl

open DerridaRetaux

private theorem red_mass_le_ancestor {m H : ℕ} {a : Leaves m H} {v : Word} :
    ∀ {u : Word}, v <:+ u → Red a u →
      vertexMass a u ≤ vertexMass a v + (u.length - v.length) := by
  intro u
  induction u with
  | nil =>
    intro hv _
    have : v = [] := List.suffix_nil.mp hv
    subst v
    simp
  | cons i u ih =>
    intro hv hu
    rcases List.suffix_cons_iff.mp hv with rfl | hv
    · simp
    have hp := Red.of_suffix (List.suffix_cons i u) hu
    have hd : u.length < H := by simpa using hu.1
    have hi := hu.2.1 i (List.mem_cons_self ..)
    have hc := childMass_le_parent_add_one hp hd ⟨i, hi⟩
    have hprev := ih hv hp
    have hl := hv.length_le
    change vertexMass a (i :: u) ≤ vertexMass a v + (u.length + 1 - v.length)
    change vertexMass a (i :: u) ≤ vertexMass a u + 1 at hc
    omega

/-- Maximum of the physical grid masses at the observed red slice. -/
def discreteMaximumMass {m H : ℕ} (a : Leaves m H) (N t : ℝ) : ℝ :=
  maxAtom ⟨(redSet a ⌊N * t⌋₊).val.map fun u => ((vertexMass a u : ℝ) / N).toNNReal⟩

theorem discreteMaximumMass_eq_population {m H : ℕ} {a : Leaves m H} {N T t : ℝ}
    (S : Skeleton T) (hs : S.data = truncate (discreteCells N a) T) (hN : 0 < N)
    (ht : t ∈ Icc 0 T) (hH : ⌊N * T⌋₊ ≤ H) :
    discreteMaximumMass a N t = maxAtom (population ⟨discreteCells N a, some N⟩ S t) := by
  rw [discrete_skeleton_reconstruction S hs hN ht hH]
  rfl

private theorem discreteMaximumMass_le_iff {m H : ℕ} {a : Leaves m H} {N t r : ℝ}
    (hN : 0 < N) :
    discreteMaximumMass a N t ≤ r ↔
      0 ≤ r ∧ ∀ u ∈ redSet a ⌊N * t⌋₊, (vertexMass a u : ℝ) / N ≤ r := by
  unfold discreteMaximumMass
  rw [maxAtom_le_iff]
  simp only [Multiset.mem_map, Finset.mem_val]
  constructor
  · rintro ⟨hr, hm⟩
    exact ⟨hr, fun u hu => by
      simpa only [Real.coe_toNNReal _ (div_nonneg (Nat.cast_nonneg _) hN.le)]
        using hm _ ⟨u, hu, rfl⟩⟩
  · rintro ⟨hr, hm⟩
    refine ⟨hr, ?_⟩
    rintro y ⟨u, hu, rfl⟩
    simpa only [Real.coe_toNNReal _ (div_nonneg (Nat.cast_nonneg _) hN.le)] using hm u hu

private theorem floor_cut_gap {N T h : ℝ} (hN : 0 < N) (hT : 0 ≤ T) (hTh : T ≤ h) :
    (⌊N * h⌋₊ : ℝ) / N - (⌊N * T⌋₊ : ℝ) / N ≤ h - T + 1 / N := by
  have ht := grid_error_le (a := ⟨fun _ => none, some N⟩) (t := T) rfl hN hT
  change |(⌊N * T⌋₊ : ℝ) / N - T| ≤ 1 / N at ht
  have hh := (grid_birth_le hN (hT.trans hTh) ⌊N * h⌋₊).2 le_rfl
  linarith [(abs_le.mp ht).1]

/-- The supremum of the largest grid mass on the terminal interval is bounded by the mass
at the fixed cutoff plus the duration and one mesh step. -/
theorem discrete_terminal_sup_bound {m : ℕ} {N T h : ℝ} (hN : 0 < N) (hT : 0 ≤ T)
    (hh : 0 ≤ h) (hcut : T ≤ (⌊N * h⌋₊ : ℝ) / N) (a : Leaves m ⌊N * h⌋₊) :
    sSup (discreteMaximumMass a N '' Icc T ((⌊N * h⌋₊ : ℝ) / N)) ≤
      discreteMaximumMass a N T + (h - T) + 1 / N := by
  have hTh : T ≤ h := hcut.trans ((grid_birth_le hN hh _).2 le_rfl)
  apply csSup_le ((nonempty_Icc.mpr hcut).image _)
  rintro _ ⟨s, hs, rfl⟩
  have hMN := (discreteMaximumMass_le_iff hN).1
    (le_rfl : discreteMaximumMass a N T ≤ discreteMaximumMass a N T)
  apply (discreteMaximumMass_le_iff hN).2
  refine ⟨by linarith [hMN.1, div_pos zero_lt_one hN], ?_⟩
  intro u hu
  obtain ⟨hd, hr⟩ := mem_redSet.mp hu
  have hle : ⌊N * T⌋₊ ≤ u.length := hd ▸ Nat.floor_mono (mul_le_mul_of_nonneg_left hs.1 hN.le)
  let v := u.drop (u.length - ⌊N * T⌋₊)
  have hv : v <:+ u := List.drop_suffix _ _
  have hvl : v.length = ⌊N * T⌋₊ := by simp [v]; omega
  have hm := hMN.2 v (mem_redSet.mpr ⟨hvl, Red.of_suffix hv hr⟩)
  have hmass : (vertexMass a u : ℝ) / N ≤ (vertexMass a v : ℝ) / N +
      (u.length : ℝ) / N - (v.length : ℝ) / N := by
    have he := Nat.cast_le (α := ℝ).2 (red_mass_le_ancestor hv hr)
    rw [Nat.cast_add, Nat.cast_sub hv.length_le] at he
    rw [← add_div, ← sub_div, div_le_div_iff_of_pos_right hN]
    linarith
  have htop : (u.length : ℝ) / N ≤ (⌊N * h⌋₊ : ℝ) / N :=
    div_le_div_of_nonneg_right (Nat.cast_le.2 hr.1) hN.le
  rw [hvl] at hmass
  linarith [floor_cut_gap hN hT hTh]

private theorem marked_bound_of_graph_matches {A B : Rep} (g : B.X → A.X)
    (hg : Isometry g) (hr : g B.root = A.root) {r : ℝ} (hr₀ : 0 ≤ r)
    (hsub : ∀ z ∈ B.graph, (g z.1, z.2) ∈ A.graph)
    {G : Set (A.X × ℝ≥0)} (hG : A.graph ⊆ closure G)
    (hm : ∀ z ∈ G, ∃ w ∈ B.graph, dist z.1 (g w.1) + dist z.2 w.2 ≤ r) :
    classDist (Quot.mk (Same true) A) (Quot.mk (Same true) B) ≤ r := by
  let : CompactSpace B.graph := isCompact_iff_compactSpace.mp B.compact_graph
  let F : Set ((A.X × ℝ≥0) × B.graph) :=
    {p | dist p.1.1 (g p.2.val.1) + dist p.1.2 p.2.val.2 ≤ r}
  have hF : IsClosed F := by
    apply isClosed_le _ continuous_const
    exact (continuous_fst.fst.dist
      (hg.continuous.comp (continuous_subtype_val.comp continuous_snd).fst)).add
      (continuous_fst.snd.dist (continuous_subtype_val.comp continuous_snd).snd)
  have hmatch (z : A.graph) : ∃ w : B.graph,
      dist z.val.1 (g w.val.1) + dist z.val.2 w.val.2 ≤ r := by
    have hs : G ⊆ Prod.fst '' F := by
      intro p hp
      obtain ⟨w, hw, hle⟩ := hm p hp
      exact ⟨(p, ⟨w, hw⟩), hle, rfl⟩
    obtain ⟨⟨p, w⟩, hw, hp⟩ :=
      closure_minimal hs (isClosedMap_fst_of_compactSpace _ hF) (hG z.property)
    exact ⟨w, hp ▸ hw⟩
  refine (classDist_le_commonCost (isometry_id (α := A.X)) hg).trans
    ((commonCost_le_iff continuous_id hg.continuous).2 ⟨?_, ⟨?_, ?_⟩, fun _ => ⟨?_, ?_⟩⟩)
  · simpa [hr] using hr₀
  · intro p
    obtain ⟨y, hy⟩ := A.covers p
    obtain ⟨w, hw⟩ := hmatch ⟨(p, y), hy⟩
    exact ⟨w.val.1, (le_add_of_nonneg_right dist_nonneg).trans hw⟩
  · intro q
    exact ⟨g q, by simpa using hr₀⟩
  · exact hmatch
  · intro w
    refine ⟨⟨(g w.val.1, w.val.2), hsub _ w.property⟩, ?_⟩
    simpa using hr₀

private theorem commonAncestor_eq_of_suffix {u v : Word} (hu : u <:+ v) :
    commonAncestor u v = u := by
  have h1 := (suffix_commonAncestor (commonAncestor u v) u v).mp (List.suffix_refl _)
  have h2 := (suffix_commonAncestor u u v).mpr ⟨List.suffix_refl _, hu⟩
  exact h1.1.eq_of_length (le_antisymm h1.1.length_le h2.length_le)

/-- For a red-root array the full marked tree and its closed grid cut have decorated distance
at most the largest cutoff mass plus twice the remaining height and two mesh steps. -/
theorem discrete_marked_truncation_bound {m : ℕ} {N T h : ℝ}
    (hN : 0 < N) (hT : 0 ≤ T) (hTh : T ≤ h)
    {a : Leaves m ⌊N * h⌋₊} (hr : Red a []) :
    let S := discreteSkeletonOf hT hN hr
    let F := discreteSkeletonOf (hT.trans hTh) hN hr
    classDist
      (Quot.mk (Same true) (discreteRep F (discreteSkeletonOf_data _ _ _) (hT.trans hTh) hN))
      (Quot.mk (Same true) (discreteRep S (discreteSkeletonOf_data _ _ _) hT hN)) ≤
      discreteMaximumMass a N T + 2 * (h - T) + 2 / N := by
  dsimp only
  let hh := hT.trans hTh
  let S := discreteSkeletonOf hT hN hr
  let F := discreteSkeletonOf hh hN hr
  let hs := discreteSkeletonOf_data hT hN hr
  let hf := discreteSkeletonOf_data hh hN hr
  let A := discreteRep F hf hh hN
  let B := discreteRep S hs hT hN
  let j := ⌊N * T⌋₊
  have hj : j ≤ ⌊N * h⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_left hTh hN.le)
  let P : RedEdgePoint N h a → A.X := fun p => Chronology.project (discreteEdgePoint F hf hh hN p)
  let Q : RedEdgePoint N T a → B.X := fun p => Chronology.project (discreteEdgePoint S hs hT hN p)
  let inc : RedEdgePoint N T a → RedEdgePoint N h a :=
    fun p => ⟨p.val, p.property.1, p.property.2.1.trans hj, p.property.2.2⟩
  let z (w : Word × ℝ) := (vertexMass a w.1 : ℝ) / N - ((w.1.length : ℝ) / N - w.2)
  let D (p q : Word × ℝ) :=
    p.2 + q.2 - 2 * min (min p.2 q.2) (((commonAncestor p.1 q.1).length : ℝ) / N)
  obtain ⟨_, hPD, hPG⟩ := discrete_chronology_reconstruction F hf hh hN le_rfl
  obtain ⟨hQ, hQD, hQG⟩ := discrete_chronology_reconstruction S hs hT hN hj
  change ∀ p q, dist (P p) (P q) = D p.val q.val at hPD
  change ∀ p q, dist (Q p) (Q q) = D p.val q.val at hQD
  change Function.Surjective Q at hQ
  change B.graph = {w | ∃ p : RedEdgePoint N T a, Q p = w.1 ∧ z p.val = w.2.val} at hQG
  change A.graph = {w | ∃ p : RedEdgePoint N h a, P p = w.1 ∧ z p.val = w.2.val} at hPG
  let g : B.X → A.X := P ∘ inc ∘ Function.surjInv hQ
  have hgQ (p : RedEdgePoint N T a) : g (Q p) = P (inc p) := by
    apply eq_of_dist_eq_zero
    rw [show dist (g (Q p)) (P (inc p)) = dist (Q (Function.surjInv hQ (Q p))) (Q p) by
      rw [show g (Q p) = P (inc (Function.surjInv hQ (Q p))) from rfl, hPD, hQD]]
    rw [Function.rightInverse_surjInv hQ _, dist_self]
  have hg : Isometry g := by
    apply Isometry.of_dist_eq
    intro x y
    obtain ⟨p, rfl⟩ := hQ x
    obtain ⟨q, rfl⟩ := hQ y
    rw [hgQ, hgQ, hPD, hQD]
  obtain ⟨e, he, heQ⟩ := discrete_reconstruction_root S hs hT hN hr
  obtain ⟨e', he', heP⟩ := discrete_reconstruction_root F hf hh hN hr
  have hroot : g B.root = A.root := by
    change Q e = B.root at heQ
    change P e' = A.root at heP
    rw [← heQ, hgQ, ← heP]
    exact congrArg P (Subtype.ext (he.trans he'.symm))
  have hsub (w : B.X × ℝ≥0) (hw : w ∈ B.graph) : (g w.1, w.2) ∈ A.graph := by
    rw [hQG] at hw
    obtain ⟨p, hp, hm⟩ := hw
    rw [hPG]
    exact ⟨inc p, (hgQ p).symm.trans (congrArg g hp), hm⟩
  have hMN := (discreteMaximumMass_le_iff hN).1
    (le_rfl : discreteMaximumMass a N T ≤ discreteMaximumMass a N T)
  have hR : 0 ≤ discreteMaximumMass a N T + 2 * (h - T) + 2 / N := by
    linarith [hMN.1, div_pos (by norm_num : (0 : ℝ) < 2) hN]
  change classDist (Quot.mk (Same true) A) (Quot.mk (Same true) B) ≤ _
  apply marked_bound_of_graph_matches g hg hroot hR hsub subset_closure
  intro w hw
  rw [hPG] at hw
  obtain ⟨p, hp, hm⟩ := hw
  by_cases hdep : p.val.1.length ≤ j
  · let q : RedEdgePoint N T a := ⟨p.val, p.property.1, hdep, p.property.2.2⟩
    refine ⟨(Q q, w.2), ?_, ?_⟩
    · rw [hQG]
      exact ⟨q, rfl, hm⟩
    · rw [hgQ, ← hp]
      have heq : inc q = p := Subtype.ext rfl
      simpa [heq] using hR
  · let u := p.val.1
    change ¬ u.length ≤ j at hdep
    let v := u.drop (u.length - j)
    have hv : v <:+ u := List.drop_suffix _ _
    have hd : v.length = j := by simp [v]; omega
    have hvr := Red.of_suffix hv p.property.1
    let q : RedEdgePoint N T a := ⟨(v, (j : ℝ) / N), hvr, hd.le,
      by rw [hd]; exact div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le ..)) hN.le,
      by rw [hd]⟩
    let b : ℝ≥0 := ⟨(vertexMass a v : ℝ) / N, div_nonneg (Nat.cast_nonneg _) hN.le⟩
    refine ⟨(Q q, b), ?_, ?_⟩
    · rw [hQG]
      refine ⟨q, rfl, ?_⟩
      change (vertexMass a v : ℝ) / N - ((v.length : ℝ) / N - (j : ℝ) / N) = _
      rw [hd, sub_self, sub_zero]
    have hlow : (j : ℝ) / N ≤ p.val.2 :=
      (div_le_div_of_nonneg_right (Nat.cast_le.2 (show j ≤ u.length - 1 by omega)) hN.le).trans
        p.property.2.2.1
    have htop : p.val.2 ≤ (⌊N * h⌋₊ : ℝ) / N :=
      p.property.2.2.2.trans (div_le_div_of_nonneg_right (Nat.cast_le.2 p.property.2.1) hN.le)
    have hspace : dist w.1 (g (Q q)) = p.val.2 - (j : ℝ) / N := by
      rw [hgQ, ← hp, dist_comm, hPD]
      change (j : ℝ) / N + p.val.2 - 2 * min (min ((j : ℝ) / N) p.val.2)
        (((commonAncestor v u).length : ℝ) / N) = _
      rw [commonAncestor_eq_of_suffix hv, hd, min_eq_left hlow, min_self]
      ring
    have hmass := Nat.cast_le (α := ℝ).2 (red_mass_le_ancestor hv p.property.1)
    rw [Nat.cast_add, Nat.cast_sub hv.length_le] at hmass
    have hmark : (w.2 : ℝ) ≤ (b : ℝ) + (p.val.2 - (j : ℝ) / N) := by
      have hscaled := div_le_div_of_nonneg_right hmass hN.le
      rw [add_div, sub_div, hd] at hscaled
      change (vertexMass a u : ℝ) / N - ((u.length : ℝ) / N - p.val.2) =
        (w.2 : ℝ) at hm
      change (w.2 : ℝ) ≤ (vertexMass a v : ℝ) / N + (p.val.2 - (j : ℝ) / N)
      linarith
    have hb := hMN.2 v (mem_redSet.mpr ⟨hd, hvr⟩)
    have hgap := floor_cut_gap hN hT hTh
    change (⌊N * h⌋₊ : ℝ) / N - (j : ℝ) / N ≤ h - T + 1 / N at hgap
    rw [hspace, NNReal.dist_eq]
    have hmarkGap : |(w.2 : ℝ) - b| ≤ max (b : ℝ) (p.val.2 - (j : ℝ) / N) := by
      apply abs_le.mpr
      constructor
      · linarith [NNReal.coe_nonneg w.2, le_max_left (b : ℝ) (p.val.2 - (j : ℝ) / N)]
      · linarith [le_max_right (b : ℝ) (p.val.2 - (j : ℝ) / N)]
    have hmax : max (b : ℝ) (p.val.2 - (j : ℝ) / N) ≤
        discreteMaximumMass a N T + (h - T) + 1 / N := by
      have hb' : (b : ℝ) ≤ discreteMaximumMass a N T := hb
      exact max_le (by linarith [div_pos zero_lt_one hN]) (by linarith [hMN.1])
    linarith [hmarkGap.trans hmax, show 2 / N = 2 * (1 / N) by ring]


section Continuum

open TransferProfile

private structure TerminalCells (C : Cells) (h x : ℝ) : Prop where
  root : ∃ v, C [] = some v ∧ v.birth = 0
  valid : ∀ {u v}, C u = some v → 0 ≤ v.birth ∧ 0 ≤ v.mass ∧ v.mass ≤ x + v.birth
  divides : ∀ {u v}, C u = some v → ∃ t, v.division = some t ∧ v.birth < t ∧ t < h
  child : ∀ {i u v}, C (i :: u) = some v →
    ∃ w, C u = some w ∧ w.division = some v.birth ∧ v.mass ≤ w.mass + v.birth - w.birth
  finite : ∀ T ∈ Ico 0 h, (bornLabels C T).Finite

private theorem ae_terminalCells {c h x : ℝ} (hc : Admissible c h) (hx : 0 ≤ x) :
    ∀ᵐ ω ∂seedMeasure, TerminalCells (limitCells c h x ω) h x := by
  filter_upwards [ae_interior_seeds, terminal_behaviour_limitCells hc hx,
    ae_limitCells_finite_births hc hx] with ω hs hd hf
  let C := limitCells c h x ω
  have he (u : Word) := generalCells_eq_limitCells hc hx (ω, ω) (fun w b => hs (w, b)) u
  have hv {u v} (hu : C u = some v) :=
    generalCells_valid hc.1 hx (profile c) (ω, ω) u v ((he u).trans hu)
  refine ⟨⟨_, rfl, rfl⟩, ?_, ?_, ?_, hf⟩
  · intro u v hu
    exact ⟨(hv hu).1, (hv hu).2.2.1,
      generalCells_birth_mass_le hc.1 hx (profile c) (ω, ω) u v ((he u).trans hu)⟩
  · intro u v hu
    obtain ⟨t, ht, heq⟩ := hd.1 u v hu
    exact ⟨t, heq, generalCells_division_gt_birth (transferProfile_signed hc) hx (ω, ω)
      (fun w => (hs (w, false)).1) u v t ((he u).trans hu) heq, ht⟩
  · intro i u v hu
    change limitCells c h x ω (i :: u) = some v at hu
    simp only [limitCells] at hu
    by_cases hi : 2 ≤ i
    · simp [hi] at hu
    cases hw : C u with
    | none =>
      change limitCells c h x ω u = none at hw
      simp [hi, hw] at hu
    | some w =>
      change limitCells c h x ω u = some w at hw
      obtain ⟨t, hth, hdiv⟩ := hd.1 u w hw
      simp [hi, hw, hdiv] at hu
      subst v
      have hmass : 0 ≤ w.mass + t - w.birth := by
        linarith [(hv hw).2.2.1, ((hv hw).2.2.2 t hdiv).1]
      refine ⟨w, hw, hdiv, ?_⟩
      change (if i = 0 then _ else _) ≤ w.mass + t - w.birth
      split
      · exact mul_le_of_le_one_left hmass (ω (u, true)).property.2
      · apply mul_le_of_le_one_left hmass
        linarith [(ω (u, true)).property.1]

variable {C : Cells} {h x : ℝ}
local notation "sample" => SampleTree.mk C none

private theorem TerminalCells.edge {u v} (d : TerminalCells C h x) (hv : C u = some v) :
    lower h sample u = v.birth ∧
      ∃ t, v.division = some t ∧ upper h sample u = t ∧ v.birth < t ∧ t < h := by
  obtain ⟨t, ht, hbt, hth⟩ := d.divides hv
  have hlow : lower h sample u = v.birth := by
    cases u with
    | nil =>
      obtain ⟨w, hw, hb⟩ := d.root
      rw [hv] at hw
      injection hw with he
      subst w
      exact hb.symm
    | cons i u =>
      obtain ⟨w, hw, hτ, _⟩ := d.child hv
      change upper h sample u = _
      simp [upper, cell, hw, hτ]
  exact ⟨hlow, t, ht, by simp [upper, cell, hv, ht], hbt, hth⟩

private theorem TerminalCells.upper_mono (d : TerminalCells C h x) {v : Word} :
    ∀ {u w}, C u = some w → v <:+ u →
      (C v).isSome ∧ upper h sample v ≤ upper h sample u := by
  intro u
  induction u with
  | nil =>
    intro w hw hs
    have : v = [] := List.suffix_nil.mp hs
    subst v
    simp [hw]
  | cons i u ih =>
    intro w hw hs
    rcases List.suffix_cons_iff.mp hs with rfl | hs
    · simp [hw]
    obtain ⟨z, hz, hdiv, _⟩ := d.child hw
    have he : upper h sample u = w.birth := by simp [upper, cell, hz, hdiv]
    obtain ⟨_, t, _, ht, hbt, _⟩ := d.edge hw
    exact ⟨(ih hz hs).1, (ih hz hs).2.trans (by rw [he, ht]; exact hbt.le)⟩

private theorem TerminalCells.dist_formula (d : TerminalCells C h x)
    (p q : SegmentPoint h sample) :
    chronoDist p q = p.val.2 + q.val.2 - 2 * min (min p.val.2 q.val.2)
      (upper h sample (commonAncestor p.val.1 q.val.1)) := by
  let w := commonAncestor p.val.1 q.val.1
  have hw := (suffix_commonAncestor w p.val.1 q.val.1).mp (List.suffix_refl w)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp p.property.1
  change C p.val.1 = some v at hv
  have hs := (d.upper_mono hv hw.1).1
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hs
  have hSup : sSup {e | ∃ u : Word, u <:+ p.val.1 ∧ u <:+ q.val.1 ∧
      e = upper h sample u} = upper h sample w := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨w, hw.1, hw.2, rfl⟩, ?_⟩
    rintro _ ⟨u, h₁, h₂, rfl⟩
    exact (d.upper_mono hz ((suffix_commonAncestor _ _ _).mpr ⟨h₁, h₂⟩)).2
  change p.val.2 + q.val.2 - 2 * min (min p.val.2 q.val.2)
    (sSup {e | ∃ u : Word, u <:+ p.val.1 ∧ u <:+ q.val.1 ∧ e = upper h sample u}) = _
  rw [hSup]

private theorem TerminalCells.incident_bounds (d : TerminalCells C h x)
    (p : SegmentPoint h sample) : 0 ≤ incidentMark p ∧ incidentMark p ≤ x + h := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp p.property.1
  change C p.val.1 = some v at hv
  have hh : p.val.2 < h := p.property.2.2.resolve_left (by change ¬ (none : Option ℝ).isSome; decide)
  have hl := p.property.2.1.1
  rw [(d.edge hv).1] at hl
  change 0 ≤ (cell C p.val.1).mass + p.val.2 - (cell C p.val.1).birth ∧ _
  simp only [incidentMark, cell, hv, Option.getD_some]
  exact ⟨by linarith [(d.valid hv).2.1], by linarith [(d.valid hv).2.2]⟩

private theorem TerminalCells.living_le_max (d : TerminalCells C h x)
    {u v s} (hv : C u = some v) (hs : alive v s) :
    v.mass + s - v.birth ≤ maximumLivingMass C s := by
  apply le_csSup
  · refine ⟨max 0 (x + s), ?_⟩
    rintro z hz
    rcases mem_insert_iff.mp hz with rfl | ⟨w, a, ha, _, rfl⟩
    · exact le_max_left _ _
    · exact (show a.mass + s - a.birth ≤ x + s by linarith [(d.valid ha).2.2]).trans
        (le_max_right _ _)
  · exact mem_insert_of_mem _ ⟨u, v, hv, hs, rfl⟩

private theorem TerminalCells.max_nonneg (d : TerminalCells C h x) (s : ℝ) :
    0 ≤ maximumLivingMass C s := by
  apply le_csSup
  · refine ⟨max 0 (x + s), ?_⟩
    rintro z hz
    rcases mem_insert_iff.mp hz with rfl | ⟨w, a, ha, _, rfl⟩
    · exact le_max_left _ _
    · exact (show a.mass + s - a.birth ≤ x + s by linarith [(d.valid ha).2.2]).trans
        (le_max_right _ _)
  · exact mem_insert _ _

/-- The incident graph before closure in a realization of the continuum chronological distance. -/
def interiorIncidentGraph {X : Type*} (f : SegmentPoint h sample → X) : Set (X × ℝ≥0) :=
  {z | ∃ p, f p = z.1 ∧ incidentMark p = (z.2 : ℝ)}

private theorem TerminalCells.height_eq (d : TerminalCells C h x)
    {A : Rep} {f : SegmentPoint h sample → A.X}
    (hf : ∀ p q, dist (f p) (f q) = chronoDist p q)
    {e : SegmentPoint h sample} (he : e.val = ([], 0)) (hr : f e = A.root)
    (p : SegmentPoint h sample) : dist A.root (f p) = p.val.2 := by
  have hp := p.property.2.1.1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp p.property.1
  change C p.val.1 = some v at hv
  rw [(d.edge hv).1] at hp
  have hnn := (d.valid hv).1.trans hp
  obtain ⟨z, hz, hb⟩ := d.root
  obtain ⟨_, t, _, ht, hbt, _⟩ := d.edge hz
  rw [← hr, hf, d.dist_formula]
  change e.val.2 + p.val.2 - 2 * min (min e.val.2 p.val.2)
    (upper h sample (commonAncestor e.val.1 p.val.1)) = _
  rw [he, commonAncestor_eq_of_suffix List.nil_suffix, ht]
  simp [min_eq_left hnn, min_eq_left (show 0 ≤ t by linarith)]


private theorem TerminalCells.height_lt (p : SegmentPoint h sample) :
    p.val.2 < h :=
  p.property.2.2.resolve_left (by change ¬ (none : Option ℝ).isSome; decide)

private theorem TerminalCells.slice_compact (d : TerminalCells C h x)
    {A : Rep} {f : SegmentPoint h sample → A.X}
    (hf : ∀ p q, dist (f p) (f q) = chronoDist p q)
    {T : ℝ} (hT : T ∈ Ico 0 h) :
    IsCompact {z ∈ interiorIncidentGraph f | ∃ p : SegmentPoint h sample,
      f p = z.1 ∧ incidentMark p = (z.2 : ℝ) ∧ p.val.2 ≤ T} := by
  let E (u : Word) := {z : A.X × ℝ≥0 | ∃ p : SegmentPoint h sample,
    p.val.1 = u ∧ f p = z.1 ∧ incidentMark p = (z.2 : ℝ) ∧ p.val.2 ≤ T}
  have hE (u : Word) (hu : u ∈ bornLabels C T) : IsCompact (E u) := by
    obtain ⟨v, hv, hb⟩ := hu
    obtain ⟨hl, t, hdiv, he, hbt, hth⟩ := d.edge hv
    let J := Icc v.birth (min t T)
    let p (r : J) : SegmentPoint h sample := ⟨(u, r.val),
      Option.isSome_iff_exists.mpr ⟨v, hv⟩,
      ⟨hl.symm ▸ r.property.1, he.symm ▸ r.property.2.trans (min_le_left _ _)⟩,
      Or.inr (r.property.2.trans_lt ((min_le_left _ _).trans_lt hth))⟩
    let g (r : J) : A.X × ℝ≥0 := (f (p r), (v.mass + r.val - v.birth).toNNReal)
    have hg₁ : Isometry (fun r : J => f (p r)) := by
      apply Isometry.of_dist_eq
      intro r s
      rw [hf, d.dist_formula]
      change r.val + s.val - 2 * min (min r.val s.val)
        (upper h sample (commonAncestor u u)) = dist r.val s.val
      rw [commonAncestor_eq_of_suffix (List.suffix_refl u), he,
        min_eq_left ((min_le_left _ _).trans (r.property.2.trans (min_le_left _ _))),
        Real.dist_eq]
      rcases le_total r.val s.val with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
        ring
    have hg : Continuous g := hg₁.continuous.prodMk (continuous_real_toNNReal.comp
      ((continuous_const.add continuous_subtype_val).sub continuous_const))
    have eqmark (r : J) : incidentMark (p r) = (g r).2.val := by
      have hn : 0 ≤ v.mass + r.val - v.birth := by linarith [(d.valid hv).2.1, r.property.1]
      change (cell C u).mass + r.val - (cell C u).birth = _
      rw [cell, hv, Option.getD_some]
      exact (Real.coe_toNNReal _ hn).symm
    have hEq : E u = range g := by
      ext z
      constructor
      · rintro ⟨q, hqu, hqz, hqm, hqT⟩
        have hq := q.property.2.1
        change lower h sample q.val.1 ≤ q.val.2 ∧ q.val.2 ≤ upper h sample q.val.1 at hq
        rw [hqu, hl, he] at hq
        let r : J := ⟨q.val.2, hq.1, le_min hq.2 hqT⟩
        have hpq : p r = q := Subtype.ext (Prod.ext hqu.symm rfl)
        exact ⟨r, Prod.ext ((congrArg f hpq).trans hqz)
          (NNReal.eq ((eqmark r).symm.trans ((congrArg incidentMark hpq).trans hqm)))⟩
      · rintro ⟨r, rfl⟩
        exact ⟨p r, rfl, rfl, eqmark r, r.property.2.trans (min_le_right _ _)⟩
    rw [hEq]
    let : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
    exact isCompact_range hg
  have hEq : {z ∈ interiorIncidentGraph f | ∃ p : SegmentPoint h sample,
      f p = z.1 ∧ incidentMark p = (z.2 : ℝ) ∧ p.val.2 ≤ T} =
      ⋃ u ∈ bornLabels C T, E u := by
    ext z
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨_, p, hp, hm, hpt⟩
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp p.property.1
      change C p.val.1 = some v at hv
      have hl := p.property.2.1.1
      rw [(d.edge hv).1] at hl
      exact ⟨p.val.1, ⟨v, hv, hl.trans hpt⟩, p, rfl, hp, hm, hpt⟩
    · rintro ⟨_, _, p, _, hp, hm, hpt⟩
      exact ⟨⟨p, hp, hm⟩, p, hp, hm, hpt⟩
  rw [hEq]
  exact (d.finite T hT).isCompact_biUnion hE

private theorem TerminalCells.graph_compact (d : TerminalCells C h x)
    {A : Rep} (f : SegmentPoint h sample → A.X) :
    IsCompact (closure (interiorIncidentGraph f)) := by
  refine (isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ≥0)) (b := (x + h).toNNReal))).of_isClosed_subset
    isClosed_closure (closure_minimal ?_ (isClosed_univ.prod isClosed_Icc))
  rintro z ⟨p, _, hm⟩
  refine ⟨mem_univ _, zero_le, ?_⟩
  change (z.2 : ℝ) ≤ ((x + h).toNNReal : ℝ)
  rw [← hm]
  exact (d.incident_bounds p).2.trans (Real.le_coe_toNNReal _)

private theorem TerminalCells.graph_covers (d : TerminalCells C h x)
    {A : Rep} {f : SegmentPoint h sample → A.X} (hf : DenseRange f) :
    ∀ a : A.X, ∃ y, (a, y) ∈ closure (interiorIncidentGraph f) := by
  intro a
  have hclosed := ((d.graph_compact f).image continuous_fst).isClosed
  have hsub : range f ⊆ Prod.fst '' closure (interiorIncidentGraph f) := by
    rintro _ ⟨p, rfl⟩
    let y : ℝ≥0 := ⟨incidentMark p, (d.incident_bounds p).1⟩
    exact ⟨(f p, y), subset_closure ⟨p, rfl, rfl⟩, rfl⟩
  obtain ⟨⟨k, y⟩, hk, rfl⟩ := closure_minimal hsub hclosed (hf a)
  exact ⟨y, hk⟩

private theorem TerminalCells.graph_interior (d : TerminalCells C h x)
    {A : Rep} {f : SegmentPoint h sample → A.X}
    (hf : ∀ p q, dist (f p) (f q) = chronoDist p q)
    (hh : ∀ p, dist A.root (f p) = p.val.2) {z : A.X × ℝ≥0}
    (hz : dist A.root z.1 < h) :
    z ∈ closure (interiorIncidentGraph f) ↔ z ∈ interiorIncidentGraph f := by
  refine ⟨?_, fun hz => subset_closure hz⟩
  intro hm
  obtain ⟨w, hw, hlim⟩ := mem_closure_iff_seq_limit.mp hm
  obtain ⟨T, ht, hTh⟩ := exists_between hz
  have ht0 : 0 ≤ T := dist_nonneg.trans ht.le
  let K := {k ∈ interiorIncidentGraph f | ∃ p : SegmentPoint h sample,
    f p = k.1 ∧ incidentMark p = (k.2 : ℝ) ∧ p.val.2 ≤ T}
  have hK : IsClosed K := (d.slice_compact hf ⟨ht0, hTh⟩).isClosed
  have hnear := ((continuous_const.dist continuous_fst).continuousAt.tendsto.comp hlim).eventually
    (gt_mem_nhds ht)
  have hev : ∀ᶠ n in atTop, w n ∈ K := by
    filter_upwards [hnear] with n hn
    obtain ⟨p, hp, hpm⟩ := hw n
    refine ⟨hw n, p, hp, hpm, ?_⟩
    change dist A.root (w n).1 < T at hn
    rw [← hp, hh] at hn
    exact hn.le
  exact (hK.mem_of_tendsto hlim hev).1

/-- The closure required by the completion relation is compact, covers the completion,
and agrees with the original incident graph at every height below the terminal height. -/
theorem terminal_graph_compact_and_interior {c h x : ℝ} (hc : Admissible c h) (hx : 0 ≤ x) :
    ∀ᵐ ω ∂seedMeasure,
      ∀ (A : Rep) (f : SegmentPoint h ⟨limitCells c h x ω, none⟩ → A.X),
        DenseRange f → (∀ p q, dist (f p) (f q) = chronoDist p q) →
        (∃ e, e.val = ([], 0) ∧ f e = A.root) →
        IsCompact (closure (interiorIncidentGraph f)) ∧
        (∀ a : A.X, ∃ y, (a, y) ∈ closure (interiorIncidentGraph f)) ∧
        ∀ z : A.X × ℝ≥0, dist A.root z.1 < h →
          (z ∈ closure (interiorIncidentGraph f) ↔ z ∈ interiorIncidentGraph f) := by
  filter_upwards [ae_terminalCells hc hx] with ω d A f hd hf hr
  obtain ⟨e, he, hre⟩ := hr
  exact ⟨d.graph_compact f, d.graph_covers hd,
    fun _ hz => d.graph_interior hf (d.height_eq hf he hre) hz⟩

private theorem TerminalCells.terminal_mark_small (d : TerminalCells C h x)
    (hz : Tendsto (maximumLivingMass C) (𝓝[<] h) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T < h, ∀ p : SegmentPoint h sample, T < p.val.2 → incidentMark p < ε := by
  have hev := hz.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity))
  rw [nhdsWithin, eventually_inf_principal, Metric.eventually_nhds_iff] at hev
  obtain ⟨a, ha, hnear⟩ := hev
  have hM (s : ℝ) (hs : h - a < s) (hsh : s < h) : maximumLivingMass C s < ε / 2 := by
    apply hnear
    · rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hsh)]
      linarith
    · exact hsh
  refine ⟨h - a, by linarith, ?_⟩
  intro p hp
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp p.property.1
  change C p.val.1 = some v at hv
  obtain ⟨hl, t, ht, he, hbt, hth⟩ := d.edge hv
  have hb := p.property.2.1.1
  have hpt := p.property.2.1.2
  rw [hl] at hb
  rw [he] at hpt
  change (cell C p.val.1).mass + p.val.2 - (cell C p.val.1).birth < ε
  rw [cell, hv, Option.getD_some]
  rcases hpt.lt_or_eq with hpt | hpt
  · have hlive : alive v p.val.2 := ⟨hb, by intro u hu; rw [ht] at hu; cases hu; exact hpt⟩
    linarith [d.living_le_max hv hlive, hM _ hp (TerminalCells.height_lt p)]
  · have hlower : max (h - a) (max v.birth (p.val.2 - ε / 2)) < p.val.2 :=
      max_lt hp (max_lt (by linarith) (by linarith))
    obtain ⟨r, hr, hrs⟩ := exists_between hlower
    have hr₁ := (le_max_left (h - a) _).trans_lt hr
    have hr₂ := (le_max_left v.birth (p.val.2 - ε / 2)).trans (le_max_right (h - a) _)
    have hr₃ := (le_max_right v.birth (p.val.2 - ε / 2)).trans (le_max_right (h - a) _)
    have hlive : alive v r := ⟨(hr₂.trans_lt hr).le, by
      intro u hu
      rw [ht] at hu
      cases hu
      exact hrs.trans_le hpt.le⟩
    linarith [d.living_le_max hv hlive, hM r hr₁ (hrs.trans (TerminalCells.height_lt p)),
      hr₃.trans_lt hr]

/-- At every added point the closed incident graph has precisely the zero mark.
The new points all lie at the terminal height. -/
theorem terminal_graph_zero_fibres {c h x : ℝ} (hc : Admissible c h) (hx : 0 ≤ x) :
    ∀ᵐ ω ∂seedMeasure,
      ∀ (A : Rep) (f : SegmentPoint h ⟨limitCells c h x ω, none⟩ → A.X),
        DenseRange f → (∀ p q, dist (f p) (f q) = chronoDist p q) →
        (∃ e, e.val = ([], 0) ∧ f e = A.root) →
        ∀ a ∉ range f, dist A.root a = h ∧
          {y : ℝ≥0 | (a, y) ∈ closure (interiorIncidentGraph f)} = {0} := by
  filter_upwards [ae_terminalCells hc hx, tree_max hc hx] with ω d hz A f hd hf hr a ha
  obtain ⟨e, he, hre⟩ := hr
  have hheight := d.height_eq hf he hre
  have hh : dist A.root a ≤ h := by
    apply closure_minimal _ (isClosed_le (continuous_const.dist continuous_id) continuous_const) (hd a)
    rintro _ ⟨p, rfl⟩
    change dist A.root (f p) ≤ h
    rw [hheight]
    exact (TerminalCells.height_lt p).le
  obtain ⟨y, hy⟩ := d.graph_covers hd a
  have hea : dist A.root a = h := by
    refine le_antisymm hh (le_of_not_gt fun hlt => ?_)
    obtain ⟨p, hp, _⟩ := (d.graph_interior hf hheight (z := (a, y)) hlt).1 hy
    exact ha ⟨p, hp⟩
  have hmark (z : ℝ≥0) (hm : (a, z) ∈ closure (interiorIncidentGraph f)) : z = 0 := by
    apply le_antisymm _ bot_le
    by_contra! hn
    have hpos : 0 < (z : ℝ) := hn
    obtain ⟨T, hT, hsmall⟩ := d.terminal_mark_small hz (half_pos hpos)
    obtain ⟨w, hw, hlim⟩ := mem_closure_iff_seq_limit.mp hm
    have hsp : ∀ᶠ n in atTop, T < dist A.root (w n).1 := by
      apply ((continuous_const.dist continuous_fst).continuousAt.tendsto.comp hlim).eventually
      exact lt_mem_nhds (by simpa only [hea] using hT)
    have hmp : ∀ᶠ n in atTop, (z : ℝ) / 2 < ((w n).2 : ℝ) := by
      apply ((NNReal.continuous_coe.comp continuous_snd).continuousAt.tendsto.comp hlim).eventually
      exact lt_mem_nhds (show (z : ℝ) / 2 < (z : ℝ) by linarith)
    obtain ⟨n, hn, hn'⟩ := (hsp.and hmp).exists
    obtain ⟨p, hp, hpm⟩ := hw n
    rw [← hp, hheight] at hn
    exact (not_lt_of_ge (hpm ▸ hn'.le)) (hsmall p hn)
  refine ⟨hea, Set.ext fun z => ⟨fun hm => hmark z hm, ?_⟩⟩
  intro h
  have hz' : z = 0 := h
  rw [hz', ← hmark y hy]
  exact hy


private theorem TerminalCells.cut_coordinates (d : TerminalCells C h x)
    {T : ℝ} {S : Skeleton T} (hs : S.data = truncate C T)
    {u v} (hv : C u = some v) (hb : v.birth ≤ T) :
    u ∈ S.nodes ∧
      (continuousChronology S).start u = v.birth ∧
      (continuousChronology S).endpoint u = min (upper h sample u) T ∧
      (cell S.data u).mass = v.mass ∧ (cell S.data u).birth = v.birth := by
  have he : S.data u = some {v with division := v.division.filter (· ≤ T)} := by
    simp [hs, truncate, hv, hb]
  have hu : u ∈ S.nodes := (S.support_eq u).mp (by simp [he])
  obtain ⟨_, t, ht, ht', _, _⟩ := d.edge hv
  refine ⟨hu, ?_, ?_, ?_, ?_⟩
  · rw [continuousChronology_start S hu, cell, he, Option.getD_some]
  · rw [continuousChronology_endpoint, ht', cell, he, Option.getD_some]
    change (v.division.filter (· ≤ T)).getD T = min t T
    by_cases hle : t ≤ T
    · simp [Option.filter, ht, hle]
    · simp [Option.filter, ht, hle, min_eq_right (le_of_not_ge hle)]
  · rw [cell, he, Option.getD_some]
  · rw [cell, he, Option.getD_some]

private theorem cut_supported {T : ℝ} {S : Skeleton T} (hs : S.data = truncate C T)
    {u : Word} (hu : u ∈ S.nodes) : ∃ v, C u = some v ∧ v.birth ≤ T := by
  have h := (S.support_eq u).mpr hu
  rw [hs] at h
  cases hv : C u with
  | none => simp [truncate, hv] at h
  | some v =>
    by_cases hb : v.birth ≤ T
    · exact ⟨v, rfl, hb⟩
    · simp [truncate, hv, hb] at h

private def TerminalCells.toFullPoint (d : TerminalCells C h x)
    {T : ℝ} {S : Skeleton T} (hs : S.data = truncate C T) (hT : T < h)
    (p : (continuousChronology S).Point) : SegmentPoint h sample := by
  let w := cut_supported hs p.mem
  let v := w.choose
  have hv := w.choose_spec.1
  have hd := d.cut_coordinates hs hv w.choose_spec.2
  have hu : p.height ≤ min (upper h sample p.label) T := hd.2.2.1 ▸ p.le_endpoint
  refine ⟨p.val, Option.isSome_iff_exists.mpr ⟨v, hv⟩, ⟨?_, hu.trans (min_le_left _ _)⟩,
    Or.inr (hu.trans_lt ((min_le_right _ _).trans_lt hT))⟩
  change lower h sample p.label ≤ p.height
  rw [(d.edge hv).1, ← hd.2.1]
  exact p.start_le

private def TerminalCells.toCutPoint (d : TerminalCells C h x)
    {T : ℝ} {S : Skeleton T} (hs : S.data = truncate C T)
    (p : SegmentPoint h sample) (hp : p.val.2 ≤ T) :
    (continuousChronology S).Point := by
  let w := Option.isSome_iff_exists.mp p.property.1
  let v := w.choose
  have hv : C p.val.1 = some v := w.choose_spec
  have hlow := p.property.2.1.1
  rw [(d.edge hv).1] at hlow
  have hd := d.cut_coordinates hs hv (hlow.trans hp)
  refine ⟨p.val, hd.1, ?_, ?_⟩
  · change (continuousChronology S).start p.val.1 ≤ p.val.2
    rw [hd.2.1]
    exact hlow
  · change p.val.2 ≤ (continuousChronology S).endpoint p.val.1
    rw [hd.2.2.1]
    exact le_min p.property.2.1.2 hp

private theorem TerminalCells.fullPoint_dist (d : TerminalCells C h x)
    {T : ℝ} {S : Skeleton T} (hs : S.data = truncate C T) (hT : T < h)
    (p q : (continuousChronology S).Point) :
    chronoDist (d.toFullPoint hs hT p) (d.toFullPoint hs hT q) = Chronology.pointDist p q := by
  let w := commonAncestor p.label q.label
  have hws := (suffix_commonAncestor w p.label q.label).mp (List.suffix_refl w)
  have hw := (continuousChronology S).ancestor_mem p.mem hws.1
  obtain ⟨v, hv, hb⟩ := cut_supported hs hw
  have hcoord := (d.cut_coordinates hs hv hb).2.2.1
  obtain ⟨z, hz, hzb⟩ := cut_supported hs p.mem
  have hpe := p.le_endpoint
  rw [(d.cut_coordinates hs hz hzb).2.2.1] at hpe
  have hps : p.height ≤ T := hpe.trans (min_le_right _ _)
  rw [d.dist_formula]
  change p.height + q.height - 2 * min (min p.height q.height) (upper h sample w) =
    p.height + q.height - 2 * min (min p.height q.height) ((continuousChronology S).endpoint w)
  rw [hcoord, ← min_assoc, min_eq_left ((min_le_left _ _).trans
    ((min_le_left _ _).trans hps))]

private theorem TerminalCells.fullPoint_mark (d : TerminalCells C h x)
    {T : ℝ} {S : Skeleton T} (hs : S.data = truncate C T) (hT : T < h)
    (p : (continuousChronology S).Point) :
    incidentMark (d.toFullPoint hs hT p) =
      (cell S.data p.label).mass + p.height - (cell S.data p.label).birth := by
  obtain ⟨v, hv, hb⟩ := cut_supported hs p.mem
  obtain ⟨_, _, _, hm, hbirth⟩ := d.cut_coordinates hs hv hb
  change (cell C p.label).mass + p.height - (cell C p.label).birth = _
  rw [hm, hbirth, cell, hv, Option.getD_some]

private theorem TerminalCells.maximum_eq_population (d : TerminalCells C h x)
    {T : ℝ} {S : Skeleton T} (hs : S.data = truncate C T) :
    maximumLivingMass C T = maxAtom (population sample S T) := by
  classical
  let L := S.nodes.filter fun w => alive (cell S.data w) T
  let z (w : Word) := ((cell S.data w).mass + T - (cell S.data w).birth).toNNReal
  have hpop : (population sample S T).points = L.val.map z := rfl
  have hcell {u v} (hv : C u = some v) (hb : v.birth ≤ T) :
      u ∈ L ∧ (z u : ℝ) = v.mass + T - v.birth ↔ alive v T := by
    have htr : S.data u = some {v with division := v.division.filter (· ≤ T)} := by
      simp [hs, truncate, hv, hb]
    have hmem : u ∈ S.nodes := (S.support_eq u).mp (by simp [htr])
    have he : cell S.data u = {v with division := v.division.filter (· ≤ T)} := by
      simp [cell, htr]
    have hz : (z u : ℝ) = v.mass + T - v.birth := by
      change (((cell S.data u).mass + T - (cell S.data u).birth).toNNReal : ℝ) = _
      rw [he]
      exact Real.coe_toNNReal _ (by linarith [(d.valid hv).2.1])
    have ha : alive (cell S.data u) T ↔ alive v T := by
      rw [he]
      constructor
      · intro h
        refine ⟨hb, fun r hr => ?_⟩
        by_contra! hnr
        exact (not_lt_of_ge hnr) (h.2 r (by simp [Option.filter, hr, hnr]))
      · intro h
        refine ⟨hb, fun r hr => ?_⟩
        obtain ⟨t, ht, _, _⟩ := d.divides hv
        rw [ht] at hr
        by_cases htT : t ≤ T
        · have hEq : t = r := by simpa [Option.filter, htT] using hr
          exact hEq ▸ h.2 t ht
        · simp [Option.filter, htT] at hr
    simpa [L, hmem, hz] using ha
  apply le_antisymm
  · have htop := (maxAtom_le_iff (population sample S T) _).mp le_rfl
    apply csSup_le ⟨0, mem_insert _ _⟩
    intro y hy
    rcases mem_insert_iff.mp hy with rfl | ⟨u, v, hv, ha, rfl⟩
    · exact htop.1
    · obtain ⟨hL, hz⟩ := (hcell hv ha.1).2 ha
      rw [← hz]
      apply htop.2
      rw [hpop]
      exact Multiset.mem_map.mpr ⟨u, hL, rfl⟩
  · apply (maxAtom_le_iff _ _).2
    refine ⟨d.max_nonneg T, ?_⟩
    intro y hy
    rw [hpop] at hy
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp hy
    have hL : u ∈ L := hu
    obtain ⟨v, hv, hb⟩ := cut_supported hs (Finset.mem_filter.mp hL).1
    have hz : (z u : ℝ) = v.mass + T - v.birth := by
      have hcoords := d.cut_coordinates hs hv hb
      change (((cell S.data u).mass + T - (cell S.data u).birth).toNNReal : ℝ) = _
      rw [hcoords.2.2.2.1, hcoords.2.2.2.2]
      exact Real.coe_toNNReal _ (by linarith [(d.valid hv).2.1])
    rw [hz]
    exact d.living_le_max hv ((hcell hv hb).1 ⟨hL, hz⟩)

/-- The largest atom of a continuum cut at its endpoint is the maximum living mass. -/
theorem maximumLivingMass_eq_population {c h x : ℝ} (hc : Admissible c h) (hx : 0 ≤ x) :
    ∀ᵐ ω ∂seedMeasure, ∀ T (S : Skeleton T), S.data = truncate (limitCells c h x ω) T →
      maximumLivingMass (limitCells c h x ω) T = maxAtom (population ⟨limitCells c h x ω, none⟩ S T) := by
  filter_upwards [ae_terminalCells hc hx] with ω d T S hs
  exact d.maximum_eq_population hs

private theorem TerminalCells.lineage_at_cut (d : TerminalCells C h x)
    {T : ℝ} (hT : 0 ≤ T) :
    ∀ {u v s}, C u = some v → T < s → v.birth ≤ s →
      s ≤ upper h sample u →
      ∃ w z, w <:+ u ∧ C w = some z ∧ alive z T ∧
        v.mass + s - v.birth ≤ (z.mass + T - z.birth) + (s - T) := by
  intro u
  induction u with
  | nil =>
    intro v s hv hs hb hu
    obtain ⟨w, hw, hb⟩ := d.root
    rw [hv] at hw
    injection hw with he
    subst w
    obtain ⟨_, t, ht, ht', _, _⟩ := d.edge hv
    refine ⟨[], v, List.suffix_refl _, hv, ⟨hb.symm ▸ hT, ?_⟩, by ring_nf; exact le_rfl⟩
    intro r hr
    rw [ht] at hr
    cases hr
    exact hs.trans_le (ht' ▸ hu)
  | cons i u ih =>
    intro v s hv hs hb hu
    by_cases hbirth : v.birth ≤ T
    · obtain ⟨_, t, ht, ht', _, _⟩ := d.edge hv
      refine ⟨i :: u, v, List.suffix_refl _, hv, ⟨hbirth, ?_⟩, by ring_nf; exact le_rfl⟩
      intro r hr
      rw [ht] at hr
      cases hr
      exact hs.trans_le (ht' ▸ hu)
    · obtain ⟨w, hw, hdiv, hm⟩ := d.child hv
      have he : upper h sample u = v.birth := by simp [upper, cell, hw, hdiv]
      obtain ⟨_, t, ht, ht', hwt, _⟩ := d.edge hw
      have htv : t = v.birth := ht'.symm.trans he
      obtain ⟨a, z, ha, hz, halive, hmass⟩ :=
        ih hw (lt_of_not_ge hbirth) (htv ▸ hwt.le) he.ge
      refine ⟨a, z, ha.trans (List.suffix_cons _ _), hz, halive, ?_⟩
      linarith

private theorem TerminalCells.truncation_bound (d : TerminalCells C h x)
    {A : Rep} {f : SegmentPoint h sample → A.X}
    (hf : ∀ p q, dist (f p) (f q) = chronoDist p q)
    (hr : ∃ p, p.val = ([], 0) ∧ f p = A.root)
    (hG : A.graph = closure (interiorIncidentGraph f))
    {T : ℝ} (hT : T ∈ Ico 0 h) (S : Skeleton T) (hs : S.data = truncate C T) :
    classDist (Quot.mk (Same true) A) (Quot.mk (Same true) (continuousRep S)) ≤
      maximumLivingMass C T + 2 * (h - T) := by
  let B := continuousRep S
  let Q : (continuousChronology S).Point → B.X := Chronology.project
  have hQ : Function.Surjective Q := Chronology.project_surjective
  let i := d.toFullPoint hs hT.2
  let P : (continuousChronology S).Point → A.X := f ∘ i
  have hdist (p q) : dist (P p) (P q) = dist (Q p) (Q q) := by
    change dist (f (i p)) (f (i q)) = dist (Chronology.project p) (Chronology.project q)
    rw [hf, Chronology.dist_project]
    exact d.fullPoint_dist hs hT.2 p q
  let g : B.X → A.X := P ∘ Function.surjInv hQ
  have hgQ (p) : g (Q p) = P p := by
    apply eq_of_dist_eq_zero
    change dist (P (Function.surjInv hQ (Q p))) (P p) = 0
    rw [hdist, Function.rightInverse_surjInv hQ _, dist_self]
  have hg : Isometry g := by
    apply Isometry.of_dist_eq
    intro u v
    obtain ⟨p, rfl⟩ := hQ u
    obtain ⟨q, rfl⟩ := hQ v
    rw [hgQ, hgQ, hdist]
  obtain ⟨e, he, hre⟩ := hr
  have hroot : g B.root = A.root := by
    change g (Q (continuousChronology S).rootPoint) = _
    rw [hgQ, ← hre]
    exact congrArg f (Subtype.ext (show ([], 0) = e.val from he.symm))
  have hBG := (continuous_chronology_reconstruction S).2
  change B.graph = {z | ∃ p : (continuousChronology S).Point, Q p = z.1 ∧
      (cell S.data p.label).mass + p.height - (cell S.data p.label).birth = z.2.val} at hBG
  have hsub (z : B.X × ℝ≥0) (hz : z ∈ B.graph) : (g z.1, z.2) ∈ A.graph := by
    rw [hBG] at hz
    obtain ⟨p, hp, hm⟩ := hz
    rw [hG]
    exact subset_closure ⟨i p, (hgQ p).symm.trans (congrArg g hp),
      (d.fullPoint_mark hs hT.2 p).trans hm⟩
  have hR : 0 ≤ maximumLivingMass C T + 2 * (h - T) := by
    linarith [d.max_nonneg T, hT.2]
  apply marked_bound_of_graph_matches g hg hroot hR hsub (le_of_eq hG)
  rintro z ⟨p, hp, hm⟩
  by_cases hcut : p.val.2 ≤ T
  · let q := d.toCutPoint hs p hcut
    have heq : i q = p := Subtype.ext rfl
    refine ⟨(Q q, z.2), ?_, ?_⟩
    · rw [hBG]
      exact ⟨q, rfl, (d.fullPoint_mark hs hT.2 q).symm.trans ((congrArg incidentMark heq).trans hm)⟩
    · rw [hgQ, ← hp, show P q = f p from congrArg f heq, dist_self, dist_self, add_zero]
      exact hR
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp p.property.1
    change C p.val.1 = some v at hv
    have hb := p.property.2.1.1
    rw [(d.edge hv).1] at hb
    obtain ⟨w, a, hw, ha, halive, hbnd⟩ :=
      d.lineage_at_cut hT.1 hv (lt_of_not_ge hcut) hb p.property.2.1.2
    obtain ⟨hl, t, ht, he, _, hth⟩ := d.edge ha
    have htT := (halive.2 t ht).le
    let r : SegmentPoint h sample := ⟨(w, T), Option.isSome_iff_exists.mpr ⟨a, ha⟩,
      ⟨hl.symm ▸ halive.1, he.symm ▸ htT⟩, Or.inr hT.2⟩
    let q := d.toCutPoint hs r le_rfl
    have heq : i q = r := Subtype.ext rfl
    let b : ℝ≥0 := ⟨incidentMark r, (d.incident_bounds r).1⟩
    refine ⟨(Q q, b), ?_, ?_⟩
    · rw [hBG]
      exact ⟨q, rfl, (d.fullPoint_mark hs hT.2 q).symm.trans (congrArg incidentMark heq)⟩
    have hspace : dist z.1 (g (Q q)) = p.val.2 - T := by
      rw [hgQ, ← hp, show P q = f r from congrArg f heq, dist_comm, hf, d.dist_formula]
      change T + p.val.2 - 2 * min (min T p.val.2) (upper h sample (commonAncestor w p.val.1)) = _
      rw [commonAncestor_eq_of_suffix hw, he, min_eq_left (le_of_not_ge hcut), min_eq_left htT]
      ring
    have hmark : (z.2 : ℝ) ≤ (b : ℝ) + (p.val.2 - T) := by
      have h₁ : incidentMark p = v.mass + p.val.2 - v.birth := by
        change (cell C p.val.1).mass + p.val.2 - (cell C p.val.1).birth = _
        rw [cell, hv, Option.getD_some]
      have h₂ : (b : ℝ) = a.mass + T - a.birth := by
        change (cell C w).mass + T - (cell C w).birth = _
        rw [cell, ha, Option.getD_some]
      linarith
    have hmax₁ : (b : ℝ) ≤ maximumLivingMass C T := by
      change (cell C w).mass + T - (cell C w).birth ≤ _
      rw [cell, ha, Option.getD_some]
      exact d.living_le_max ha halive
    rw [hspace, NNReal.dist_eq]
    have hmarkGap : |(z.2 : ℝ) - b| ≤ max (b : ℝ) (p.val.2 - T) := by
      exact abs_le.mpr ⟨by linarith [NNReal.coe_nonneg z.2, le_max_left (b : ℝ) (p.val.2 - T)],
        by linarith [le_max_right (b : ℝ) (p.val.2 - T)]⟩
    have hmax := max_le (show (b : ℝ) ≤ maximumLivingMass C T + (h - T) by linarith [hT.2])
      (show p.val.2 - T ≤ maximumLivingMass C T + (h - T) by
        linarith [TerminalCells.height_lt p, d.max_nonneg T])
    linarith [hmarkGap.trans hmax, TerminalCells.height_lt p]

/-- The continuum marked completion and its finite cut have the stated decorated distance bound. -/
theorem limiting_marked_truncation_bound {c h x : ℝ} (hc : Admissible c h) (hx : 0 ≤ x) :
    ∀ᵐ ω ∂seedMeasure,
      ∀ (A : Rep) (f : SegmentPoint h ⟨limitCells c h x ω, none⟩ → A.X),
        (∀ p q, dist (f p) (f q) = chronoDist p q) →
        (∃ p, p.val = ([], 0) ∧ f p = A.root) →
        A.graph = closure (interiorIncidentGraph f) →
        ∀ T ∈ Ico 0 h, ∀ S : Skeleton T, S.data = truncate (limitCells c h x ω) T →
          classDist (Quot.mk (Same true) A) (Quot.mk (Same true) (continuousRep S)) ≤
            maximumLivingMass (limitCells c h x ω) T + 2 * (h - T) := by
  filter_upwards [ae_terminalCells hc hx] with ω d A f hf hr hg T hT S hs
  exact d.truncation_bound hf hr hg hT S hs

/-- A compact unmarked completion admits the actual closure of the incident graph as decoration. -/
theorem terminal_graph_completion {c h x : ℝ} (hc : Admissible c h) (hx : 0 ≤ x) :
    ∀ᵐ ω ∂seedMeasure, ∀ q,
      IsCompletion false h ⟨limitCells c h x ω, none⟩ q →
        ∃ q', IsCompletion true h ⟨limitCells c h x ω, none⟩ q' := by
  filter_upwards [ae_terminalCells hc hx] with ω d q hq
  obtain ⟨A, f, _, hd, hf, hr, _⟩ := hq
  let B : Rep := { A with
    graph := closure (interiorIncidentGraph f)
    compact_graph := d.graph_compact f
    nonempty_graph := by
      obtain ⟨y, hy⟩ := d.graph_covers hd A.root
      exact ⟨(A.root, y), hy⟩
    covers := d.graph_covers hd }
  exact ⟨Quot.mk (Same true) B, B, f, rfl, hd, hf, hr,
    fun _ => ⟨fun p => (d.incident_bounds p).1, rfl⟩⟩


end Continuum

/-- Given the scalar weak limit at each fixed cutoff, the probability of a terminal grid
mass exceeding any fixed positive threshold vanishes in the prescribed order of limits. -/
theorem uniform_discrete_terminal_marks {m : ℕ} {c h x δ : ℝ}
    (hc : Admissible c h) (hx : 0 ≤ x) (hδ : 0 < δ)
    (μN : ∀ N : ℝ, Measure (Leaves m ⌊N * h⌋₊)) [∀ N, IsProbabilityMeasure (μN N)]
    (hweak : ∀ T ∈ Ico 0 h, ∃ (νN : ℝ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ),
      (∀ᶠ N in atTop, AEMeasurable (fun a => discreteMaximumMass a N T) (μN N) ∧
        (νN N : Measure ℝ) = (μN N).map (fun a => discreteMaximumMass a N T)) ∧
      AEMeasurable (fun ω => maximumLivingMass (limitCells c h x ω) T) TransferProfile.seedMeasure ∧
      (ν : Measure ℝ) = TransferProfile.seedMeasure.map
        (fun ω => maximumLivingMass (limitCells c h x ω) T) ∧ Tendsto νN atTop (𝓝 ν)) :
    Tendsto (fun T => limsup (fun N => μN N {a |
      δ < sSup (discreteMaximumMass a N '' Icc T ((⌊N * h⌋₊ : ℝ) / N))}) atTop)
      (𝓝[<] h) (𝓝 0) := by
  refine uniform_terminal_marks_of_growth μN hc.1 hδ
    (fun T ω => maximumLivingMass (limitCells c h x ω) T)
    (fun N T a => discreteMaximumMass a N T)
    (fun N T a => sSup (discreteMaximumMass a N '' Icc T ((⌊N * h⌋₊ : ℝ) / N)))
    (tree_max hc hx) ?_ hweak
  intro T hT
  filter_upwards [eventually_ge_atTop (1 / (h - T))] with N hN
  have hgap : 0 < h - T := sub_pos.mpr hT.2
  have hp : 0 < N := (div_pos zero_lt_one hgap).trans_le hN
  have he : 1 / N ≤ h - T := by
    rw [div_le_iff₀ hp, mul_comm]
    exact (div_le_iff₀ hgap).mp hN
  have hf := grid_error_le (a := ⟨fun _ => none, some N⟩) (t := h) rfl hp hc.1.le
  change |(⌊N * h⌋₊ : ℝ) / N - h| ≤ 1 / N at hf
  exact ae_of_all _ fun a => discrete_terminal_sup_bound hp hT.1 hc.1.le
    (by linarith [(abs_le.mp hf).1]) a


end DerridaRetaux.Genealogy
