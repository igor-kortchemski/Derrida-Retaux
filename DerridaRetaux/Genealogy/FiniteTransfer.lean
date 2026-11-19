module

public import DerridaRetaux.Genealogy.CouplingLaw
public import DerridaRetaux.Genealogy.SkeletonOf
public import DerridaRetaux.Genealogy.SkeletonPolish
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! # Transfer of the finite genealogy laws -/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology

namespace DerridaRetaux.Genealogy

open TransferProfile

private theorem birth_le_end {T : ℝ} (S : Skeleton T) (u : S.nodes) :
    (cell S.data u).birth ≤ (cell S.data u).division.getD T := by
  cases hd : (cell S.data u).division with
  | none => exact (S.bounds u u.2).1.2
  | some t => exact (S.time_bounds u t hd).1

private theorem affine_edge_bound {T : ℝ} (S : Skeleton T) (u : S.nodes)
    (q : unitInterval) :
    |edgeValue ⟨S.data, none⟩ T (cell S.data u) q| ≤ (cell S.data u).mass + T := by
  let v := cell S.data u
  have hb := (S.bounds u u.2).1.1
  have hm := (S.bounds u u.2).2
  have he := birth_le_end S u
  have ht : v.division.getD T ≤ T := by
    cases hd : v.division with
    | none => exact le_rfl
    | some t => exact (S.time_bounds u t hd).2
  rw [edgeValue_continuum rfl]
  change |v.mass + (q : ℝ) * (v.division.getD T - v.birth)| ≤ v.mass + T
  rw [abs_of_nonneg (add_nonneg hm (mul_nonneg q.2.1 (sub_nonneg.mpr he)))]
  have hq := mul_le_mul_of_nonneg_right q.2.2 (sub_nonneg.mpr he)
  rw [one_mul] at hq
  linarith

/-- Attach the normalized continuum edge paths to a finite skeleton. -/
def continuumEdges {T : ℝ} (S : Skeleton T) : EdgeSkeleton T where
  toSkeleton := S
  path u := edgeValue ⟨S.data, none⟩ T (cell S.data u)
  bounded u := ⟨(cell S.data u).mass + T, by
    rintro _ ⟨q, rfl⟩
    exact affine_edge_bound S u q⟩

/-- Attach the normalized grid edge paths, with the left limit at a divided endpoint. -/
def gridEdges {T N : ℝ} (hN : 0 < N) (S : Skeleton T) : EdgeSkeleton T where
  toSkeleton := S
  path u := edgeValue ⟨S.data, some N⟩ T (cell S.data u)
  bounded u := ⟨(cell S.data u).mass + T + 1 / N, by
    rintro _ ⟨q, rfl⟩
    have hg := edgeValue_grid_error_le (a := ⟨S.data, some N⟩) (b := ⟨S.data, none⟩)
      rfl rfl hN (cell S.data u) (S.bounds u u.2).1.1 (birth_le_end S u) q
    have ha := affine_edge_bound S u q
    exact (abs_le.2 ⟨by linarith [(abs_le.mp hg).1, (abs_le.mp ha).1],
      by linarith [(abs_le.mp hg).2, (abs_le.mp ha).2]⟩)⟩

private theorem coordinate_error {T : ℝ} {A B : Skeleton T} (hn : A.nodes = B.nodes)
    {u : Word} (hu : u ∈ B.nodes) :
    |(cell A.data u).birth - (cell B.data u).birth| +
      |(cell A.data u).mass - (cell B.data u).mass| +
      |(cell A.data u).division.getD T - (cell B.data u).division.getD T| ≤
        skeletonCouplingError T B.nodes A.data B.data := by
  classical
  unfold skeletonCouplingError
  apply add_le_add
  · exact (Finset.le_fold_max _).2 (Or.inr ⟨u, hu, le_rfl⟩)
  · by_cases hd : 0 :: u ∈ B.nodes
    · apply (Finset.le_fold_max _).2
      refine Or.inr ⟨u, Finset.mem_filter.mpr ⟨hu, ?_⟩, le_rfl⟩
      have hb := (B.internal u hu).mpr hd
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((B.support_eq u).mpr hu)
      simpa [cell, hv] using hb
    · have ha : (cell A.data u).division = none := by
        cases h : (cell A.data u).division with
        | none => rfl
        | some t =>
          apply False.elim
          apply hd
          rw [← hn]
          exact (A.internal u (by rwa [hn])).mp (by simp [h])
      have hb : (cell B.data u).division = none := by
        cases h : (cell B.data u).division with
        | none => rfl
        | some t => exact (hd ((B.internal u hu).mp (by simp [h]))).elim
      simp only [ha, hb, Option.getD_none, sub_self, abs_zero]
      exact (Finset.le_fold_max _).2 (Or.inl le_rfl)

private theorem skeleton_distance_le {T : ℝ} {A B : Skeleton T} (hn : A.nodes = B.nodes) :
    dist A B ≤ 2 * skeletonCouplingError T B.nodes A.data B.data := by
  rw [skeletonDist_eq_dist, skeletonDist, ite_eq_left hn]
  refine min_le_of_right_le ?_
  have : Nonempty A.nodes := ⟨⟨[], A.plane.1⟩⟩
  have h₁ : (⨆ u : A.nodes, |(cell A.data u).birth - (cell B.data u).birth| +
      |(cell A.data u).mass - (cell B.data u).mass|) ≤
      skeletonCouplingError T B.nodes A.data B.data := by
    apply ciSup_le
    intro u
    linarith [coordinate_error hn (u := (u : Word)) (by rw [← hn]; exact u.2), abs_nonneg
      ((cell A.data u).division.getD T - (cell B.data u).division.getD T)]
  have h₂ : (⨆ u : A.nodes, |(cell A.data u).division.getD T -
      (cell B.data u).division.getD T|) ≤ skeletonCouplingError T B.nodes A.data B.data := by
    apply ciSup_le
    intro u
    linarith [coordinate_error hn (u := (u : Word)) (by rw [← hn]; exact u.2),
      abs_nonneg ((cell A.data u).birth - (cell B.data u).birth),
      abs_nonneg ((cell A.data u).mass - (cell B.data u).mass)]
  linarith

private theorem edge_distance_le {T N : ℝ} {A B : Skeleton T}
    (hN : 0 < N) (hn : A.nodes = B.nodes) :
    dist (gridEdges hN A) (continuumEdges B) ≤
      3 * skeletonCouplingError T B.nodes A.data B.data + 1 / N := by
  have : Nonempty A.nodes := ⟨⟨[], A.plane.1⟩⟩
  rw [edgeDist_eq_dist, edgeDist]
  change (if A.nodes = B.nodes then _ else _) ≤ _
  rw [ite_eq_left hn]
  apply min_le_of_right_le
  have hs := skeleton_distance_le hn
  rw [skeletonDist_eq_dist] at hs
  have he : (⨆ u : A.nodes, ⨆ q, |readEdge (gridEdges hN A) u q -
      readEdge (continuumEdges B) u q|) ≤
      skeletonCouplingError T B.nodes A.data B.data + 1 / N := by
    apply ciSup_le
    intro u
    apply ciSup_le
    intro q
    have hu : (u : Word) ∈ B.nodes := by rw [← hn]; exact u.2
    have hA : (u : Word) ∈ (gridEdges hN A).nodes := u.2
    have hB : (u : Word) ∈ (continuumEdges B).nodes := hu
    simp only [readEdge, dite_eq_left hA, dite_eq_left hB]
    change |edgeValue ⟨A.data, some N⟩ T (cell A.data u) q -
      edgeValue ⟨B.data, none⟩ T (cell B.data u) q| ≤ _
    have hq := edgeValue_grid_comparison (a := ⟨A.data, some N⟩)
      (b := ⟨B.data, none⟩) rfl rfl hN (cell A.data u) (cell B.data u)
      (A.bounds u u.2).1.1 (birth_le_end A u) q
    linarith [coordinate_error hn hu]
  change skeletonDist A B + (⨆ u : A.nodes, ⨆ q, _) ≤ _
  linarith

/-- Matched finite shapes and vanishing coordinate and mesh errors give simultaneous
convergence of the skeleton, its normalized edge paths and its population in J₁. -/
theorem coupled_skeletons_tendsto {T : ℝ} (hT : 0 ≤ T) {ι : Type*} {l : Filter ι}
    (A : ι → Skeleton T) (B : Skeleton T) (N : ι → ℝ) (hN : ∀ i, 0 < N i)
    (hmesh : Tendsto (fun i => 1 / N i) l (𝓝 0))
    (hshape : ∀ᶠ i in l, (A i).nodes = B.nodes)
    (herr : Tendsto (fun i => skeletonCouplingError T B.nodes (A i).data B.data) l (𝓝 0))
    (hinterior : 0 < T → ∀ u : {u : Word // 0 :: u ∈ B.nodes},
      (cell B.data u).division.getD T ∈ Ioo 0 T)
    (hdistinct : 0 < T → Function.Injective (fun u : {u : Word // 0 :: u ∈ B.nodes} =>
      (cell B.data u).division.getD T)) :
    Tendsto A l (𝓝 B) ∧
      Tendsto (fun i => gridEdges (hN i) (A i)) l (𝓝 (continuumEdges B)) ∧
      Tendsto (fun i => reconstructGridPopulation (hN i) (A i)) l
        (𝓝 (reconstructPopulation B)) := by
  have h₂ := herr.const_mul 2
  have h₃ := (herr.const_mul 3).add hmesh
  refine ⟨tendsto_iff_dist_tendsto_zero.2 (squeeze_zero'
    (Eventually.of_forall fun _ => dist_nonneg) (hshape.mono fun _ hn => skeleton_distance_le hn)
    (by simpa using h₂)), tendsto_iff_dist_tendsto_zero.2 (squeeze_zero'
    (Eventually.of_forall fun _ => dist_nonneg) (hshape.mono fun i hn => edge_distance_le (hN i) hn)
    (by simpa using h₃)), ?_⟩
  have hcoord (u : B.nodes) (g : Cell → ℝ) (hg : ∀ v w,
      |g v - g w| ≤ |v.birth - w.birth| + |v.mass - w.mass| +
        |v.division.getD T - w.division.getD T|) :
      Tendsto (fun i => g (cell (A i).data u)) l (𝓝 (g (cell B.data u))) := by
    apply tendsto_iff_dist_tendsto_zero.2
    simp only [Real.dist_eq]
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      (hshape.mono fun _ hi => (hg _ _).trans (coordinate_error hi u.2)) herr
  have hm (u : B.nodes) := hcoord u Cell.mass (fun v w => by
    linarith [abs_nonneg (v.birth - w.birth),
      abs_nonneg (v.division.getD T - w.division.getD T)])
  apply tendsto_iff_dist_tendsto_zero.2
  rcases eq_or_lt_of_le hT with rfl | ht
  · -- On the one-point interval the actual J₁ distance is the distance of the initial atoms.
    exact finiteEvent_j1_tendsto_zero_horizon A B (fun i => ⟨(A i).data, some (N i)⟩)
      ⟨B.data, none⟩ _ _ (fun _ _ => rfl) (fun _ => rfl) hshape hm
  · apply finiteEvent_grid_j1_tendsto ht A B (fun i => ⟨(A i).data, some (N i)⟩)
      _ (fun _ _ => rfl) N hN (fun _ => rfl) hmesh hshape
      (hinterior ht) (hdistinct ht) _ hm
    intro u
    exact hcoord ⟨u, (B.plane.2 0 u u.2).1⟩ (fun v => v.division.getD T)
      (fun _ _ => le_add_of_nonneg_left (by positivity))

private def rootSkeleton {T : ℝ} (hT : 0 ≤ T) : Skeleton T where
  nodes := {[]}
  plane := ⟨by simp, by simp⟩
  data u := if u = [] then some ⟨0, 0, none⟩ else none
  support_eq u := by by_cases h : u = [] <;> simp [h]
  root_zero := by simp [cell]
  bounds u hu := by simp at hu; subst u; simp [cell, hT]
  internal u hu := by simp at hu; subst u; simp [cell]
  time_bounds u t := by by_cases h : u = [] <;> simp [cell, h, show (default : Cell).division = none from rfl]
  glued := by simp

private def skeletonOfTable {T : ℝ} (hT : 0 ≤ T) (d : Cells) : Skeleton T :=
  open Classical in
  if h : ∃ S : Skeleton T, S.data = d then h.choose else rootSkeleton hT

private theorem skeletonOfTable_data {T : ℝ} (hT : 0 ≤ T) {d : Cells}
    (h : ∃ S : Skeleton T, S.data = d) : (skeletonOfTable hT d).data = d := by
  unfold skeletonOfTable
  rw [dite_eq_left h]
  exact h.choose_spec

private theorem ae_general_skeleton {h x T : ℝ} {f : ℝ → ℝ → ℝ}
    (P : TransferProfile h f) (hx : 0 ≤ x) (hT0 : 0 ≤ T) (hT : T < h) :
    ∀ᵐ ω ∂generalSeedMeasure, ∃ S : Skeleton T, S.data = truncate (generalCells h f x ω) T := by
  filter_upwards [ae_goodSeeds P hx hT, ae_generalCells_division_gt_birth P hx] with ω hg hl
  have hc : CellTableCoherent (generalCells h f x ω) := by
    refine ⟨⟨_, rfl, rfl⟩, ?_, fun {u v t} hv ht => hl u v t hv ht, ?_, ?_⟩
    · intro u v hv
      have hh := generalCells_valid P.h_pos hx f ω u v hv
      exact ⟨hh.1, hh.2.2.1⟩
    · intro i u w hw
      obtain ⟨hi, v, t, hv, hd, hb, -⟩ := generalCells_cons_some hw
      refine ⟨⟨v, hv, hb.symm ▸ hd⟩, fun j hj => ?_⟩
      rw [hb]
      exact generalCells_cons_isSome (hj.trans hi) hv hd
    · intro u v t hv ht
      exact generalCells_cons_isSome (by decide : 0 < 2) hv ht
  exact ⟨(truncate_valid hT0 hc hg.finite).val, (truncate_valid hT0 hc hg.finite).property⟩

private theorem division_of_truncate {T t : ℝ} {a : Cells} {S : Skeleton T}
    (hs : S.data = truncate a T) {u : Word} (hu : u ∈ S.nodes)
    (ht : (cell S.data u).division = some t) :
    ∃ v, a u = some v ∧ (cell S.data u).birth = v.birth ∧ v.division = some t := by
  obtain ⟨v, hv, hbirth⟩ := truncate_isSome_iff.mp (hs ▸ (S.support_eq u).mpr hu)
  have he := truncate_eq_some_of hv hbirth
  have hc : cell S.data u = {v with division := v.division.filter (· ≤ T)} := by
    simp [cell, hs, he]
  rw [hc] at ht
  exact ⟨v, hv, by rw [hc], (filter_eq_some ht).1⟩

private theorem birth_le_of_append {T : ℝ} (S : Skeleton T) (w u : Word)
    (hw : w ++ u ∈ S.nodes) :
    (cell S.data u).birth ≤ (cell S.data (w ++ u)).birth := by
  induction w with
  | nil => exact le_rfl
  | cons i w ih =>
    have hp := (S.plane.2 i (w ++ u) hw).1
    exact (ih hp).trans (S.time_bounds _ _ (S.glued i (w ++ u) hw)).1

private theorem mem_of_append {T : ℝ} (S : Skeleton T) (p u : Word)
    (hp : p ++ u ∈ S.nodes) : u ∈ S.nodes := by
  induction p with
  | nil => exact hp
  | cons i p ih => exact ih (S.plane.2 i (p ++ u) hp).1

private theorem division_lt_of_suffix {T : ℝ} (S : Skeleton T)
    (hstrict : ∀ u t, u ∈ S.nodes → (cell S.data u).division = some t →
      (cell S.data u).birth < t) {u w : Word} {t r : ℝ} (hus : u <:+ w) (hne : u ≠ w)
    (hw : w ∈ S.nodes) (ht : (cell S.data u).division = some t)
    (hr : (cell S.data w).division = some r) : t < r := by
  obtain ⟨p, rfl⟩ := List.suffix_iff_exists_eq_append.mp hus
  cases p using List.reverseRecOn with
  | nil => exact (hne rfl).elim
  | append_singleton p i _ =>
    rw [List.append_assoc] at hw hr
    change p ++ i :: u ∈ S.nodes at hw
    have hnode := mem_of_append S p (i :: u) hw
    have he := Option.some.inj (ht.symm.trans (S.glued i u hnode))
    exact he ▸ (birth_le_of_append S p (i :: u) hw).trans_lt (hstrict _ _ hw hr)

private theorem ae_general_skeleton_divisions {h x T : ℝ} {f : ℝ → ℝ → ℝ}
    (P : TransferProfile h f) (hx : 0 ≤ x) :
    ∀ᵐ ω ∂generalSeedMeasure, ∀ S : Skeleton T, S.data = truncate (generalCells h f x ω) T →
      (∀ u : {u : Word // 0 :: u ∈ S.nodes}, (cell S.data u).division.getD T ∈ Ioo 0 T) ∧
      Function.Injective (fun u : {u : Word // 0 :: u ∈ S.nodes} => (cell S.data u).division.getD T) := by
  filter_upwards [ae_generalCells_division_gt_birth P hx, ae_generalCells_division_ne P hx T,
    ae_generalCells_incomparable_divisions_ne P hx] with ω hstrict hcut hinc
  intro S hs
  have hlt (u : Word) (t : ℝ) (hu : u ∈ S.nodes) (ht : (cell S.data u).division = some t) :
      (cell S.data u).birth < t := by
    obtain ⟨v, hv, hb, hd⟩ := division_of_truncate hs hu ht
    rw [hb]
    exact hstrict u v t hv hd
  have hsome (u : {u : Word // 0 :: u ∈ S.nodes}) :
      ∃ t, (cell S.data u).division = some t :=
    Option.isSome_iff_exists.mp ((S.internal u (S.plane.2 0 u u.2).1).mpr u.2)
  constructor
  · intro u
    have hu := (S.plane.2 0 u u.2).1
    obtain ⟨t, ht⟩ := hsome u
    obtain ⟨v, hv, -, hd⟩ := division_of_truncate hs hu ht
    simpa [ht] using And.intro ((S.bounds u hu).1.1.trans_lt (hlt u t hu ht))
      (lt_of_le_of_ne (S.time_bounds u t ht).2 (fun e => hcut u v hv (e ▸ hd)))
  · intro u w he
    apply Subtype.ext
    by_contra hne
    have hu := (S.plane.2 0 u u.2).1
    have hw := (S.plane.2 0 w w.2).1
    obtain ⟨t, ht⟩ := hsome u
    obtain ⟨r, hr⟩ := hsome w
    have heq : t = r := by simpa [ht, hr] using he
    subst r
    by_cases huw : (u : Word) <:+ w
    · exact (division_lt_of_suffix S hlt huw hne hw ht hr).false
    by_cases hwu : (w : Word) <:+ u
    · exact (division_lt_of_suffix S hlt hwu (fun he => hne he.symm) hu hr ht).false
    obtain ⟨v, hv, -, hvd⟩ := division_of_truncate hs hu ht
    obtain ⟨z, hz, -, hzd⟩ := division_of_truncate hs hw hr
    exact hinc u w huw hwu v z t hv hz hzd hvd

/-- At horizon zero the discrete population is one atom at the rescaled root mass. -/
theorem discrete_zero_population {m H : ℕ} {N : ℝ} {a : Leaves m H}
    (hN : 0 < N) (hr : Red a []) (S : Skeleton 0)
    (hs : S.data = truncate (discreteCells N a) 0) :
    population ⟨discreteCells N a, some N⟩ S 0 = ⟨{((vertexMass a [] : ℝ) / N).toNNReal}⟩ := by
  have he := discrete_skeleton_reconstruction S hs hN (t := 0)
    (by simp) (by simp : ⌊N * 0⌋₊ ≤ H)
  have hroot : redSet a 0 = {[]} := by
    ext u
    cases u <;> simp [mem_redSet, hr]
  simpa [hroot] using he

/-- At horizon zero the general population is one atom at the entrance mass,
including when that mass is zero. -/
theorem ae_general_zero_population {h x : ℝ} {f : ℝ → ℝ → ℝ}
    (P : TransferProfile h f) (hx : 0 ≤ x) :
    ∀ᵐ ω ∂generalSeedMeasure, ∀ S : Skeleton 0,
      S.data = truncate (generalCells h f x ω) 0 →
      population ⟨generalCells h f x ω, none⟩ S 0 = ⟨{x.toNNReal}⟩ := by
  filter_upwards [ae_general_skeleton_divisions (T := 0) P hx] with ω hω
  intro S hs
  have hd := (hω S hs).1
  have hnone (u : Word) : 0 :: u ∉ S.nodes := fun hu => by
    have hi := hd ⟨u, hu⟩
    exact (lt_asymm hi.1 hi.2)
  have hn : S.nodes = {[]} := by
    ext u
    cases u with
    | nil => simp [S.plane.1]
    | cons i u =>
      simp only [Finset.mem_singleton, List.cons_ne_nil, iff_false]
      intro hi
      by_cases h : i = 0
      · exact hnone u (h ▸ hi)
      · exact hnone u ((S.plane.2 i u hi).2 0 (Nat.pos_of_ne_zero h))
  have hdiv : (cell S.data []).division = none := by
    cases he : (cell S.data []).division with
    | none => rfl
    | some t => exact (hnone [] ((S.internal [] S.plane.1).mp (by simp [he]))).elim
  have hm : (cell S.data []).mass = x := by
    simp [cell, hs, truncate, generalCells]
  have ha : alive (cell S.data []) 0 := by simp [alive, S.root_zero, hdiv]
  classical
  unfold population
  rw [hn]
  simp [Multiset.filter_singleton, ha, hm, S.root_zero, grid]

/-- The sequential form of the frozen observation-law convergence, with rows indexed by ℕ. -/
def SequentialLaw {B : Type*} [TopologicalSpace B] (a : ℕ → Experiment) (b : Experiment)
    (R : SampleTree → B → Prop) : Prop :=
  letI := borel B
  letI : BorelSpace B := ⟨rfl⟩
  ∃ (μ : ℕ → ProbabilityMeasure B) (ν : ProbabilityMeasure B),
    (∀ᶠ n in atTop, LawOf (a n) R (μ n)) ∧ LawOf b R ν ∧ Tendsto μ atTop (𝓝 ν)

/-- A coupling with measurable row observations and almost-sure convergence yields the
frozen observation laws. The limiting observation is made measurable by the convergence. -/
theorem weak_of_coupled_skeletons {B : Type*} [PseudoMetricSpace B]
    {Ω : Type*} [MeasurableSpace Ω] (η : Measure Ω) [IsProbabilityMeasure η]
    (a : ℕ → Experiment) (b : Experiment) (R : SampleTree → B → Prop)
    (X : ℕ → Ω → B) (Z : Ω → B) (F : ∀ n, (a n).Ω → B) (G : b.Ω → B)
    (hX : letI := borel B; ∀ n, AEMeasurable (X n) η)
    (hconv : ∀ᵐ ω ∂η, Tendsto (fun n => X n ω) atTop (𝓝 (Z ω)))
    (hrow : letI := borel B; ∀ᶠ n in atTop,
      AEMeasurable (F n) (a n).measure ∧
      (∀ᵐ ω ∂(a n).measure, R ((a n).sample ω) (F n ω)) ∧
      (a n).measure.map (F n) = η.map (X n))
    (hlimit : letI := borel B; AEMeasurable Z η →
      AEMeasurable G b.measure ∧ (∀ᵐ ω ∂b.measure, R (b.sample ω) (G ω)) ∧
      b.measure.map G = η.map Z) :
    SequentialLaw a b R := by
  let : MeasurableSpace B := borel B
  let : BorelSpace B := ⟨rfl⟩
  have hZ := aemeasurable_of_tendsto_metrizable_ae' hX hconv
  have hd := tendstoInDistribution_of_ae_tendsto hX hZ hconv
  refine ⟨_, _, ?_, ?_, hd.tendsto⟩
  · filter_upwards [hrow] with n hn
    exact ⟨F n, hn.1, hn.2.1, hn.2.2⟩
  · exact ⟨G, hlimit hZ⟩

private local instance cellTableEntryMeasurable : MeasurableSpace (Option Cell) := ⊤
private local instance cellTableEntrySingleton : MeasurableSingletonClass (Option Cell) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

private def tableRange (m H : ℕ) (N T : ℝ) :=
  Set.range (fun a : Leaves m H => truncate (discreteCells N a) T)

private theorem measurable_tableRange (m H : ℕ) (N T : ℝ) :
    MeasurableSet (tableRange m H N T) := (Set.countable_range _).measurableSet

private def onDiscreteTables {B : Type*} {m H : ℕ} {N T : ℝ}
    (g : Cells → B) (d : B) : Cells → B :=
  Function.extend (Subtype.val : tableRange m H N T → Cells) (g ∘ Subtype.val) (fun _ => d)

private theorem measurable_onDiscreteTables {B : Type*} [MeasurableSpace B]
    {m H : ℕ} {N T : ℝ} (g : Cells → B) (d : B) :
    Measurable (onDiscreteTables (m := m) (H := H) (N := N) (T := T) g d) := by
  have : Countable (tableRange m H N T) := (Set.countable_range _).to_subtype
  exact (MeasurableEmbedding.subtype_coe (measurable_tableRange m H N T)).measurable_extend
    (measurable_of_countable _) measurable_const

private theorem onDiscreteTables_apply {B : Type*} {m H : ℕ} {N T : ℝ}
    (g : Cells → B) (d : B) {a : Cells} (ha : a ∈ tableRange m H N T) :
    onDiscreteTables (m := m) (H := H) (N := N) (T := T) g d a = g a :=
  (Subtype.val_injective.extend_apply _ _ ⟨a, ha⟩)

private theorem ae_discrete_skeleton {m : ℕ} {Y : PMF ℕ} {p N h T : ℝ} {k : ℕ}
    (hT : 0 ≤ T) (hN : 0 < N) (hk : 1 ≤ k) :
    ∀ᵐ a ∂rootConditioned m ⌊N * h⌋₊ Y p k,
      (skeletonOfTable hT (truncate (discreteCells N a) T)).data =
        truncate (discreteCells N a) T := by
  have he := ae_cond_mem (μ := leafLaw m ⌊N * h⌋₊ Y p)
    (Set.to_countable {a : Leaves m ⌊N * h⌋₊ | vertexMass a [] = k}).measurableSet
  filter_upwards [he] with a ha
  have hr : Red a [] := by
    refine ⟨by simp, by simp, ?_⟩
    intro v hv
    have hv' : v = [] := List.eq_nil_of_suffix_nil hv
    subst v
    change vertexMass a [] = k at ha
    omega
  exact skeletonOfTable_data hT ⟨discreteSkeletonOf hT hN hr, discreteSkeletonOf_data hT hN hr⟩

/-- Along one local-limit family, the exact root-conditioned skeleton, edge and J₁ laws
converge to the general cell system at the given cutoff. -/
theorem finite_transfer_sequence {m : ℕ} {h x T : ℝ} {f : ℝ → ℝ → ℝ}
    (F : LocalLimitFamily m h f) (hT0 : 0 ≤ T) (hT : T < h) (hx : 0 ≤ x)
    (Y : ℕ → PMF ℕ) (p : ℕ → ℝ) (hY : ∀ n, initLaw (Y n) (p n) = F.init n)
    (k : ℕ → ℕ) (hk1 : ∀ n, 1 ≤ k n)
    (hk : Tendsto (fun n => (k n : ℝ) / F.scale n) atTop (𝓝 x)) :
    let a n := discrete m (Y n) (p n) (F.scale n) h (· = k n)
    let b := generalExperiment h f x
    SequentialLaw a b (fun r (S : Skeleton T) => S.data = truncate r.cells T) ∧
    SequentialLaw a b (IsEdges T) ∧ SequentialLaw a b (IsPath T) := by
  dsimp only
  let P : TransferProfile h f := ⟨F.h_pos, F.profile_pos, F.profile_continuousOn⟩
  -- Positivity is needed to construct paths on every row. On the tail this is the actual scale.
  let N n := max 1 (F.scale n)
  have hN (n : ℕ) : 0 < N n := zero_lt_one.trans_le (le_max_left _ _)
  have hNe : ∀ᶠ n in atTop, N n = F.scale n := (F.tendsto_scale.eventually
    (eventually_ge_atTop 1)).mono fun _ h => max_eq_right h
  have hmesh : Tendsto (fun n => 1 / N n) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def, N] using tendsto_inv_atTop_zero.comp
      (tendsto_atTop_mono (fun n => le_max_right 1 (F.scale n)) F.tendsto_scale)
  let d (n : ℕ) (a : Leaves m ⌊F.scale n * h⌋₊) := truncate (discreteCells (F.scale n) a) T
  let D n (ω : GeneralSeeds) := truncate (seededCells F T k n ω) T
  let A n (ω : GeneralSeeds) := onDiscreteTables (m := m) (H := ⌊F.scale n * h⌋₊)
    (N := F.scale n) (T := T) (skeletonOfTable hT0) (rootSkeleton hT0) (D n ω)
  let L (ω : GeneralSeeds) := skeletonOfTable hT0 (truncate (generalCells h f x ω) T)
  obtain ⟨hmap, hc⟩ := seeded_coupling_has_marginals F hT0 hT hk1 hk Y p hY
  have hD (n : ℕ) : Measurable (D n) := measurable_truncate_seededCells F T T k n
  have hL : ∀ᵐ ω ∂generalSeedMeasure, (L ω).data = truncate (generalCells h f x ω) T :=
    (ae_general_skeleton P hx hT0 hT).mono fun _ hw => skeletonOfTable_data hT0 hw
  have hgood : ∀ᶠ n in atTop, ∀ᵐ ω ∂generalSeedMeasure, (A n ω).data = D n ω := by
    filter_upwards [hmap, hNe] with n hmn hn
    let r := rootConditioned m ⌊F.scale n * h⌋₊ (Y n) (p n) (k n)
    have hvalid : ∀ᵐ a ∂r, ∃ S : Skeleton T, S.data = d n a :=
      (ae_discrete_skeleton hT0 (show 0 < F.scale n from hn ▸ hN n) (hk1 n)).mono
        fun a ha => ⟨_, ha⟩
    have hv : ∀ᵐ b ∂r, d n b ∈ tableRange m ⌊F.scale n * h⌋₊ (F.scale n) T ∧
        ∃ S : Skeleton T, S.data = d n b :=
      hvalid.mono fun a ha => ⟨⟨a, rfl⟩, ha⟩
    have hmem : MeasurableSet {b : Cells | b ∈ tableRange m ⌊F.scale n * h⌋₊ (F.scale n) T ∧
        ∃ S : Skeleton T, S.data = b} :=
      ((Set.countable_range (d n)).mono inter_subset_left).measurableSet
    have hv' := (ae_map_iff (measurable_of_countable (d n)).aemeasurable hmem).2 hv
    change generalSeedMeasure.map (D n) = r.map (d n) at hmn
    rw [← hmn] at hv'
    filter_upwards [ae_of_ae_map (hD n).aemeasurable hv'] with ω hω
    dsimp only [A]
    rw [onDiscreteTables_apply _ _ hω.1]
    exact skeletonOfTable_data hT0 hω.2
  have haed : ∀ᵐ ω ∂generalSeedMeasure, ∀ᶠ n in atTop, (A n ω).data = D n ω := by
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hgood
    have hall : ∀ᵐ ω ∂generalSeedMeasure, ∀ n : ℕ, n₀ ≤ n → (A n ω).data = D n ω :=
      ae_all_iff.mpr fun n => by
        by_cases hn : n₀ ≤ n
        · exact (hn₀ n hn).mono fun _ he _ => he
        · exact ae_of_all _ fun _ hh => (hn hh).elim
    exact hall.mono fun _ hw => eventually_atTop.mpr ⟨n₀, hw⟩
  have hconv : ∀ᵐ ω ∂generalSeedMeasure,
      Tendsto (fun n => A n ω) atTop (𝓝 (L ω)) ∧
      Tendsto (fun n => gridEdges (hN n) (A n ω)) atTop (𝓝 (continuumEdges (L ω))) ∧
      Tendsto (fun n => reconstructGridPopulation (hN n) (A n ω)) atTop
        (𝓝 (reconstructPopulation (L ω))) := by
    filter_upwards [hc, hL, haed, ae_general_skeleton_divisions (T := T) P hx] with
      ω hω hl hd hdiv
    obtain ⟨S, hS, hs, herr⟩ := hω
    have hSL : S = (L ω).nodes := by
      ext u
      exact (hS u).symm.trans (hl ▸ (L ω).support_eq u)
    obtain ⟨hi, hij⟩ := hdiv (L ω) hl
    apply coupled_skeletons_tendsto hT0 _ _ N hN hmesh _ _ (fun _ => hi) (fun _ => hij)
    · filter_upwards [hs, hd] with n hn he
      ext u
      exact ((A n ω).support_eq u).symm.trans (he ▸ (hn u).1.trans (hSL ▸ Iff.rfl))
    · apply herr.congr'
      filter_upwards [hd] with n hn
      rw [hn, hl, ← hSL]
  have transfer {B : Type} [PseudoMetricSpace B] (R : SampleTree → B → Prop)
      (G : Skeleton T → B) (Gdisc : ℕ → Skeleton T → B)
      (hg : ∀ r S, r.scale = none → S.data = truncate r.cells T → R r (G S))
      (hgd : ∀ r S n, r.scale = some (N n) → S.data = truncate r.cells T → R r (Gdisc n S))
      (hc : ∀ᵐ ω ∂generalSeedMeasure,
        Tendsto (fun n => Gdisc n (A n ω)) atTop (𝓝 (G (L ω)))) :
      SequentialLaw (fun n => discrete m (Y n) (p n) (F.scale n) h (· = k n))
        (generalExperiment h f x) R := by
    let : MeasurableSpace B := borel B
    let g n := onDiscreteTables (m := m) (H := ⌊F.scale n * h⌋₊)
      (N := F.scale n) (T := T) (Gdisc n ∘ skeletonOfTable hT0) (Gdisc n (rootSkeleton hT0))
    have hg' (n : ℕ) : Measurable (g n) := measurable_onDiscreteTables _ _
    have he (n : ℕ) (v : Cells) :
        g n v = Gdisc n (onDiscreteTables (skeletonOfTable hT0) (rootSkeleton hT0)
          (m := m) (H := ⌊F.scale n * h⌋₊) (N := F.scale n) (T := T) v) := by
      by_cases hv : v ∈ tableRange m ⌊F.scale n * h⌋₊ (F.scale n) T
      · rw [show g n v = _ from onDiscreteTables_apply _ _ hv, onDiscreteTables_apply _ _ hv]
        rfl
      · have hn : ¬∃ a : tableRange m ⌊F.scale n * h⌋₊ (F.scale n) T, a.val = v :=
          fun ⟨a, ha⟩ => hv (ha ▸ a.property)
        simp only [g, onDiscreteTables, Function.extend_apply' _ _ _ hn]
    apply weak_of_coupled_skeletons generalSeedMeasure _ _ R
      (fun n ω => Gdisc n (A n ω)) (fun ω => G (L ω))
      (fun n a => g n (d n a)) (fun ω => G (L ω))
    · intro n
      simpa only [Function.comp_def, he, A] using ((hg' n).comp (hD n)).aemeasurable
    · exact hc
    · filter_upwards [hmap, hNe] with n hm hn
      change AEMeasurable (g n ∘ d n) _ ∧ _ ∧ _
      have hmd : Measurable (g n ∘ d n) := measurable_of_countable _
      refine ⟨hmd.aemeasurable, ?_, ?_⟩
      · filter_upwards [ae_discrete_skeleton hT0 (show 0 < F.scale n from hn ▸ hN n)
          (hk1 n)] with a ha
        change R ⟨discreteCells (F.scale n) a, some (F.scale n)⟩ (g n (d n a))
        have hd : d n a ∈ tableRange m ⌊F.scale n * h⌋₊ (F.scale n) T := ⟨a, rfl⟩
        change R _ (onDiscreteTables _ _ (d n a))
        rw [onDiscreteTables_apply _ _ hd]
        exact hgd _ _ n (congrArg some hn.symm) ha
      · change (rootConditioned m _ _ _ _).map (g n ∘ d n) =
          generalSeedMeasure.map (fun ω => Gdisc n (A n ω))
        have hfun : (fun ω => Gdisc n (A n ω)) = g n ∘ D n :=
          funext fun ω => (he n (D n ω)).symm
        rw [hfun, ← Measure.map_map (hg' n) (measurable_of_countable (d n)),
          ← Measure.map_map (hg' n) (hD n), hm]
    · intro hz
      exact ⟨hz, hL.mono fun ω hw => hg _ _ rfl hw, rfl⟩
  refine ⟨transfer _ id (fun _ => id) (fun _ _ _ hs => hs) (fun _ _ _ _ hs => hs)
    (hconv.mono fun _ hw => hw.1), ?_, ?_⟩
  · apply transfer _ continuumEdges (fun n => gridEdges (hN n)) _ _
      (hconv.mono fun _ hw => hw.2.1)
    · intro r S hr hs
      exact ⟨hs, fun _ _ => by simp only [continuumEdges, edgeValue, grid, hr]⟩
    · intro r S n hr hs
      exact ⟨hs, fun _ _ => by simp only [gridEdges, edgeValue, grid, hr]⟩
  · apply transfer _ reconstructPopulation (fun n => reconstructGridPopulation (hN n)) _ _
      (hconv.mono fun _ hw => hw.2.2)
    · intro r S hr hs
      exact ⟨S, hs, fun t => by simp only [reconstructPopulation, population, grid, hr]⟩
    · intro r S n hr hs
      exact ⟨S, hs, fun t => by simp only [reconstructGridPopulation, population, grid, hr]⟩

private theorem skeleton_data_injective {T : ℝ} : Function.Injective (Skeleton.data (T := T)) := by
  intro A B he
  have hn : A.nodes = B.nodes := by
    ext u
    rw [← A.support_eq, ← B.support_eq, he]
  cases A
  cases B
  cases hn
  cases he
  rfl

private theorem edges_unique {T : ℝ} {r : SampleTree} {A B : EdgeSkeleton T}
    (hA : IsEdges T r A) (hB : IsEdges T r B) : A = B := by
  obtain ⟨Ad, Ap, Ab⟩ := A
  obtain ⟨Bd, Bp, Bb⟩ := B
  obtain ⟨hAd, hAp⟩ := hA
  obtain ⟨hBd, hBp⟩ := hB
  have hd : Ad = Bd := skeleton_data_injective (hAd.trans hBd.symm)
  subst Bd
  have hp : Ap = Bp := funext fun u => funext fun q => (hAp u q).trans (hBp u q).symm
  subst Bp
  rfl

private theorem path_unique {T : ℝ} {r : SampleTree} {p q : MassPath T}
    (hp : IsPath T r p) (hq : IsPath T r q) : p = q := by
  obtain ⟨A, hA, hp⟩ := hp
  obtain ⟨B, hB, hq⟩ := hq
  have he : A = B := skeleton_data_injective (hA.trans hB.symm)
  subst B
  cases p with
  | mk p hp' =>
    cases q with
    | mk q hq' =>
      have hv : p = q := funext fun t => (hp t).trans (hq t).symm
      subst q
      rfl

private theorem lawOf_unique {B : Type*} [TopologicalSpace B] {a : Experiment}
    {R : SampleTree → B → Prop}
    (hR : ∀ r b c, R r b → R r c → b = c)
    {ν ν' : @ProbabilityMeasure B (borel B)} (h : LawOf a R ν) (h' : LawOf a R ν') :
    ν = ν' := by
  let : MeasurableSpace B := borel B
  obtain ⟨F, -, hF, hmap⟩ := h
  obtain ⟨G, -, hG, hmap'⟩ := h'
  have he : F =ᵐ[a.measure] G := (hF.and hG).mono fun _ hw => hR _ _ _ hw.1 hw.2
  exact Subtype.ext (hmap.symm.trans ((Measure.map_congr he).trans hmap'))

private theorem weak_of_sequential {B : Type*} [TopologicalSpace B] {a : ℝ → Experiment}
    {b : Experiment} {R : SampleTree → B → Prop}
    (hR : ∀ r b c, R r b → R r c → b = c)
    (hseq : ∀ N : ℕ → ℝ, Tendsto N atTop atTop → SequentialLaw (a ∘ N) b R) :
    Weak a b R := by
  classical
  let : MeasurableSpace B := borel B
  let : BorelSpace B := ⟨rfl⟩
  obtain ⟨_, ν, _, hν, _⟩ := hseq (fun n => (n : ℝ)) tendsto_natCast_atTop_atTop
  have hμ : ∀ᶠ N in atTop, ∃ μ : ProbabilityMeasure B, LawOf (a N) R μ := by
    apply eventually_iff_seq_eventually.mpr
    intro N hN
    obtain ⟨μ, _, hμ, _, _⟩ := hseq N hN
    exact hμ.mono fun n hn => ⟨μ n, hn⟩
  let μ (N : ℝ) : ProbabilityMeasure B :=
    if h : ∃ μ : ProbabilityMeasure B, LawOf (a N) R μ then h.choose else ν
  have hμ' : ∀ᶠ N in atTop, LawOf (a N) R (μ N) := hμ.mono fun N h => by
    simpa only [μ, dite_eq_left h] using h.choose_spec
  refine ⟨μ, ν, hμ', hν, tendsto_of_seq_tendsto ?_⟩
  intro N hN
  obtain ⟨μN, νN, hμN, hνN, hlim⟩ := hseq N hN
  rw [lawOf_unique hR hνN hν] at hlim
  apply hlim.congr'
  filter_upwards [hμN, hN.eventually hμ'] with n hn hm
  exact lawOf_unique hR hn hm

/-- Exact root conditioning transfers the three finite genealogy laws to the general cell
system. The local-limit hypothesis is imposed along each sequence of real scales. -/
theorem finite_transfer {m : ℕ} {h x : ℝ} {f : ℝ → ℝ → ℝ}
    (Y : ℝ → PMF ℕ) (p : ℝ → ℝ) (k : ℝ → ℕ)
    (hx : 0 ≤ x) (hk1 : ∀ N, 1 ≤ k N)
    (hk : Tendsto (fun N => (k N : ℝ) / N) atTop (𝓝 x))
    (hF : ∀ N : ℕ → ℝ, Tendsto N atTop atTop →
      ∃ F : LocalLimitFamily m h f, F.scale = N ∧ F.init = fun n => initLaw (Y (N n)) (p (N n))) :
    FiniteConclusions (fun N => discrete m (Y N) (p N) N h (· = k N))
      (generalExperiment h f x) h := by
  let a N := discrete m (Y N) (p N) N h (· = k N)
  let b := generalExperiment h f x
  have hs (T : ℝ) (hT0 : 0 ≤ T) (hT : T < h) (N : ℕ → ℝ) (hN : Tendsto N atTop atTop) :
      SequentialLaw (a ∘ N) b (fun r (S : Skeleton T) => S.data = truncate r.cells T) ∧
      SequentialLaw (a ∘ N) b (IsEdges T) ∧ SequentialLaw (a ∘ N) b (IsPath T) := by
    obtain ⟨F, hscale, hinit⟩ := hF N hN
    have hc := finite_transfer_sequence F hT0 hT hx (Y ∘ N) (p ∘ N)
      (fun n => by simp [hinit]) (k ∘ N) (fun n => hk1 (N n))
      (by rw [hscale]; exact hk.comp hN)
    simpa only [hscale, Function.comp_def, a, b] using hc
  constructor
  · intro T hT0 hT
    exact weak_of_sequential (fun _ _ _ => path_unique) (fun N hN => (hs T hT0 hT N hN).2.2)
  · intro T hT0 hT
    exact weak_of_sequential (fun _ _ _ ha hb => skeleton_data_injective (ha.trans hb.symm))
      (fun N hN => (hs T hT0 hT N hN).1)
  · intro T hT0 hT
    exact weak_of_sequential (fun _ _ _ => edges_unique) (fun N hN => (hs T hT0 hT N hN).2.1)

private theorem lawOf_continuum_of_general {B : Type*} [TopologicalSpace B]
    {c h x : ℝ} (hc : Admissible c h) (hx : 0 ≤ x) {R : SampleTree → B → Prop}
    (hR : ∀ r b d, R r b → R r d → b = d)
    {ν : @ProbabilityMeasure B (borel B)} (hν : LawOf (generalExperiment h (profile c) x) R ν) :
    LawOf (continuum c h x) R ν := by
  let : MeasurableSpace B := borel B
  obtain ⟨F, hF, hrel, hmap⟩ := hν
  let F₀ := hF.mk F
  have hf : Measurable F₀ := hF.measurable_mk
  have he : ∀ᵐ z ∂generalSeedMeasure, R ((continuum c h x).sample z.1) (F₀ z) := by
    filter_upwards [generalCells_ae_eq_limitCells hc hx, hrel, hF.ae_eq_mk] with z hz hRz hEq
    change R ⟨limitCells c h x z.1, none⟩ (F₀ z)
    rw [← hz]
    change F z = F₀ z at hEq
    exact hEq ▸ hRz
  have hswap : MeasurePreserving Prod.swap generalSeedMeasure generalSeedMeasure :=
    Measure.measurePreserving_swap
  have hsect : ∀ᵐ s ∂seedMeasure, ∀ᵐ ω ∂seedMeasure,
      R ((continuum c h x).sample ω) (F₀ (ω, s)) :=
    Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae he)
  obtain ⟨s, hs⟩ := hsect.exists
  let G (ω : Seeds) := F₀ (ω, s)
  have hg : Measurable G := hf.comp (measurable_id.prodMk measurable_const)
  have hp : MeasurePreserving Prod.fst generalSeedMeasure seedMeasure := measurePreserving_fst
  have hsame : (G ∘ Prod.fst) =ᵐ[generalSeedMeasure] F := by
    filter_upwards [hp.quasiMeasurePreserving.ae hs, he, hF.ae_eq_mk] with z hG h₀ hEq
    exact (hR _ _ _ hG h₀).trans hEq.symm
  refine ⟨G, hg.aemeasurable, hs, ?_⟩
  change seedMeasure.map G = _
  rw [← hp.map_eq, Measure.map_map hg hp.measurable, Measure.map_congr hsame]
  exact hmap

private theorem weak_continuum_of_general {B : Type*} [TopologicalSpace B]
    {a : ℝ → Experiment} {c h x : ℝ} (hc : Admissible c h) (hx : 0 ≤ x)
    {R : SampleTree → B → Prop} (hR : ∀ r b d, R r b → R r d → b = d)
    (hw : Weak a (generalExperiment h (profile c) x) R) :
    Weak a (continuum c h x) R := by
  obtain ⟨μ, ν, hμ, hν, hlim⟩ := hw
  exact ⟨μ, ν, hμ, lawOf_continuum_of_general hc hx hR hν, hlim⟩

/-- Specialization of finite transfer to the signed-sine continuum experiment. -/
theorem finite_transfer_continuum {m : ℕ} {c h x : ℝ}
    (Y : ℝ → PMF ℕ) (p : ℝ → ℝ) (k : ℝ → ℕ)
    (hc : Admissible c h) (hx : 0 ≤ x) (hk1 : ∀ N, 1 ≤ k N)
    (hk : Tendsto (fun N => (k N : ℝ) / N) atTop (𝓝 x))
    (hF : ∀ N : ℕ → ℝ, Tendsto N atTop atTop →
      ∃ F : LocalLimitFamily m h (profile c),
        F.scale = N ∧ F.init = fun n => initLaw (Y (N n)) (p (N n))) :
    FiniteConclusions (fun N => discrete m (Y N) (p N) N h (· = k N))
      (continuum c h x) h := by
  have hw := finite_transfer Y p k hx hk1 hk hF
  constructor
  · intro T hT0 hT
    exact weak_continuum_of_general hc hx (fun _ _ _ => path_unique) (hw.path T hT0 hT)
  · intro T hT0 hT
    exact weak_continuum_of_general hc hx
      (fun _ _ _ ha hb => skeleton_data_injective (ha.trans hb.symm)) (hw.skeleton T hT0 hT)
  · intro T hT0 hT
    exact weak_continuum_of_general hc hx (fun _ _ _ => edges_unique) (hw.edges T hT0 hT)

end DerridaRetaux.Genealogy
