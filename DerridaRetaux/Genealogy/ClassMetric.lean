module

public import DerridaRetaux.Genealogy.Completion
public import DerridaRetaux.Genealogy.Skeleton
public import Mathlib.Topology.MetricSpace.Kuratowski
public import Mathlib.Topology.MetricSpace.Gluing
import Mathlib.Topology.MetricSpace.Closeds

/-! The rooted Gromov–Hausdorff and decorated distances of §7.1. -/

@[expose] public section

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped NNReal

namespace DerridaRetaux.Genealogy

/-! ## Rooted isometry classes -/

private def markMap {X Y : Type*} (f : X → Y) (p : X × ℝ≥0) : Y × ℝ≥0 :=
  (f p.1, p.2)

theorem Same.refl (marked : Bool) (A : Rep) : Same marked A A := by
  refine ⟨IsometryEquiv.refl A.X, rfl, fun _ => ?_⟩
  change id '' A.graph = A.graph
  exact image_id _

theorem Same.symm {marked : Bool} {A B : Rep} (h : Same marked A B) : Same marked B A := by
  obtain ⟨e, hr, hg⟩ := h
  refine ⟨e.symm, by simp [← hr], fun hm => ?_⟩
  rw [← hg hm, image_image]
  convert image_id A.graph using 1
  ext p
  simp

theorem Same.trans {marked : Bool} {A B C : Rep} (h : Same marked A B)
    (k : Same marked B C) : Same marked A C := by
  obtain ⟨e, hr, hg⟩ := h
  obtain ⟨f, hs, hf⟩ := k
  refine ⟨e.trans f, by simp [hr, hs], fun hm => ?_⟩
  rw [← hf hm, ← hg hm, image_image]
  rfl

/-- Rooted isometry with the optional graph condition is an equivalence relation. -/
theorem rooted_decorated_same_relation (marked : Bool) : Equivalence (Same marked) :=
  ⟨Same.refl marked, Same.symm, Same.trans⟩

theorem treeClass_mk_eq_iff {marked : Bool} {A B : Rep} :
    Quot.mk (Same marked) A = Quot.mk (Same marked) B ↔ Same marked A B := by
  let : Setoid Rep := ⟨Same marked, rooted_decorated_same_relation marked⟩
  exact ⟨Quotient.exact, Quot.sound⟩

/-! ## Common embeddings and their costs -/

/-- The manuscript cost of two embeddings into an arbitrary common metric space. -/
def commonCost {E : Type*} [MetricSpace E] (marked : Bool) (A B : Rep)
    (f : A.X → E) (g : B.X → E) : ℝ :=
  let cross := fun p q => dist (f p) (g q)
  let base := max (cross A.root B.root) (hausCost cross)
  if marked then max base (hausCost fun (p : A.graph) (q : B.graph) =>
    cross p.val.1 q.val.1 + dist p.val.2 q.val.2)
  else base

theorem commonCost_ambient (marked : Bool) (A B : Rep) (f : A.X → Ambient)
    (g : B.X → Ambient) : commonCost marked A B f g = embedCost marked A B f g := rfl

private theorem commonCost_congr {E F : Type*} [MetricSpace E] [MetricSpace F]
    {marked : Bool} {A B : Rep} {f : A.X → E} {g : B.X → E}
    {f' : A.X → F} {g' : B.X → F} (h : ∀ p q, dist (f p) (g q) = dist (f' p) (g' q)) :
    commonCost marked A B f g = commonCost marked A B f' g' := by
  simp only [commonCost, h]

/-- The compact union of the two embedded trees admits the same cross-distances in `Ambient`. -/
theorem common_embedding_cost_realizable {E : Type*} [MetricSpace E] (A B : Rep)
    {f : A.X → E} {g : B.X → E} (hf : Isometry f) (hg : Isometry g) :
    ∃ (f' : A.X → Ambient) (g' : B.X → Ambient),
      Isometry f' ∧ Isometry g' ∧ ∀ p q, dist (f' p) (g' q) = dist (f p) (g q) := by
  let S := range f ∪ range g
  have hc : IsCompact S := (isCompact_range hf.continuous).union (isCompact_range hg.continuous)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hc
  let f₀ : A.X → S := fun p => ⟨f p, Or.inl (mem_range_self p)⟩
  let g₀ : B.X → S := fun q => ⟨g q, Or.inr (mem_range_self q)⟩
  have hf₀ : Isometry f₀ := Isometry.of_dist_eq hf.dist_eq
  have hg₀ : Isometry g₀ := Isometry.of_dist_eq hg.dist_eq
  let k := kuratowskiEmbedding S
  have hk : Isometry k := kuratowskiEmbedding.isometry S
  exact ⟨k ∘ f₀, k ∘ g₀, hk.comp hf₀, hk.comp hg₀, fun p q => hk.dist_eq (f₀ p) (g₀ q)⟩

/-- Every pair of representatives has a common realization. -/
theorem common_embeddings_nonempty (A B : Rep) :
    ∃ (f : A.X → Ambient) (g : B.X → Ambient), Isometry f ∧ Isometry g := by
  let f : A.X → A.X × B.X := fun p => (p, B.root)
  let g : B.X → A.X × B.X := fun q => (A.root, q)
  have hf : Isometry f := Isometry.of_dist_eq fun p q => by simp [f, Prod.dist_eq, dist_nonneg]
  have hg : Isometry g := Isometry.of_dist_eq fun p q => by simp [g, Prod.dist_eq, dist_nonneg]
  obtain ⟨f', g', hf', hg', _⟩ := common_embedding_cost_realizable A B hf hg
  exact ⟨f', g', hf', hg'⟩

/-- Each real-valued common cost is bounded below by the root error. -/
theorem root_dist_le_commonCost {E : Type*} [MetricSpace E] (marked : Bool) (A B : Rep)
    (f : A.X → E) (g : B.X → E) : dist (f A.root) (g B.root) ≤ commonCost marked A B f g := by
  cases marked <;> simp only [commonCost, Bool.false_eq_true, ite_false, ite_true]
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_left _ _)

theorem commonCost_nonneg {E : Type*} [MetricSpace E] (marked : Bool) (A B : Rep)
    (f : A.X → E) (g : B.X → E) : 0 ≤ commonCost marked A B f g :=
  dist_nonneg.trans (root_dist_le_commonCost marked A B f g)

private theorem directedCost_le_iff {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [CompactSpace P] [CompactSpace Q] [Nonempty P] [Nonempty Q]
    {cross : P → Q → ℝ} (hc : Continuous (fun z : P × Q => cross z.1 z.2)) {r : ℝ} :
    (⨆ p, ⨅ q, cross p q) ≤ r ↔ ∀ p, ∃ q, cross p q ≤ r := by
  have row (p : P) : ∃ q, cross p q = ⨅ t, cross p t := by
    have h : Continuous (cross p) := hc.comp (continuous_const.prodMk continuous_id)
    obtain ⟨q, _, hq⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty h.continuousOn
    have hq' : ∀ t, cross p q ≤ cross p t := fun t => hq (mem_univ t)
    refine ⟨q, le_antisymm (le_ciInf hq') (ciInf_le ?_ q)⟩
    exact ⟨cross p q, forall_mem_range.mpr hq'⟩
  have hb : BddAbove (range fun p => ⨅ q, cross p q) := by
    obtain ⟨M, hM⟩ := (isCompact_range hc).bddAbove
    refine ⟨M, forall_mem_range.mpr fun p => ?_⟩
    obtain ⟨q, hq⟩ := row p
    exact hq ▸ hM (mem_range_self (p, q))
  rw [ciSup_le_iff hb]
  constructor
  · intro h p
    obtain ⟨q, hq⟩ := row p
    exact ⟨q, hq.trans_le (h p)⟩
  · intro h p
    obtain ⟨q, hq⟩ := h p
    have hb' : BddBelow (range (cross p)) :=
      (isCompact_range (hc.comp (continuous_const.prodMk continuous_id))).bddBelow
    exact (ciInf_le hb' q).trans hq

private theorem hausCost_le_iff {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [CompactSpace P] [CompactSpace Q] [Nonempty P] [Nonempty Q]
    {cross : P → Q → ℝ} (hc : Continuous (fun z : P × Q => cross z.1 z.2)) {r : ℝ} :
    hausCost cross ≤ r ↔ (∀ p, ∃ q, cross p q ≤ r) ∧ (∀ q, ∃ p, cross p q ≤ r) := by
  rw [hausCost, max_le_iff]
  exact and_congr (directedCost_le_iff hc)
    (directedCost_le_iff (cross := fun q p => cross p q)
      (hc.comp (continuous_snd.prodMk continuous_fst)))

/-- A cost is at most `r` exactly when the roots and both directed sets of matches have
error at most `r`. Graph matches use the sum of spatial and mark distances. -/
theorem commonCost_le_iff {E : Type*} [MetricSpace E] {marked : Bool} {A B : Rep}
    {f : A.X → E} {g : B.X → E} (hf : Continuous f) (hg : Continuous g) {r : ℝ} :
    commonCost marked A B f g ≤ r ↔
      dist (f A.root) (g B.root) ≤ r ∧
      ((∀ p, ∃ q, dist (f p) (g q) ≤ r) ∧ (∀ q, ∃ p, dist (f p) (g q) ≤ r)) ∧
      (marked = true →
        (∀ p : A.graph, ∃ q : B.graph, dist (f p.val.1) (g q.val.1) + dist p.val.2 q.val.2 ≤ r) ∧
        (∀ q : B.graph, ∃ p : A.graph, dist (f p.val.1) (g q.val.1) + dist p.val.2 q.val.2 ≤ r)) := by
  let : Nonempty A.X := ⟨A.root⟩
  let : Nonempty B.X := ⟨B.root⟩
  let : Nonempty A.graph := A.nonempty_graph.to_subtype
  let : Nonempty B.graph := B.nonempty_graph.to_subtype
  let : CompactSpace A.graph := isCompact_iff_compactSpace.mp A.compact_graph
  let : CompactSpace B.graph := isCompact_iff_compactSpace.mp B.compact_graph
  have ht : Continuous (fun z : A.X × B.X => dist (f z.1) (g z.2)) :=
    (hf.comp continuous_fst).dist (hg.comp continuous_snd)
  have ha : Continuous (fun p : A.graph => p.val) := continuous_subtype_val
  have hb : Continuous (fun q : B.graph => q.val) := continuous_subtype_val
  have hm : Continuous (fun z : A.graph × B.graph =>
      dist (f z.1.val.1) (g z.2.val.1) + dist z.1.val.2 z.2.val.2) :=
    ((hf.comp (continuous_fst.comp (ha.comp continuous_fst))).dist
      (hg.comp (continuous_fst.comp (hb.comp continuous_snd)))).add
      ((continuous_snd.comp (ha.comp continuous_fst)).dist
        (continuous_snd.comp (hb.comp continuous_snd)))
  have htree := hausCost_le_iff (cross := fun p q => dist (f p) (g q)) ht (r := r)
  have hgraph := hausCost_le_iff (cross := fun (p : A.graph) (q : B.graph) =>
    dist (f p.val.1) (g q.val.1) + dist p.val.2 q.val.2) hm (r := r)
  cases marked <;>
    simp only [commonCost, Bool.false_eq_true, ite_false, ite_true, true_implies, false_implies,
      max_le_iff, htree, hgraph, and_true, and_assoc]

private theorem matches_reindex {P Q P' Q' : Type*} {u : P → P'} {v : Q → Q'}
    (hu : Function.Surjective u) (hv : Function.Surjective v) (s : P' → Q' → Prop) :
    (∀ p, ∃ q, s (u p) (v q)) ↔ ∀ p, ∃ q, s p q := by
  simp only [← hv.exists (p := s (u _))]
  exact (hu.forall (p := fun p => ∃ q, s p q)).symm

private theorem commonCost_representatives {E : Type*} [MetricSpace E] {marked : Bool}
    {A B A' B' : Rep} (hA : Same marked A A') (hB : Same marked B B')
    {f : A'.X → E} {g : B'.X → E} (hf : Continuous f) (hg : Continuous g) :
    ∃ (e : A.X ≃ᵢ A'.X) (e' : B.X ≃ᵢ B'.X),
      commonCost marked A B (f ∘ e) (g ∘ e') = commonCost marked A' B' f g := by
  obtain ⟨e, he, heG⟩ := hA
  obtain ⟨e', he', heG'⟩ := hB
  refine ⟨e, e', eq_of_forall_ge_iff fun r => ?_⟩
  rw [commonCost_le_iff (hf.comp e.isometry.continuous) (hg.comp e'.isometry.continuous),
    commonCost_le_iff hf hg]
  simp only [Function.comp_apply, he, he']
  apply and_congr Iff.rfl
  refine and_congr (and_congr
    (matches_reindex e.surjective e'.surjective (fun p q => dist (f p) (g q) ≤ r))
    (matches_reindex e'.surjective e.surjective (fun q p => dist (f p) (g q) ≤ r))) ?_
  apply forall_congr'
  intro hm
  let u : A.graph → A'.graph := fun p => ⟨markMap e p, heG hm ▸ mem_image_of_mem _ p.property⟩
  let v : B.graph → B'.graph := fun q => ⟨markMap e' q, heG' hm ▸ mem_image_of_mem _ q.property⟩
  have hu : Function.Surjective u := by
    intro p
    have hp : p.val ∈ (fun x : A.X × ℝ≥0 => (e x.1, x.2)) '' A.graph := by
      rw [heG hm]
      exact p.property
    obtain ⟨x, hx, hxp⟩ := hp
    exact ⟨⟨x, hx⟩, Subtype.ext hxp⟩
  have hv : Function.Surjective v := by
    intro q
    have hq : q.val ∈ (fun y : B.X × ℝ≥0 => (e' y.1, y.2)) '' B.graph := by
      rw [heG' hm]
      exact q.property
    obtain ⟨y, hy, hyq⟩ := hq
    exact ⟨⟨y, hy⟩, Subtype.ext hyq⟩
  change ((∀ p, ∃ q, dist (f (u p).val.1) (g (v q).val.1) + dist (u p).val.2 (v q).val.2 ≤ r) ∧
    (∀ q, ∃ p, dist (f (u p).val.1) (g (v q).val.1) + dist (u p).val.2 (v q).val.2 ≤ r)) ↔ _
  exact and_congr
    (matches_reindex hu hv (fun p q => dist (f p.val.1) (g q.val.1) + dist p.val.2 q.val.2 ≤ r))
    (matches_reindex hv hu (fun q p => dist (f p.val.1) (g q.val.1) + dist p.val.2 q.val.2 ≤ r))

/-- Costs of isometric embeddings of the given representatives into the fixed ambient. -/
def fixedCosts (marked : Bool) (A B : Rep) : Set ℝ :=
  {r | ∃ (f : A.X → Ambient) (g : B.X → Ambient),
    Isometry f ∧ Isometry g ∧ r = embedCost marked A B f g}

theorem fixedCosts_nonempty (marked : Bool) (A B : Rep) : (fixedCosts marked A B).Nonempty := by
  obtain ⟨f, g, hf, hg⟩ := common_embeddings_nonempty A B
  exact ⟨_, f, g, hf, hg, rfl⟩

theorem fixedCosts_bddBelow (marked : Bool) (A B : Rep) : BddBelow (fixedCosts marked A B) :=
  ⟨0, by
    rintro r ⟨f, g, _, _, rfl⟩
    exact commonCost_nonneg marked A B f g⟩

theorem classDist_mk_eq_fixed_infimum (marked : Bool) (A B : Rep) :
    classDist (Quot.mk (Same marked) A) (Quot.mk (Same marked) B) = sInf (fixedCosts marked A B) := by
  unfold classDist
  apply congrArg sInf
  ext r
  constructor
  · rintro ⟨A', B', f, g, hA, hB, hf, hg, rfl⟩
    obtain ⟨e, e', he⟩ := commonCost_representatives
      (treeClass_mk_eq_iff.mp hA.symm) (treeClass_mk_eq_iff.mp hB.symm) hf.continuous hg.continuous
    exact ⟨f ∘ e, g ∘ e', hf.comp e.isometry, hg.comp e'.isometry, he.symm⟩
  · rintro ⟨f, g, hf, hg, rfl⟩
    exact ⟨A, B, f, g, rfl, rfl, hf, hg, rfl⟩

universe u

/-- For any universe of common ambient spaces, the infimum is the manuscript's
rooted Gromov–Hausdorff infimum for `false` and its decorated infimum for `true`. -/
theorem classDist_eq_manuscript_infimum (marked : Bool) (A B : Rep) :
    classDist (Quot.mk (Same marked) A) (Quot.mk (Same marked) B) =
      sInf {r | ∃ (E : Type u) (m : MetricSpace E) (f : A.X → E) (g : B.X → E),
        @Isometry _ _ _ m.toPseudoEMetricSpace f ∧ @Isometry _ _ _ m.toPseudoEMetricSpace g ∧
        r = @commonCost E m marked A B f g} := by
  rw [classDist_mk_eq_fixed_infimum]
  congr 1
  ext r
  constructor
  · rintro ⟨f, g, hf, hg, rfl⟩
    let up : Ambient → ULift.{u} Ambient := ULift.up
    have hu : Isometry up := Isometry.of_dist_eq fun _ _ => rfl
    exact ⟨_, inferInstance, up ∘ f, up ∘ g, hu.comp hf, hu.comp hg,
      commonCost_congr (fun _ _ => rfl)⟩
  · rintro ⟨E, m, f, g, hf, hg, rfl⟩
    let := m
    obtain ⟨f', g', hf', hg', h⟩ := common_embedding_cost_realizable A B hf hg
    exact ⟨f', g', hf', hg', commonCost_congr (fun p q => (h p q).symm)⟩

/-- The class distance is bounded by the cost of any pair of common isometric embeddings. -/
theorem classDist_le_commonCost {E : Type*} [MetricSpace E] {marked : Bool} {A B : Rep}
    {f : A.X → E} {g : B.X → E} (hf : Isometry f) (hg : Isometry g) :
    classDist (Quot.mk (Same marked) A) (Quot.mk (Same marked) B) ≤ commonCost marked A B f g := by
  rw [classDist_mk_eq_fixed_infimum]
  obtain ⟨f', g', hf', hg', h⟩ := common_embedding_cost_realizable A B hf hg
  exact csInf_le (fixedCosts_bddBelow marked A B)
    ⟨f', g', hf', hg', commonCost_congr (fun p q => (h p q).symm)⟩

/-- Every strict upper bound on the class distance admits a common realization below it. -/
theorem exists_commonCost_lt {marked : Bool} {A B : Rep} {r : ℝ}
    (h : classDist (Quot.mk (Same marked) A) (Quot.mk (Same marked) B) < r) :
    ∃ (f : A.X → Ambient) (g : B.X → Ambient),
      Isometry f ∧ Isometry g ∧ commonCost marked A B f g < r := by
  rw [classDist_mk_eq_fixed_infimum] at h
  obtain ⟨_, ⟨f, g, hf, hg, rfl⟩, hc⟩ :=
    exists_lt_of_csInf_lt (fixedCosts_nonempty marked A B) h
  exact ⟨f, g, hf, hg, hc⟩

/-! ## Metric axioms -/

theorem classDist_nonneg {marked : Bool} (a b : TreeClass marked) : 0 ≤ classDist a b := by
  induction a using Quot.inductionOn with
  | _ A =>
    induction b using Quot.inductionOn with
    | _ B =>
      rw [classDist_mk_eq_fixed_infimum]
      apply le_csInf (fixedCosts_nonempty marked A B)
      rintro r ⟨f, g, _, _, rfl⟩
      exact commonCost_nonneg marked A B f g

@[simp] theorem classDist_self {marked : Bool} (a : TreeClass marked) : classDist a a = 0 := by
  induction a using Quot.inductionOn with
  | _ A =>
    let f := kuratowskiEmbedding A.X
    have hf : Isometry f := kuratowskiEmbedding.isometry A.X
    refine le_antisymm ((classDist_le_commonCost hf hf).trans ?_) (classDist_nonneg _ _)
    exact (commonCost_le_iff hf.continuous hf.continuous).2
      ⟨by simp, ⟨fun p => ⟨p, by simp⟩, fun q => ⟨q, by simp⟩⟩,
        fun _ => ⟨fun p => ⟨p, by simp⟩, fun q => ⟨q, by simp⟩⟩⟩

private theorem commonCost_comm {E : Type*} [MetricSpace E] (marked : Bool) (A B : Rep)
    (f : A.X → E) (g : B.X → E) :
    commonCost marked A B f g = commonCost marked B A g f := by
  have ht : hausCost (fun p q => dist (f p) (g q)) =
      hausCost (fun q p => dist (g q) (f p)) := by
    simp only [hausCost, dist_comm (g _), max_comm]
  have hm : hausCost (fun (p : A.graph) (q : B.graph) =>
      dist (f p.val.1) (g q.val.1) + dist p.val.2 q.val.2) =
      hausCost (fun (q : B.graph) (p : A.graph) =>
        dist (g q.val.1) (f p.val.1) + dist q.val.2 p.val.2) := by
    have swap : (fun (q : B.graph) (p : A.graph) =>
        dist (g q.val.1) (f p.val.1) + dist q.val.2 p.val.2) =
        (fun q p => dist (f p.val.1) (g q.val.1) + dist p.val.2 q.val.2) :=
      funext fun q => funext fun p => congrArg₂ (· + ·) (dist_comm _ _) (dist_comm _ _)
    rw [swap, hausCost, hausCost, max_comm]
  simp only [commonCost, ht, hm, dist_comm (g B.root)]

theorem classDist_comm {marked : Bool} (a b : TreeClass marked) : classDist a b = classDist b a := by
  induction a using Quot.inductionOn with
  | _ A =>
    induction b using Quot.inductionOn with
    | _ B =>
      simp only [classDist_mk_eq_fixed_infimum]
      congr 1
      ext r
      constructor
      · rintro ⟨f, g, hf, hg, rfl⟩
        exact ⟨g, f, hg, hf, commonCost_comm marked A B f g⟩
      · rintro ⟨g, f, hg, hf, rfl⟩
        exact ⟨f, g, hf, hg, commonCost_comm marked B A g f⟩

private theorem commonCost_triangle {E : Type*} [MetricSpace E] {marked : Bool} {A B C : Rep}
    {f : A.X → E} {g : B.X → E} {k : C.X → E}
    (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) {r s : ℝ}
    (h₁ : commonCost marked A B f g ≤ r) (h₂ : commonCost marked B C g k ≤ s) :
    commonCost marked A C f k ≤ r + s := by
  obtain ⟨hr, ⟨hAB, hBA⟩, hG⟩ := (commonCost_le_iff hf hg).1 h₁
  obtain ⟨hs, ⟨hBC, hCB⟩, hH⟩ := (commonCost_le_iff hg hk).1 h₂
  refine (commonCost_le_iff hf hk).2 ⟨(dist_triangle _ (g B.root) _).trans (add_le_add hr hs),
    ⟨?_, ?_⟩, ?_⟩
  · intro a
    obtain ⟨b, hab⟩ := hAB a
    obtain ⟨c, hbc⟩ := hBC b
    exact ⟨c, (dist_triangle _ (g b) _).trans (add_le_add hab hbc)⟩
  · intro c
    obtain ⟨b, hbc⟩ := hCB c
    obtain ⟨a, hab⟩ := hBA b
    exact ⟨a, (dist_triangle _ (g b) _).trans (add_le_add hab hbc)⟩
  · intro hm
    obtain ⟨hAB', hBA'⟩ := hG hm
    obtain ⟨hBC', hCB'⟩ := hH hm
    have bound (a : A.graph) (b : B.graph) (c : C.graph)
        (hab : dist (f a.val.1) (g b.val.1) + dist a.val.2 b.val.2 ≤ r)
        (hbc : dist (g b.val.1) (k c.val.1) + dist b.val.2 c.val.2 ≤ s) :
        dist (f a.val.1) (k c.val.1) + dist a.val.2 c.val.2 ≤ r + s := by
      have hspace := dist_triangle (f a.val.1) (g b.val.1) (k c.val.1)
      have hmark := dist_triangle a.val.2 b.val.2 c.val.2
      linarith
    constructor
    · intro a
      obtain ⟨b, hab⟩ := hAB' a
      obtain ⟨c, hbc⟩ := hBC' b
      exact ⟨c, bound a b c hab hbc⟩
    · intro c
      obtain ⟨b, hbc⟩ := hCB' c
      obtain ⟨a, hab⟩ := hBA' b
      exact ⟨a, bound a b c hab hbc⟩

/-- Glue two realizations along the middle tree and pass to the infimum. -/
theorem classDist_triangle {marked : Bool} (a b c : TreeClass marked) :
    classDist a c ≤ classDist a b + classDist b c := by
  induction a using Quot.inductionOn with
  | _ A =>
    induction b using Quot.inductionOn with
    | _ B =>
      induction c using Quot.inductionOn with
      | _ C =>
        apply le_of_forall_pos_le_add
        intro ε hε
        let r := classDist (Quot.mk (Same marked) A) (Quot.mk (Same marked) B) + ε / 2
        let s := classDist (Quot.mk (Same marked) B) (Quot.mk (Same marked) C) + ε / 2
        obtain ⟨f, g, hf, hg, hr⟩ := exists_commonCost_lt (r := r) (marked := marked) (A := A) (B := B)
          (lt_add_of_pos_right _ (half_pos hε))
        obtain ⟨g', k, hg', hk, hs⟩ := exists_commonCost_lt (r := s) (marked := marked) (A := B) (B := C)
          (lt_add_of_pos_right _ (half_pos hε))
        let : Nonempty B.X := ⟨B.root⟩
        let left := Metric.toGlueL hg hg'
        let right := Metric.toGlueR hg hg'
        have hl := Metric.toGlueL_isometry hg hg'
        have hi := Metric.toGlueR_isometry hg hg'
        have he : left ∘ g = right ∘ g' := Metric.toGlue_commute hg hg'
        have hab : commonCost marked A B (left ∘ f) (left ∘ g) ≤ r :=
          (commonCost_congr (fun p q => hl.dist_eq (f p) (g q))).trans_le hr.le
        have hbc : commonCost marked B C (left ∘ g) (right ∘ k) ≤ s := by
          rw [he]
          exact (commonCost_congr (fun p q => hi.dist_eq (g' p) (k q))).trans_le hs.le
        have h := (classDist_le_commonCost (marked := marked) (hl.comp hf) (hi.comp hk)).trans
          (commonCost_triangle (hl.comp hf).continuous (hl.comp hg).continuous (hi.comp hk).continuous
            hab hbc)
        dsimp [r, s] at h
        linarith

/-! ## Compactness of correspondences -/

/-- A correspondence of zero distortion is the graph of an onto isometry. -/
private theorem relation_isometry {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {R : Set (X × Y)} (hX : ∀ x, ∃ y, (x, y) ∈ R) (hY : ∀ y, ∃ x, (x, y) ∈ R)
    (hd : ∀ p ∈ R, ∀ q ∈ R, dist p.1 q.1 = dist p.2 q.2) :
    ∃ e : X ≃ᵢ Y, ∀ x y, (x, y) ∈ R ↔ e x = y := by
  choose f hf using hX
  choose g hg using hY
  have single (x : X) (y : Y) (hy : (x, y) ∈ R) : f x = y :=
    eq_of_dist_eq_zero ((hd (x, f x) (hf x) (x, y) hy).symm.trans (dist_self _))
  let e := IsometryEquiv.mk' f g (fun y => single (g y) y (hg y))
    (Isometry.of_dist_eq fun x x' => (hd (x, f x) (hf x) (x', f x') (hf x')).symm)
  refine ⟨e, fun x y => ⟨single x y, ?_⟩⟩
  change f x = y → (x, y) ∈ R
  rintro rfl
  exact hf x

private theorem mem_hyperspace_limit {X : Type*} [MetricSpace X]
    {l : Filter ℕ} [l.NeBot] {S : ℕ → NonemptyCompacts X} {R : NonemptyCompacts X}
    {p : ℕ → X} {q : X} (hS : Tendsto S l (𝓝 R)) (hp : Tendsto p l (𝓝 q))
    (hm : ∀ n, p n ∈ (S n : Set X)) : q ∈ (R : Set X) := by
  apply (R.isCompact.isClosed.mem_iff_infDist_zero R.nonempty).2
  have ht := (NonemptyCompacts.lipschitz_infDist.continuous.tendsto (q, R)).comp
    (hp.prodMk_nhds hS)
  have he : (fun n => Metric.infDist (p n) (↑(S n) : Set X)) = fun _ => 0 :=
    funext fun n => Metric.infDist_zero_of_mem (hm n)
  change Tendsto (fun n => Metric.infDist (p n) (↑(S n) : Set X)) l
    (𝓝 (Metric.infDist q (R : Set X))) at ht
  rw [he] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

private theorem eventually_matched {X D : Type*} [MetricSpace X] [MetricSpace D] [CompactSpace D]
    {S : ℕ → NonemptyCompacts X} {R : NonemptyCompacts X} {ε : ℕ → ℝ}
    (hS : Tendsto S atTop (𝓝 R)) (hε : Tendsto ε atTop (𝓝 0))
    {p : D → X} {v : D → ℝ} (hp : Continuous p) (hv : Continuous v)
    (h : ∀ n, ∃ d, p d ∈ (S n : Set X) ∧ v d ≤ ε n) :
    ∃ d, p d ∈ (R : Set X) ∧ v d ≤ 0 := by
  choose d hd hvd using h
  obtain ⟨d₀, φ, hφ, hd₀⟩ := CompactSpace.tendsto_subseq d
  have htop := hφ.tendsto_atTop
  exact ⟨d₀, mem_hyperspace_limit (hS.comp htop) ((hp.tendsto _).comp hd₀) (fun n => hd (φ n)),
    le_of_tendsto_of_tendsto' ((hv.tendsto _).comp hd₀) (hε.comp htop) (fun n => hvd (φ n))⟩

private theorem approximate_hyperspace_limit {X : Type*} [MetricSpace X]
    {S : ℕ → NonemptyCompacts X} {R : NonemptyCompacts X} (hS : Tendsto S atTop (𝓝 R))
    {p : X} (hp : p ∈ (R : Set X)) :
    ∃ q : ℕ → X, (∀ n, q n ∈ (S n : Set X)) ∧ Tendsto q atTop (𝓝 p) := by
  have hex (n : ℕ) : ∃ q ∈ (S n : Set X), dist q p ≤ dist (S n) R := by
    obtain ⟨q, hq, he⟩ := (S n).isCompact.exists_infDist_eq_dist (S n).nonempty p
    refine ⟨q, hq, ?_⟩
    rw [dist_comm q p, ← he, dist_comm (S n), NonemptyCompacts.dist_eq]
    exact Metric.infDist_le_hausdorffDist_of_mem hp (edist_ne_top R (S n))
  choose q hq hle using hex
  exact ⟨q, hq, tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) hle (tendsto_iff_dist_tendsto_zero.1 hS))⟩

private theorem same_of_classDist_zero {marked : Bool} {A B : Rep}
    (h : classDist (Quot.mk (Same marked) A) (Quot.mk (Same marked) B) = 0) :
    Same marked A B := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε₀ : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex (n : ℕ) : ∃ (f : A.X → Ambient) (g : B.X → Ambient),
      Isometry f ∧ Isometry g ∧ commonCost marked A B f g < ε n :=
    exists_commonCost_lt (h ▸ hε n)
  choose f g hf hg hc using hex
  have controls (n : ℕ) := (commonCost_le_iff (hf n).continuous (hg n).continuous).1 (hc n).le
  let S (n : ℕ) : NonemptyCompacts (A.X × B.X) :=
    { carrier := {p : A.X × B.X | dist (f n p.1) (g n p.2) ≤ ε n}
      isCompact' := (isClosed_le (((hf n).continuous.comp continuous_fst).dist
        ((hg n).continuous.comp continuous_snd)) continuous_const).isCompact
      nonempty' := ⟨(A.root, B.root), (controls n).1⟩ }
  obtain ⟨R, φ, hφ, hR⟩ := CompactSpace.tendsto_subseq S
  have hεφ := hε₀.comp hφ.tendsto_atTop
  have left (a : A.X) : ∃ b, (a, b) ∈ (R : Set (A.X × B.X)) := by
    obtain ⟨b, hb, _⟩ := eventually_matched hR hεφ
      (p := fun b : B.X => (a, b)) (v := fun _ => 0)
      (continuous_const.prodMk continuous_id) continuous_const (fun n => by
        obtain ⟨b, hb⟩ := (controls (φ n)).2.1.1 a
        exact ⟨b, hb, (hε _).le⟩)
    exact ⟨b, hb⟩
  have right (b : B.X) : ∃ a, (a, b) ∈ (R : Set (A.X × B.X)) := by
    obtain ⟨a, ha, _⟩ := eventually_matched hR hεφ
      (p := fun a : A.X => (a, b)) (v := fun _ => 0)
      (continuous_id.prodMk continuous_const) continuous_const (fun n => by
        obtain ⟨a, ha⟩ := (controls (φ n)).2.1.2 b
        exact ⟨a, ha, (hε _).le⟩)
    exact ⟨a, ha⟩
  have distortion (p : A.X × B.X) (hp : p ∈ (R : Set (A.X × B.X)))
      (q : A.X × B.X) (hq : q ∈ (R : Set (A.X × B.X))) :
      dist p.1 q.1 = dist p.2 q.2 := by
    obtain ⟨p', hp', hp₀⟩ := approximate_hyperspace_limit hR hp
    obtain ⟨q', hq', hq₀⟩ := approximate_hyperspace_limit hR hq
    have h₁ : Tendsto (fun n => dist (p' n).1 (q' n).1) atTop (𝓝 (dist p.1 q.1)) :=
      ((continuous_fst.tendsto p).comp hp₀).dist ((continuous_fst.tendsto q).comp hq₀)
    have h₂ : Tendsto (fun n => dist (p' n).2 (q' n).2) atTop (𝓝 (dist p.2 q.2)) :=
      ((continuous_snd.tendsto p).comp hp₀).dist ((continuous_snd.tendsto q).comp hq₀)
    have herr (n : ℕ) : |dist (p' n).1 (q' n).1 - dist (p' n).2 (q' n).2| ≤ 2 * ε (φ n) := by
      let i := φ n
      have hp₁ : dist (f i (p' n).1) (g i (p' n).2) ≤ ε i := hp' n
      have hq₁ : dist (f i (q' n).1) (g i (q' n).2) ≤ ε i := hq' n
      have ha := dist_triangle4 (f i (p' n).1) (g i (p' n).2) (g i (q' n).2) (f i (q' n).1)
      have hb := dist_triangle4 (g i (p' n).2) (f i (p' n).1) (f i (q' n).1) (g i (q' n).2)
      rw [dist_comm (g i (q' n).2) (f i (q' n).1), (hf i).dist_eq, (hg i).dist_eq] at ha
      rw [dist_comm (g i (p' n).2) (f i (p' n).1), (hg i).dist_eq, (hf i).dist_eq] at hb
      change _ ≤ 2 * ε i
      exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    have ht : Tendsto (fun n => 2 * ε (φ n)) atTop (𝓝 0) := by
      have ht' : Tendsto (fun n => 2 * ε (φ n)) atTop (𝓝 (2 * (0 : ℝ))) :=
        tendsto_const_nhds.mul hεφ
      simpa only [mul_zero] using ht'
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
      (le_of_tendsto_of_tendsto' (h₁.sub h₂).abs ht herr) (abs_nonneg _)))
  obtain ⟨e, he⟩ := relation_isometry left right distortion
  refine ⟨e, (he _ _).1 (mem_hyperspace_limit hR tendsto_const_nhds
    (fun n => (controls (φ n)).1)), fun hm => ?_⟩
  let : CompactSpace A.graph := isCompact_iff_compactSpace.mp A.compact_graph
  let : CompactSpace B.graph := isCompact_iff_compactSpace.mp B.compact_graph
  apply Subset.antisymm
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hz⟩ := eventually_matched hR hεφ
      (p := fun b : B.graph => (a.1, b.val.1)) (v := fun b => dist a.2 b.val.2)
      (continuous_const.prodMk (continuous_fst.comp continuous_subtype_val))
      (continuous_const.dist (continuous_snd.comp continuous_subtype_val)) (fun n => by
        obtain ⟨b, hb⟩ := ((controls (φ n)).2.2 hm).1 ⟨a, ha⟩
        exact ⟨b, (le_add_of_nonneg_right dist_nonneg).trans hb,
          (le_add_of_nonneg_left dist_nonneg).trans hb⟩)
    have hspace := (he _ _).1 hb
    have hmark := eq_of_dist_eq_zero (le_antisymm hz dist_nonneg)
    simpa only [hspace, hmark, Prod.mk.eta] using b.property
  · intro b hb
    obtain ⟨a, ha, hz⟩ := eventually_matched hR hεφ
      (p := fun a : A.graph => (a.val.1, b.1)) (v := fun a => dist a.val.2 b.2)
      ((continuous_fst.comp continuous_subtype_val).prodMk continuous_const)
      ((continuous_snd.comp continuous_subtype_val).dist continuous_const) (fun n => by
        obtain ⟨a, ha⟩ := ((controls (φ n)).2.2 hm).2 ⟨b, hb⟩
        exact ⟨a, (le_add_of_nonneg_right dist_nonneg).trans ha,
          (le_add_of_nonneg_left dist_nonneg).trans ha⟩)
    exact ⟨a.val, a.property, Prod.ext ((he _ _).1 ha)
      (eq_of_dist_eq_zero (le_antisymm hz dist_nonneg))⟩

/-- Zero rooted or decorated distance forces equality of the two classes. -/
theorem classDist_separates_classes {marked : Bool} (a b : TreeClass marked)
    (h : classDist a b = 0) : a = b := by
  revert h
  induction a using Quot.inductionOn with
  | _ A =>
    induction b using Quot.inductionOn with
    | _ B =>
      intro h
      exact Quot.sound (same_of_classDist_zero h)

/-- The class metric with the topology already used in the convergence statements. -/
instance rooted_decorated_metric_instance {marked : Bool} : MetricSpace (TreeClass marked) :=
  MetricSpace.ofDistTopology classDist classDist_self classDist_comm classDist_triangle
    (ballTopology_open_iff _ classDist_self classDist_triangle) classDist_separates_classes

@[simp] theorem treeClass_dist_eq {marked : Bool} (a b : TreeClass marked) :
    dist a b = classDist a b := rfl

/-- The given topology is definitionally the topology of the class metric. -/
theorem treeClass_metric_topology {marked : Bool} :
    (rooted_decorated_metric_instance (marked := marked)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      ballTopology (classDist (marked := marked)) := rfl

/-! ## Uniqueness of completion -/

/-- The completion relation determines the rooted class, including its graph when marked. -/
theorem completion_relation_unique {marked : Bool} {h : ℝ} {a : SampleTree}
    {q q' : TreeClass marked} (hq : IsCompletion marked h a q)
    (hq' : IsCompletion marked h a q') : q = q' := by
  obtain ⟨A, f, rfl, hf, hd, ⟨p, hp, hr⟩, hG⟩ := hq
  obtain ⟨B, g, rfl, hg, hd', ⟨p', hp', hr'⟩, hG'⟩ := hq'
  have heq : p = p' := Subtype.ext (hp.trans hp'.symm)
  subst p'
  let S := range (fun p => (f p, g p))
  let R := closure S
  have hR : IsCompact R := isClosed_closure.isCompact
  have left (x : A.X) : ∃ y, (x, y) ∈ R := by
    have hrange : range f ⊆ Prod.fst '' R := by
      rintro _ ⟨p, rfl⟩
      exact ⟨_, subset_closure (mem_range_self p), rfl⟩
    have hx : x ∈ closure (range f) := hf x
    obtain ⟨⟨_, y⟩, hy, rfl⟩ := closure_minimal hrange (hR.image continuous_fst).isClosed hx
    exact ⟨y, hy⟩
  have right (y : B.X) : ∃ x, (x, y) ∈ R := by
    have hrange : range g ⊆ Prod.snd '' R := by
      rintro _ ⟨p, rfl⟩
      exact ⟨_, subset_closure (mem_range_self p), rfl⟩
    have hy : y ∈ closure (range g) := hg y
    obtain ⟨⟨x, _⟩, hx, rfl⟩ := closure_minimal hrange (hR.image continuous_snd).isClosed hy
    exact ⟨x, hx⟩
  have hclosed : IsClosed {v : (A.X × B.X) × (A.X × B.X) |
      dist v.1.1 v.2.1 = dist v.1.2 v.2.2} :=
    isClosed_eq ((continuous_fst.comp continuous_fst).dist (continuous_fst.comp continuous_snd))
      ((continuous_snd.comp continuous_fst).dist (continuous_snd.comp continuous_snd))
  have hsub : S ×ˢ S ⊆ {v : (A.X × B.X) × (A.X × B.X) |
      dist v.1.1 v.2.1 = dist v.1.2 v.2.2} := by
    rintro ⟨_, _⟩ ⟨⟨p, rfl⟩, ⟨r, rfl⟩⟩
    exact (hd p r).trans (hd' p r).symm
  have hsub' := closure_minimal hsub hclosed
  rw [closure_prod_eq] at hsub'
  have hdist (u : A.X × B.X) (hu : u ∈ R) (v : A.X × B.X) (hv : v ∈ R) :
      dist u.1 v.1 = dist u.2 v.2 :=
    hsub' (show (u, v) ∈ closure S ×ˢ closure S from ⟨hu, hv⟩)
  obtain ⟨e, he⟩ := relation_isometry left right hdist
  have hedge (p : SegmentPoint h a) : e (f p) = g p :=
    (he _ _).1 (subset_closure (mem_range_self p))
  apply Quot.sound
  refine ⟨e, by rw [← hr, ← hr', hedge], fun hm => ?_⟩
  let F := e.toHomeomorph.prodCongr (Homeomorph.refl ℝ≥0)
  change F '' A.graph = B.graph
  rw [(hG hm).2, (hG' hm).2, F.image_closure]
  congr 1
  ext v
  constructor
  · rintro ⟨u, ⟨p, hp, hv⟩, rfl⟩
    exact ⟨p, (hedge p).symm.trans (congrArg e hp), hv⟩
  · rintro ⟨p, hp, hv⟩
    exact ⟨(f p, v.2), ⟨p, rfl, hv⟩, Prod.ext ((hedge p).trans hp) rfl⟩

end DerridaRetaux.Genealogy
