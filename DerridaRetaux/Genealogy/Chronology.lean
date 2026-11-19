module

public import DerridaRetaux.Genealogy.Completion
public import DerridaRetaux.Genealogy.SkeletonPolish
public import DerridaRetaux.Genealogy.ConditionalBranching
public import Mathlib.Topology.MetricSpace.Kuratowski
public import Mathlib.Topology.MetricSpace.Gluing

/-! # Finite chronological trees and their incident marks -/

@[expose] public section
noncomputable section

open Set
open scoped NNReal

namespace DerridaRetaux.Genealogy

def commonPrefix : Word → Word → Word
  | i :: u, j :: v => if i = j then i :: commonPrefix u v else []
  | _, _ => []

private theorem prefix_commonPrefix (w u v : Word) :
    w <+: commonPrefix u v ↔ w <+: u ∧ w <+: v := by
  induction u generalizing w v with
  | nil => cases w <;> simp [commonPrefix]
  | cons i u ih =>
    cases v with
    | nil =>
      cases w <;> simp [commonPrefix]
    | cons j v =>
      cases w with
      | nil => simp
      | cons k w =>
        by_cases hij : i = j
        · subst j
          simp only [commonPrefix, ite_true, List.cons_prefix_cons, ih]
          tauto
        · simp only [commonPrefix, ite_eq_right hij, List.prefix_nil, List.cons_ne_nil,
            List.cons_prefix_cons, false_iff]
          rintro ⟨⟨rfl, _⟩, rfl, _⟩
          exact hij rfl

/-- The longest common ancestral label in the reversed-word convention. -/
def commonAncestor (u v : Word) : Word :=
  (commonPrefix u.reverse v.reverse).reverse

theorem suffix_commonAncestor (w u v : Word) :
    w <:+ commonAncestor u v ↔ w <:+ u ∧ w <:+ v := by
  simpa [commonAncestor, ← List.reverse_prefix] using
    prefix_commonPrefix w.reverse u.reverse v.reverse

private theorem commonAncestor_left (u v : Word) : commonAncestor u v <:+ u :=
  ((suffix_commonAncestor _ _ _).mp List.suffix_rfl).1

private theorem commonAncestor_right (u v : Word) : commonAncestor u v <:+ v :=
  ((suffix_commonAncestor _ _ _).mp List.suffix_rfl).2

private theorem suffix_antisymm {u v : Word} (h : u <:+ v) (h' : v <:+ u) : u = v :=
  h.eq_of_length_le h'.length_le

private theorem commonAncestor_comm (u v : Word) : commonAncestor u v = commonAncestor v u :=
  suffix_antisymm
    ((suffix_commonAncestor _ _ _).mpr ⟨commonAncestor_right _ _, commonAncestor_left _ _⟩)
    ((suffix_commonAncestor _ _ _).mpr ⟨commonAncestor_right _ _, commonAncestor_left _ _⟩)

/-- Closed finite segment data. The physical lower endpoint is 0 at the root and the
parent's upper endpoint at each daughter. -/
structure Chronology where
  nodes : Finset Word
  plane : Plane nodes
  endpoint : Word → ℝ
  root_nonneg : 0 ≤ endpoint []
  parent_le : ∀ i u, i :: u ∈ nodes → endpoint u ≤ endpoint (i :: u)

namespace Chronology

variable (C : Chronology)

def start : Word → ℝ
  | [] => 0
  | _ :: u => C.endpoint u

theorem ancestor_mem {u w : Word} (hu : u ∈ C.nodes) (hw : w <:+ u) : w ∈ C.nodes := by
  induction u with
  | nil => simpa [(List.suffix_nil.mp hw)] using hu
  | cons i u ih =>
    rcases List.suffix_cons_iff.mp hw with rfl | hw
    · exact hu
    · exact ih (C.plane.2 i u hu).1 hw

theorem endpoint_mono {u w : Word} (hu : u ∈ C.nodes) (hw : w <:+ u) :
    C.endpoint w ≤ C.endpoint u := by
  induction u with
  | nil => simp [List.suffix_nil.mp hw]
  | cons i u ih =>
    rcases List.suffix_cons_iff.mp hw with rfl | hw
    · exact le_rfl
    · exact (ih (C.plane.2 i u hu).1 hw).trans (C.parent_le i u hu)

theorem start_le_endpoint {u : Word} (hu : u ∈ C.nodes) : C.start u ≤ C.endpoint u := by
  cases u with
  | nil => exact C.root_nonneg
  | cons i u => exact C.parent_le i u hu

theorem start_nonneg {u : Word} (hu : u ∈ C.nodes) : 0 ≤ C.start u := by
  cases u with
  | nil => exact le_rfl
  | cons i u =>
    exact C.root_nonneg.trans (C.endpoint_mono (C.plane.2 i u hu).1 List.nil_suffix)

/-- The closed labeled segments, including singleton segments. -/
def Point := {p : Word × ℝ // p.1 ∈ C.nodes ∧ p.2 ∈ Icc (C.start p.1) (C.endpoint p.1)}

namespace Point

variable {C}

def label (p : C.Point) : Word := p.val.1
def height (p : C.Point) : ℝ := p.val.2

theorem mem (p : C.Point) : p.label ∈ C.nodes := p.property.1
theorem start_le (p : C.Point) : C.start p.label ≤ p.height := p.property.2.1
theorem le_endpoint (p : C.Point) : p.height ≤ C.endpoint p.label := p.property.2.2

theorem height_nonneg (p : C.Point) : 0 ≤ p.height :=
  (C.start_nonneg p.mem).trans p.start_le

end Point

variable {C}

/-- The height of the last common ancestor of two labeled segment points. -/
def meetHeight (p q : C.Point) : ℝ :=
  min (min p.height q.height) (C.endpoint (commonAncestor p.label q.label))

theorem sup_commonEndpoints (p q : C.Point) :
    sSup {e | ∃ w : Word, w <:+ p.label ∧ w <:+ q.label ∧ e = C.endpoint w} =
      C.endpoint (commonAncestor p.label q.label) := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨_, commonAncestor_left _ _, commonAncestor_right _ _, rfl⟩, ?_⟩
  rintro _ ⟨w, hp, hq, rfl⟩
  exact C.endpoint_mono (C.ancestor_mem p.mem (commonAncestor_left _ _))
    ((suffix_commonAncestor _ _ _).mpr ⟨hp, hq⟩)

theorem meetHeight_comm (p q : C.Point) : meetHeight p q = meetHeight q p := by
  simp only [meetHeight, min_comm p.height q.height, commonAncestor_comm p.label q.label]

theorem meetHeight_le_left (p q : C.Point) : meetHeight p q ≤ p.height :=
  (min_le_left _ _).trans (min_le_left _ _)

theorem meetHeight_le_right (p q : C.Point) : meetHeight p q ≤ q.height :=
  (min_le_left _ _).trans (min_le_right _ _)

private theorem min_commonEndpoint_le (p q r : C.Point) :
    min (C.endpoint (commonAncestor p.label q.label))
      (C.endpoint (commonAncestor q.label r.label)) ≤
        C.endpoint (commonAncestor p.label r.label) := by
  rcases List.suffix_or_suffix_of_suffix (commonAncestor_right p.label q.label)
      (commonAncestor_left q.label r.label) with h | h
  · apply (min_le_left _ _).trans
    exact C.endpoint_mono (C.ancestor_mem p.mem (commonAncestor_left _ _))
      ((suffix_commonAncestor _ _ _).mpr ⟨commonAncestor_left _ _,
        h.trans (commonAncestor_right _ _)⟩)
  · apply (min_le_right _ _).trans
    exact C.endpoint_mono (C.ancestor_mem p.mem (commonAncestor_left _ _))
      ((suffix_commonAncestor _ _ _).mpr ⟨h.trans (commonAncestor_left _ _),
        commonAncestor_right _ _⟩)

theorem min_meetHeight_le (p q r : C.Point) :
    min (meetHeight p q) (meetHeight q r) ≤ meetHeight p r := by
  refine le_min (le_min ?_ ?_) (?_ : _)
  · exact (min_le_left _ _).trans (meetHeight_le_left _ _)
  · exact (min_le_right _ _).trans (meetHeight_le_right _ _)
  · exact (le_min ((min_le_left _ _).trans (min_le_right _ _))
      ((min_le_right _ _).trans (min_le_right _ _))).trans (min_commonEndpoint_le p q r)

theorem meetHeight_of_suffix (p q : C.Point) (h : p.label <:+ q.label) :
    meetHeight p q = min p.height q.height := by
  have he : commonAncestor p.label q.label = p.label :=
    suffix_antisymm (commonAncestor_left _ _)
      ((suffix_commonAncestor _ _ _).mpr ⟨List.suffix_rfl, h⟩)
  rw [meetHeight, he, min_eq_left ((min_le_left _ _).trans p.le_endpoint)]

/-- Chronological distance on the closed labeled segments before gluing. -/
def pointDist (p q : C.Point) : ℝ := p.height + q.height - 2 * meetHeight p q

theorem pointDist_self (p : C.Point) : pointDist p p = 0 := by
  rw [pointDist, meetHeight_of_suffix p p List.suffix_rfl, min_self]
  ring

theorem pointDist_comm (p q : C.Point) : pointDist p q = pointDist q p := by
  simp only [pointDist, add_comm p.height q.height, meetHeight_comm p q]

theorem pointDist_triangle (p q r : C.Point) :
    pointDist p r ≤ pointDist p q + pointDist q r := by
  have hh := min_meetHeight_le p q r
  rcases le_total (meetHeight p q) (meetHeight q r) with h | h
  · rw [min_eq_left h] at hh
    unfold pointDist
    linarith [meetHeight_le_left q r]
  · rw [min_eq_right h] at hh
    unfold pointDist
    linarith [meetHeight_le_right p q]

instance (C : Chronology) : PseudoMetricSpace C.Point where
  dist := pointDist
  dist_self := pointDist_self
  dist_comm := pointDist_comm
  dist_triangle := pointDist_triangle

theorem pointDist_of_suffix (p q : C.Point) (h : p.label <:+ q.label) :
    pointDist p q = |p.height - q.height| := by
  rw [pointDist, meetHeight_of_suffix p q h]
  rcases le_total p.height q.height with hh | hh
  · rw [min_eq_left hh, abs_of_nonpos (sub_nonpos.mpr hh)]
    ring
  · rw [min_eq_right hh, abs_of_nonneg (sub_nonneg.mpr hh)]
    ring

theorem pointDist_eq_zero (p q : C.Point) :
    pointDist p q = 0 ↔ p.height = q.height ∧
      p.height ≤ C.endpoint (commonAncestor p.label q.label) := by
  constructor
  · intro h
    have hp := meetHeight_le_left p q
    have hq := meetHeight_le_right p q
    have he : meetHeight p q = p.height := by unfold pointDist at h; linarith
    refine ⟨by unfold pointDist at h; linarith, ?_⟩
    rw [← he]
    exact min_le_right _ _
  · rintro ⟨h, he⟩
    rw [pointDist, meetHeight, ← h, min_self, min_eq_left he]
    ring


@[simp] theorem dist_point (p q : C.Point) : dist p q = pointDist p q := rfl

/-- A branch join identifies the daughter's lower point with the parent's upper point. -/
def Join (p q : C.Point) : Prop :=
  (∃ i, p.label = i :: q.label) ∧ p.height = q.height ∧ q.height = C.endpoint q.label

theorem join_dist_zero {p q : C.Point} (h : Join p q) : pointDist p q = 0 := by
  rcases h with ⟨⟨i, hi⟩, hs, _⟩
  rw [pointDist_comm, pointDist_of_suffix, hs, sub_self, abs_zero]
  rw [hi]
  exact List.suffix_cons_iff.mpr (Or.inr List.suffix_rfl)

private theorem glue_to_ancestor (w : Word) (u : Word) (hu : u ∈ C.nodes) (hw : w <:+ u)
    (s : ℝ) (hs : s ∈ Icc (C.start w) (C.endpoint w))
    (ht : s ∈ Icc (C.start u) (C.endpoint u)) :
    Relation.EqvGen (@Join C) (⟨(u, s), hu, ht⟩ : C.Point)
      ⟨(w, s), C.ancestor_mem hu hw, hs⟩ := by
  induction u with
  | nil =>
    obtain rfl := List.suffix_nil.mp hw
    exact .refl _
  | cons i u ih =>
    rcases List.suffix_cons_iff.mp hw with rfl | hw'
    · exact .refl _
    · have hu' := (C.plane.2 i u hu).1
      have he : s = C.endpoint u :=
        le_antisymm (hs.2.trans (C.endpoint_mono hu' hw')) ht.1
      have ht' : s ∈ Icc (C.start u) (C.endpoint u) :=
        ⟨(C.start_le_endpoint hu').trans he.ge, he.le⟩
      apply Relation.EqvGen.trans _ (⟨(u, s), hu', ht'⟩ : C.Point)
      · exact Relation.EqvGen.rel _ _ ⟨⟨i, rfl⟩, rfl, he⟩
      · exact ih hu' hw' ht'

/-- Every height up to a label's upper endpoint occurs on its ancestral chain. -/
theorem exists_ancestor_at (u : Word) (hu : u ∈ C.nodes) {s : ℝ}
    (hs : 0 ≤ s) (he : s ≤ C.endpoint u) :
    ∃ p : C.Point, p.label <:+ u ∧ p.height = s := by
  induction u with
  | nil => exact ⟨⟨([], s), hu, hs, he⟩, List.suffix_rfl, rfl⟩
  | cons i u ih =>
    by_cases h : C.endpoint u ≤ s
    · exact ⟨⟨(i :: u, s), hu, h, he⟩, List.suffix_rfl, rfl⟩
    · obtain ⟨p, hp, hp'⟩ := ih (C.plane.2 i u hu).1 (le_of_not_ge h)
      exact ⟨p, List.suffix_cons_iff.mpr (Or.inr hp), hp'⟩

/-- Zero distance is exactly the equivalence generated by the branch joins. -/
theorem pointDist_zero_iff_glued (p q : C.Point) :
    pointDist p q = 0 ↔ Relation.EqvGen (@Join C) p q := by
  constructor
  · intro h
    obtain ⟨he, hw⟩ := (pointDist_eq_zero p q).mp h
    obtain ⟨r, hr, hrs⟩ := exists_ancestor_at (commonAncestor p.label q.label)
      (C.ancestor_mem p.mem (commonAncestor_left _ _)) p.height_nonneg hw
    have h₁ : r.label <:+ p.label := hr.trans (commonAncestor_left _ _)
    have h₂ : r.label <:+ q.label := hr.trans (commonAncestor_right _ _)
    have hp : Relation.EqvGen (@Join C) p r := by
      have e : (⟨(r.label, p.height), r.mem, hrs ▸ r.property.2⟩ : C.Point) = r :=
        Subtype.ext (Prod.ext rfl hrs.symm)
      exact e ▸ glue_to_ancestor r.label p.label p.mem h₁ p.height
        (hrs ▸ r.property.2) p.property.2
    have hq : Relation.EqvGen (@Join C) q r := by
      have hs : r.height = q.height := hrs.trans he
      have e : (⟨(r.label, q.height), r.mem, hs ▸ r.property.2⟩ : C.Point) = r :=
        Subtype.ext (Prod.ext rfl hs.symm)
      exact e ▸ glue_to_ancestor r.label q.label q.mem h₂ q.height
        (hs ▸ r.property.2) q.property.2
    exact .trans _ _ _ hp (.symm _ _ hq)
  · intro h
    induction h with
    | rel _ _ h => exact join_dist_zero h
    | refl x => exact pointDist_self x
    | symm x y _ ih => rwa [pointDist_comm]
    | trans x y z _ _ ih₁ ih₂ =>
      apply le_antisymm _ (dist_nonneg (x := x) (y := z))
      simpa [ih₁, ih₂] using pointDist_triangle x y z

/-- The unlabelled metric tree obtained by gluing the closed segments. -/
def Tree (C : Chronology) := SeparationQuotient C.Point

instance (C : Chronology) : MetricSpace C.Tree :=
  inferInstanceAs (MetricSpace (SeparationQuotient C.Point))

def project (p : C.Point) : C.Tree := SeparationQuotient.mk p

theorem project_surjective : Function.Surjective (@project C) :=
  SeparationQuotient.surjective_mk

@[simp] theorem dist_project (p q : C.Point) : dist (project p) (project q) = pointDist p q :=
  SeparationQuotient.dist_mk p q

theorem project_eq_iff (p q : C.Point) :
    project p = project q ↔ Relation.EqvGen (@Join C) p q := by
  rw [← dist_eq_zero, dist_project, pointDist_zero_iff_glued]

def rootPoint (C : Chronology) : C.Point := ⟨([], 0), C.plane.1, le_rfl, C.root_nonneg⟩

def root (C : Chronology) : C.Tree := project C.rootPoint

/-- Each closed segment maps isometrically into the tree. -/
def segment (u : Word) (hu : u ∈ C.nodes) (s : Icc (C.start u) (C.endpoint u)) : C.Tree :=
  project ⟨(u, s), hu, s.property⟩

theorem segment_isometry (u : Word) (hu : u ∈ C.nodes) : Isometry (segment (C := C) u hu) := by
  apply Isometry.of_dist_eq
  intro s t
  exact pointDist_of_suffix (⟨(u, s.val), hu, s.property⟩ : C.Point)
    ⟨(u, t.val), hu, t.property⟩ List.suffix_rfl

instance (C : Chronology) : CompactSpace C.Tree where
  isCompact_univ := by
    classical
    have h : (univ : Set C.Tree) =
        ⋃ u : {u // u ∈ C.nodes}, range (segment u.val u.property) := by
      ext x
      obtain ⟨p, rfl⟩ := project_surjective x
      exact iff_of_true (mem_univ _) (mem_iUnion.mpr
        ⟨⟨p.label, p.mem⟩, ⟨⟨p.height, p.property.2⟩, rfl⟩⟩)
    rw [h]
    exact isCompact_iUnion fun u => by
      let := isCompact_iff_compactSpace.mp (isCompact_Icc (a := C.start u.val)
        (b := C.endpoint u.val))
      exact isCompact_range (segment_isometry u.val u.property).continuous

private theorem four_meet_of_le (a b c d : C.Point) (hab : meetHeight a b ≤ meetHeight c d) :
    min (meetHeight a c + meetHeight b d) (meetHeight a d + meetHeight b c) ≤
      meetHeight a b + meetHeight c d := by
  have h₁ := min_meetHeight_le a c b
  have h₂ := min_meetHeight_le a d b
  rw [meetHeight_comm c b] at h₁
  rw [meetHeight_comm d b] at h₂
  rcases min_le_iff.mp h₁ with h₁ | h₁ <;> rcases min_le_iff.mp h₂ with h₂ | h₂
  · have h₃ := min_meetHeight_le c b d
    rw [meetHeight_comm c b] at h₃
    rcases min_le_iff.mp h₃ with h₃ | h₃
    · exact (min_le_right _ _).trans (add_le_add h₂ h₃)
    · exact (min_le_left _ _).trans (add_le_add h₁ h₃)
  · exact (min_le_left _ _).trans (add_le_add h₁ (h₂.trans hab))
  · exact (min_le_right _ _).trans (add_le_add h₂ (h₁.trans hab))
  · have h₃ := min_meetHeight_le c a d
    rw [meetHeight_comm c a] at h₃
    rcases min_le_iff.mp h₃ with h₃ | h₃
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)

theorem four_point (a b c d : C.Tree) :
    dist a b + dist c d ≤ max (dist a c + dist b d) (dist a d + dist b c) := by
  obtain ⟨a, rfl⟩ := project_surjective a
  obtain ⟨b, rfl⟩ := project_surjective b
  obtain ⟨c, rfl⟩ := project_surjective c
  obtain ⟨d, rfl⟩ := project_surjective d
  have h := (le_total (meetHeight a b) (meetHeight c d)).elim (four_meet_of_le a b c d)
    (fun h => by
      have hh := four_meet_of_le c d a b h
      rw [meetHeight_comm c a, meetHeight_comm d b, meetHeight_comm c b, meetHeight_comm d a,
        add_comm (meetHeight b c), add_comm (meetHeight c d)] at hh
      exact hh)
  simp only [dist_project, pointDist, le_max_iff]
  rcases min_le_iff.mp h with h | h
  · left
    linarith
  · right
    linarith

theorem meetHeight_nonneg (p q : C.Point) : 0 ≤ meetHeight p q := by
  refine le_min (le_min p.height_nonneg q.height_nonneg) ?_
  exact C.root_nonneg.trans (C.endpoint_mono
    (C.ancestor_mem p.mem (commonAncestor_left _ _)) List.nil_suffix)

/-- Restricting one point to an ancestor clips the height of the meet. -/
theorem meetHeight_ancestor (p q r : C.Point) (h : r.label <:+ p.label)
    (hr : r.height ≤ p.height) : meetHeight r q = min r.height (meetHeight p q) := by
  have he : meetHeight r p = r.height := by
    rw [meetHeight_of_suffix _ _ h, min_eq_left hr]
  have h₁ := min_meetHeight_le r p q
  rw [he] at h₁
  have h₂ := min_meetHeight_le p r q
  rw [meetHeight_comm p r, he, min_eq_right (meetHeight_le_left _ _)] at h₂
  exact le_antisymm (le_min (meetHeight_le_left _ _) h₂) h₁

private theorem midpoint_of_ge (p q : C.Point) (h : q.height ≤ p.height) :
    ∃ r : C.Point, pointDist p r = pointDist p q / 2 ∧
      pointDist r q = pointDist p q / 2 := by
  let s := meetHeight p q + (p.height - q.height) / 2
  have hs : meetHeight p q ≤ s := by dsimp [s]; linarith
  have hp : s ≤ p.height := by dsimp [s]; linarith [meetHeight_le_right p q]
  obtain ⟨r, hr, hrs⟩ := exists_ancestor_at p.label p.mem
    ((meetHeight_nonneg p q).trans hs) (hp.trans p.le_endpoint)
  have h₂ := meetHeight_ancestor p q r hr (hrs ▸ hp)
  rw [hrs, min_eq_right hs] at h₂
  refine ⟨r, ?_, ?_⟩
  · rw [pointDist_comm p r, pointDist_of_suffix _ _ hr, hrs, abs_of_nonpos (sub_nonpos.mpr hp)]
    unfold pointDist
    dsimp [s]
    ring
  · rw [pointDist, h₂, hrs]
    unfold pointDist
    dsimp [s]
    ring

theorem midpoints (a b : C.Tree) : ∃ z, dist a z = dist a b / 2 ∧ dist z b = dist a b / 2 := by
  obtain ⟨p, rfl⟩ := project_surjective a
  obtain ⟨q, rfl⟩ := project_surjective b
  rcases le_total q.height p.height with h | h
  · obtain ⟨r, h₁, h₂⟩ := midpoint_of_ge p q h
    exact ⟨project r, h₁, h₂⟩
  · obtain ⟨r, h₁, h₂⟩ := midpoint_of_ge q p h
    exact ⟨project r, by simpa only [dist_project, pointDist_comm p r, pointDist_comm p q]
      using h₂, by simpa only [dist_project, pointDist_comm r q, pointDist_comm p q] using h₁⟩


/-- Height on the glued tree is distance from its root. -/
def height (x : C.Tree) : ℝ := dist C.root x

@[simp] theorem height_project (p : C.Point) : height (project p) = p.height := by
  change pointDist C.rootPoint p = _
  rw [pointDist_of_suffix C.rootPoint p List.nil_suffix]
  change |0 - p.height| = p.height
  rw [zero_sub, abs_neg, abs_of_nonneg p.height_nonneg]

/-- A point is ancestral when it lies on the metric segment from the root. -/
def IsAncestor (x y : C.Tree) : Prop := height x + dist x y = height y

theorem isAncestor_project_iff (p q : C.Point) :
    IsAncestor (project p) (project q) ↔ meetHeight p q = p.height := by
  rw [IsAncestor, height_project, height_project, dist_project, pointDist]
  constructor <;> intro h <;> linarith

/-- The ancestor of a glued point at any height from zero to its own height is unique. -/
theorem existsUnique_ancestor_at (p : C.Point) {s : ℝ} (hs : 0 ≤ s) (hp : s ≤ p.height) :
    ∃! r : C.Tree, height r = s ∧ IsAncestor r (project p) := by
  obtain ⟨r, hr, hheight⟩ := exists_ancestor_at p.label p.mem hs (hp.trans p.le_endpoint)
  have hh : meetHeight r p = r.height := by
    rw [meetHeight_of_suffix _ _ hr, min_eq_left (hheight ▸ hp)]
  refine ⟨project r, ⟨(height_project r).trans hheight, (isAncestor_project_iff r p).mpr hh⟩, ?_⟩
  rintro z ⟨hz, hzp⟩
  obtain ⟨q, rfl⟩ := project_surjective z
  rw [height_project] at hz
  rw [isAncestor_project_iff] at hzp
  have hm := min_meetHeight_le q p r
  rw [hzp, meetHeight_comm p r, hh, hz, hheight, min_self] at hm
  exact eq_of_dist_eq_zero ((pointDist_eq_zero q r).mpr ⟨hz.trans hheight.symm,
    hz ▸ hm.trans (min_le_right _ _)⟩)

/-- The meet height is realized by the unique greatest common ancestor in the glued tree. -/
theorem exists_lastCommonAncestor (p q : C.Point) :
    ∃! r : C.Tree, height r = meetHeight p q ∧
      IsAncestor r (project p) ∧ IsAncestor r (project q) ∧
      ∀ s, IsAncestor s (project p) → IsAncestor s (project q) → IsAncestor s r := by
  obtain ⟨r, hr, hrs⟩ := exists_ancestor_at (commonAncestor p.label q.label)
    (C.ancestor_mem p.mem (commonAncestor_left _ _)) (meetHeight_nonneg p q)
    (min_le_right _ _)
  have hp : IsAncestor (project r) (project p) := by
    rw [isAncestor_project_iff, meetHeight_of_suffix _ _ (hr.trans (commonAncestor_left _ _))]
    exact min_eq_left (hrs ▸ meetHeight_le_left p q)
  have hq : IsAncestor (project r) (project q) := by
    rw [isAncestor_project_iff, meetHeight_of_suffix _ _ (hr.trans (commonAncestor_right _ _))]
    exact min_eq_left (hrs ▸ meetHeight_le_right p q)
  have hh : height (project r) = meetHeight p q := (height_project r).trans hrs
  refine ⟨project r, ⟨hh, hp, hq, ?_⟩, ?_⟩
  · intro z hzp hzq
    obtain ⟨s, rfl⟩ := project_surjective z
    rw [isAncestor_project_iff] at hzp hzq ⊢
    have h₁ := min_meetHeight_le p s q
    rw [meetHeight_comm p s, hzp, hzq, min_self] at h₁
    have h₂ := min_meetHeight_le s p r
    rw [hzp, meetHeight_comm p r, (isAncestor_project_iff r p).mp hp,
      hrs, min_eq_left h₁] at h₂
    exact le_antisymm (meetHeight_le_left s r) h₂
  · intro z hz
    have hz' := hz.2.2.2 _ hp hq
    change height (project r) + dist (project r) z = height z at hz'
    rw [hz.1, hh] at hz'
    exact (eq_of_dist_eq_zero (by linarith : dist (project r) z = 0)).symm

/-- The affine mark on a segment whose mass minus birth height is its intercept. -/
def mark (offset : Word → ℝ) (p : C.Point) : ℝ := offset p.label + p.height

def MarkDomain (C : Chronology) (offset : Word → ℝ) : Prop :=
  ∀ u ∈ C.nodes, 0 ≤ offset u + C.start u

theorem mark_nonneg {offset : Word → ℝ} (h : C.MarkDomain offset) (p : C.Point) :
    0 ≤ mark offset p :=
  (h p.label p.mem).trans (add_le_add_right p.start_le _)

/-- The graph uses every labeled representative, including both sides of each branch join. -/
def incidentGraph (offset : Word → ℝ) : Set (C.Tree × ℝ≥0) :=
  {z | ∃ p : C.Point, project p = z.1 ∧ mark offset p = z.2.val}

theorem graph_compact {offset : Word → ℝ} (h : C.MarkDomain offset) :
    IsCompact (incidentGraph (C := C) offset) := by
  classical
  let graphEdge (u : {u // u ∈ C.nodes}) (s : Icc (C.start u.val) (C.endpoint u.val)) :
      C.Tree × ℝ≥0 :=
    (segment u.val u.property s, ⟨offset u.val + s.val,
      (h u.val u.property).trans (add_le_add_right s.property.1 _)⟩)
  have he : incidentGraph (C := C) offset = ⋃ u, range (graphEdge u) := by
    ext z
    constructor
    · rintro ⟨p, hp, hm⟩
      refine mem_iUnion.mpr ⟨⟨p.label, p.mem⟩, ⟨⟨p.height, p.property.2⟩, ?_⟩⟩
      exact Prod.ext hp (Subtype.ext hm)
    · intro hz
      obtain ⟨u, s, rfl⟩ := mem_iUnion.mp hz
      exact ⟨⟨(u.val, s.val), u.property, s.property⟩, rfl, rfl⟩
  rw [he]
  refine isCompact_iUnion fun u => ?_
  let := isCompact_iff_compactSpace.mp (isCompact_Icc (a := C.start u.val)
    (b := C.endpoint u.val))
  apply isCompact_range
  exact (segment_isometry u.val u.property).continuous.prodMk
    ((continuous_const.add continuous_subtype_val).subtype_mk _)

/-- Each side of a branch join contributes its own mark at the glued point. -/
theorem incidentGraph_join_marks {offset : Word → ℝ} (h : C.MarkDomain offset)
    {p q : C.Point} (hpq : Join p q) :
    (project q, ⟨mark offset p, mark_nonneg h p⟩) ∈ incidentGraph offset ∧
      (project q, ⟨mark offset q, mark_nonneg h q⟩) ∈ incidentGraph offset := by
  have he : project p = project q := (project_eq_iff p q).mpr (.rel _ _ hpq)
  exact ⟨⟨p, he, rfl⟩, ⟨q, rfl, rfl⟩⟩

theorem graph_covers {offset : Word → ℝ} (h : C.MarkDomain offset) (x : C.Tree) :
    ∃ y, (x, y) ∈ incidentGraph (C := C) offset := by
  obtain ⟨p, rfl⟩ := project_surjective x
  exact ⟨⟨mark offset p, mark_nonneg h p⟩, p, rfl, rfl⟩

/-- The compact rooted real tree with its full incident graph. -/
def rep (C : Chronology) (offset : Word → ℝ) (h : C.MarkDomain offset) : Rep where
  X := C.Tree
  four_point := four_point
  midpoints := midpoints
  root := C.root
  graph := incidentGraph offset
  compact_graph := graph_compact h
  nonempty_graph := by
    obtain ⟨y, hy⟩ := graph_covers h C.root
    exact ⟨(C.root, y), hy⟩
  covers := graph_covers h


section Comparison

variable {D : Chronology}

/-- The same-label correspondence on the closed segments. -/
def SameLabel (ε : ℝ) (p : C.Point) (q : D.Point) : Prop :=
  p.label = q.label ∧ |p.height - q.height| ≤ ε

theorem sameLabel_symm {ε : ℝ} {p : C.Point} {q : D.Point} (h : SameLabel ε p q) :
    SameLabel ε q p :=
  ⟨h.1.symm, by simpa only [abs_sub_comm q.height p.height] using h.2⟩

private theorem abs_start_sub_le {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ u ∈ C.nodes, |C.endpoint u - D.endpoint u| ≤ ε) {u : Word}
    (hu : u ∈ C.nodes) : |C.start u - D.start u| ≤ ε := by
  cases u with
  | nil => simpa [start] using hε
  | cons i u => exact he u (C.plane.2 i u hu).1

/-- Clamping to the partner segment gives coverage in one direction. -/
theorem sameLabel_exists {ε : ℝ} (hε : 0 ≤ ε) (shape : C.nodes = D.nodes)
    (he : ∀ u ∈ C.nodes, |C.endpoint u - D.endpoint u| ≤ ε) (p : C.Point) :
    ∃ q : D.Point, SameLabel ε p q := by
  have hmem : p.label ∈ D.nodes := shape ▸ p.mem
  let s := min (D.endpoint p.label) (max (D.start p.label) p.height)
  have hs : s ∈ Icc (D.start p.label) (D.endpoint p.label) :=
    ⟨le_min (D.start_le_endpoint hmem) (le_max_left _ _), min_le_left _ _⟩
  refine ⟨⟨(p.label, s), hmem, hs⟩, rfl, ?_⟩
  change |p.height - s| ≤ ε
  have h₁ := abs_le.mp (he p.label p.mem)
  have h₂ := abs_le.mp (abs_start_sub_le hε he p.mem)
  have hp := p.start_le
  have hq := p.le_endpoint
  dsimp [s]
  rcases le_total (D.start p.label) p.height with h | h
  · rw [max_eq_right h]
    rcases le_total (D.endpoint p.label) p.height with h' | h'
    · rw [min_eq_left h']
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rwa [min_eq_right h', sub_self, abs_zero]
  · rw [max_eq_left h, min_eq_right (D.start_le_endpoint hmem)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem sameLabel_meetHeight {ε : ℝ}
    (he : ∀ u ∈ C.nodes, |C.endpoint u - D.endpoint u| ≤ ε)
    {p r : C.Point} {q s : D.Point} (hpq : SameLabel ε p q) (hrs : SameLabel ε r s) :
    |meetHeight p r - meetHeight q s| ≤ ε := by
  have h := he _ (C.ancestor_mem p.mem (commonAncestor_left p.label r.label))
  rw [meetHeight, meetHeight, ← hpq.1, ← hrs.1]
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ h)
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le hpq.2 hrs.2)

theorem sameLabel_distortion {ε : ℝ}
    (he : ∀ u ∈ C.nodes, |C.endpoint u - D.endpoint u| ≤ ε)
    {p r : C.Point} {q s : D.Point} (hpq : SameLabel ε p q) (hrs : SameLabel ε r s) :
    |pointDist p r - pointDist q s| ≤ 4 * ε := by
  have h := abs_le.mp (sameLabel_meetHeight he hpq hrs)
  have h₁ := abs_le.mp hpq.2
  have h₂ := abs_le.mp hrs.2
  unfold pointDist
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem sameLabel_mark {ε ε' : ℝ} {offset offset' : Word → ℝ}
    (hm : ∀ u ∈ C.nodes, |offset u - offset' u| ≤ ε')
    {p : C.Point} {q : D.Point} (hpq : SameLabel ε p q) :
    |mark offset p - mark offset' q| ≤ ε + ε' := by
  have h := abs_le.mp (hm p.label p.mem)
  have hh := abs_le.mp hpq.2
  rw [mark, mark, ← hpq.1]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem hausCost_le_of_matching {P Q : Type*} [Nonempty P] [Nonempty Q]
    {cross : P → Q → ℝ} {k : ℝ} (h₀ : ∀ p q, 0 ≤ cross p q)
    (h₁ : ∀ p, ∃ q, cross p q ≤ k) (h₂ : ∀ q, ∃ p, cross p q ≤ k) :
    hausCost cross ≤ k := by
  refine max_le (ciSup_le fun p => ?_) (ciSup_le fun q => ?_)
  · obtain ⟨q, hq⟩ := h₁ p
    exact (ciInf_le ⟨0, forall_mem_range.mpr (h₀ p)⟩ q).trans hq
  · obtain ⟨p, hp⟩ := h₂ q
    exact (ciInf_le ⟨0, forall_mem_range.mpr (fun p => h₀ p q)⟩ p).trans hp

private theorem classDist_le_embedCost {m : Bool} (A B : Rep)
    {f : A.X → Ambient} {g : B.X → Ambient} (hf : Isometry f) (hg : Isometry g) :
    classDist (Quot.mk (Same m) A) (Quot.mk (Same m) B) ≤ embedCost m A B f g := by
  refine csInf_le ⟨0, ?_⟩ ⟨A, B, f, g, rfl, rfl, hf, hg, rfl⟩
  rintro _ ⟨A', B', f', g', _, _, _, _, rfl⟩
  dsimp only [embedCost]
  split
  · exact (dist_nonneg.trans (le_max_left _ _)).trans (le_max_left _ _)
  · exact dist_nonneg.trans (le_max_left _ _)

/-- Common ambient embeddings for same-label trees, with arbitrary positive slack. -/
theorem sameShape_embeddings {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (he : ∀ u ∈ C.nodes, |C.endpoint u - D.endpoint u| ≤ ε) :
    ∃ (f : C.Tree → Ambient) (g : D.Tree → Ambient), Isometry f ∧ Isometry g ∧
      ∀ (p : C.Point) (q : D.Point), SameLabel ε p q →
        dist (f (project p)) (g (project q)) ≤ 2 * ε + δ := by
  let R := {pq : C.Point × D.Point // SameLabel ε pq.1 pq.2}
  have hr : SameLabel ε C.rootPoint D.rootPoint := ⟨rfl, by simpa [rootPoint, Point.height]⟩
  let : Nonempty R := ⟨⟨(C.rootPoint, D.rootPoint), hr⟩⟩
  let left : R → C.Tree := fun r => project r.val.1
  let right : R → D.Tree := fun r => project r.val.2
  have distortion (p q : R) :
      |dist (left p) (left q) - dist (right p) (right q)| ≤ 2 * (2 * ε + δ) := by
    have h := sameLabel_distortion he p.property q.property
    dsimp only [left, right]
    rw [dist_project, dist_project]
    linarith
  let : MetricSpace (C.Tree ⊕ D.Tree) :=
    Metric.glueMetricApprox left right (2 * ε + δ) (by linarith) distortion
  let L : C.Tree → C.Tree ⊕ D.Tree := Sum.inl
  let M : D.Tree → C.Tree ⊕ D.Tree := Sum.inr
  have hL : Isometry L := Isometry.of_dist_eq fun _ _ => rfl
  have hM : Isometry M := Isometry.of_dist_eq fun _ _ => rfl
  have hcover : (univ : Set (C.Tree ⊕ D.Tree)) = range L ∪ range M := by
    ext x
    cases x with
    | inl x => exact iff_of_true (mem_univ _) (Or.inl ⟨x, rfl⟩)
    | inr x => exact iff_of_true (mem_univ _) (Or.inr ⟨x, rfl⟩)
  let : CompactSpace (C.Tree ⊕ D.Tree) :=
    ⟨hcover.symm ▸ (isCompact_range hL.continuous).union (isCompact_range hM.continuous)⟩
  let F := kuratowskiEmbedding (C.Tree ⊕ D.Tree)
  have hF := kuratowskiEmbedding.isometry (C.Tree ⊕ D.Tree)
  refine ⟨F ∘ L, F ∘ M, hF.comp hL, hF.comp hM, ?_⟩
  intro p q h
  change dist (F (L (project p))) (F (M (project q))) ≤ _
  rw [hF.dist_eq]
  let r : R := ⟨(p, q), h⟩
  exact (Metric.glueDist_glued_points left right (2 * ε + δ) r).le

/-- The rooted GH bound for closed same-shape chronological trees. -/
theorem same_shape_gh {ε : ℝ} (hε : 0 ≤ ε) (shape : C.nodes = D.nodes)
    (he : ∀ u ∈ C.nodes, |C.endpoint u - D.endpoint u| ≤ ε)
    {offset offset' : Word → ℝ} (hm : C.MarkDomain offset) (hm' : D.MarkDomain offset') :
    classDist (Quot.mk (Same false) (C.rep offset hm))
      (Quot.mk (Same false) (D.rep offset' hm')) ≤ 2 * ε := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨f, g, hf, hg, h⟩ := sameShape_embeddings hε hδ he
  apply (classDist_le_embedCost _ _ hf hg).trans
  change max (dist (f C.root) (g D.root)) (hausCost fun p q => dist (f p) (g q)) ≤ _
  have hr : SameLabel ε C.rootPoint D.rootPoint := ⟨rfl, by simpa [rootPoint, Point.height]⟩
  refine max_le (h _ _ hr) ?_
  let : Nonempty C.Tree := ⟨C.root⟩
  let : Nonempty D.Tree := ⟨D.root⟩
  apply hausCost_le_of_matching (fun _ _ => dist_nonneg)
  · intro x
    obtain ⟨p, rfl⟩ := project_surjective x
    obtain ⟨q, hpq⟩ := sameLabel_exists hε shape he p
    exact ⟨project q, h _ _ hpq⟩
  · intro y
    obtain ⟨q, rfl⟩ := project_surjective y
    obtain ⟨p, hqp⟩ := sameLabel_exists hε shape.symm
      (fun u hu => by rw [abs_sub_comm]; exact he u (shape.symm ▸ hu)) q
    exact ⟨project p, h _ _ (sameLabel_symm hqp)⟩

/-- The rooted decorated bound uses the sum of the spatial and mark errors. -/
theorem same_shape_decorated {ε ε' : ℝ} (hε : 0 ≤ ε) (shape : C.nodes = D.nodes)
    (he : ∀ u ∈ C.nodes, |C.endpoint u - D.endpoint u| ≤ ε)
    {offset offset' : Word → ℝ} (hm : C.MarkDomain offset) (hm' : D.MarkDomain offset')
    (hmarks : ∀ u ∈ C.nodes, |offset u - offset' u| ≤ ε') :
    classDist (Quot.mk (Same true) (C.rep offset hm))
      (Quot.mk (Same true) (D.rep offset' hm')) ≤ 3 * ε + ε' := by
  have hε' := (abs_nonneg _).trans (hmarks [] C.plane.1)
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨f, g, hf, hg, h⟩ := sameShape_embeddings hε hδ he
  apply (classDist_le_embedCost _ _ hf hg).trans
  let A := C.rep offset hm
  let B := D.rep offset' hm'
  change max (max (dist (f C.root) (g D.root)) (hausCost fun p q => dist (f p) (g q)))
    (hausCost fun (p : A.graph) (q : B.graph) =>
      dist (f p.val.1) (g q.val.1) + dist p.val.2 q.val.2) ≤ _
  have hr : SameLabel ε C.rootPoint D.rootPoint := ⟨rfl, by simpa [rootPoint, Point.height]⟩
  have hb : 2 * ε + δ ≤ 3 * ε + ε' + δ := by linarith
  have reverseEnds (u : Word) (hu : u ∈ D.nodes) :
      |D.endpoint u - C.endpoint u| ≤ ε := by
    rw [abs_sub_comm]
    exact he u (shape.symm ▸ hu)
  have hmarks' (p : C.Point) (q : D.Point) (hpq : SameLabel ε p q) :
      |mark offset p - mark offset' q| ≤ ε + ε' := sameLabel_mark hmarks hpq
  refine max_le (max_le ((h _ _ hr).trans hb) ?_) ?_
  · let : Nonempty C.Tree := ⟨C.root⟩
    let : Nonempty D.Tree := ⟨D.root⟩
    apply hausCost_le_of_matching (fun _ _ => dist_nonneg)
    · intro x
      obtain ⟨p, rfl⟩ := project_surjective x
      obtain ⟨q, hpq⟩ := sameLabel_exists hε shape he p
      exact ⟨project q, (h _ _ hpq).trans hb⟩
    · intro y
      obtain ⟨q, rfl⟩ := project_surjective y
      obtain ⟨p, hqp⟩ := sameLabel_exists hε shape.symm reverseEnds q
      exact ⟨project p, (h _ _ (sameLabel_symm hqp)).trans hb⟩
  · let : Nonempty A.graph := A.nonempty_graph.to_subtype
    let : Nonempty B.graph := B.nonempty_graph.to_subtype
    apply hausCost_le_of_matching (fun _ _ => add_nonneg dist_nonneg dist_nonneg)
    · intro x
      obtain ⟨p, hp, hpm⟩ := x.property
      obtain ⟨q, hpq⟩ := sameLabel_exists hε shape he p
      let y : B.graph :=
        ⟨(project q, ⟨mark offset' q, mark_nonneg hm' q⟩), q, rfl, rfl⟩
      refine ⟨y, ?_⟩
      change dist (f x.val.1) (g (project q)) + |(x.val.2 : ℝ) - mark offset' q| ≤ _
      change mark offset p = (x.val.2 : ℝ) at hpm
      rw [← hp, ← hpm]
      linarith [h _ _ hpq, hmarks' _ _ hpq]
    · intro y
      obtain ⟨q, hq, hqm⟩ := y.property
      obtain ⟨p, hqp⟩ := sameLabel_exists hε shape.symm reverseEnds q
      have hpq := sameLabel_symm hqp
      let x : A.graph :=
        ⟨(project p, ⟨mark offset p, mark_nonneg hm p⟩), p, rfl, rfl⟩
      refine ⟨x, ?_⟩
      change dist (f (project p)) (g y.val.1) + |mark offset p - (y.val.2 : ℝ)| ≤ _
      change mark offset' q = (y.val.2 : ℝ) at hqm
      rw [← hq, ← hqm]
      linarith [h _ _ hpq, hmarks' _ _ hpq]

end Comparison
end Chronology

/-- The mark intercept read from a cell table. -/
def cellOffset (a : Cells) (u : Word) : ℝ := (cell a u).mass - (cell a u).birth

/-- Close the labeled segments at their physical upper endpoints. -/
def Chronology.ofSample (h : ℝ) (a : SampleTree) (nodes : Finset Word) (plane : Plane nodes)
    (hr : 0 ≤ upper h a []) (he : ∀ i u, i :: u ∈ nodes → upper h a u ≤ upper h a (i :: u)) :
    Chronology :=
  ⟨nodes, plane, upper h a, hr, he⟩

@[simp] theorem Chronology.ofSample_start (h : ℝ) (a : SampleTree) (nodes : Finset Word)
    (plane : Plane nodes) (hr : 0 ≤ upper h a [])
    (he : ∀ i u, i :: u ∈ nodes → upper h a u ≤ upper h a (i :: u)) (u : Word) :
    (Chronology.ofSample h a nodes plane hr he).start u = lower h a u := by
  cases u <;> rfl

section Sample

variable {h : ℝ} {a : SampleTree} {nodes : Finset Word} {plane : Plane nodes}
variable {hr : 0 ≤ upper h a []}
variable {he : ∀ i u, i :: u ∈ nodes → upper h a u ≤ upper h a (i :: u)}

local notation "sampleChron" => Chronology.ofSample h a nodes plane hr he

/-- Full labeled points map into the closed segments with the same label and height. -/
def Chronology.ofSamplePoint (hs : ∀ u, (a.cells u).isSome → u ∈ nodes)
    (p : SegmentPoint h a) : Chronology.Point sampleChron :=
  ⟨p.val, hs _ p.property.1, by
    change p.val.2 ∈ Icc (lower h a p.val.1) (upper h a p.val.1)
    exact p.property.2.1⟩

theorem Chronology.ofSamplePoint_dist (hs : ∀ u, (a.cells u).isSome → u ∈ nodes)
    (p q : SegmentPoint h a) :
    Chronology.pointDist (C := sampleChron) (Chronology.ofSamplePoint hs p) (Chronology.ofSamplePoint hs q) =
      chronoDist p q := by
  let x : Chronology.Point sampleChron := Chronology.ofSamplePoint hs p
  let y : Chronology.Point sampleChron := Chronology.ofSamplePoint hs q
  change Chronology.pointDist x y = x.height + y.height - 2 * min (min x.height y.height)
    (sSup {e | ∃ w : Word, w <:+ x.label ∧ w <:+ y.label ∧ e = (sampleChron).endpoint w})
  rw [Chronology.sup_commonEndpoints]
  rfl

theorem Chronology.ofSamplePoint_mark (hs : ∀ u, (a.cells u).isSome → u ∈ nodes)
    (p : SegmentPoint h a) :
    Chronology.mark (C := sampleChron) (cellOffset a.cells) (Chronology.ofSamplePoint hs p) =
      incidentMark p := by
  change (cell a.cells p.val.1).mass - (cell a.cells p.val.1).birth + p.val.2 =
    (cell a.cells p.val.1).mass + p.val.2 - (cell a.cells p.val.1).birth
  ring

/-- The frozen distance is a pseudometric on finite valid samples. -/
@[instance_reducible] def chronoDist_pseudometric (hs : ∀ u, (a.cells u).isSome → u ∈ nodes) :
    PseudoMetricSpace (SegmentPoint h a) where
  dist := chronoDist
  dist_self p := (Chronology.ofSamplePoint_dist (plane := plane) (hr := hr) (he := he) hs p p).symm.trans
    (Chronology.pointDist_self _)
  dist_comm p q := by
    simp only [← Chronology.ofSamplePoint_dist (plane := plane) (hr := hr) (he := he) hs]
    exact Chronology.pointDist_comm _ _
  dist_triangle p q r := by
    simp only [← Chronology.ofSamplePoint_dist (plane := plane) (hr := hr) (he := he) hs]
    exact Chronology.pointDist_triangle _ _ _

end Sample

namespace Chronology

/-- Finite discrete samples give the frozen completion relation, including their closed graph. -/
theorem ofSample_isCompletion {h : ℝ} {a : SampleTree} {nodes : Finset Word} {plane : Plane nodes}
    {hr : 0 ≤ upper h a []}
    {he : ∀ i u, i :: u ∈ nodes → upper h a u ≤ upper h a (i :: u)}
    (hs : ∀ u, (a.cells u).isSome ↔ u ∈ nodes) (hscale : a.scale.isSome)
    (hm : (ofSample h a nodes plane hr he).MarkDomain (cellOffset a.cells)) (marked : Bool) :
    IsCompletion marked h a
      (Quot.mk (Same marked) ((ofSample h a nodes plane hr he).rep (cellOffset a.cells) hm)) := by
  let C := ofSample h a nodes plane hr he
  let toPoint := ofSamplePoint (plane := plane) (hr := hr) (he := he) (fun u => (hs u).mp)
  let f := fun p => project (toPoint p)
  have hsurj : Function.Surjective toPoint := by
    intro p
    refine ⟨⟨p.val, (hs p.label).mpr p.mem, ?_, Or.inl hscale⟩, ?_⟩
    · exact p.property.2
    · exact Subtype.ext rfl
  refine ⟨C.rep (cellOffset a.cells) hm, f, rfl,
    (project_surjective.comp hsurj).denseRange, ?_, ?_, ?_⟩
  · intro p q
    exact ofSamplePoint_dist _ _ _
  · refine ⟨⟨([], 0), (hs []).mpr plane.1, ⟨le_rfl, hr⟩, Or.inl hscale⟩, rfl, rfl⟩
  · intro _
    refine ⟨fun p => ?_, ?_⟩
    · rw [← ofSamplePoint_mark (plane := plane) (hr := hr) (he := he) (fun u => (hs u).mp)]
      exact mark_nonneg hm (toPoint p)
    · have eqGraph : {v | ∃ p, f p = v.1 ∧ incidentMark p = (v.2 : ℝ)} = incidentGraph
          (C := C) (cellOffset a.cells) := by
        ext z
        constructor
        · rintro ⟨p, hp, hy⟩
          exact ⟨toPoint p, hp, (ofSamplePoint_mark _ p).trans hy⟩
        · rintro ⟨q, hq, hy⟩
          obtain ⟨p, rfl⟩ := hsurj q
          exact ⟨p, hq, (ofSamplePoint_mark _ p).symm.trans hy⟩
      change incidentGraph (C := C) (cellOffset a.cells) =
        closure {v : C.Tree × ℝ≥0 | ∃ p, f p = v.1 ∧ incidentMark p = (v.2 : ℝ)}
      rw [eqGraph, (graph_compact hm).isClosed.closure_eq]

end Chronology

theorem continuum_upper_ge_birth {T : ℝ} (S : Skeleton T)
    {u : Word} (hu : u ∈ S.nodes) :
    (cell S.data u).birth ≤ upper T ⟨S.data, none⟩ u := by
  cases hd : (cell S.data u).division with
  | none => simpa [upper, hd, topHeight] using (S.bounds u hu).1.2
  | some t => simpa [upper, hd] using (S.time_bounds u t hd).1

/-- The closed chronological reconstruction of a continuum skeleton, including height T. -/
def continuousChronology {T : ℝ} (S : Skeleton T) : Chronology :=
  Chronology.ofSample T ⟨S.data, none⟩ S.nodes S.plane
    (S.root_zero ▸ continuum_upper_ge_birth S S.plane.1) fun i u hu => by
      have h : upper T ⟨S.data, none⟩ u = (cell S.data (i :: u)).birth := by
        simp [upper, S.glued i u hu]
      exact h.le.trans (continuum_upper_ge_birth S hu)

theorem continuousChronology_endpoint {T : ℝ} (S : Skeleton T) (u : Word) :
    (continuousChronology S).endpoint u = ((cell S.data u).division).getD T := by
  change upper T ⟨S.data, none⟩ u = _
  cases hd : (cell S.data u).division <;> simp [upper, hd, topHeight]

theorem continuousChronology_start {T : ℝ} (S : Skeleton T) {u : Word} (hu : u ∈ S.nodes) :
    (continuousChronology S).start u = (cell S.data u).birth := by
  cases u with
  | nil => exact S.root_zero.symm
  | cons i u =>
    change upper T ⟨S.data, none⟩ u = _
    simp [upper, S.glued i u hu]

theorem continuousChronology_markDomain {T : ℝ} (S : Skeleton T) :
    (continuousChronology S).MarkDomain (cellOffset S.data) := by
  intro u hu
  have h := continuousChronology_start S hu
  rw [h]
  simpa [cellOffset] using (S.bounds u hu).2

/-- The continuum mass graph is the incident graph of the reconstructed closed tree. -/
def continuousRep {T : ℝ} (S : Skeleton T) : Rep :=
  (continuousChronology S).rep (cellOffset S.data) (continuousChronology_markDomain S)


/-- The continuum cut uses the division time or the cap, with affine marks on closed segments. -/
theorem continuous_chronology_reconstruction {T : ℝ} (S : Skeleton T) :
    (∀ u, (continuousChronology S).endpoint u = (cell S.data u).division.getD T) ∧
      (continuousRep S).graph = {z | ∃ p : (continuousChronology S).Point,
        Chronology.project p = z.1 ∧
        (cell S.data p.label).mass + p.height - (cell S.data p.label).birth = z.2.val} := by
  refine ⟨continuousChronology_endpoint S, ?_⟩
  have sameMark (p : (continuousChronology S).Point) :
      Chronology.mark (cellOffset S.data) p =
        (cell S.data p.label).mass + p.height - (cell S.data p.label).birth := by
    unfold Chronology.mark cellOffset
    ring
  change Chronology.incidentGraph (cellOffset S.data) = _
  ext z
  change (∃ p : (continuousChronology S).Point,
    Chronology.project p = z.1 ∧ Chronology.mark (cellOffset S.data) p = z.2.val) ↔
      (∃ p : (continuousChronology S).Point, Chronology.project p = z.1 ∧
        (cell S.data p.label).mass + p.height - (cell S.data p.label).birth = z.2.val)
  simp only [sameMark]

/-- Successive table truncations keep exactly the births and divisions of the earlier cut. -/
theorem truncate_truncate_of_le {T U : ℝ} (a : Cells) (hTU : T ≤ U) :
    truncate (truncate a U) T = truncate a T := by
  funext u
  cases hu : a u with
  | none => simp [truncate, hu]
  | some c =>
    by_cases hb : c.birth ≤ T
    · have hb' := hb.trans hTU
      cases hd : c.division with
      | none => simp [truncate, hu, hb, hb', hd]
      | some t =>
        by_cases ht : t ≤ T
        · simp [truncate, hu, hb, hb', hd, Option.filter, ht, ht.trans hTU]
        · by_cases ht' : t ≤ U <;> simp [truncate, hu, hb, hb', hd, Option.filter, ht, ht']
    · by_cases hb' : c.birth ≤ U <;> simp [truncate, hu, hb, hb']

section NestedCuts

variable {T U : ℝ} {S : Skeleton T} {S' : Skeleton U}

theorem truncate_cell_of_mem (ht : S.data = truncate S'.data T)
    {u : Word} (hu : u ∈ S.nodes) :
    u ∈ S'.nodes ∧ (cell S'.data u).birth ≤ T ∧
      cell S.data u = {cell S'.data u with division := (cell S'.data u).division.filter (· ≤ T)} := by
  have hsome := (S.support_eq u).mpr hu
  rw [ht] at hsome
  cases h : S'.data u with
  | none => simp [truncate, h] at hsome
  | some c =>
    have hc : c.birth ≤ T := by
      by_contra hn
      simp [truncate, h, hn] at hsome
    refine ⟨(S'.support_eq u).mp (by simp [h]), ?_, ?_⟩
    · simpa [cell, h] using hc
    · simp [ht, cell, truncate, h, hc]

theorem continuous_endpoint_truncate (hTU : T ≤ U) (ht : S.data = truncate S'.data T)
    {u : Word} (hu : u ∈ S.nodes) :
    (continuousChronology S).endpoint u = min T ((continuousChronology S').endpoint u) := by
  have ⟨_, _, hc⟩ := truncate_cell_of_mem ht hu
  rw [continuousChronology_endpoint, continuousChronology_endpoint, hc]
  cases hd : (cell S'.data u).division with
  | none => simp [min_eq_left hTU]
  | some t =>
    by_cases h : t ≤ T
    · simp [Option.filter, h]
    · simp [Option.filter, h, min_eq_left (le_of_not_ge h)]

/-- Inclusion of closed continuum segments from an earlier cut into a later cut. -/
def continuousCutPoint (hTU : T ≤ U) (ht : S.data = truncate S'.data T)
    (p : (continuousChronology S).Point) : (continuousChronology S').Point := by
  have ⟨hu, _, hc⟩ := truncate_cell_of_mem ht p.mem
  refine ⟨p.val, hu, ?_, ?_⟩
  · have hb := congrArg Cell.birth hc
    change (continuousChronology S').start p.label ≤ p.height
    rw [continuousChronology_start S' hu, ← hb, ← continuousChronology_start S p.mem]
    exact p.start_le
  · exact p.le_endpoint.trans ((continuous_endpoint_truncate hTU ht p.mem).le.trans
      (min_le_right _ _))

theorem continuousCutPoint_dist (hTU : T ≤ U) (ht : S.data = truncate S'.data T)
    (p q : (continuousChronology S).Point) :
    Chronology.pointDist (continuousCutPoint hTU ht p) (continuousCutPoint hTU ht q) =
      Chronology.pointDist p q := by
  have hh : min p.height q.height ≤ T := (min_le_left _ _).trans
    (p.le_endpoint.trans ((continuous_endpoint_truncate hTU ht p.mem).le.trans (min_le_left _ _)))
  have hw := (continuousChronology S).ancestor_mem p.mem (commonAncestor_left p.label q.label)
  change p.height + q.height - 2 * min (min p.height q.height)
    ((continuousChronology S').endpoint (commonAncestor p.label q.label)) =
    p.height + q.height - 2 * min (min p.height q.height)
      ((continuousChronology S).endpoint (commonAncestor p.label q.label))
  rw [continuous_endpoint_truncate hTU ht hw, ← min_assoc, min_eq_left hh]

theorem continuousCutPoint_mark (hTU : T ≤ U) (ht : S.data = truncate S'.data T)
    (p : (continuousChronology S).Point) :
    Chronology.mark (cellOffset S'.data) (continuousCutPoint hTU ht p) =
      Chronology.mark (cellOffset S.data) p := by
  have ⟨_, _, hc⟩ := truncate_cell_of_mem ht p.mem
  change cellOffset S'.data p.label + p.height = cellOffset S.data p.label + p.height
  simp [cellOffset, hc]

/-- The cut inclusion descends to the glued trees. -/
def continuousCutEmbedding (hTU : T ≤ U) (ht : S.data = truncate S'.data T) :
    (continuousChronology S).Tree → (continuousChronology S').Tree :=
  SeparationQuotient.lift (fun p => Chronology.project (continuousCutPoint hTU ht p)) <| by
    intro p q hpq
    apply eq_of_dist_eq_zero
    rw [Chronology.dist_project, continuousCutPoint_dist]
    exact Metric.inseparable_iff.mp hpq

@[simp] theorem continuousCutEmbedding_project (hTU : T ≤ U) (ht : S.data = truncate S'.data T)
    (p : (continuousChronology S).Point) :
    continuousCutEmbedding hTU ht (Chronology.project p) =
      Chronology.project (continuousCutPoint hTU ht p) := rfl

theorem continuousCutEmbedding_isometry (hTU : T ≤ U) (ht : S.data = truncate S'.data T) :
    Isometry (continuousCutEmbedding hTU ht) := by
  apply Isometry.of_dist_eq
  intro x y
  obtain ⟨p, rfl⟩ := Chronology.project_surjective x
  obtain ⟨q, rfl⟩ := Chronology.project_surjective y
  simp only [continuousCutEmbedding_project, Chronology.dist_project, continuousCutPoint_dist]

theorem continuousCutEmbedding_root (hTU : T ≤ U) (ht : S.data = truncate S'.data T) :
    continuousCutEmbedding hTU ht (continuousChronology S).root =
      (continuousChronology S').root := rfl

theorem continuousCutEmbedding_graph (hTU : T ≤ U) (ht : S.data = truncate S'.data T) :
    (fun z : (continuousRep S).X × ℝ≥0 => (continuousCutEmbedding hTU ht z.1, z.2))
      '' (continuousRep S).graph ⊆ (continuousRep S').graph := by
  rintro _ ⟨⟨x, y⟩, ⟨p, hp, hm⟩, rfl⟩
  refine ⟨continuousCutPoint hTU ht p, ?_, ?_⟩
  · change Chronology.project (continuousCutPoint hTU ht p) = continuousCutEmbedding hTU ht x
    change Chronology.project p = x at hp
    rw [← hp, continuousCutEmbedding_project]
  · rw [continuousCutPoint_mark, hm]

end NestedCuts


section DiscreteCuts

open DerridaRetaux

/-- The depth of a grid birth is at most the cutoff depth exactly when its birth time is kept. -/
theorem grid_birth_le {N T : ℝ} (hN : 0 < N) (hT : 0 ≤ T) (j : ℕ) :
    (j : ℝ) / N ≤ T ↔ j ≤ ⌊N * T⌋₊ := by
  rw [div_le_iff₀ hN, Nat.le_floor_iff (mul_nonneg hN.le hT), mul_comm T N]

/-- The intercept is constant along unary edges, including their incoming endpoint marks. -/
theorem discrete_unary_offset {m H : ℕ} {a : Leaves m H} {N : ℝ} {i : ℕ} {u : Word}
    (hi : Red a (i :: u)) (hunary : (posSlots a u).card = 1) :
    (vertexMass a (i :: u) : ℝ) / N - ((i :: u).length : ℝ) / N =
      (vertexMass a u : ℝ) / N - (u.length : ℝ) / N := by
  have hm := unary_child_mass (Red.of_suffix (List.suffix_cons i u) hi)
    (show u.length < H by have h := hi.1; simp only [List.length_cons] at h; omega)
    (⟨i, hi.2.1 i (by simp)⟩ : Fin m) hi hunary
  change vertexMass a (i :: u) = vertexMass a u + 1 at hm
  rw [hm, List.length_cons]
  push_cast
  ring

/-- The first mark on a red daughter's edge is its mass minus one grid unit. -/
theorem discrete_daughter_start_mark {m H : ℕ} {a : Leaves m H} {N : ℝ} {u : Word} {i : ℕ}
    (hN : 0 < N) (hi : Red a (i :: u)) :
    (vertexMass a (i :: u) : ℝ) / N - ((i :: u).length : ℝ) / N + (u.length : ℝ) / N =
      ((vertexMass a (i :: u) : ℝ) - 1) / N ∧
    0 ≤ ((vertexMass a (i :: u) : ℝ) - 1) / N := by
  constructor
  · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    ring
  · have h : (1 : ℝ) ≤ (vertexMass a (i :: u) : ℝ) := by exact_mod_cast hi.vertexMass_pos
    exact div_nonneg (sub_nonneg.mpr h) hN.le

/-- On every red vertex the incoming edge uses the intercept of its unary cell. -/
theorem discrete_cell_offset {m H : ℕ} {a : Leaves m H} {N : ℝ}
    {u : Word} (hu : Red a u) :
    cellOffset (discreteCells N a) (cellLabel a u) =
      (vertexMass a u : ℝ) / N - (u.length : ℝ) / N := by
  induction u with
  | nil =>
    rw [cellOffset, cell, discreteCells_of_start N a ⟨hu, Or.inl rfl⟩ rfl]
    rfl
  | cons i u ih =>
    by_cases h : 2 ≤ (posSlots a u).card
    · rw [cellOffset, cell, discreteCells_of_start N a ⟨hu, Or.inr h⟩ rfl]
      rfl
    · have hm := mem_posSlots_iff.mpr ⟨hu.2.1 i (by simp), hu⟩
      have hcard : (posSlots a u).card = 1 := by
        have := Finset.card_pos.mpr ⟨i, hm⟩
        omega
      rw [cellLabel, ite_eq_right h, ih (Red.of_suffix (List.suffix_cons i u) hu)]
      exact (discrete_unary_offset hu hcard).symm

/-- Physical interpolation of the incoming red edge agrees with the affine mark of its cell. -/
theorem discrete_edge_marks {m H : ℕ} {a : Leaves m H} {N : ℝ}
    {u : Word} (hu : Red a u) (s : ℝ) :
    cellOffset (discreteCells N a) (cellLabel a u) + s =
      (vertexMass a u : ℝ) / N - ((u.length : ℝ) / N - s) := by
  rw [discrete_cell_offset hu]
  ring

theorem discrete_truncate_cell {m H : ℕ} {a : Leaves m H} {N T : ℝ}
    {u : Word} (hu : StartsCell a u) (hb : (u.length : ℝ) / N ≤ T) :
    truncate (discreteCells N a) T (cellLabel a u) =
      some ⟨(u.length : ℝ) / N, (vertexMass a u : ℝ) / N,
        (cellDivision N a (cellLabel a u)).filter (· ≤ T)⟩ := by
  simp [truncate, discreteCells_of_start N a hu rfl, hb]

private theorem discrete_truncate_start {m H : ℕ} {a : Leaves m H} {N T : ℝ} {w : Word}
    (hw : (truncate (discreteCells N a) T w).isSome) :
    ∃ u, StartsCell a u ∧ cellLabel a u = w ∧ (u.length : ℝ) / N ≤ T := by
  cases h : discreteCells N a w with
  | none => simp [truncate, h] at hw
  | some c =>
    obtain ⟨u, hu, hl⟩ := (discreteCells_isSome_iff N a w).mp (by simp [h])
    refine ⟨u, hu, hl, ?_⟩
    by_contra hn
    simp [truncate, discreteCells_of_start N a hu hl, hn] at hw

private theorem cellDivision_eq_some_of_branch {m H : ℕ} {a : Leaves m H} {N : ℝ}
    {w v : Word} (hv : CellBranch a w v) :
    cellDivision N a w = some (((v.length : ℝ) + 1) / N) := by
  have h : ∃ z, CellBranch a w z := ⟨v, hv⟩
  rw [cellDivision, dite_eq_left h, cellBranch_unique h.choose_spec hv]

/-- The skeleton division endpoint is the branching vertex's physical height. -/
theorem discrete_branch_upper {m H : ℕ} {a : Leaves m H} {N T : ℝ}
    {u v : Word} (hu : StartsCell a u) (hv : CellBranch a (cellLabel a u) v)
    (hb : (u.length : ℝ) / N ≤ T) (ht : ((v.length : ℝ) + 1) / N ≤ T) :
    upper T ⟨truncate (discreteCells N a) T, some N⟩ (cellLabel a u) = (v.length : ℝ) / N := by
  simp [upper, cell, discrete_truncate_cell hu hb, cellDivision_eq_some_of_branch hv, Option.filter, ht]
  ring

/-- The physical endpoint on the grid is at a retained branch or at the final grid depth. -/
theorem discrete_upper_cases {T N : ℝ} (S : Skeleton T) (u : Word) :
    upper T ⟨S.data, some N⟩ u =
      ((cell S.data u).division.map (· - 1 / N)).getD ((⌊N * T⌋₊ : ℝ) / N) := by
  cases hd : (cell S.data u).division <;> simp [upper, hd, topHeight]

/-- A discrete skeleton whose retained lifetimes cover the divided edges and grid cap. -/
def discreteChronology {T N : ℝ} (S : Skeleton T)
    (hbirth : ∀ u ∈ S.nodes, (cell S.data u).birth ≤ upper T ⟨S.data, some N⟩ u)
    (hN : 0 < N) : Chronology :=
  Chronology.ofSample T ⟨S.data, some N⟩ S.nodes S.plane
    (S.root_zero ▸ hbirth [] S.plane.1) fun i u hu => by
      have h : upper T ⟨S.data, some N⟩ u = (cell S.data (i :: u)).birth - 1 / N := by
        simp [upper, S.glued i u hu]
      rw [h]
      exact (sub_le_self _ (div_nonneg zero_le_one hN.le)).trans (hbirth _ hu)

theorem discreteChronology_start {T N : ℝ} (S : Skeleton T) (hbirth) (hN)
    {i : ℕ} {u : Word} (hu : i :: u ∈ S.nodes) :
    (discreteChronology (N := N) S hbirth hN).start (i :: u) =
      (cell S.data (i :: u)).birth - 1 / N := by
  change upper T ⟨S.data, some N⟩ u = _
  simp [upper, S.glued i u hu]

/-- Truncated red cells satisfy the physical lifetime condition. -/
theorem discrete_birth_le_upper {m H : ℕ} {a : Leaves m H} {T N : ℝ}
    (S : Skeleton T) (hs : S.data = truncate (discreteCells N a) T)
    (hT : 0 ≤ T) (hN : 0 < N) (u : Word) (hu : u ∈ S.nodes) :
    (cell S.data u).birth ≤ upper T ⟨S.data, some N⟩ u := by
  have hsome := (S.support_eq _).mpr hu
  rw [hs] at hsome
  obtain ⟨v, hv, hlabel, hb⟩ := discrete_truncate_start hsome
  subst u
  rw [hs]
  have hd := discrete_truncate_cell hv hb
  cases ht : (cell (truncate (discreteCells N a) T) (cellLabel a v)).division with
  | none =>
    have hb' : (cell (truncate (discreteCells N a) T) (cellLabel a v)).birth =
        (v.length : ℝ) / N := by simp [cell, hd]
    rw [hb']
    simp only [upper, ht, Option.elim, topHeight]
    apply (div_le_div_iff_of_pos_right hN).mpr
    exact_mod_cast (grid_birth_le hN hT v.length).mp hb
  | some t =>
    have hdiv : (cellDivision N a (cellLabel a v)).filter (· ≤ T) = some t := by
      simpa [cell, hd] using ht
    obtain ⟨hdv, _⟩ := Option.filter_eq_some_iff.mp hdiv
    classical
    by_cases hex : ∃ w, CellBranch a (cellLabel a v) w
    · obtain ⟨w, hw⟩ := hex
      obtain ⟨z, hz, hz', hzl⟩ := exists_cell_start hw.1
      have he : z = v := cellLabel_unique_start hz' hv (hzl.trans hw.2.1)
      have hlen : (v.length : ℝ) ≤ (w.length : ℝ) := by
        exact_mod_cast (he ▸ hz).length_le
      rw [cellDivision_eq_some_of_branch hw] at hdv
      have ht' := Option.some.inj hdv
      have hb' : (cell (truncate (discreteCells N a) T) (cellLabel a v)).birth =
          (v.length : ℝ) / N := by simp [cell, hd]
      rw [hb']
      simp only [upper, ht, Option.elim]
      rw [← ht']
      convert (div_le_div_iff_of_pos_right hN).mpr hlen using 1
      ring
    · simp [cellDivision, hex] at hdv

/-- The incident mark domain holds for every skeleton extracted from red discrete cells. -/
theorem discrete_markDomain {m H : ℕ} {a : Leaves m H} {T N : ℝ}
    (S : Skeleton T) (hs : S.data = truncate (discreteCells N a) T)
    (hT : 0 ≤ T) (hN : 0 < N) :
    (discreteChronology S (discrete_birth_le_upper S hs hT hN) hN).MarkDomain
      (cellOffset S.data) := by
  intro u hu
  cases u with
  | nil =>
    change 0 ≤ (cell S.data []).mass - (cell S.data []).birth + 0
    simpa [S.root_zero] using (S.bounds [] hu).2
  | cons i u =>
    rw [discreteChronology_start S _ _ hu]
    have hsome := (S.support_eq _).mpr hu
    rw [hs] at hsome
    obtain ⟨v, hv, hlabel, hb⟩ := discrete_truncate_start hsome
    have hd := discrete_truncate_cell hv hb
    rw [← hlabel, hs]
    simp only [cellOffset, cell, hd, Option.getD_some, sub_add_sub_cancel]
    have hm : (1 : ℝ) ≤ (vertexMass a v : ℝ) := by exact_mod_cast hv.1.vertexMass_pos
    have hd := (div_le_div_iff_of_pos_right hN).mpr hm
    linarith

/-- Reconstruct the closed marked tree from the truncated discrete skeleton. -/
def discreteRep {m H : ℕ} {a : Leaves m H} {T N : ℝ}
    (S : Skeleton T) (hs : S.data = truncate (discreteCells N a) T)
    (hT : 0 ≤ T) (hN : 0 < N) : Rep :=
  (discreteChronology S (discrete_birth_le_upper S hs hT hN) hN).rep
    (cellOffset S.data) (discrete_markDomain S hs hT hN)

end DiscreteCuts


section RedReconstruction

variable {m H : ℕ} {a : Leaves m H} {T N : ℝ}
variable (S : Skeleton T) (hs : S.data = truncate (discreteCells N a) T)
variable (hT : 0 ≤ T) (hN : 0 < N)

local notation "cutChronology" => discreteChronology S (discrete_birth_le_upper S hs hT hN) hN
local notation "cutDepth" => ⌊N * T⌋₊

theorem cellLabel_suffix {u v : Word} (h : u <:+ v) : cellLabel a u <:+ cellLabel a v := by
  induction v with
  | nil => obtain rfl := List.suffix_nil.mp h; exact List.suffix_rfl
  | cons i v ih =>
    rcases List.suffix_cons_iff.mp h with rfl | h
    · exact List.suffix_rfl
    · rw [cellLabel]
      split
      · exact (ih h).trans (List.suffix_cons _ _)
      · exact ih h

/-- The physical endpoint depth of a cell after truncation. -/
def cutEndDepth (N T : ℝ) (a : Leaves m H) (w : Word) : ℕ := by
  classical
  exact if h : ∃ v, CellBranch a w v then min ⌊N * T⌋₊ h.choose.length else ⌊N * T⌋₊

theorem cutEndDepth_le_cut (w : Word) : cutEndDepth N T a w ≤ cutDepth := by
  unfold cutEndDepth
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem cutEndDepth_le_branch {w v : Word} (hv : CellBranch a w v) :
    cutEndDepth N T a w ≤ v.length := by
  have h : ∃ z, CellBranch a w z := ⟨v, hv⟩
  rw [cutEndDepth, dite_eq_left h, cellBranch_unique h.choose_spec hv]
  exact min_le_right _ _

theorem discrete_endpoint_depth (w : Word) (hw : w ∈ S.nodes) :
    (cutChronology).endpoint w = (cutEndDepth N T a w : ℝ) / N := by
  have hsome := (S.support_eq w).mpr hw
  rw [hs] at hsome
  obtain ⟨v, hv, rfl, hb⟩ := discrete_truncate_start hsome
  change upper T ⟨S.data, some N⟩ (cellLabel a v) = _
  rw [hs]
  classical
  by_cases h : ∃ z, CellBranch a (cellLabel a v) z
  · let z := h.choose
    have hz : CellBranch a (cellLabel a v) z := h.choose_spec
    rw [cutEndDepth, dite_eq_left h]
    change _ = ((min cutDepth z.length : ℕ) : ℝ) / N
    have hh := grid_birth_le hN hT (z.length + 1)
    push_cast at hh
    by_cases ht : ((z.length : ℝ) + 1) / N ≤ T
    · have hk : z.length ≤ cutDepth := by have := hh.mp ht; omega
      rw [discrete_branch_upper hv hz hb ht, min_eq_right hk]
    · have hk : cutDepth ≤ z.length := by have := mt hh.mpr ht; omega
      rw [min_eq_left hk]
      simp [upper, cell, topHeight, discrete_truncate_cell hv hb,
        cellDivision_eq_some_of_branch hz, Option.filter, ht]
  · rw [cutEndDepth, dite_eq_right h]
    simp [upper, cell, topHeight, discrete_truncate_cell hv hb, cellDivision, h]

include hT hN in
theorem discrete_cut_offset_of_red {u : Word} (hu : Red a u) (hd : u.length ≤ cutDepth) :
    cellOffset (truncate (discreteCells N a) T) (cellLabel a u) =
      (vertexMass a u : ℝ) / N - (u.length : ℝ) / N := by
  obtain ⟨v, hv, hv', hlabel⟩ := exists_cell_start hu
  have hb : (v.length : ℝ) / N ≤ T := (grid_birth_le hN hT _).mpr (hv.length_le.trans hd)
  rw [← hlabel]
  have he : cellOffset (truncate (discreteCells N a) T) (cellLabel a v) =
      cellOffset (discreteCells N a) (cellLabel a v) := by
    simp [cellOffset, cell, discrete_truncate_cell hv' hb, discreteCells_of_start N a hv' rfl]
  rw [he, hlabel]
  exact discrete_cell_offset hu

/-- The uncontracted physical segments of the red tree truncated at the grid depth. -/
def RedEdgePoint (N T : ℝ) (a : Leaves m H) :=
  {p : Word × ℝ // Red a p.1 ∧ p.1.length ≤ ⌊N * T⌋₊ ∧
    p.2 ∈ Icc (((p.1.length - 1 : ℕ) : ℝ) / N) ((p.1.length : ℝ) / N)}

/-- Each red edge (including the root point) belongs to the segment of its incoming cell. -/
def discreteEdgePoint (p : RedEdgePoint N T a) : (cutChronology).Point := by
  let witness := exists_cell_start p.property.1
  let v := witness.choose
  have hv := witness.choose_spec.1
  have hv' := witness.choose_spec.2.1
  have hlabel := witness.choose_spec.2.2
  have hd := p.property.2.1
  have hb : (v.length : ℝ) / N ≤ T := (grid_birth_le hN hT _).mpr (hv.length_le.trans hd)
  have hdata := discrete_truncate_cell hv' hb
  have hmem : cellLabel a p.val.1 ∈ S.nodes := (S.support_eq _).mp (by rw [hs, ← hlabel, hdata]; simp)
  refine ⟨(cellLabel a p.val.1, p.val.2), hmem, ?_, ?_⟩
  · change (cutChronology).start (cellLabel a p.val.1) ≤ p.val.2
    cases hl : cellLabel a p.val.1 with
    | nil =>
      exact (div_nonneg (Nat.cast_nonneg _) hN.le).trans p.property.2.2.1
    | cons i u =>
      have hmem' : i :: u ∈ S.nodes := hl ▸ hmem
      rw [discreteChronology_start S _ _ hmem', ← hl, ← hlabel, hs]
      have hlen : (v.length : ℝ) ≤ (((p.val.1.length - 1 : ℕ) : ℝ) + 1) := by
        have hh : v.length ≤ p.val.1.length := hv.length_le
        exact_mod_cast (show v.length ≤ p.val.1.length - 1 + 1 by omega)
      have he : (v.length : ℝ) / N - 1 / N ≤ ((p.val.1.length - 1 : ℕ) : ℝ) / N := by
        rw [← sub_div, div_le_div_iff_of_pos_right hN]
        linarith
      rw [cell, hdata, Option.getD_some]
      exact he.trans p.property.2.2.1
  · change p.val.2 ≤ (cutChronology).endpoint (cellLabel a p.val.1)
    rw [discrete_endpoint_depth S hs hT hN _ hmem]
    refine p.property.2.2.2.trans ((div_le_div_iff_of_pos_right hN).mpr ?_)
    apply Nat.cast_le.mpr
    unfold cutEndDepth
    split
    · rename_i hex
      let z := hex.choose
      have hz : CellBranch a (cellLabel a p.val.1) z := hex.choose_spec
      have hc := cellLabel_suffix_comparable _ _ _ le_rfl p.property.1 hz.1 hz.2.1.symm
      refine le_min hd (hc.elim List.IsSuffix.length_le ?_)
      intro h
      by_cases he : z = p.val.1
      · change p.val.1.length ≤ z.length
        rw [he]
      · have hh := cellLabel_length_lt_of_branch hz.1 p.property.1 h he hz.2.2
        rw [hz.2.1] at hh
        exact (lt_irrefl _ hh).elim
    · exact hd

/-- In the reconstruction each uncontracted edge has exactly its physical affine mark. -/
theorem discreteEdgePoint_mark (p : RedEdgePoint N T a) :
    Chronology.mark (cellOffset S.data) (discreteEdgePoint S hs hT hN p) =
      (vertexMass a p.val.1 : ℝ) / N - ((p.val.1.length : ℝ) / N - p.val.2) := by
  change cellOffset S.data (cellLabel a p.val.1) + p.val.2 = _
  rw [hs, discrete_cut_offset_of_red hT hN p.property.1 p.property.2.1]
  ring


private theorem commonAncestor_of_suffix {u v : Word} (h : u <:+ v) :
    commonAncestor u v = u :=
  suffix_antisymm (commonAncestor_left _ _)
    ((suffix_commonAncestor _ _ _).mpr ⟨List.suffix_rfl, h⟩)

private theorem commonAncestor_of_diverging {i j : ℕ} {w u v : Word}
    (hi : i :: w <:+ u) (hj : j :: w <:+ v) (hne : i ≠ j) :
    commonAncestor u v = w := by
  have hw : w <:+ commonAncestor u v := (suffix_commonAncestor _ _ _).mpr
    ⟨(List.suffix_cons _ _).trans hi, (List.suffix_cons _ _).trans hj⟩
  apply (hw.eq_of_length_le ?_).symm
  by_contra! h
  have hlen : (i :: w).length ≤ (commonAncestor u v).length := by
    simp only [List.length_cons]
    omega
  have h₁ := List.suffix_of_suffix_length_le hi (commonAncestor_left u v) hlen
  have h₂ := List.suffix_of_suffix_length_le hj (commonAncestor_right u v) hlen
  have he := (List.suffix_of_suffix_length_le h₁ h₂ (by simp)).eq_of_length (by simp)
  exact hne (List.cons.inj he).1

private theorem discrete_meet_of_branch {u v : Word} (hu : Red a u) (hv : Red a v)
    (hdu : u.length ≤ cutDepth)
    (hwu : commonAncestor u v ≠ u) (hwv : commonAncestor u v ≠ v) :
    (cutChronology).endpoint (commonAncestor (cellLabel a u) (cellLabel a v)) =
      ((commonAncestor u v).length : ℝ) / N := by
  let w := commonAncestor u v
  have hw₁ : w <:+ u := commonAncestor_left _ _
  have hw₂ : w <:+ v := commonAncestor_right _ _
  obtain ⟨i, hi⟩ := exists_child_suffix_of_strict_suffix hw₁ hwu
  obtain ⟨j, hj⟩ := exists_child_suffix_of_strict_suffix hw₂ hwv
  have hne : i ≠ j := by
    rintro rfl
    have h := ((suffix_commonAncestor _ _ _).mpr ⟨hi, hj⟩).length_le
    change (i :: w).length ≤ w.length at h
    simp at h
  have hi' := Red.of_suffix hi hu
  have hj' := Red.of_suffix hj hv
  have hslots₁ := mem_posSlots_iff.mpr ⟨hi'.2.1 i (by simp), hi'⟩
  have hslots₂ := mem_posSlots_iff.mpr ⟨hj'.2.1 j (by simp), hj'⟩
  have hcard : 2 ≤ (posSlots a w).card := by
    by_contra! h
    exact hne (Finset.card_le_one.mp (by omega) i hslots₁ j hslots₂)
  have hlabel₁ := cellLabel_suffix (a := a) hi
  have hlabel₂ := cellLabel_suffix (a := a) hj
  rw [cellLabel, ite_eq_left hcard] at hlabel₁ hlabel₂
  have hlabel := commonAncestor_of_diverging hlabel₁ hlabel₂
    (fun he => hne (card_filter_lt_inj hslots₁ hslots₂ he))
  rw [hlabel]
  obtain ⟨z, hz, hz', hl⟩ := exists_cell_start (Red.of_suffix hw₁ hu)
  have hdepth : w.length + 1 ≤ cutDepth := by
    have := hi.length_le.trans hdu
    simpa using this
  have hbirth : (z.length : ℝ) / N ≤ T := (grid_birth_le hN hT _).mpr (hz.length_le.trans (by omega))
  have hbranch : CellBranch a (cellLabel a z) w := ⟨Red.of_suffix hw₂ hv, hl.symm, hcard⟩
  have htime : ((w.length : ℝ) + 1) / N ≤ T := by
    simpa only [Nat.cast_add, Nat.cast_one] using (grid_birth_le hN hT (w.length + 1)).mpr hdepth
  change upper T ⟨S.data, some N⟩ (cellLabel a w) = _
  rw [hs, ← hl]
  exact discrete_branch_upper hz' hbranch hbirth htime

/-- Contraction preserves the ancestral distance between all points of the red edges. -/
theorem discreteEdgePoint_dist (p q : RedEdgePoint N T a) :
    Chronology.pointDist (discreteEdgePoint S hs hT hN p) (discreteEdgePoint S hs hT hN q) =
      p.val.2 + q.val.2 - 2 * min (min p.val.2 q.val.2)
        (((commonAncestor p.val.1 q.val.1).length : ℝ) / N) := by
  let x := discreteEdgePoint S hs hT hN p
  let y := discreteEdgePoint S hs hT hN q
  change p.val.2 + q.val.2 - 2 * Chronology.meetHeight x y = _
  by_cases h₁ : commonAncestor p.val.1 q.val.1 = p.val.1
  · have h := cellLabel_suffix (a := a) (h₁ ▸ commonAncestor_right p.val.1 q.val.1)
    rw [Chronology.meetHeight_of_suffix x y h, h₁,
      min_eq_left ((min_le_left _ _).trans p.property.2.2.2)]
    rfl
  · by_cases h₂ : commonAncestor p.val.1 q.val.1 = q.val.1
    · have h := cellLabel_suffix (a := a) (h₂ ▸ commonAncestor_left p.val.1 q.val.1)
      rw [Chronology.meetHeight_comm x y, Chronology.meetHeight_of_suffix y x h, h₂,
        min_eq_left ((min_le_right _ _).trans q.property.2.2.2)]
      exact congrArg (fun v => p.val.2 + q.val.2 - 2 * v) (min_comm _ _)
    · change p.val.2 + q.val.2 - 2 * min (min p.val.2 q.val.2)
        ((cutChronology).endpoint (commonAncestor (cellLabel a p.val.1) (cellLabel a q.val.1))) = _
      rw [discrete_meet_of_branch S hs hT hN p.property.1 q.property.1 p.property.2.1 h₁ h₂]

private theorem exists_red_at_depth_same_label {u : Word} (hu : Red a u) (k : ℕ)
    (hk : u.length ≤ k) (hH : k ≤ H)
    (he : ∀ w, CellBranch a (cellLabel a u) w → k ≤ w.length) :
    ∃ v, Red a v ∧ cellLabel a v = cellLabel a u ∧ v.length = k := by
  induction k with
  | zero => exact ⟨u, hu, rfl, Nat.le_zero.mp hk⟩
  | succ k ih =>
    by_cases h : u.length ≤ k
    · obtain ⟨v, hv, hl, hd⟩ := ih h (by omega) (fun w hw => (Nat.le_succ _).trans (he w hw))
      have hnv : ¬2 ≤ (posSlots a v).card := by
        intro hc
        have := he v ⟨hv, hl, hc⟩
        omega
      obtain ⟨i, hi⟩ := hv.exists_red_child (by omega)
      exact ⟨i.val :: v, hi, by simp [cellLabel, hnv, hl], by simp [hd]⟩
    · exact ⟨u, hu, rfl, by omega⟩

/-- Every cell point is reached from an original red edge, including all its endpoints. -/
theorem discreteEdgePoint_surjective (hH : cutDepth ≤ H) :
    Function.Surjective (discreteEdgePoint S hs hT hN) := by
  intro p
  have hsome := (S.support_eq _).mpr p.mem
  rw [hs] at hsome
  obtain ⟨z, hz, hl, hb⟩ := discrete_truncate_start hsome
  have hend := discrete_endpoint_depth S hs hT hN p.label p.mem
  let k := max z.length ⌈p.height * N⌉₊
  have hk : k ≤ cutEndDepth N T a p.label := by
    apply max_le
    · have hb' : (cell S.data p.label).birth = (z.length : ℝ) / N := by
        rw [← hl, hs, cell, discrete_truncate_cell hz hb, Option.getD_some]
      have hh : (cell S.data p.label).birth ≤ (cutChronology).endpoint p.label :=
        discrete_birth_le_upper S hs hT hN p.label p.mem
      rw [hb', hend, div_le_div_iff_of_pos_right hN] at hh
      exact_mod_cast hh
    · have hh := p.le_endpoint
      rw [hend, le_div_iff₀ hN] at hh
      exact Nat.ceil_le.mpr hh
  obtain ⟨v, hv, hv', hd⟩ := exists_red_at_depth_same_label hz.1 k (le_max_left _ _)
    (hk.trans ((cutEndDepth_le_cut p.label).trans hH))
    (fun w hw => hk.trans (cutEndDepth_le_branch (hl ▸ hw)))
  have hzlow : (((z.length - 1 : ℕ) : ℝ) / N) ≤ p.height := by
    by_cases hnil : p.label = []
    · have hz' : z = [] := by
        have hr := Red.of_suffix (List.nil_suffix (l := z)) hz.1
        exact cellLabel_unique_start hz ⟨hr, Or.inl rfl⟩ (hl.trans hnil)
      simpa [hz'] using p.height_nonneg
    · obtain ⟨i, u, hcons⟩ := List.exists_cons_of_ne_nil hnil
      have hmem : i :: u ∈ S.nodes := hcons ▸ p.mem
      have hstart := p.start_le
      rw [hcons, discreteChronology_start S _ _ hmem, ← hcons, ← hl, hs, cell,
        discrete_truncate_cell hz hb, Option.getD_some] at hstart
      have hzn : 1 ≤ z.length := by
        cases z with
        | nil => exact (hnil hl.symm).elim
        | cons => simp
      rwa [Nat.cast_sub hzn, Nat.cast_one, sub_div]
  have hsN : 0 ≤ p.height * N := mul_nonneg p.height_nonneg hN.le
  have hklow : (((k - 1 : ℕ) : ℝ) / N) ≤ p.height := by
    rcases le_total ⌈p.height * N⌉₊ z.length with h | h
    · simpa only [k, max_eq_left h] using hzlow
    · rw [show k = ⌈p.height * N⌉₊ from max_eq_right h]
      by_cases hpos : 1 ≤ ⌈p.height * N⌉₊
      · rw [Nat.cast_sub hpos, Nat.cast_one, div_le_iff₀ hN]
        linarith [Nat.ceil_lt_add_one hsN]
      · have he : ⌈p.height * N⌉₊ = 0 := by omega
        simpa [he] using p.height_nonneg
  have hkhigh : p.height ≤ (k : ℝ) / N := by
    apply (le_div_iff₀ hN).mpr
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  let q : RedEdgePoint N T a := ⟨(v, p.height), hv,
    hd.symm ▸ hk.trans (cutEndDepth_le_cut p.label), hd.symm ▸ hklow, hd.symm ▸ hkhigh⟩
  refine ⟨q, Subtype.ext (Prod.ext ?_ rfl)⟩
  exact hv'.trans hl

/-- The red-edge projection reconstructs the tree, its metric, and every incident mark. -/
theorem discrete_chronology_reconstruction (hH : cutDepth ≤ H) :
    let f := fun p : RedEdgePoint N T a => Chronology.project (discreteEdgePoint S hs hT hN p)
    Function.Surjective f ∧
      (∀ p q, dist (f p) (f q) = p.val.2 + q.val.2 - 2 * min (min p.val.2 q.val.2)
        (((commonAncestor p.val.1 q.val.1).length : ℝ) / N)) ∧
      (discreteRep S hs hT hN).graph = {z | ∃ p : RedEdgePoint N T a, f p = z.1 ∧
        (vertexMass a p.val.1 : ℝ) / N - ((p.val.1.length : ℝ) / N - p.val.2) = z.2.val} := by
  dsimp only
  have hsurj := discreteEdgePoint_surjective S hs hT hN hH
  refine ⟨Chronology.project_surjective.comp hsurj, ?_, ?_⟩
  · intro p q
    rw [Chronology.dist_project, discreteEdgePoint_dist]
  · ext z
    constructor
    · rintro ⟨p, hp, hm⟩
      obtain ⟨q, rfl⟩ := hsurj p
      exact ⟨q, hp, (discreteEdgePoint_mark S hs hT hN q).symm.trans hm⟩
    · rintro ⟨q, hq, hm⟩
      exact ⟨discreteEdgePoint S hs hT hN q, hq, (discreteEdgePoint_mark S hs hT hN q).trans hm⟩


end RedReconstruction


/-- The physical red root maps to the root of the reconstructed tree. -/
theorem discrete_reconstruction_root {m H : ℕ} {a : Leaves m H} {T N : ℝ}
    (S : Skeleton T) (hs : S.data = truncate (discreteCells N a) T)
    (hT : 0 ≤ T) (hN : 0 < N) (hr : Red a []) :
    ∃ p : RedEdgePoint N T a, p.val = ([], 0) ∧
      Chronology.project (discreteEdgePoint S hs hT hN p) = (discreteRep S hs hT hN).root := by
  refine ⟨⟨([], 0), hr, by simp, by simp⟩, rfl, ?_⟩
  rfl

/-- At the full grid horizon truncation retains every discrete cell and division. -/
theorem truncate_full_discreteCells {m : ℕ} {h N : ℝ} (hh : 0 ≤ h) (hN : 0 < N)
    (a : Leaves m ⌊N * h⌋₊) :
    truncate (discreteCells N a) h = discreteCells N a := by
  classical
  funext w
  by_cases hb : ∃ u, StartsCell a u ∧ cellLabel a u = w
  · obtain ⟨u, hu, rfl⟩ := hb
    have ht := (grid_birth_le hN hh _).mpr hu.1.1
    rw [discrete_truncate_cell hu ht, discreteCells_of_start N a hu rfl]
    by_cases h : ∃ z, CellBranch a (cellLabel a u) z
    · obtain ⟨v, hv⟩ := h
      have hpos : 0 < (posSlots a v).card := by have := hv.2.2; omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      have hlen : v.length + 1 ≤ ⌊N * h⌋₊ := by
        simpa using ((mem_posSlots_iff.mp hi).2).1
      have hdiv : ((v.length : ℝ) + 1) / N ≤ h := by
        simpa only [Nat.cast_add, Nat.cast_one] using (grid_birth_le hN hh _).mpr hlen
      simp [cellDivision_eq_some_of_branch hv, Option.filter, hdiv]
    · simp [cellDivision, h]
  · simp [truncate, (discreteCells_eq_none_iff N a w).mpr hb]

/-- A full discrete reconstruction realizes the frozen completion relation. -/
theorem full_discrete_isCompletion {m : ℕ} {h N : ℝ} (hh : 0 ≤ h) (hN : 0 < N)
    {a : Leaves m ⌊N * h⌋₊} (S : Skeleton h) (hs : S.data = discreteCells N a)
    (marked : Bool) :
    IsCompletion marked h ⟨discreteCells N a, some N⟩
      (Quot.mk (Same marked) (discreteRep S (hs.trans (truncate_full_discreteCells hh hN a).symm)
        hh hN)) := by
  let hs' := hs.trans (truncate_full_discreteCells hh hN a).symm
  let C := discreteChronology S (discrete_birth_le_upper S hs' hh hN) hN
  have hm := discrete_markDomain S hs' hh hN
  have hcomp := Chronology.ofSample_isCompletion (plane := S.plane) (hr := C.root_nonneg)
    (he := C.parent_le) S.support_eq (show (some N).isSome from rfl) hm marked
  have e : (⟨S.data, some N⟩ : SampleTree) = ⟨discreteCells N a, some N⟩ := by rw [hs]
  exact e ▸ hcomp

end DerridaRetaux.Genealogy
