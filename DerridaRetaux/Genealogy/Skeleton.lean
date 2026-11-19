module

public import DerridaRetaux.Defs
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Data.List.Fold

/-!
# Finite skeleton spaces and their population paths

Phase-one metric and path-space infrastructure for §7.1.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
open scoped NNReal

namespace DerridaRetaux.Genealogy

theorem ballTopology_open_iff {α : Type*} (d : α → α → ℝ)
    (hself : ∀ x, d x x = 0) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (s : Set α) :
    @IsOpen α (ballTopology d) s ↔
      ∀ x ∈ s, ∃ ε > 0, ∀ y, d x y < ε → y ∈ s := by
  letI : TopologicalSpace α := ballTopology d
  constructor
  · intro hs x hx
    change TopologicalSpace.GenerateOpen
      {s | ∃ a r, 0 < r ∧ s = {b | d a b < r}} s at hs
    induction hs generalizing x with
    | basic u hu =>
        rcases hu with ⟨a, r, hr, rfl⟩
        change d a x < r at hx
        refine ⟨r - d a x, sub_pos.mpr hx, ?_⟩
        intro y hy
        change d a y < r
        calc
          d a y ≤ d a x + d x y := htri a x y
          _ < d a x + (r - d a x) := by linarith
          _ = r := by ring
    | univ =>
        exact ⟨1, zero_lt_one, fun _ _ => mem_univ _⟩
    | inter u v hu hv ihu ihv =>
        obtain ⟨ε₁, hε₁, hball₁⟩ := ihu x hx.1
        obtain ⟨ε₂, hε₂, hball₂⟩ := ihv x hx.2
        refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
        intro y hy
        exact ⟨hball₁ y (lt_of_lt_of_le hy (min_le_left _ _)),
          hball₂ y (lt_of_lt_of_le hy (min_le_right _ _))⟩
    | sUnion S hS ih =>
        rcases mem_sUnion.mp hx with ⟨u, hu, hxu⟩
        obtain ⟨ε, hε, hball⟩ := ih u hu x hxu
        exact ⟨ε, hε, fun y hy => mem_sUnion.mpr ⟨u, hu, hball y hy⟩⟩
  · intro hs
    let U : Set (Set α) :=
      {u | ∃ x ∈ s, ∃ ε, 0 < ε ∧ (∀ y, d x y < ε → y ∈ s) ∧ u = {y | d x y < ε}}
    have hUnion : ⋃₀ U = s := by
      ext y
      constructor
      · intro hy
        rcases mem_sUnion.mp hy with ⟨u, hu, hyu⟩
        rcases hu with ⟨x, hxs, ε, hε, hball, rfl⟩
        exact hball y hyu
      · intro hy
        obtain ⟨ε, hε, hball⟩ := hs y hy
        apply mem_sUnion.mpr
        refine ⟨{z | d y z < ε}, ?_, ?_⟩
        · exact ⟨y, hy, ε, hε, hball, rfl⟩
        · change d y y < ε
          rw [hself y]
          exact hε
    rw [← hUnion]
    apply isOpen_sUnion
    intro u hu
    rcases hu with ⟨x, hxs, ε, hε, hball, rfl⟩
    exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, ε, hε, rfl⟩

private theorem foldl_max_nonneg_from (l : List ℝ) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ l.foldl max x := by
  induction l generalizing x with
  | nil => simpa
  | cons y ys ih =>
      simp only [List.foldl_cons]
      apply ih (max x y)
      exact le_trans hx (le_max_left x y)

private theorem foldl_max_nonneg (l : List ℝ) : 0 ≤ l.foldl max 0 :=
  foldl_max_nonneg_from l 0 le_rfl

private theorem foldl_max_replicate_zero (n : ℕ) :
    (List.replicate n (0 : ℝ)).foldl max 0 = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simpa [List.replicate_succ, List.foldl_cons] using ih

private def coordGap (xs ys : List ℝ≥0) : ℝ :=
  (xs.zipWith (fun y z => dist y z) ys).foldl max 0

private theorem coordGap_triangle (xs ys zs : List ℝ≥0)
    (hxy : xs.length = ys.length) (hyz : ys.length = zs.length) :
    coordGap xs zs ≤ coordGap xs ys + coordGap ys zs := by
  unfold coordGap
  rw [List.foldl_eq_foldr, List.foldl_eq_foldr, List.foldl_eq_foldr]
  induction xs generalizing ys zs with
  | nil =>
      cases ys with
      | nil => cases zs with
        | nil => simp
        | cons z zs => simp at hyz
      | cons y ys => simp at hxy
  | cons x xs ih =>
      cases ys with
      | nil => simp at hxy
      | cons y ys =>
          cases zs with
          | nil => simp at hyz
          | cons z zs =>
              have hxy' : xs.length = ys.length := Nat.succ.inj hxy
              have hyz' : ys.length = zs.length := Nat.succ.inj hyz
              simp only [List.zipWith, List.foldr]
              calc
                max (dist x z) (List.zipWith (fun y z => dist y z) xs zs |>.foldr max 0)
                    ≤ max (dist x y + dist y z)
                        ((List.zipWith (fun y z => dist y z) xs ys).foldr max 0 +
                          (List.zipWith (fun y z => dist y z) ys zs).foldr max 0) :=
                      max_le_max (dist_triangle x y z) (ih ys zs hxy' hyz')
                _ ≤ max (dist x y) ((List.zipWith (fun y z => dist y z) xs ys).foldr max 0) +
                      max (dist y z) ((List.zipWith (fun y z => dist y z) ys zs).foldr max 0) := by
                  apply max_le
                  · exact add_le_add (le_max_left _ _) (le_max_left _ _)
                  · exact add_le_add (le_max_right _ _) (le_max_right _ _)

private theorem foldl_max_start_le (l : List ℝ) (x : ℝ) :
    x ≤ l.foldl max x := by
  induction l generalizing x with
  | nil => simp
  | cons y ys ih =>
      rw [List.foldl_cons]
      exact (le_max_left x y).trans (ih (max x y))

private theorem foldl_max_zero_forall {l : List ℝ}
    (h0 : ∀ x ∈ l, 0 ≤ x) (hz : l.foldl max 0 = 0) : ∀ x ∈ l, x = 0 := by
  induction l with
  | nil => simp
  | cons y ys ih =>
      have hy0 : 0 ≤ y := h0 y (by simp)
      have htail0 : ∀ x ∈ ys, 0 ≤ x := fun x hx => h0 x (by simp [hx])
      have hz' : ys.foldl max y = 0 := by
        simpa [List.foldl_cons, max_eq_right hy0] using hz
      have hy_le : y ≤ ys.foldl max y := foldl_max_start_le ys y
      have hy : y = 0 := le_antisymm (by simpa [hz'] using hy_le) hy0
      subst y
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · exact ih htail0 (by simpa [List.foldl_cons] using hz) x hx

private theorem coordZip_nonneg (xs ys : List ℝ≥0) :
    ∀ d ∈ List.zipWith (fun a b => dist a b) xs ys, 0 ≤ d := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
      cases ys with
      | nil => simp
      | cons y ys =>
          intro d hd
          simp only [List.zipWith] at hd
          rcases List.mem_cons.mp hd with h | h
          · subst d
            exact dist_nonneg
          · exact ih ys d h

private theorem coordGap_eq_zero_iff (xs ys : List ℝ≥0) (hlen : xs.length = ys.length) :
    coordGap xs ys = 0 ↔ xs = ys := by
  constructor
  · intro hgap
    induction xs generalizing ys with
    | nil =>
        cases ys with
        | nil => rfl
        | cons y ys => simp at hlen
    | cons x xs ih =>
        cases ys with
        | nil => simp at hlen
        | cons y ys =>
            have hlen' : xs.length = ys.length := Nat.succ.inj hlen
            have hall := foldl_max_zero_forall
              (l := List.zipWith (fun a b => dist a b) (x :: xs) (y :: ys))
              (coordZip_nonneg (x :: xs) (y :: ys))
              (by simpa [coordGap] using hgap)
            have hxy : x = y := by
              apply dist_eq_zero.mp
              exact hall (dist x y) (by simp [List.zipWith])
            have htail : coordGap xs ys = 0 := by
              simpa [coordGap, List.zipWith, hxy] using hgap
            subst y
            congr 1
            exact ih ys hlen' htail
  · rintro rfl
    simp [coordGap, foldl_max_replicate_zero]

/-- The atom distance is nonnegative. -/
theorem atomDist_nonneg (a b : Atoms) : 0 ≤ atomDist a b := by
  unfold atomDist
  split_ifs with h
  · exact le_min (by norm_num) (foldl_max_nonneg _)
  · norm_num

/-- The atom distance is bounded by its truncation radius. -/
theorem atomDist_le_one (a b : Atoms) : atomDist a b ≤ 1 := by
  unfold atomDist
  split_ifs with h
  · exact min_le_left _ _
  · norm_num

/-- The atom distance vanishes on the diagonal. -/
theorem atomDist_self (a : Atoms) : atomDist a a = 0 := by
  simp [atomDist, foldl_max_replicate_zero]

/-- Unequal atom counts are separated by distance one. -/
theorem atomDist_eq_one_of_card_ne {a b : Atoms} (h : a.points.card ≠ b.points.card) :
    atomDist a b = 1 := by
  simp [atomDist, h]

/-- Zero atom distance forces equality of the atom counts. -/
theorem atomDist_card_eq_of_eq_zero {a b : Atoms} (h : atomDist a b = 0) :
    a.points.card = b.points.card := by
  by_contra hc
  rw [atomDist_eq_one_of_card_ne hc] at h
  norm_num at h

/-- Zero atom distance is equivalent to equality of finite counting configurations. -/
theorem atomDist_eq_zero_iff (a b : Atoms) : atomDist a b = 0 ↔ a = b := by
  constructor
  · intro h
    have hcard := atomDist_card_eq_of_eq_zero h
    have hgap : coordGap a.points.sort b.points.sort = 0 := by
      unfold atomDist at h
      rw [if_pos hcard] at h
      change min 1 (coordGap a.points.sort b.points.sort) = 0 at h
      by_cases hone : 1 ≤ coordGap a.points.sort b.points.sort
      · rw [min_eq_left hone] at h
        norm_num at h
      · rw [min_eq_right (le_of_lt (lt_of_not_ge hone))] at h
        exact h
    have hlen : a.points.sort.length = b.points.sort.length := by simpa using hcard
    have hsort : a.points.sort = b.points.sort :=
      (coordGap_eq_zero_iff _ _ hlen).mp hgap
    have hpoints : a.points = b.points := by
      have hs := congrArg (fun l : List ℝ≥0 => (l : Multiset ℝ≥0)) hsort
      simpa using hs
    cases a with
    | mk ap => cases b with
      | mk bp => simpa using hpoints
  · rintro rfl
    exact atomDist_self a

/-- The atom distance is symmetric. -/
theorem atomDist_comm (a b : Atoms) : atomDist a b = atomDist b a := by
  unfold atomDist
  by_cases h : a.points.card = b.points.card
  · rw [if_pos h, if_pos h.symm]
    congr 2
    rw [List.zipWith_comm_of_comm dist_comm]
  · have h' : ¬ b.points.card = a.points.card := fun hab => h hab.symm
    rw [if_neg h, if_neg h']

/-- The atom distance satisfies the triangle inequality. -/
theorem atomDist_triangle (a b c : Atoms) :
    atomDist a c ≤ atomDist a b + atomDist b c := by
  by_cases hac : a.points.card = c.points.card
  · by_cases hab : a.points.card = b.points.card
    · have hbc : b.points.card = c.points.card := hab.symm.trans hac
      have hlenAB : a.points.sort.length = b.points.sort.length := by simpa using hab
      have hlenBC : b.points.sort.length = c.points.sort.length := by simpa using hbc
      have hg : coordGap a.points.sort c.points.sort ≤
          coordGap a.points.sort b.points.sort + coordGap b.points.sort c.points.sort :=
        coordGap_triangle _ _ _ hlenAB hlenBC
      have hgapAB : 0 ≤ coordGap a.points.sort b.points.sort := by
        exact foldl_max_nonneg _
      have hgapBC : 0 ≤ coordGap b.points.sort c.points.sort := by
        exact foldl_max_nonneg _
      have hcap : min 1 (coordGap a.points.sort c.points.sort) ≤
          min 1 (coordGap a.points.sort b.points.sort) +
            min 1 (coordGap b.points.sort c.points.sort) := by
        by_cases hab1 : 1 ≤ coordGap a.points.sort b.points.sort
        · calc
            min 1 (coordGap a.points.sort c.points.sort) ≤ 1 := min_le_left _ _
            _ ≤ min 1 (coordGap a.points.sort b.points.sort) +
                  min 1 (coordGap b.points.sort c.points.sort) := by
                rw [min_eq_left hab1]
                have hmin : 0 ≤ min 1 (coordGap b.points.sort c.points.sort) :=
                  le_min (by norm_num) hgapBC
                linarith
        · by_cases hbc1 : 1 ≤ coordGap b.points.sort c.points.sort
          · calc
              min 1 (coordGap a.points.sort c.points.sort) ≤ 1 := min_le_left _ _
              _ ≤ min 1 (coordGap a.points.sort b.points.sort) +
                    min 1 (coordGap b.points.sort c.points.sort) := by
                  rw [min_eq_left hbc1]
                  have hmin : 0 ≤ min 1 (coordGap a.points.sort b.points.sort) :=
                    le_min (by norm_num) hgapAB
                  linarith
          · have hablt : coordGap a.points.sort b.points.sort < 1 := lt_of_not_ge hab1
            have hbc_lt : coordGap b.points.sort c.points.sort < 1 := lt_of_not_ge hbc1
            rw [min_eq_right (le_of_lt hablt), min_eq_right (le_of_lt hbc_lt)]
            exact (min_le_right _ _).trans hg
      unfold atomDist
      rw [if_pos hac, if_pos hab, if_pos hbc]
      simpa [coordGap] using hcap
    · have hleft : atomDist a b = 1 := atomDist_eq_one_of_card_ne hab
      have hnonneg : 0 ≤ atomDist b c := atomDist_nonneg _ _
      calc
        atomDist a c ≤ 1 := by simp [atomDist, hac]
        _ ≤ atomDist a b + atomDist b c := by rw [hleft]; linarith
  · by_cases hab : a.points.card = b.points.card
    · have hbc : b.points.card ≠ c.points.card := by
        intro hbc
        apply hac
        exact hab.trans hbc
      have hright : atomDist b c = 1 := atomDist_eq_one_of_card_ne hbc
      have hnonneg : 0 ≤ atomDist a b := atomDist_nonneg _ _
      calc
        atomDist a c ≤ 1 := by simp [atomDist, hac]
        _ ≤ atomDist a b + atomDist b c := by rw [hright]; linarith
    · have hleft : atomDist a b = 1 := atomDist_eq_one_of_card_ne hab
      have hnonneg : 0 ≤ atomDist b c := atomDist_nonneg _ _
      calc
        atomDist a c ≤ 1 := by simp [atomDist, hac]
        _ ≤ atomDist a b + atomDist b c := by rw [hleft]; linarith

private theorem finiteMeasure_mass_add (μ ν : FiniteMeasure ℝ≥0) :
    (μ + ν).mass = μ.mass + ν.mass := by
  change (μ + ν) Set.univ = μ Set.univ + ν Set.univ
  simp only [FiniteMeasure.coeFn_add, Pi.add_apply]

private def diracFinite (x : ℝ≥0) : FiniteMeasure ℝ≥0 :=
  ⟨Measure.dirac x, inferInstance⟩

private theorem diracNNReal_mass (x : ℝ≥0) :
    (diracFinite x).mass = 1 := by
  simp [diracFinite, FiniteMeasure.mass]

private theorem multiset_dirac_mass (s : Multiset ℝ≥0) :
    (s.map diracFinite).sum.mass = (s.card : ℝ≥0) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x xs ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, finiteMeasure_mass_add,
        diracNNReal_mass, ih]
      simp only [Multiset.card_cons, Nat.cast_succ]
      ring

/-- The total mass of a counting measure is the number of its atoms, including zero atoms. -/
theorem countingMeasure_mass (a : Atoms) :
    (countingMeasure a).mass = (a.points.card : ℝ≥0) := by
  change (a.points.map diracFinite).sum.mass = (a.points.card : ℝ≥0)
  exact multiset_dirac_mass a.points

/-- Every fixed-cardinality stratum is closed in the weak topology on `Atoms`. -/
theorem isClosed_atoms_card (n : ℕ) :
    IsClosed {a : Atoms | a.points.card = n} := by
  have hcont : Continuous (fun a : Atoms => (countingMeasure a).mass) :=
    FiniteMeasure.continuous_mass.comp continuous_induced_dom
  have hset : {a : Atoms | a.points.card = n} =
      (fun a : Atoms => (countingMeasure a).mass) ⁻¹' {(n : ℝ≥0)} := by
    ext a
    simp [countingMeasure_mass]
  rw [hset]
  exact isClosed_singleton.preimage hcont

/-- The skeleton distance is nonnegative. -/
theorem skeletonDist_nonneg {T : ℝ} (a b : Skeleton T) : 0 ≤ skeletonDist a b := by
  unfold skeletonDist
  split_ifs with h
  · apply le_min (by norm_num)
    apply add_nonneg
    · exact Real.iSup_nonneg fun u => add_nonneg (abs_nonneg _) (abs_nonneg _)
    · exact Real.iSup_nonneg fun u => abs_nonneg _
  · norm_num

/-- The skeleton distance vanishes on the diagonal. -/
theorem skeletonDist_self {T : ℝ} (a : Skeleton T) : skeletonDist a a = 0 := by
  simp [skeletonDist]

/-- Different plane shapes are separated by skeleton distance one. -/
theorem skeletonDist_eq_one_of_nodes_ne {T : ℝ} {a b : Skeleton T}
    (h : a.nodes ≠ b.nodes) : skeletonDist a b = 1 := by
  simp [skeletonDist, h]

/-- The skeleton distance is symmetric. -/
theorem skeletonDist_comm {T : ℝ} (a b : Skeleton T) :
    skeletonDist a b = skeletonDist b a := by
  unfold skeletonDist
  by_cases h : a.nodes = b.nodes
  · rw [if_pos h, if_pos h.symm, h]
    simp only [abs_sub_comm]
  · have h' : b.nodes ≠ a.nodes := fun hba => h hba.symm
    rw [if_neg h, if_neg h']

private def skeletonBaseGapOn {T : ℝ} (n : Finset Word)
    (a b : Skeleton T) : ℝ :=
  ⨆ u : n, |(cell a.data u.val).birth - (cell b.data u.val).birth| +
    |(cell a.data u.val).mass - (cell b.data u.val).mass|

private def skeletonDivisionGapOn {T : ℝ} (n : Finset Word)
    (a b : Skeleton T) : ℝ :=
  ⨆ u : n, |((cell a.data u.val).division.getD T) -
    ((cell b.data u.val).division.getD T)|

private def skeletonRawGapOn {T : ℝ} (n : Finset Word)
    (a b : Skeleton T) : ℝ :=
  skeletonBaseGapOn n a b + skeletonDivisionGapOn n a b

private theorem le_iSup_finite {ι : Type*} [Finite ι] (f : ι → ℝ) (i : ι) :
    f i ≤ ⨆ j, f j := by
  exact le_csSup (Set.finite_range f).bddAbove ⟨i, rfl⟩

private theorem abs_sub_triangle_real (x y z : ℝ) :
    |x - z| ≤ |x - y| + |y - z| := by
  calc
    |x - z| = |(x - y) + (y - z)| := by congr 1 <;> ring
    _ ≤ |x - y| + |y - z| := abs_add_le _ _

private theorem skeletonBaseGapOn_triangle {T : ℝ} (n : Finset Word)
    (a b c : Skeleton T) :
    skeletonBaseGapOn n a c ≤ skeletonBaseGapOn n a b + skeletonBaseGapOn n b c := by
  apply Real.iSup_le
  · intro u
    have hab : |(cell a.data u.val).birth - (cell b.data u.val).birth| +
        |(cell a.data u.val).mass - (cell b.data u.val).mass| ≤ skeletonBaseGapOn n a b := by
      change |(cell a.data u.val).birth - (cell b.data u.val).birth| +
          |(cell a.data u.val).mass - (cell b.data u.val).mass| ≤
        (⨆ v : n, |(cell a.data v.val).birth - (cell b.data v.val).birth| +
          |(cell a.data v.val).mass - (cell b.data v.val).mass|)
      exact le_iSup_finite (fun v : n => |(cell a.data v.val).birth - (cell b.data v.val).birth| +
        |(cell a.data v.val).mass - (cell b.data v.val).mass|) u
    have hbc : |(cell b.data u.val).birth - (cell c.data u.val).birth| +
        |(cell b.data u.val).mass - (cell c.data u.val).mass| ≤ skeletonBaseGapOn n b c := by
      change |(cell b.data u.val).birth - (cell c.data u.val).birth| +
          |(cell b.data u.val).mass - (cell c.data u.val).mass| ≤
        (⨆ v : n, |(cell b.data v.val).birth - (cell c.data v.val).birth| +
          |(cell b.data v.val).mass - (cell c.data v.val).mass|)
      exact le_iSup_finite (fun v : n => |(cell b.data v.val).birth - (cell c.data v.val).birth| +
        |(cell b.data v.val).mass - (cell c.data v.val).mass|) u
    calc
      |(cell a.data u.val).birth - (cell c.data u.val).birth| +
          |(cell a.data u.val).mass - (cell c.data u.val).mass|
          ≤ (|(cell a.data u.val).birth - (cell b.data u.val).birth| +
              |(cell b.data u.val).birth - (cell c.data u.val).birth|) +
            (|(cell a.data u.val).mass - (cell b.data u.val).mass| +
              |(cell b.data u.val).mass - (cell c.data u.val).mass|) :=
            add_le_add (abs_sub_triangle_real _ _ _) (abs_sub_triangle_real _ _ _)
      _ = (|(cell a.data u.val).birth - (cell b.data u.val).birth| +
            |(cell a.data u.val).mass - (cell b.data u.val).mass|) +
          (|(cell b.data u.val).birth - (cell c.data u.val).birth| +
            |(cell b.data u.val).mass - (cell c.data u.val).mass|) := by ring
      _ ≤ skeletonBaseGapOn n a b + skeletonBaseGapOn n b c := add_le_add hab hbc
  · exact add_nonneg (Real.iSup_nonneg fun u => add_nonneg (abs_nonneg _) (abs_nonneg _))
      (Real.iSup_nonneg fun u => add_nonneg (abs_nonneg _) (abs_nonneg _))

private theorem skeletonDivisionGapOn_triangle {T : ℝ} (n : Finset Word)
    (a b c : Skeleton T) :
    skeletonDivisionGapOn n a c ≤ skeletonDivisionGapOn n a b +
      skeletonDivisionGapOn n b c := by
  apply Real.iSup_le
  · intro u
    have h₁ : |((cell a.data u.val).division.getD T) -
        ((cell b.data u.val).division.getD T)| ≤ skeletonDivisionGapOn n a b := by
      change |((cell a.data u.val).division.getD T) - ((cell b.data u.val).division.getD T)| ≤
        (⨆ v : n, |((cell a.data v.val).division.getD T) -
          ((cell b.data v.val).division.getD T)|)
      exact le_iSup_finite (fun v : n => |((cell a.data v.val).division.getD T) -
        ((cell b.data v.val).division.getD T)|) u
    have h₂ : |((cell b.data u.val).division.getD T) -
        ((cell c.data u.val).division.getD T)| ≤ skeletonDivisionGapOn n b c := by
      change |((cell b.data u.val).division.getD T) - ((cell c.data u.val).division.getD T)| ≤
        (⨆ v : n, |((cell b.data v.val).division.getD T) -
          ((cell c.data v.val).division.getD T)|)
      exact le_iSup_finite (fun v : n => |((cell b.data v.val).division.getD T) -
        ((cell c.data v.val).division.getD T)|) u
    exact (abs_sub_triangle_real _ _ _).trans (add_le_add h₁ h₂)
  · exact add_nonneg (Real.iSup_nonneg fun u => abs_nonneg _)
      (Real.iSup_nonneg fun u => abs_nonneg _)

private theorem skeletonRawGapOn_nonneg {T : ℝ} (n : Finset Word)
    (a b : Skeleton T) : 0 ≤ skeletonRawGapOn n a b := by
  exact add_nonneg (Real.iSup_nonneg fun u => add_nonneg (abs_nonneg _) (abs_nonneg _))
    (Real.iSup_nonneg fun u => abs_nonneg _)

private theorem min_one_add_triangle {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (h : x ≤ y + z) : min 1 x ≤ min 1 y + min 1 z := by
  by_cases hy1 : 1 ≤ y
  · calc
      min 1 x ≤ 1 := min_le_left _ _
      _ ≤ min 1 y + min 1 z := by
        rw [min_eq_left hy1]
        have hz' : 0 ≤ min 1 z := le_min (by norm_num) hz
        linarith
  · by_cases hz1 : 1 ≤ z
    · calc
        min 1 x ≤ 1 := min_le_left _ _
        _ ≤ min 1 y + min 1 z := by
          rw [min_eq_left hz1]
          have hy' : 0 ≤ min 1 y := le_min (by norm_num) hy
          linarith
    · rw [min_eq_right (le_of_lt (lt_of_not_ge hy1)),
        min_eq_right (le_of_lt (lt_of_not_ge hz1))]
      exact (min_le_right _ _).trans h

/-- The skeleton distance satisfies the triangle inequality. -/
theorem skeletonDist_triangle {T : ℝ} (a b c : Skeleton T) :
    skeletonDist a c ≤ skeletonDist a b + skeletonDist b c := by
  by_cases hac : a.nodes = c.nodes
  · by_cases hab : a.nodes = b.nodes
    · have hbc : b.nodes = c.nodes := hab.symm.trans hac
      have hraw : skeletonRawGapOn a.nodes a c ≤
          skeletonRawGapOn a.nodes a b + skeletonRawGapOn a.nodes b c := by
        unfold skeletonRawGapOn
        linarith [skeletonBaseGapOn_triangle a.nodes a b c,
          skeletonDivisionGapOn_triangle a.nodes a b c]
      have hnonnegAC : 0 ≤ skeletonRawGapOn a.nodes a c :=
        skeletonRawGapOn_nonneg _ _ _
      have hnonnegAB : 0 ≤ skeletonRawGapOn a.nodes a b :=
        skeletonRawGapOn_nonneg _ _ _
      have hnonnegBC : 0 ≤ skeletonRawGapOn a.nodes b c :=
        skeletonRawGapOn_nonneg _ _ _
      unfold skeletonDist
      rw [if_pos hac, if_pos hab, if_pos hbc]
      rw [hbc, ← hac]
      change min 1 (skeletonRawGapOn a.nodes a c) ≤
        min 1 (skeletonRawGapOn a.nodes a b) + min 1 (skeletonRawGapOn a.nodes b c)
      exact min_one_add_triangle hnonnegAC hnonnegAB hnonnegBC hraw
    · have hleft : skeletonDist a b = 1 := skeletonDist_eq_one_of_nodes_ne hab
      have hnonneg : 0 ≤ skeletonDist b c := skeletonDist_nonneg _ _
      calc
        skeletonDist a c ≤ 1 := by simp [skeletonDist, hac]
        _ ≤ skeletonDist a b + skeletonDist b c := by rw [hleft]; linarith

  · by_cases hab : a.nodes = b.nodes
    · have hbc : b.nodes ≠ c.nodes := by
        intro hbc
        exact hac (hab.trans hbc)
      have hright : skeletonDist b c = 1 := skeletonDist_eq_one_of_nodes_ne hbc
      have hnonneg : 0 ≤ skeletonDist a b := skeletonDist_nonneg _ _
      calc
        skeletonDist a c ≤ 1 := by simp [skeletonDist, hac]
        _ ≤ skeletonDist a b + skeletonDist b c := by rw [hright]; linarith
    · have hleft : skeletonDist a b = 1 := skeletonDist_eq_one_of_nodes_ne hab
      have hnonneg : 0 ≤ skeletonDist b c := skeletonDist_nonneg _ _
      calc
        skeletonDist a c ≤ 1 := by simp [skeletonDist, hac]
        _ ≤ skeletonDist a b + skeletonDist b c := by rw [hleft]; linarith

/-- Zero skeleton distance is equivalent to equality of the labeled coordinates and shape. -/
theorem skeletonDist_eq_zero_iff {T : ℝ} (a b : Skeleton T) :
    skeletonDist a b = 0 ↔ a = b := by
  constructor
  · intro hdist
    have hnodes : a.nodes = b.nodes := by
      by_contra hne
      rw [skeletonDist_eq_one_of_nodes_ne hne] at hdist
      norm_num at hdist
    have hraw : skeletonRawGapOn a.nodes a b = 0 := by
      unfold skeletonDist at hdist
      rw [if_pos hnodes] at hdist
      change min 1 (skeletonRawGapOn a.nodes a b) = 0 at hdist
      by_cases hone : 1 ≤ skeletonRawGapOn a.nodes a b
      · rw [min_eq_left hone] at hdist
        norm_num at hdist
      · rw [min_eq_right (le_of_lt (lt_of_not_ge hone))] at hdist
        exact hdist
    have hbaseNonneg : 0 ≤ skeletonBaseGapOn a.nodes a b :=
      Real.iSup_nonneg fun u => add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hdivNonneg : 0 ≤ skeletonDivisionGapOn a.nodes a b :=
      Real.iSup_nonneg fun u => abs_nonneg _
    have hbase : skeletonBaseGapOn a.nodes a b = 0 := by
      unfold skeletonRawGapOn at hraw
      nlinarith
    have hdiv : skeletonDivisionGapOn a.nodes a b = 0 := by
      unfold skeletonRawGapOn at hraw
      nlinarith
    have hcoords (u : a.nodes) :
        (cell a.data u.val).birth = (cell b.data u.val).birth ∧
        (cell a.data u.val).mass = (cell b.data u.val).mass ∧
        (cell a.data u.val).division.getD T = (cell b.data u.val).division.getD T := by
      have hbnd : |(cell a.data u.val).birth - (cell b.data u.val).birth| +
          |(cell a.data u.val).mass - (cell b.data u.val).mass| ≤
            skeletonBaseGapOn a.nodes a b := by
        change |(cell a.data u.val).birth - (cell b.data u.val).birth| +
          |(cell a.data u.val).mass - (cell b.data u.val).mass| ≤
            ⨆ v : a.nodes, |(cell a.data v.val).birth - (cell b.data v.val).birth| +
              |(cell a.data v.val).mass - (cell b.data v.val).mass|
        exact le_iSup_finite (fun v : a.nodes =>
          |(cell a.data v.val).birth - (cell b.data v.val).birth| +
            |(cell a.data v.val).mass - (cell b.data v.val).mass|) u
      have hdnd : |(cell a.data u.val).division.getD T -
          (cell b.data u.val).division.getD T| ≤ skeletonDivisionGapOn a.nodes a b := by
        change |(cell a.data u.val).division.getD T - (cell b.data u.val).division.getD T| ≤
          ⨆ v : a.nodes, |(cell a.data v.val).division.getD T -
            (cell b.data v.val).division.getD T|
        exact le_iSup_finite (fun v : a.nodes =>
          |(cell a.data v.val).division.getD T - (cell b.data v.val).division.getD T|) u
      have hsum0 : |(cell a.data u.val).birth - (cell b.data u.val).birth| +
          |(cell a.data u.val).mass - (cell b.data u.val).mass| = 0 := by
        have hle : |(cell a.data u.val).birth - (cell b.data u.val).birth| +
            |(cell a.data u.val).mass - (cell b.data u.val).mass| ≤ 0 := by
          simpa [hbase] using hbnd
        nlinarith [abs_nonneg ((cell a.data u.val).birth - (cell b.data u.val).birth),
          abs_nonneg ((cell a.data u.val).mass - (cell b.data u.val).mass)]
      have hb0 : |(cell a.data u.val).birth - (cell b.data u.val).birth| = 0 := by
        have hm0 : 0 ≤ |(cell a.data u.val).mass - (cell b.data u.val).mass| := abs_nonneg _
        have hb0' : 0 ≤ |(cell a.data u.val).birth - (cell b.data u.val).birth| := abs_nonneg _
        nlinarith [hsum0]
      have hm0 : |(cell a.data u.val).mass - (cell b.data u.val).mass| = 0 := by
        have hb0' : 0 ≤ |(cell a.data u.val).birth - (cell b.data u.val).birth| := abs_nonneg _
        have hm0' : 0 ≤ |(cell a.data u.val).mass - (cell b.data u.val).mass| := abs_nonneg _
        nlinarith [hsum0]
      have hd0 : |(cell a.data u.val).division.getD T -
          (cell b.data u.val).division.getD T| = 0 := by
        have hle : |(cell a.data u.val).division.getD T -
            (cell b.data u.val).division.getD T| ≤ 0 := by simpa [hdiv] using hdnd
        nlinarith [abs_nonneg ((cell a.data u.val).division.getD T -
          (cell b.data u.val).division.getD T)]
      exact ⟨sub_eq_zero.mp (abs_eq_zero.mp hb0),
        sub_eq_zero.mp (abs_eq_zero.mp hm0), sub_eq_zero.mp (abs_eq_zero.mp hd0)⟩
    have hdivOpt (u : a.nodes) :
        (cell a.data u.val).division = (cell b.data u.val).division := by
      have huv : u.val ∈ b.nodes := by simpa [hnodes] using u.property
      have hia := a.internal u.val u.property
      have hib := b.internal u.val huv
      have hmem : (0 :: u.val ∈ a.nodes) = (0 :: u.val ∈ b.nodes) :=
        congrArg (fun s : Finset Word => 0 :: u.val ∈ s) hnodes
      have hsome : (cell a.data u.val).division.isSome ↔
          (cell b.data u.val).division.isSome := by
        calc
          (cell a.data u.val).division.isSome ↔ 0 :: u.val ∈ a.nodes := hia
          _ ↔ 0 :: u.val ∈ b.nodes := iff_of_eq hmem
          _ ↔ (cell b.data u.val).division.isSome := hib.symm
      obtain ⟨_, _, hd⟩ := hcoords u
      cases ha : (cell a.data u.val).division with
      | none =>
          cases hb : (cell b.data u.val).division with
          | none => rfl
          | some t => simp [ha, hb] at hsome
      | some s =>
          cases hb : (cell b.data u.val).division with
          | none => simp [ha, hb] at hsome
          | some t =>
              have hst : s = t := by simpa [ha, hb] using hd
              subst t
              rfl
    have hcell (u : a.nodes) : cell a.data u.val = cell b.data u.val := by
      obtain ⟨hb, hm, hd⟩ := hcoords u
      have hdiv := hdivOpt u
      cases ha : cell a.data u.val with
      | mk abirth amass adiv =>
        cases hbCell : cell b.data u.val with
        | mk bbirth bmass bdiv =>
          have hbirth : abirth = bbirth := by simpa [ha, hbCell] using hb
          have hmass : amass = bmass := by simpa [ha, hbCell] using hm
          have hdivEq : adiv = bdiv := by simpa [ha, hbCell] using hdiv
          simp only [Cell.mk.injEq]
          exact ⟨hbirth, hmass, hdivEq⟩
    have hdata : a.data = b.data := by
      funext u
      by_cases hu : u ∈ a.nodes
      · let v : a.nodes := ⟨u, hu⟩
        have huv : u ∈ b.nodes := by simpa [hnodes] using hu
        have haSome : (a.data u).isSome := (a.support_eq u).2 hu
        have hbSome : (b.data u).isSome := (b.support_eq u).2 huv
        cases ha : a.data u with
        | none => simp [ha] at haSome
        | some ca =>
          cases hb : b.data u with
          | none => simp [hb] at hbSome
          | some cb =>
            have hh := hcell v
            change (a.data u).getD default = (b.data u).getD default at hh
            simp [ha, hb] at hh
            have hca : ca = cb := hh
            simp [ha, hb, hca]
      · have huv : u ∉ b.nodes := by simpa [hnodes] using hu
        have ha : a.data u = none := by
          cases h : a.data u with
          | none => rfl
          | some x => have : u ∈ a.nodes := (a.support_eq u).mp (by simp [h]); contradiction
        have hb : b.data u = none := by
          cases h : b.data u with
          | none => rfl
          | some x => have : u ∈ b.nodes := (b.support_eq u).mp (by simp [h]); contradiction
        simp [ha, hb]
    cases a with
    | mk an ap ad asup ar ab ai atb ag =>
      cases b with
      | mk bn bp bd bsup br bb bi btb bg =>
        simp_all
  · rintro rfl
    exact skeletonDist_self a

@[instance_reducible] noncomputable instance {T : ℝ} : MetricSpace (Skeleton T) :=
  MetricSpace.ofDistTopology skeletonDist
    skeletonDist_self skeletonDist_comm skeletonDist_triangle
    (ballTopology_open_iff skeletonDist skeletonDist_self skeletonDist_triangle)
    (fun a b hab => (skeletonDist_eq_zero_iff a b).mp hab)

/-- The extended `J₁` comparison is nonnegative. -/
theorem j1_nonneg {T : ℝ} (a b : MassPath T) : 0 ≤ j1 a b := by
  apply Real.iInf_nonneg
  intro σ
  apply le_trans (Real.iSup_nonneg fun t => abs_nonneg _)
  exact le_max_left _ _

/-- The extended `J₁` comparison vanishes on the diagonal. -/
theorem j1_self {T : ℝ} (a : MassPath T) : j1 a a = 0 := by
  apply le_antisymm
  · unfold j1
    let σ : Time T ≃o Time T := OrderIso.refl _
    let f : (Time T ≃o Time T) → ℝ := fun τ =>
      max (⨆ t : Time T, |((τ t : ℝ) - t)|)
        (⨆ t : Time T, atomDist (a.value t) (a.value (τ t)))
    have hb : BddBelow (Set.range f) := by
      refine ⟨0, ?_⟩
      rintro x ⟨τ, rfl⟩
      dsimp [f]
      exact le_trans (Real.iSup_nonneg fun t => abs_nonneg _) (le_max_left _ _)
    calc
      (⨅ τ : Time T ≃o Time T, f τ)
          ≤ max (⨆ t : Time T, |((σ t : ℝ) - t)|)
              (⨆ t : Time T, atomDist (a.value t) (a.value (σ t))) :=
        ciInf_le hb σ
      _ = 0 := by simp [σ, atomDist_self]
  · exact j1_nonneg a a

private def j1Cost {T : ℝ} (a b : MassPath T) (σ : Time T ≃o Time T) : ℝ :=
  max (⨆ t : Time T, |((σ t : ℝ) - t)|)
    (⨆ t : Time T, atomDist (a.value t) (b.value (σ t)))

private theorem j1Cost_nonneg {T : ℝ} (a b : MassPath T) (σ : Time T ≃o Time T) :
    0 ≤ j1Cost a b σ := by
  unfold j1Cost
  exact le_max_of_le_left (Real.iSup_nonneg fun t => abs_nonneg _)

private theorem j1_le_cost {T : ℝ} (a b : MassPath T) (σ : Time T ≃o Time T) :
    j1 a b ≤ j1Cost a b σ := by
  have hbelow : BddBelow (Set.range fun τ : Time T ≃o Time T => j1Cost a b τ) := by
    refine ⟨0, ?_⟩
    rintro x ⟨τ, rfl⟩
    exact j1Cost_nonneg a b τ
  exact ciInf_le hbelow σ

/-- A chosen increasing time change gives an upper bound on the `J₁` comparison. -/
theorem j1_le_timeChange_cost {T : ℝ} (a b : MassPath T) (σ : Time T ≃o Time T) :
    j1 a b ≤ max (⨆ t : Time T, |((σ t : ℝ) - t)|)
      (⨆ t : Time T, atomDist (a.value t) (b.value (σ t))) :=
  j1_le_cost a b σ

private theorem j1Cost_refl {T : ℝ} (a : MassPath T) :
    j1Cost a a (OrderIso.refl _) = 0 := by
  simp [j1Cost, atomDist_self]

private theorem j1Cost_symm {T : ℝ} (a b : MassPath T) (σ : Time T ≃o Time T) :
    j1Cost b a σ.symm = j1Cost a b σ := by
  unfold j1Cost
  rw [show (⨆ t : Time T, |((σ.symm t : ℝ) - t)|) =
      ⨆ t : Time T, |((σ t : ℝ) - t)| by
    calc
      (⨆ t : Time T, |((σ.symm t : ℝ) - t)|) =
          ⨆ t : Time T, |((σ (σ.symm t) : ℝ) - σ.symm t)| := by
            apply iSup_congr
            intro t
            rw [σ.apply_symm_apply]
            simp only [abs_sub_comm]
      _ = ⨆ t : Time T, |((σ t : ℝ) - t)| :=
          Equiv.iSup_comp (g := fun t : Time T => |((σ t : ℝ) - t)|) σ.symm.toEquiv]
  congr 1
  calc
    (⨆ t : Time T, atomDist (b.value t) (a.value (σ.symm t))) =
        ⨆ t : Time T, atomDist (b.value (σ t)) (a.value (σ.symm (σ t))) :=
          (Equiv.iSup_comp
            (g := fun t : Time T => atomDist (b.value t) (a.value (σ.symm t)))
            σ.toEquiv).symm
    _ = ⨆ t : Time T, atomDist (a.value t) (b.value (σ t)) := by
          apply iSup_congr
          intro t
          rw [σ.symm_apply_apply]
          exact atomDist_comm _ _

private theorem j1Cost_trans_le {T : ℝ} (hT : 0 ≤ T)
    (a b c : MassPath T) (σ τ : Time T ≃o Time T) :
    j1Cost a c (σ.trans τ) ≤ j1Cost a b σ + j1Cost b c τ := by
  letI : Nonempty (Time T) := ⟨⟨0, by simp [hT]⟩⟩
  have hdisp (ρ : Time T ≃o Time T) :
      BddAbove (Set.range fun t : Time T => |((ρ t : ℝ) - t)|) := by
    refine ⟨T, ?_⟩
    rintro x ⟨t, rfl⟩
    rw [abs_le]
    constructor <;> rcases t.property with ⟨ht0, htT⟩ <;>
      rcases (ρ t).property with ⟨hρ0, hρT⟩ <;> linarith
  have hspace (u v : Atoms) : atomDist u v ≤ 1 := atomDist_le_one u v
  have hspaceBound (x y : MassPath T) (ρ : Time T ≃o Time T) :
      BddAbove (Set.range fun t : Time T => atomDist (x.value t) (y.value (ρ t))) := by
    exact ⟨1, by rintro z ⟨t, rfl⟩; exact hspace _ _⟩
  have htime :
      (⨆ t : Time T, |((σ.trans τ t : ℝ) - t)|) ≤
        (⨆ t : Time T, |((σ t : ℝ) - t)|) +
          (⨆ t : Time T, |((τ t : ℝ) - t)|) := by
    apply ciSup_le
    intro t
    have hσ := le_ciSup (hdisp σ) t
    have hτ := le_ciSup (hdisp τ) (σ t)
    have htri : |((τ (σ t) : ℝ) - t)| ≤
        |((τ (σ t) : ℝ) - σ t)| + |((σ t : ℝ) - t)| := by
      calc
        |((τ (σ t) : ℝ) - t)| =
            |(((τ (σ t) : ℝ) - σ t) + ((σ t : ℝ) - t))| := by congr 1 <;> ring
        _ ≤ _ := abs_add_le _ _
    calc
      |((σ.trans τ t : ℝ) - t)| = |((τ (σ t) : ℝ) - t)| := rfl
      _ ≤ _ := htri
      _ ≤ (⨆ s : Time T, |((τ s : ℝ) - s)|) +
          (⨆ s : Time T, |((σ s : ℝ) - s)|) := add_le_add hτ hσ
      _ = _ := by ring
  have hpath :
      (⨆ t : Time T, atomDist (a.value t) (c.value (σ.trans τ t))) ≤
        (⨆ t : Time T, atomDist (a.value t) (b.value (σ t))) +
          (⨆ t : Time T, atomDist (b.value t) (c.value (τ t))) := by
    apply ciSup_le
    intro t
    have hσ := le_ciSup (hspaceBound a b σ) t
    have hτ := le_ciSup (hspaceBound b c τ) (σ t)
    calc
      atomDist (a.value t) (c.value (σ.trans τ t)) =
          atomDist (a.value t) (c.value (τ (σ t))) := rfl
      _ ≤ atomDist (a.value t) (b.value (σ t)) +
          atomDist (b.value (σ t)) (c.value (τ (σ t))) := atomDist_triangle _ _ _
      _ ≤ _ := add_le_add hσ hτ
  unfold j1Cost
  calc
    max (⨆ t, |((σ.trans τ t : ℝ) - t)|)
        (⨆ t, atomDist (a.value t) (c.value (σ.trans τ t))) ≤
      max ((⨆ t, |((σ t : ℝ) - t)|) + (⨆ t, |((τ t : ℝ) - t)|))
        ((⨆ t, atomDist (a.value t) (b.value (σ t))) +
          (⨆ t, atomDist (b.value t) (c.value (τ t)))) := max_le_max htime hpath
    _ ≤ max (⨆ t, |((σ t : ℝ) - t)|)
          (⨆ t, atomDist (a.value t) (b.value (σ t))) +
        max (⨆ t, |((τ t : ℝ) - t)|)
          (⨆ t, atomDist (b.value t) (c.value (τ t))) := by
      refine max_le ?_ ?_
      · exact add_le_add (le_max_left _ _) (le_max_left _ _)
      · exact add_le_add (le_max_right _ _) (le_max_right _ _)

theorem j1_triangle {T : ℝ} (a b c : MassPath T) :
    j1 a c ≤ j1 a b + j1 b c := by
  by_cases hT : 0 ≤ T
  · have hε : ∀ ε > 0, j1 a c ≤ j1 a b + j1 b c + ε := by
      intro ε hε
      have hex₁ : j1 a b < j1 a b + ε / 2 := by linarith
      have hex₂ : j1 b c < j1 b c + ε / 2 := by linarith
      obtain ⟨σ, hσ⟩ := exists_lt_of_ciInf_lt (f := fun σ : Time T ≃o Time T => j1Cost a b σ) <| by
        change j1 a b < j1 a b + ε / 2
        exact hex₁
      obtain ⟨τ, hτ⟩ := exists_lt_of_ciInf_lt (f := fun τ : Time T ≃o Time T => j1Cost b c τ) <| by
        change j1 b c < j1 b c + ε / 2
        exact hex₂
      exact (calc
        j1 a c ≤ j1Cost a c (σ.trans τ) := j1_le_cost _ _ _
        _ ≤ j1Cost a b σ + j1Cost b c τ := j1Cost_trans_le hT a b c σ τ
        _ < j1 a b + j1 b c + ε := by linarith).le
    exact le_of_forall_pos_le_add hε
  · have hneg : T < 0 := lt_of_not_ge hT
    simp [j1, hneg]

@[instance_reducible] noncomputable instance {T : ℝ} : PseudoMetricSpace (MassPath T) :=
  PseudoMetricSpace.ofDistTopology j1 j1_self
    (fun a b => by
      apply le_antisymm
      · apply le_ciInf
        intro σ
        calc
          j1 a b ≤ j1Cost a b σ.symm := j1_le_cost _ _ _
          _ = j1Cost b a σ := j1Cost_symm b a σ
      · apply le_ciInf
        intro σ
        calc
          j1 b a ≤ j1Cost b a σ.symm := j1_le_cost _ _ _
          _ = j1Cost a b σ := j1Cost_symm a b σ)
    j1_triangle
    (ballTopology_open_iff j1 j1_self j1_triangle)

end DerridaRetaux.Genealogy
