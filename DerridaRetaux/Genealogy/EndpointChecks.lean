module

public import DerridaRetaux.Genealogy.Completion

/-!
# Theorem 1.4: endpoint checks of the definitions (development only)

Kernel-checked examples of the endpoint conventions (§7.1, lines 1865–1917): a root splitting
immediately, an undivided chain, a split entering exactly at `T`, the singleton at `T = 0`.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal lp
namespace DerridaRetaux.Genealogy

/-! ### Endpoint checks (development only) -/

section EndpointChecks

/-- §7.1, lines 1865 and 1912–1917. At N=2 the root of mass 3 splits at depth 0 into
ordered masses 1 and 3. The rescaled birth time of both daughters is 1/2. -/
private def immediateSplit : SampleTree where
  scale := some 2
  cells
    | [] => some ⟨0, 3/2, some (1/2)⟩
    | [0] => some ⟨1/2, 1/2, none⟩
    | [1] => some ⟨1/2, 3/2, none⟩
    | _ => none

-- At the root branch the parent and both daughters carry incident marks at physical height zero.
example : upper 1 immediateSplit [] = 0 ∧
    ∃ p d₀ d₁ : SegmentPoint 1 immediateSplit,
      p.val = ([], 0) ∧ d₀.val = ([0], 0) ∧ d₁.val = ([1], 0) ∧
      chronoDist p d₀ = 0 ∧ chronoDist p d₁ = 0 ∧
      incidentMark p = 3/2 ∧ incidentMark d₀ = 0 ∧ incidentMark d₁ = 1 := by
  have e : upper 1 immediateSplit [] = 0 := by norm_num [upper, cell, immediateSplit, Option.elim]
  let p : SegmentPoint 1 immediateSplit := ⟨([], 0), rfl, ⟨le_rfl, e.ge⟩, Or.inl rfl⟩
  let d₀ : SegmentPoint 1 immediateSplit := ⟨([0], 0), by
    norm_num [lower, upper, cell, immediateSplit, topHeight, Option.elim]⟩
  let d₁ : SegmentPoint 1 immediateSplit := ⟨([1], 0), by
    norm_num [lower, upper, cell, immediateSplit, topHeight, Option.elim]⟩
  refine ⟨e, p, d₀, d₁, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [chronoDist, p, d₀, e]
  · simp [chronoDist, p, d₁, e]
  all_goals norm_num [incidentMark, p, d₀, d₁, cell, immediateSplit]

-- An undivided chain at mesh 1/2 is still at its birth mass at 3/8.
-- At T=3/4 its final mark uses floor(2T)/2=1/2.
example : let a : SampleTree := ⟨fun u => if u = [] then some ⟨0, 1, none⟩ else none, some 2⟩
    let v := cell a.cells []
    edgeValue a (3/4) v ⟨1/2, by norm_num, by norm_num⟩ = 1 ∧
      edgeValue a (3/4) v 1 = 3/2 := by
  have hgrid : ⌊(3 / 2 : ℝ)⌋₊ = 1 := (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)
  norm_num [edgeValue, grid, Option.elim, cell, hgrid]

-- At the cut T=1/2 the division is retained, the parent exits with its left limit,
-- and both daughters enter. Just before the cut the daughters are absent.
example : let a := immediateSplit
    let T : ℝ := 1/2
    (truncate a.cells (1/4) []).map Cell.division = some none ∧
    truncate a.cells (1/4) [0] = none ∧
    truncate a.cells T [0] = some ⟨T, 1/2, none⟩ ∧
    truncate a.cells T [1] = some ⟨T, 3/2, none⟩ ∧
    (cell (truncate a.cells T) []).division = some T ∧
    ¬ alive (cell (truncate a.cells T) []) T ∧
    alive (cell (truncate a.cells T) [0]) T ∧ alive (cell (truncate a.cells T) [1]) T ∧
    edgeValue a T (cell (truncate a.cells T) []) 1 = 3/2 ∧
    edgeValue a T (cell (truncate a.cells T) [0]) 1 = 1/2 := by
  norm_num [immediateSplit, truncate, cell, alive, edgeValue, grid, Option.elim, Option.filter]

/-- §7.1, lines 1874–1880. The skeleton on [0,0] consists of one undivided cell of mass x. -/
private def entrance (x : ℝ≥0) : Skeleton 0 where
  nodes := {[]}
  plane := by simp [Plane]
  data u := if u = [] then some ⟨0, x, none⟩ else none
  support_eq := by intro u; by_cases hu : u = [] <;> simp [hu]
  root_zero := by simp [cell]
  bounds := by simp [cell]
  internal := by simp [cell]
  time_bounds := by
    intro u t
    by_cases hu : u = [] <;> simp [cell, hu]
    exact fun h => nomatch h
  glued := by simp

-- T=0 gives one atom δₓ for either clock. In particular x=0 gives the singleton {0}.
example (x : ℝ≥0) (scale : Option ℝ) :
    let pop := population ⟨(entrance x).data, scale⟩ (entrance x) 0
    pop.points = {x} ∧ (countingMeasure pop).toMeasure = Measure.dirac x := by
  dsimp only
  have keep : ∀ u ∈ (entrance x).nodes, alive (cell (entrance x).data u) 0 := by
    simp [entrance, alive, cell]
  have oneAtom : (population ⟨(entrance x).data, scale⟩ (entrance x) 0).points = {x} := by
    let decision (u : Word) : Decidable (alive (cell (entrance x).data u) 0) := Classical.propDecidable _
    dsimp only [population]
    rw [Finset.filter_true_of_mem keep]
    cases scale <;> simp [entrance, grid, cell, Option.elim]
  refine ⟨oneAtom, ?_⟩
  rw [countingMeasure, oneAtom]
  exact congrArg FiniteMeasure.toMeasure
    (Multiset.sum_singleton (M := FiniteMeasure ℝ≥0) ⟨Measure.dirac x, inferInstance⟩)

end EndpointChecks

end DerridaRetaux.Genealogy
