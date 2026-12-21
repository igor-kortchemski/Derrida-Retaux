module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.MetricSpace.Kuratowski
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Data.Multiset.Sort

/-!
# The critical window of the Derrida–Retaux model — Challenge

The statement interface: the definitions of the model and the statements of Theorem 1.1
(`thm:window`), Corollary 1.2 (`cor:critical`, `cor:higher-moments`) and Theorem 1.3
(`thm:energy`) of the manuscript, with `sorry` proofs, restated verbatim from the
development with Mathlib-only imports. `Solution.lean` exports the proved declarations
with the same names; it does not import this file. Theorem 1.3 is stated together with its
existence claims (`F_∞`, `r`; see `lem:representation`(i)). Theorem 1.4 (`thm:tree`) has three stages
under both exact-root and survival conditioning. The finite stage covers the J₁ mass process,
ordered skeletons and edge paths. The unmarked stage gives rooted Gromov–Hausdorff convergence
of completed trees. The full statements also give convergence of the trees with mass marks.
-/
@[expose] public section

-- From `DerridaRetaux/Defs.lean`.

open scoped ENNReal NNReal

namespace DerridaRetaux

/-- The law of the sum of `k` independent random variables of law `μ`. -/
noncomputable def sumLaw (μ : PMF ℕ) : ℕ → PMF ℕ
  | 0 => PMF.pure 0
  | k + 1 => (sumLaw μ k).bind fun a => μ.map (a + ·)

/-- One step of the recursion: the law of `(X^{(1)} + ⋯ + X^{(m)} - 1)^+` for independent
`X^{(i)}` of law `μ` (natural subtraction is the positive part). -/
noncomputable def step (m : ℕ) (μ : PMF ℕ) : PMF ℕ :=
  (sumLaw μ m).map (· - 1)

/-- The initial law `(1 - p) δ₀ + p · Y`. The parameter is clamped to `[0, 1]`, so for
`p ∈ [0, 1]` this is exactly the mixture of the manuscript. Outside `[0, 1]` the value is a
junk extension: every statement concerns `p ∈ [0, 1]`, or `p_N = p_c + λ_N / N²`, which lies
in `(0, 1)` for `N` large (as `0 < p_c < 1`). -/
noncomputable def initLaw (Y : PMF ℕ) (p : ℝ) : PMF ℕ :=
  (PMF.bernoulli (Real.toNNReal (min p 1)) (Real.toNNReal_le_one.mpr (min_le_right _ _))).bind
    fun b => if b then Y else PMF.pure 0

/-- The law of `X_n(p)`: `n` steps of the recursion from `initLaw Y p`. -/
noncomputable def law (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) : PMF ℕ :=
  (step m)^[n] (initLaw Y p)

/-- `P(X_n(p) = k)`. -/
noncomputable def prob (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n k : ℕ) : ℝ :=
  (law m Y p n k).toReal

/-- The survival probability `P(X_n(p) > 0) = 1 - P(X_n(p) = 0)`. -/
noncomputable def survival (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  1 - prob m Y p n 0

/-- The mean `E[X_n(p)] = ∑_{k ≥ 0} k P(X_n(p) = k)` (a real `tsum`). -/
noncomputable def mean (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) * prob m Y p n k

/-- The generating function `E[s^{X_n(p)}] = ∑_{k ≥ 0} s^k P(X_n(p) = k)` (a real `tsum`). -/
noncomputable def pgf (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  ∑' k : ℕ, s ^ k * prob m Y p n k

/-- The tilted coefficient `w_n(k; p) = β m^k P(X_n(p) = k)`, with `β = m - 1`
(used for `k ≥ 1`). -/
noncomputable def coeff (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n k : ℕ) : ℝ :=
  ((m : ℝ) - 1) * (m : ℝ) ^ k * prob m Y p n k

/-- The tilted moment `∑_{k ≥ 1} k^j w_n(k; p)`. -/
noncomputable def tiltedMoment (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n j : ℕ) : ℝ :=
  ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ j * coeff m Y p n (k + 1)

end DerridaRetaux

namespace DerridaRetaux

/-- The critical parameter `p_c = 1 / (1 + E[(β Y - 1) m^Y])`, with `β = m - 1`. -/
noncomputable def criticalParameter (m : ℕ) (Y : PMF ℕ) : ℝ :=
  1 / (1 + ∑' k : ℕ, (((m : ℝ) - 1) * k - 1) * (m : ℝ) ^ k * (Y k).toReal)

/-- The cubic constant `P_c = p_c E[Y (Y + 1) (β Y - 1) m^Y]`. -/
noncomputable def cubicConstant (m : ℕ) (Y : PMF ℕ) : ℝ :=
  criticalParameter m Y *
    ∑' k : ℕ, (k : ℝ) * (k + 1) * (((m : ℝ) - 1) * k - 1) * (m : ℝ) ^ k * (Y k).toReal

/-- `κ = √(3 / (2 p_c P_c))`. -/
noncomputable def kappa (m : ℕ) (Y : PMF ℕ) : ℝ :=
  Real.sqrt (3 / (2 * criticalParameter m Y * cubicConstant m Y))

/-- The standing assumptions of the manuscript: `m ≥ 2` (with `β = m - 1`) and `eq:hyp`,
namely `Y ∈ {1, 2, …}`, `E[Y³ m^Y] < ∞` and `p_c < 1`. -/
structure StandingHyp (m : ℕ) (Y : PMF ℕ) : Prop where
  two_le : 2 ≤ m
  apply_zero : Y 0 = 0
  tilted_third : Summable fun k : ℕ => (k : ℝ) ^ 3 * (m : ℝ) ^ k * (Y k).toReal
  criticalParameter_lt_one : criticalParameter m Y < 1

end DerridaRetaux

namespace DerridaRetaux

/-- The signed sine `u_c(t)`: `sin(√c t)/√c` for `c > 0`, `t` for `c = 0`,
`sinh(√(-c) t)/√(-c)` for `c < 0`. -/
noncomputable def signedSine (c t : ℝ) : ℝ :=
  if 0 < c then Real.sin (Real.sqrt c * t) / Real.sqrt c
  else if c = 0 then t
  else Real.sinh (Real.sqrt (-c) * t) / Real.sqrt (-c)

/-- `0 < t < T_c`: `t > 0`, and `√c t < π` when `c > 0`. -/
def Admissible (c t : ℝ) : Prop :=
  0 < t ∧ (c ≤ 0 ∨ Real.sqrt c * t < Real.pi)

/-- `0 < t < T_c / 2`, the times where `u_c' > 0`: `t > 0`, and `2 √c t < π` when `c > 0`. -/
def MomentAdmissible (c t : ℝ) : Prop :=
  0 < t ∧ (c ≤ 0 ∨ 2 * (Real.sqrt c * t) < Real.pi)

/-- The profile `f_c(t, x) = 4 / u_c(t)² · exp(-2 (u_c'(t) / u_c(t)) x)` of `eq:profile-family`,
meaningful for `0 < t < T_c`, `x ≥ 0`. -/
noncomputable def profile (c t x : ℝ) : ℝ :=
  4 / signedSine c t ^ 2 * Real.exp (-2 * (deriv (signedSine c) t / signedSine c t) * x)

end DerridaRetaux

-- Theorem 1.4, finite stage (§7.1): approved 18 November 2026.

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal lp
namespace DerridaRetaux.Genealogy

/-- §7.1, lines 1874–1888 and 1926–1933. The topology generated by the balls {b | d(a,b) < r}, r > 0. -/
@[instance_reducible] def ballTopology {A : Type*} (d : A → A → ℝ) : TopologicalSpace A :=
  TopologicalSpace.generateFrom {s | ∃ a r, 0 < r ∧ s = {b | d a b < r}}

/-- §7.1, lines 1883–1887. A finite counting measure ∑ᵢ δ(yᵢ) on [0,∞), represented by its multiset
of atoms. -/
structure Atoms where
  points : Multiset ℝ≥0

/-- §7.1, lines 1883–1887. Send the atoms to ∑ᵢ δ(yᵢ) as a finite Borel measure, counting repeats
and zero. -/
def countingMeasure (a : Atoms) : FiniteMeasure ℝ≥0 :=
  Multiset.sum (M := FiniteMeasure ℝ≥0) (a.points.map fun y => ⟨Measure.dirac y, inferInstance⟩)

/-- §7.1, lines 1883–1887. The metric d_𝒩 is 1 at unequal counts and min(1, maxᵢ |y₍ᵢ₎−z₍ᵢ₎|) on
sorted atoms at equal counts. The empty maximum is zero. -/
def atomDist (a b : Atoms) : ℝ :=
  if a.points.card = b.points.card then
    min 1 ((a.points.sort.zipWith (fun y z => dist y z) b.points.sort).foldl max 0)
  else 1

/-- §7.1, line 1883. Pull back weak convergence of finite measures along countingMeasure. -/
instance : TopologicalSpace Atoms := TopologicalSpace.induced countingMeasure inferInstance

/-- `eq:tree-limit`, lines 280–285. The closed interval [0,T], including the one-point interval
[0,0]. -/
abbrev Time (T : ℝ) := Icc 0 T

/-- `eq:tree-limit`, lines 280–285. D([0,T],𝒩_f) consists of right-continuous paths with left
limits. -/
structure MassPath (T : ℝ) where
  value : Time T → Atoms
  cadlag : IsCadlag value

/-- `eq:tree-limit` and §7.1, line 1888. The manuscript’s J₁ topology uses the metric inf_σ
max(supₜ |σ(t)−t|, supₜ d_𝒩(a(t),b(σ(t)))), over increasing interval isomorphisms. G01
identifies d_𝒩 with the weak topology used for càdlàg paths. -/
def j1 {T : ℝ} (a b : MassPath T) : ℝ :=
  ⨅ σ : Time T ≃o Time T,
    max (⨆ t : Time T, |(σ t : ℝ) - t|) (⨆ t : Time T, atomDist (a.value t) (b.value (σ t)))

/-- `eq:tree-limit`, lines 280–285. The topology of the J₁ metric balls. -/
instance {T : ℝ} : TopologicalSpace (MassPath T) := ballTopology j1

/-- `sec:tree-defs`, line 1863. A reversed Ulam–Harris address has root [] and daughter i :: u in
slot order, with zero-based ranks. -/
abbrev Word := List ℕ

/-- `sec:tree-defs`, lines 1865–1874. The cell coordinates are birth bᵤ, birth mass yᵤ, and
optional division time τᵤ (none represents ∞). -/
structure Cell where
  birth : ℝ
  mass : ℝ
  division : Option ℝ
  deriving Inhabited, DecidableEq

/-- `sec:tree-defs`, lines 1863–1865. The ordered cell table sends u to its coordinates if u is
born and to none otherwise. -/
abbrev Cells := Word → Option Cell

/-- `eq:tree-discrete-path` and §7.1, lines 1888–1892. A cell table uses grid time ⌊Ns⌋/N at scale
some N and time s at scale none. -/
structure SampleTree where
  cells : Cells
  /-- §7.1, lines 1888–1892. Use none for continuous time and some N for mesh 1/N. -/
  scale : Option ℝ

/-- `sec:tree-defs`, line 1874. Read (bᵤ,yᵤ,τᵤ) at a supported label u. The default totalizes
lookup outside the shape. -/
def cell (a : Cells) (u : Word) : Cell := (a u).getD default

/-- `sec:tree-defs`, lines 1863 and 1874. The finite plane shape contains [] and all parents, with
daughter ranks 0,…,d−1 at each vertex. -/
def Plane (w : Finset Word) : Prop :=
  [] ∈ w ∧ ∀ i u, i :: u ∈ w → u ∈ w ∧ ∀ j < i, j :: u ∈ w

/-- §7.1, lines 1874–1879. 𝕊_T records the finite plane shape, bᵤ ∈ [0,T], yᵤ ≥ 0 and internal τᵤ ∈
[bᵤ,T], with b_root = 0, b_ui = τᵤ and τ_leaf = ∞. -/
structure Skeleton (T : ℝ) where
  nodes : Finset Word
  plane : Plane nodes
  data : Cells
  support_eq : ∀ u, (data u).isSome ↔ u ∈ nodes
  root_zero : (cell data []).birth = 0
  bounds : ∀ u ∈ nodes, (cell data u).birth ∈ Icc 0 T ∧ 0 ≤ (cell data u).mass
  internal : ∀ u ∈ nodes, (cell data u).division.isSome ↔ 0 :: u ∈ nodes
  time_bounds : ∀ u t, (cell data u).division = some t → t ∈ Icc (cell data u).birth T
  glued : ∀ i u, i :: u ∈ nodes → (cell data u).division = some (cell data (i :: u)).birth

/-- §7.1, lines 1874–1879. On a common shape d_𝕊 is min(1, maxᵤ(|Δbᵤ|+|Δyᵤ|) + max_internal |Δτᵤ|).
Distinct shapes have distance 1. -/
def skeletonDist {T : ℝ} (a b : Skeleton T) : ℝ :=
  if a.nodes = b.nodes then
    let A := cell a.data
    let B := cell b.data
    min 1 ((⨆ u : a.nodes, |(A u).birth - (B u).birth| + |(A u).mass - (B u).mass|) +
      (⨆ u : a.nodes, |((A u).division.getD T) - ((B u).division.getD T)|))
  else 1

/-- §7.1, lines 1874–1879. The topology of the d_𝕊 metric balls. -/
instance {T : ℝ} : TopologicalSpace (Skeleton T) := ballTopology skeletonDist

/-- `sec:tree-defs`, line 1865. Keep births bᵤ ≤ T and divisions τᵤ ≤ T; on the grid these
divisions have branching depth l < ⌊NT⌋. -/
def truncate (a : Cells) (T : ℝ) (u : Word) : Option Cell := do
  let v ← a u
  if v.birth ≤ T then
    return {v with division := v.division.filter (· ≤ T)}
  else none

/-- §7.1, lines 1888–1892. A cell contributes an atom at s precisely for bᵤ ≤ s < τᵤ, with none
read as ∞. -/
def alive (v : Cell) (s : ℝ) : Prop :=
  v.birth ≤ s ∧ ∀ t, v.division = some t → s < t

/-- `eq:tree-discrete-path`, lines 1866–1869 and 1892. Read s as ⌊Ns⌋/N on the grid and as s in the
continuum. -/
def grid (a : SampleTree) (t : ℝ) : ℝ :=
  a.scale.elim t fun N => (⌊N * t⌋₊ : ℝ) / N

/-- `eq:tree-process`, lines 260–263 and 1888–1892. Sum one atom δ(yᵤ+grid(t)−bᵤ) over every cell
alive at t. -/
def population {T : ℝ} (a : SampleTree) (S : Skeleton T) (t : ℝ) : Atoms :=
  letI (u : Word) : Decidable (alive (cell S.data u) t) := Classical.propDecidable _
  let w := S.nodes.filter fun u => alive (cell S.data u) t
  ⟨w.val.map fun u =>
    let v := cell S.data u
    (v.mass + grid a t - v.birth).toNNReal⟩

/-- `eq:tree-limit`, lines 280–285 and 1888–1892. The observed path at each t is the population of
the cell table truncated at T. -/
def IsPath (T : ℝ) (a : SampleTree) (p : MassPath T) : Prop :=
  ∃ S : Skeleton T, S.data = truncate a.cells T ∧ ∀ t, p.value t = population a S t

/-- `thm:tree`(ii), lines 289–290 and 1880. Attach to each labeled edge its bounded mass path
pulled back by q ↦ bᵤ+q(eᵤ−bᵤ) on [0,1]. -/
structure EdgeSkeleton (T : ℝ) extends Skeleton T where
  path : (u : nodes) → unitInterval → ℝ
  bounded : ∀ u, BddAbove (Set.range fun q => |path u q|)

/-- §7.1, line 1880. Evaluate the pulled-back path at label u and fraction q. An absent label has
default value zero. -/
def readEdge {T : ℝ} (S : EdgeSkeleton T) (u : Word) (q : unitInterval) : ℝ :=
  if hu : u ∈ S.nodes then S.path ⟨u, hu⟩ q else 0

/-- `thm:tree`(ii), lines 289–290 and 1880. On a common shape take min(1, d_𝕊 + maxᵤ sup_q
|aᵤ(q)−bᵤ(q)|). Distinct shapes have distance 1. -/
def edgeDist {T : ℝ} (a b : EdgeSkeleton T) : ℝ :=
  if a.nodes = b.nodes then min 1 (skeletonDist a.toSkeleton b.toSkeleton +
    ⨆ u : a.nodes, ⨆ q, |readEdge a u q - readEdge b u q|)
  else 1

/-- §7.1, line 1880. The joint topology of skeleton coordinates and uniform edge comparison. -/
instance {T : ℝ} : TopologicalSpace (EdgeSkeleton T) := ballTopology edgeDist

/-- `eq:tree-discrete-path`, lines 1866–1872. Evaluate at s = b+q(e−b). At q = 1 a divided discrete
parent takes its left limit y+τ−b−1/N (lines 1870–1871); an undivided cell takes y+⌊NT⌋/N−b at
T. -/
def edgeValue (a : SampleTree) (T : ℝ) (v : Cell) (q : unitInterval) : ℝ :=
  let e := v.division.getD T
  let s := v.birth + (q : ℝ) * (e - v.birth)
  if q = 1 ∧ v.division.isSome then
    v.mass + e - v.birth - a.scale.elim 0 (fun N => 1 / N)
  else v.mass + grid a s - v.birth

/-- `thm:tree`(ii), lines 289–290 and 1880. Observe the truncated coordinates together with all q ↦
edgeValue(q) on [0,1]. -/
def IsEdges (T : ℝ) (a : SampleTree) (S : EdgeSkeleton T) : Prop :=
  S.data = truncate a.cells T ∧ ∀ u q, S.path u q = edgeValue a T (cell S.data u) q

/-- `sec:tree-defs`, line 1863. The ordered m-ary tree has m^H independent leaf masses, indexed
from 0 to m^H−1. -/
abbrev Leaves (m H : ℕ) := Fin (m ^ H) → ℕ

/-- `sec:tree-defs`, line 1863. In base m the root index is 0 and child i of index j has index
jm+i. -/
def index (m : ℕ) : Word → ℕ
  | [] => 0
  | i :: u => index m u * m + i

/-- `eq:model` on the tree of §7.1, line 1863. Read a leaf at remaining height 0; otherwise use (∑ᵢ
Xᵢ−1)⁺ by natural subtraction. -/
def subtreeMass {m H : ℕ} (a : Leaves m H) : ℕ → ℕ → ℕ
  | 0, j => if hj : j < m ^ H then a ⟨j,hj⟩ else 0
  | n+1, j => (∑ i : Fin m, subtreeMass a n (j*m+i)) - 1

/-- `eq:model` and §7.1, line 1863. The mass at u is the recursive mass at its index and remaining
height H−|u|. -/
def vertexMass {m H : ℕ} (a : Leaves m H) (u : Word) : ℕ :=
  subtreeMass a (H-u.length) (index m u)

/-- `sec:tree-defs`, line 1863. A legal vertex of depth ≤ H is red when X(v)>0 for every ancestor
v, including itself. -/
def Red {m H : ℕ} (a : Leaves m H) (u : Word) : Prop :=
  u.length ≤ H ∧ (∀ i ∈ u, i < m) ∧ ∀ v : Word, v <:+ u → 0 < vertexMass a v

/-- `sec:tree-defs`, line 1863. Select precisely the slots i < m with red child i :: u. -/
def posSlots {m H : ℕ} (a : Leaves m H) (u : Word) : Finset ℕ :=
  letI (i : ℕ) : Decidable (Red a (i :: u)) := Classical.propDecidable _
  (Finset.range m).filter fun i => Red a (i::u)

/-- `sec:tree-defs`, line 1863. A unary step keeps its label. A branch appends the daughter’s rank
among its positive slots. -/
def cellLabel {m H : ℕ} (a : Leaves m H) : Word → Word
  | [] => []
  | i :: u =>
    let slots := posSlots a u
    if 2 ≤ slots.card then (slots.filter (· < i)).card :: cellLabel a u else cellLabel a u

/-- `sec:tree-defs`, line 1863. A maximal unary chain begins at the red root or a red daughter of a
vertex with at least two red children. -/
def StartsCell {m H : ℕ} (a : Leaves m H) (u : Word) : Prop :=
  Red a u ∧ (u = [] ∨ 2 ≤ (posSlots a u.tail).card)

/-- `sec:tree-defs`, line 1865. At a cell start of depth j and mass k store (j/N,k/N). A branch at
depth l gives τ=(l+1)/N, otherwise τ=∞. -/
def discreteCells {m H : ℕ} (N : ℝ) (a : Leaves m H) (label : Word) : Option Cell :=
  letI (P : Prop) : Decidable P := Classical.propDecidable P
  if born : ∃ u, StartsCell a u ∧ cellLabel a u = label then
    let u := born.choose
    let branches := fun v => Red a v ∧ cellLabel a v = label ∧ 2 ≤ (posSlots a v).card
    let tau := if split : ∃ v, branches v then some (((split.choose.length : ℝ)+1)/N) else none
    some ⟨(u.length : ℝ)/N, (vertexMass a u : ℝ)/N, tau⟩
  else none

/-- `thm:tree`, lines 277–299. A sample measure on Ω and a map ω ↦ ordered cell table determine the
observation laws. -/
structure Experiment where
  Ω : Type
  [meas : MeasurableSpace Ω]
  measure : Measure Ω
  sample : Ω → SampleTree

attribute [instance] Experiment.meas

/-- `thm:tree`, lines 259 and 277–299. Form the product of m^⌊Nh⌋ initial laws, condition the array
on its root event, and read its red cells at scale N. -/
def discrete (m : ℕ) (Y : PMF ℕ) (p N h : ℝ) (event : ℕ → Prop) : Experiment :=
  let H := ⌊N*h⌋₊
  let μ : Measure (Leaves m H) := Measure.pi fun _ => (initLaw Y p).toMeasure
  { Ω := Leaves m H
    measure := ProbabilityTheory.cond μ {a | event (vertexMass a [])}
    sample := fun a => ⟨discreteCells N a, some N⟩ }

/-- `prop:tree-construction`, line 2002. Each label uses two independent uniforms on [0,1], one for
its lifetime and one for its split. -/
abbrev Seeds := Word × Bool → unitInterval

/-- `eq:tree-survival` with `eq:window-tree-rate`. Take the first t < h where 1−exp(−∫ᵦᵗ
2(y+r−b)/u_c(h−r)² dr) reaches U; an empty hitting set gives ∞. -/
def divisionTime (c h b y : ℝ) (U : unitInterval) : Option ℝ :=
  let hits := {t : ℝ | b < t ∧ t < h ∧ (U : ℝ) ≤
    1 - Real.exp (-(∫ r in b..t, 2*(y+r-b) / signedSine c (h-r)^2))}
  letI : Decidable hits.Nonempty := Classical.propDecidable _
  if hits.Nonempty then some (sInf hits) else none

/-- `prop:tree-construction` and `eq:window-tree-rate`, lines 266–270. Start at (0,x); a parent of
mass y′=y+τ−b divides into ordered masses Zy′ and (1−Z)y′. -/
def limitCells (c h x : ℝ) (ω : Seeds) : Word → Option Cell
  | [] => some ⟨0, x, divisionTime c h 0 x (ω ([], false))⟩
  | i :: u => do
    if 2 ≤ i then none else
      let v ← limitCells c h x ω u
      let t ← v.division
      let z : ℝ := ω (u, true)
      let y := (if i = 0 then z else 1-z) * (v.mass + t - v.birth)
      return ⟨t, y, divisionTime c h t y (ω (i::u, false))⟩

/-- `eq:window-tree-rate`, lines 266–270. The product-uniform experiment realizes unit growth,
division rate 2y/u_c(h−s)² and a uniform proportional split. -/
def continuum (c h x : ℝ) : Experiment where
  Ω := Seeds
  measure := Measure.infinitePi fun _ => (volume : Measure unitInterval)
  sample := fun ω => ⟨limitCells c h x ω, none⟩


/-- `thm:tree`, lines 280–299. An observation has law ν when a Borel almost-everywhere measurable
realization F satisfies its defining relation almost surely and F₊μ = ν. -/
def LawOf {B : Type*} [TopologicalSpace B] (a : Experiment) (R : SampleTree → B → Prop)
    (ν : @ProbabilityMeasure B (borel B)) : Prop :=
  letI := borel B
  ∃ f : a.Ω → B, AEMeasurable f a.measure ∧ (∀ᵐ ω ∂a.measure, R (a.sample ω) (f ω)) ∧
    a.measure.map f = ν.toMeasure

/-- `thm:tree`, lines 280–299. The eventual conditional laws μ_N of the observation tend weakly to
its limit law ν as real N → ∞. -/
def Weak {B : Type*} [TopologicalSpace B] (a : ℝ → Experiment) (l : Experiment)
    (R : SampleTree → B → Prop) : Prop :=
  letI := borel B
  letI : BorelSpace B := ⟨rfl⟩
  ∃ (μ : ℝ → ProbabilityMeasure B) (ν : ProbabilityMeasure B),
    (∀ᶠ N in atTop, LawOf (a N) R (μ N)) ∧ LawOf l R ν ∧ Tendsto μ atTop (𝓝 ν)

/-- `thm:tree`(i)–(ii), lines 280–290. For every 0 ≤ T < h record J₁ convergence, ordered skeleton
convergence and joint convergence with the normalized edge paths. -/
structure FiniteConclusions (a : ℝ → Experiment) (l : Experiment) (h : ℝ) : Prop where
  path : ∀ T, 0 ≤ T → T < h → Weak a l (IsPath T)
  skeleton : ∀ T, 0 ≤ T → T < h →
    Weak a l (fun r (S : Skeleton T) => S.data = truncate r.cells T)
  edges : ∀ T, 0 ≤ T → T < h → Weak a l (IsEdges T)

end DerridaRetaux.Genealogy

-- Theorem 1.4, completion geometry (moved from `DerridaRetaux/Genealogy/Completion.lean` on
-- 19 November 2026 for the stage-two freeze; the definitions are unchanged).

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal lp
namespace DerridaRetaux.Genealogy

/-- §7.1, lines 1912–1916 and 1919–1924. The full physical top is ⌊Nh⌋/N on the grid and h in the
continuum. -/
def topHeight (h : ℝ) (a : SampleTree) : ℝ :=
  a.scale.elim h fun N => (⌊N * h⌋₊ : ℝ) / N

/-- `eq:tree-discrete-ends`, lines 1913–1916. The upper height of a divided cell is τ−1/N on the
grid and τ in the continuum; an undivided cell reaches the physical top. -/
def upper (h : ℝ) (a : SampleTree) (u : Word) : ℝ :=
  let v := cell a.cells u
  v.division.elim (topHeight h a) fun t => t - a.scale.elim 0 (fun N => 1 / N)

/-- §7.1, line 1895. The root starts at height 0 and the lower height of daughter ui equals the
upper height eᵤ of its parent. -/
def lower (h : ℝ) (a : SampleTree) : Word → ℝ
  | [] => 0
  | _ :: u => upper h a u

/-- §7.1, lines 1895 and 1919–1924. Labeled segment points (u,s) satisfy e̲ᵤ ≤ s ≤ eᵤ. The full
continuum union runs over s < h. -/
def SegmentPoint (h : ℝ) (a : SampleTree) :=
  {p : Word × ℝ // (a.cells p.1).isSome ∧ p.2 ∈ Icc (lower h a p.1) (upper h a p.1) ∧
    (a.scale.isSome ∨ p.2 < h)}

/-- `eq:tree-chrono-metric`, lines 1895–1899. The pseudodistance is s+t−2 ht(p∧q), with common
ancestral edges indexed by common suffixes. -/
def chronoDist {h : ℝ} {a : SampleTree} (p q : SegmentPoint h a) : ℝ :=
  let (u,s) := p.val
  let (v,t) := q.val
  let common := {e | ∃ w : Word, w <:+ u ∧ w <:+ v ∧ e = upper h a w}
  s + t - 2 * min (min s t) (sSup common)

/-- The incident graph 𝒢, lines 1905–1912, contains ((u,s),yᵤ+s−bᵤ) on each closed edge, including
all one-sided branch marks. -/
def incidentMark {h : ℝ} {a : SampleTree} (p : SegmentPoint h a) : ℝ :=
  let v := cell a.cells p.val.1
  v.mass + p.val.2 - v.birth

/-- `eq:tree-decorated-distance`, lines 1926–1933. A representative is a compact real tree (four
points and midpoints), a root ρ, and a compact graph in X × ℝ≥0 over the tree. -/
structure Rep where
  X : Type
  [metric : MetricSpace X]
  [compact : CompactSpace X]
  four_point : ∀ a b c d : X, dist a b + dist c d ≤
    max (dist a c + dist b d) (dist a d + dist b c)
  midpoints : ∀ a b : X, ∃ z, dist a z = dist a b / 2 ∧ dist z b = dist a b / 2
  root : X
  graph : Set (X × ℝ≥0)
  compact_graph : IsCompact graph
  nonempty_graph : graph.Nonempty
  covers : ∀ p : X, ∃ y, (p,y) ∈ graph

attribute [instance] Rep.metric Rep.compact

/-- §7.1, line 1933. Isometric representatives have e(ρ)=ρ′ and, in the marked case, (e ×
id)(𝒢)=𝒢′. -/
def Same (marked : Bool) (A B : Rep) : Prop :=
  ∃ e : A.X ≃ᵢ B.X, e A.root = B.root ∧
    (marked = true → (fun p : A.X × ℝ≥0 => (e p.1,p.2)) '' A.graph = B.graph)

/-- `thm:tree`(iii), lines 292–296 and 1933. Take rooted isometry classes with graph preservation
when marked = true. -/
def TreeClass (marked : Bool) := Quot (Same marked)

/-- `eq:tree-decorated-distance`, lines 1926–1933. The compact union of any two images embeds
isometrically in ℓ∞(ℕ,ℝ), a common ambient for the infimum. -/
abbrev Ambient := ℓ^∞(ℕ, ℝ)

/-- `eq:tree-decorated-distance`, lines 1926–1933. The Hausdorff term is the maximum of the two
directed sup–inf cross-distances. -/
def hausCost {P Q : Type*} (cross : P → Q → ℝ) : ℝ :=
  max (⨆ p, ⨅ q, cross p q) (⨆ q, ⨅ p, cross p q)

/-- `eq:tree-decorated-distance`, lines 1926–1933. Take the maximum of the root and tree Hausdorff
errors and, for marks, the graph Hausdorff error in d_E+|y−z|. -/
def embedCost (marked : Bool) (A B : Rep) (f : A.X → Ambient) (g : B.X → Ambient) : ℝ :=
  let cross := fun p q => dist (f p) (g q)
  let base := max (cross A.root B.root) (hausCost cross)
  if marked then max base (hausCost fun (p : A.graph) (q : B.graph) =>
    cross p.val.1 q.val.1 + dist p.val.2 q.val.2)
  else base

/-- `eq:tree-decorated-distance`, lines 1926–1933. The infimum of embedCost over common isometric
realizations gives rooted d_GH or d_dec. -/
def classDist {marked : Bool} (a b : TreeClass marked) : ℝ :=
  sInf {r | ∃ (A B : Rep) (f : A.X → Ambient) (g : B.X → Ambient),
    Quot.mk (Same marked) A = a ∧ Quot.mk (Same marked) B = b ∧
    Isometry f ∧ Isometry g ∧ r = embedCost marked A B f g}

/-- `eq:tree-decorated-distance`, lines 1926–1933. The rooted GH or decorated metric topology. -/
instance {marked : Bool} : TopologicalSpace (TreeClass marked) := ballTopology classDist

/-- §7.1, lines 1919–1924. The compact tree is the completion of its dense labeled segments modulo
zero pseudodistance; in the marked case 𝒢 is the closure of their incident graph. -/
def IsCompletion (marked : Bool) (h : ℝ) (a : SampleTree) (q : TreeClass marked) : Prop :=
  ∃ (A : Rep) (f : SegmentPoint h a → A.X), Quot.mk (Same marked) A = q ∧
    DenseRange f ∧ (∀ p r, dist (f p) (f r) = chronoDist p r) ∧
    (∃ p, p.val = ([], 0) ∧ f p = A.root) ∧
    (marked = true → (∀ p : SegmentPoint h a, 0 ≤ incidentMark p) ∧
      A.graph = closure {v | ∃ p, f p = v.1 ∧ incidentMark p = (v.2 : ℝ)})


/-- `thm:tree`(i)–(iii), lines 280–299. The conjunction of the finite stage (path, skeleton,
edges), the unmarked stage (tree), and the closed incident-graph convergence (markedTree). -/
structure Conclusions (a : ℝ → Experiment) (l : Experiment) (h : ℝ) : Prop
    extends FiniteConclusions a l h where
  tree : Weak a l (IsCompletion false h)
  markedTree : Weak a l (IsCompletion true h)

end DerridaRetaux.Genealogy

-- From `DerridaRetaux/Main/Window.lean`.

open Filter Topology MeasureTheory

namespace DerridaRetaux

/-- `thm:window`(i), `eq:window-local`: for `N → ∞` through real values,
`N² w_{⌊Nt⌋}(k_N(x); p_c + ℓ/N²) → f_{κ²ℓ}(t, x)` uniformly on every compact set `K` of triples
`(ℓ, t, x)` with `x ≥ 0` and `0 < t < T_{κ²ℓ}`, where `k_N(x) = 1 + ⌊N x⌋` and
`w_n(k; p) = β m^k P(X_n(p) = k)`. -/
theorem signed_local_limit_uniform {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (K : Set (ℝ × ℝ × ℝ)) (hK : IsCompact K)
    (hKadm : ∀ q ∈ K, Admissible (kappa m Y ^ 2 * q.1) q.2.1 ∧ 0 ≤ q.2.2) :
    TendstoUniformlyOn
      (fun (N : ℝ) (q : ℝ × ℝ × ℝ) =>
        N ^ 2 * coeff m Y (criticalParameter m Y + q.1 / N ^ 2) ⌊N * q.2.1⌋₊ (1 + ⌊N * q.2.2⌋₊))
      (fun q => profile (kappa m Y ^ 2 * q.1) q.2.1 q.2.2) atTop K := by
  sorry

/-- `thm:window`(i), the "in particular" after `eq:window-local`: if `p_N = p_c + λ_N / N²`
with `λ_N → λ` and `c = κ² λ`, then `N² w_{⌊Nt⌋}(k_N(x); p_N) → f_c(t, x)` locally uniformly
for `0 < t < T_c`, `x ≥ 0`. -/
theorem signed_local_limit_sequence {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (lam : ℝ → ℝ) (l : ℝ) (hlam : Tendsto lam atTop (𝓝 l)) :
    TendstoLocallyUniformlyOn
      (fun (N : ℝ) (q : ℝ × ℝ) =>
        N ^ 2 * coeff m Y (criticalParameter m Y + lam N / N ^ 2) ⌊N * q.1⌋₊ (1 + ⌊N * q.2⌋₊))
      (fun q => profile (kappa m Y ^ 2 * l) q.1 q.2) atTop
      {q | Admissible (kappa m Y ^ 2 * l) q.1 ∧ 0 ≤ q.2} := by
  sorry

/-- `thm:window`(i), `eq:window-survival` (first limit): with `p_N = p_c + λ_N / N²`, `λ_N → λ`,
`c = κ² λ`, `N² P(X_{⌊Nt⌋}(p_N) > 0) → 4 / (β² u_c(t)²)` locally uniformly for `0 < t < T_c`. -/
theorem signed_survival_limit {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (lam : ℝ → ℝ) (l : ℝ) (hlam : Tendsto lam atTop (𝓝 l)) :
    TendstoLocallyUniformlyOn
      (fun (N : ℝ) (t : ℝ) =>
        N ^ 2 * survival m Y (criticalParameter m Y + lam N / N ^ 2) ⌊N * t⌋₊)
      (fun t => 4 / (((m : ℝ) - 1) ^ 2 * signedSine (kappa m Y ^ 2 * l) t ^ 2)) atTop
      {t | Admissible (kappa m Y ^ 2 * l) t} := by
  sorry

/-- `thm:window`(i), `eq:window-survival` (second limit): with `p_N = p_c + λ_N / N²`,
`λ_N → λ`, `c = κ² λ`, `N² E X_{⌊Nt⌋}(p_N) → 4 m / (β³ u_c(t)²)` locally uniformly for
`0 < t < T_c`. -/
theorem signed_mean_limit {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (lam : ℝ → ℝ) (l : ℝ) (hlam : Tendsto lam atTop (𝓝 l)) :
    TendstoLocallyUniformlyOn
      (fun (N : ℝ) (t : ℝ) =>
        N ^ 2 * mean m Y (criticalParameter m Y + lam N / N ^ 2) ⌊N * t⌋₊)
      (fun t => 4 * m / (((m : ℝ) - 1) ^ 3 * signedSine (kappa m Y ^ 2 * l) t ^ 2)) atTop
      {t | Admissible (kappa m Y ^ 2 * l) t} := by
  sorry

/-- `thm:window`(ii): with `p_N = p_c + λ_N / N²`, `λ_N → λ`, `c = κ² λ`, for `j = 0, 1, 2, 3`,
`N^{1-j} ∑_{k ≥ 1} k^j w_{⌊Nt⌋}(k; p_N)` tends to `∫_0^∞ x^j f_c(t, x) dx` locally uniformly
while `u_c' > 0` (`0 < t < T_c / 2`). -/
theorem signed_tilted_moments {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (lam : ℝ → ℝ) (l : ℝ) (hlam : Tendsto lam atTop (𝓝 l)) (j : ℕ) (hj : j ≤ 3) :
    TendstoLocallyUniformlyOn
      (fun (N : ℝ) (t : ℝ) =>
        N ^ ((1 : ℤ) - j) * tiltedMoment m Y (criticalParameter m Y + lam N / N ^ 2) ⌊N * t⌋₊ j)
      (fun t => ∫ x in Set.Ioi (0 : ℝ), x ^ j * profile (kappa m Y ^ 2 * l) t x) atTop
      {t | MomentAdmissible (kappa m Y ^ 2 * l) t} := by
  sorry

/-- `thm:window`(ii): with `p_N = p_c + λ_N / N²`, `λ_N → λ` and `c = κ² λ > 0`, for each
`t ∈ [T_c / 2, T_c)` the moments `N^{1-j} ∑_{k ≥ 1} k^j w_{⌊Nt⌋}(k; p_N)`, `j = 0, 1, 2, 3`,
tend to `+∞`. -/
theorem signed_tilted_moments_diverge {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (lam : ℝ → ℝ) (l : ℝ) (hlam : Tendsto lam atTop (𝓝 l)) (hc : 0 < kappa m Y ^ 2 * l)
    (j : ℕ) (hj : j ≤ 3) (t : ℝ)
    (ht₁ : Real.pi ≤ 2 * (Real.sqrt (kappa m Y ^ 2 * l) * t))
    (ht₂ : Real.sqrt (kappa m Y ^ 2 * l) * t < Real.pi) :
    Tendsto
      (fun (N : ℝ) =>
        N ^ ((1 : ℤ) - j) * tiltedMoment m Y (criticalParameter m Y + lam N / N ^ 2) ⌊N * t⌋₊ j)
      atTop atTop := by
  sorry

end DerridaRetaux

-- From `DerridaRetaux/Main/Critical.lean`.

open Filter Topology Asymptotics

namespace DerridaRetaux

/-- `cor:critical`, `eq:critical-local`: for `X_n = X_n(p_c)`,
`sup_{k ≥ 1} |β n² m^k P(X_n = k) - 4 e^{-2k/n}| → 0` as `n → ∞`. -/
theorem critical_local_limit {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k →
      |((m : ℝ) - 1) * (n : ℝ) ^ 2 * (m : ℝ) ^ k * prob m Y (criticalParameter m Y) n k
        - 4 * Real.exp (-2 * k / n)| ≤ ε := by
  sorry

/-- `cor:critical`, with `X_n = X_n(p_c)`, as `n → ∞`: `P(X_n > 0) ∼ 4 / (β² n²)`. -/
theorem critical_survival {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    (fun n : ℕ => survival m Y (criticalParameter m Y) n) ~[atTop]
      fun n : ℕ => 4 / (((m : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2) := by
  sorry

/-- `cor:critical`, with `X_n = X_n(p_c)`, as `n → ∞`: `E X_n ∼ 4 m / (β³ n²)`. -/
theorem critical_mean {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    (fun n : ℕ => mean m Y (criticalParameter m Y) n) ~[atTop]
      fun n : ℕ => 4 * m / (((m : ℝ) - 1) ^ 3 * (n : ℝ) ^ 2) := by
  sorry

/-- `cor:critical`, with `X_n = X_n(p_c)`, as `n → ∞`: `E[m^{X_n}] - 1 ∼ 2 / (β n)`. -/
theorem critical_tilted_mass {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    (fun n : ℕ => pgf m Y (criticalParameter m Y) n m - 1) ~[atTop]
      fun n : ℕ => 2 / (((m : ℝ) - 1) * n) := by
  sorry

/-- `cor:critical`, `eq:critical-pgf`: for `X_n = X_n(p_c)`,
`n² (E[s^{X_n}] - 1) → 4 m (s - 1) / (β² (m - s))` locally uniformly for `0 < s < m`. -/
theorem critical_pgf {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (s : ℝ) => (n : ℝ) ^ 2 * (pgf m Y (criticalParameter m Y) n s - 1))
      (fun s => 4 * m * (s - 1) / (((m : ℝ) - 1) ^ 2 * (m - s))) atTop
      (Set.Ioo 0 (m : ℝ)) := by
  sorry

/-- `cor:critical`: for `X_n = X_n(p_c)`, conditionally on `X_n > 0`, `X_n` converges in total
variation to the geometric law `P(Z = k) = β m^{-k}`, `k ≥ 1`. Stated as `ℓ¹` convergence
(twice the total variation distance): `∑_{k ≥ 1} |P(X_n = k) / P(X_n > 0) - β m^{-k}| → 0`. -/
theorem critical_conditional_tv {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    Tendsto
      (fun n : ℕ => ∑' k : ℕ,
        |prob m Y (criticalParameter m Y) n (k + 1) / survival m Y (criticalParameter m Y) n
          - ((m : ℝ) - 1) * ((m : ℝ) ^ (k + 1))⁻¹|)
      atTop (𝓝 0) := by
  sorry

/-- `cor:critical`: for `X_n = X_n(p_c)`, `E[X_n^q | X_n > 0] → E[Z^q]` for every real `q > 0`,
where `P(Z = k) = β m^{-k}`, `k ≥ 1`. Written as
`∑_{k ≥ 1} k^q P(X_n = k) / P(X_n > 0) → ∑_{k ≥ 1} k^q β m^{-k}`. -/
theorem critical_conditional_moments {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (q : ℝ) (hq : 0 < q) :
    Tendsto
      (fun n : ℕ => ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ q *
        (prob m Y (criticalParameter m Y) n (k + 1) / survival m Y (criticalParameter m Y) n))
      atTop
      (𝓝 (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ q * (((m : ℝ) - 1) * ((m : ℝ) ^ (k + 1))⁻¹))) := by
  sorry

/-- `cor:higher-moments`, `eq:higher-moments`: for `X_n = X_n(p_c)` and every integer `r ≥ 1`
with `E[Y^{max(3,r)} m^Y] < ∞`,
`n^{1-r} E[X_n^r m^{X_n}] → r! / (β 2^{r-1})`. -/
theorem critical_higher_tilted_moments {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (r : ℕ) (hr : 1 ≤ r)
    (hY : Summable fun k : ℕ => (k : ℝ) ^ max 3 r * (m : ℝ) ^ k * (Y k).toReal) :
    Tendsto
      (fun n : ℕ => (n : ℝ) ^ ((1 : ℤ) - r) *
        ∑' k : ℕ, (k : ℝ) ^ r * (m : ℝ) ^ k * prob m Y (criticalParameter m Y) n k)
      atTop (𝓝 ((r.factorial : ℝ) / (((m : ℝ) - 1) * 2 ^ (r - 1)))) := by
  sorry

end DerridaRetaux

-- From `DerridaRetaux/Main/Energy.lean`.

open Filter Topology

namespace DerridaRetaux

/-- `thm:energy`, `eq:energy` (the existence of `F_∞` is `lem:representation`(i), bundled
here): there is a function `F` on `ℝ`, which on `[0, 1]` is the free energy
`F_∞(p) = lim m^{-n} E X_n(p)` (the limit exists for every `p ∈ [0, 1]`), such that
`√(p - p_c) log F(p) → -π log m / κ` as `p ↓ p_c`. Only the values of `F` on `[0, 1]`
matter. -/
theorem free_energy_constant {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    ∃ F : ℝ → ℝ,
      (∀ p : ℝ, 0 ≤ p → p ≤ 1 →
        Tendsto (fun n : ℕ => mean m Y p n / (m : ℝ) ^ n) atTop (𝓝 (F p))) ∧
      Tendsto (fun p => Real.sqrt (p - criticalParameter m Y) * Real.log (F p))
        (𝓝[>] criticalParameter m Y) (𝓝 (-(Real.pi * Real.log m / kappa m Y))) := by
  sorry

/-- `thm:energy`, `eq:rate-definition` and `eq:dual`: if also `E[s₀^Y] < ∞` for some `s₀ > m`,
there is a real function `r` such that for every `0 < p < p_c`, `r(p) > 0` and
`r(p) = -lim (1/n) log P(X_n(p) > 0) = -lim (1/n) log E X_n(p)`, and
`r(p) / √(p_c - p) → 2κ` as `p ↑ p_c`. Only `r` on `(0, p_c)` matters. -/
theorem subcritical_rate {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (s₀ : ℝ) (hs₀ : (m : ℝ) < s₀) (hY : Summable fun k : ℕ => s₀ ^ k * (Y k).toReal) :
    ∃ r : ℝ → ℝ,
      (∀ p : ℝ, 0 < p → p < criticalParameter m Y →
        0 < r p ∧
        Tendsto (fun n : ℕ => -Real.log (survival m Y p n) / n) atTop (𝓝 (r p)) ∧
        Tendsto (fun n : ℕ => -Real.log (mean m Y p n) / n) atTop (𝓝 (r p))) ∧
      Tendsto (fun p => r p / Real.sqrt (criticalParameter m Y - p))
        (𝓝[<] criticalParameter m Y) (𝓝 (2 * kappa m Y)) := by
  sorry

end DerridaRetaux

-- From `DerridaRetaux/Main/GenealogyFinite.lean`.

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal lp
namespace DerridaRetaux.Genealogy

/-- `thm:tree`, lines 274–299. Condition on X_H = k_N. The finite export asserts eventual
positivity, (i) the J₁ path law and (ii) the skeleton and edge laws. The full Conclusions adds
(iii), the completed tree laws. The assumption hx mirrors x ≥ 0 in line 277 and follows from hk
and hkx. -/
theorem genealogies_root_finite {m : ℕ} {Y : PMF ℕ} (hm : StandingHyp m Y)
    (lam : ℝ → ℝ) (l h x : ℝ) (hl : Tendsto lam atTop (𝓝 l))
    (hh : Admissible (kappa m Y ^ 2 * l) h) (hx : 0 ≤ x)
    (k : ℝ → ℕ) (hk : ∀ N, 1 ≤ k N) (hkx : Tendsto (fun N => (k N : ℝ)/N) atTop (𝓝 x)) :
    (∀ᶠ N in atTop, 0 < prob m Y (criticalParameter m Y + lam N / N ^ 2) ⌊N*h⌋₊ (k N)) ∧
    FiniteConclusions (fun N => discrete m Y (criticalParameter m Y + lam N / N ^ 2) N h (· = k N))
      (continuum (kappa m Y ^ 2 * l) h x) h := by
  sorry

/-- `thm:tree`, lines 274–299. Condition on X_H > 0 and start the limit at x = 0. The finite export
asserts eventual positivity, (i) the J₁ path law and (ii) the skeleton and edge laws. The full
Conclusions adds (iii), the completed tree laws. -/
theorem genealogies_survival_finite {m : ℕ} {Y : PMF ℕ} (hm : StandingHyp m Y)
    (lam : ℝ → ℝ) (l h : ℝ) (hl : Tendsto lam atTop (𝓝 l))
    (hh : Admissible (kappa m Y ^ 2 * l) h) :
    (∀ᶠ N in atTop, 0 < survival m Y (criticalParameter m Y + lam N / N ^ 2) ⌊N*h⌋₊) ∧
    FiniteConclusions (fun N => discrete m Y (criticalParameter m Y + lam N / N ^ 2) N h (0 < ·))
      (continuum (kappa m Y ^ 2 * l) h 0) h := by
  sorry

end DerridaRetaux.Genealogy

-- From `DerridaRetaux/Main/Genealogy.lean`.

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal lp
namespace DerridaRetaux.Genealogy

/-- `thm:tree`, lines 274–299. Condition on X_H = k_N. This stage gives rooted GH convergence in
(iii). The full Conclusions joins it with (i) the J₁ path law, (ii) the ordered skeleton and
edge laws, and the marked law in (iii). The assumption hx mirrors x ≥ 0 in line 277 and follows
from hk and hkx. -/
theorem genealogies_root_unmarked {m : ℕ} {Y : PMF ℕ} (hm : StandingHyp m Y)
    (lam : ℝ → ℝ) (l h x : ℝ) (hl : Tendsto lam atTop (𝓝 l))
    (hh : Admissible (kappa m Y ^ 2 * l) h) (hx : 0 ≤ x)
    (k : ℝ → ℕ) (hk : ∀ N, 1 ≤ k N) (hkx : Tendsto (fun N => (k N : ℝ)/N) atTop (𝓝 x)) :
    Weak (fun N => discrete m Y (criticalParameter m Y + lam N / N ^ 2) N h (· = k N))
      (continuum (kappa m Y ^ 2 * l) h x) (IsCompletion false h) := by
  sorry

/-- `thm:tree`, lines 274–299. Condition on X_H > 0 and start the limit at x = 0. This stage gives
rooted GH convergence in (iii). The full Conclusions joins it with (i) the J₁ path law, (ii)
the ordered skeleton and edge laws, and the marked law in (iii). -/
theorem genealogies_survival_unmarked {m : ℕ} {Y : PMF ℕ} (hm : StandingHyp m Y)
    (lam : ℝ → ℝ) (l h : ℝ) (hl : Tendsto lam atTop (𝓝 l))
    (hh : Admissible (kappa m Y ^ 2 * l) h) :
    Weak (fun N => discrete m Y (criticalParameter m Y + lam N / N ^ 2) N h (0 < ·))
      (continuum (kappa m Y ^ 2 * l) h 0) (IsCompletion false h) := by
  sorry

/-- `thm:tree`, lines 274–299. Condition on X_H = k_N. The event is eventually positive.
Conclusions is the conjunction of (i) the J₁ path law, (ii) the ordered skeleton and edge laws,
and (iii) the rooted GH and decorated completion laws. The assumption hx mirrors x ≥ 0 in line
277 and follows from hk and hkx. -/
theorem genealogies_root {m : ℕ} {Y : PMF ℕ} (hm : StandingHyp m Y)
    (lam : ℝ → ℝ) (l h x : ℝ) (hl : Tendsto lam atTop (𝓝 l))
    (hh : Admissible (kappa m Y ^ 2 * l) h) (hx : 0 ≤ x)
    (k : ℝ → ℕ) (hk : ∀ N, 1 ≤ k N) (hkx : Tendsto (fun N => (k N : ℝ)/N) atTop (𝓝 x)) :
    (∀ᶠ N in atTop, 0 < prob m Y (criticalParameter m Y + lam N / N ^ 2) ⌊N*h⌋₊ (k N)) ∧
    Conclusions (fun N => discrete m Y (criticalParameter m Y + lam N / N ^ 2) N h (· = k N))
      (continuum (kappa m Y ^ 2 * l) h x) h := by
  obtain ⟨hpos, hfinite⟩ := genealogies_root_finite hm lam l h x hl hh hx k hk hkx
  refine ⟨hpos, ⟨hfinite, genealogies_root_unmarked hm lam l h x hl hh hx k hk hkx, ?_⟩⟩
  sorry

/-- `thm:tree`, lines 274–299. Condition on X_H > 0 and start the limit at x = 0. The event is
eventually positive. Conclusions is the conjunction of (i) the J₁ path law, (ii) the ordered
skeleton and edge laws, and (iii) the rooted GH and decorated completion laws. -/
theorem genealogies_survival {m : ℕ} {Y : PMF ℕ} (hm : StandingHyp m Y)
    (lam : ℝ → ℝ) (l h : ℝ) (hl : Tendsto lam atTop (𝓝 l))
    (hh : Admissible (kappa m Y ^ 2 * l) h) :
    (∀ᶠ N in atTop, 0 < survival m Y (criticalParameter m Y + lam N / N ^ 2) ⌊N*h⌋₊) ∧
    Conclusions (fun N => discrete m Y (criticalParameter m Y + lam N / N ^ 2) N h (0 < ·))
      (continuum (kappa m Y ^ 2 * l) h 0) h := by
  obtain ⟨hpos, hfinite⟩ := genealogies_survival_finite hm lam l h hl hh
  refine ⟨hpos, ⟨hfinite, genealogies_survival_unmarked hm lam l h hl hh, ?_⟩⟩
  sorry

end DerridaRetaux.Genealogy
