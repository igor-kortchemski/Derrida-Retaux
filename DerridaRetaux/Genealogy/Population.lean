module

public import DerridaRetaux.Genealogy.DivisionEstimates
public import DerridaRetaux.Genealogy.TreeBlocks

/-!
# Population bounds and unary survival for the actual exploration

Manuscript results (`lem:tree-population`, the last assertion of
`lem:tree-bounds`, and the exact product preceding `lem:tree-survival`, lines 2069–2106).

Row `q` of a `LocalLimitFamily` is realized on the leaf array of height `⌊N h⌋₊`, `N = F.scale q`,
with the leaf law `leafLaw m ⌊N h⌋₊ Y p` for any `Y, p` with `initLaw Y p = F.init q` (for
instance `Y = F.init q`, `p = 1`, or the Derrida–Retaux window law). The exact root
conditioning is `rootConditioned`, which is the measure of the `discrete` experiment.

* `redPopulation a j` is `Z_{N,j} = #𝓡_{N,j}`, the number of red vertices at depth `j`.
* `DepthDetermined m H j G` says that `G` is determined by the masses down to depth `j`,
  i.e. `G ∈ 𝓕_j`. The one-step estimate `E[Z_{N,j+1} | 𝓕_j] ≤ (1 + C/N) Z_{N,j}` is stated as
  `E[Z_{N,j+1}; G] ≤ (1 + C/N) E[Z_{N,j}; G]` for every such `G`
  (`one_step_population_expectation`).
* `population_expectation_and_maximum` iterates it and applies Markov's inequality.
* `no_high_arity_before_T` is the `O(1/N)` bound for a division into three or more daughters.
* `unary_survival_exact_product` identifies the actual root-chain survival probability
  (`discrete_unary_chain_ordered_probability`) with `unarySurvivalProduct`, and
  `unary_survival_actual_limit` combines this with `unary_survival_riemann_limit`.
* For a cell born at an arbitrary vertex `u` with mass `k₀`, given any history visible at `u`,
  `unaryFrom_measure` is the adaptive chain factorization, `cell_unary_survival_exact_product`
  identifies it with `S^N_{j₀,k₀}(j)`, and `cell_unary_survival_limit` gives its conditional form
  and the uniform limit. `cellGeneration_unary_survival_exact_product` instantiates the history
  with the actual cell-generation history of `TreeBlocks`.
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace DerridaRetaux.Genealogy

open DerridaRetaux

variable {m : ℕ} {h : ℝ} {f : ℝ → ℝ → ℝ}

/-! ## The red population -/

/-- Words of length `j` whose letters are child slots `< m`. -/
def wordsOfLength (m : ℕ) : ℕ → Finset Word
  | 0 => {[]}
  | j + 1 => (wordsOfLength m j).biUnion fun u => (Finset.range m).image (· :: u)

theorem mem_wordsOfLength {m j : ℕ} {u : Word} :
    u ∈ wordsOfLength m j ↔ u.length = j ∧ ∀ i ∈ u, i < m := by
  induction j generalizing u with
  | zero => cases u <;> simp [wordsOfLength]
  | succ j ih =>
    cases u with
    | nil => simp [wordsOfLength]
    | cons i u =>
      rw [wordsOfLength, Finset.mem_biUnion]
      constructor
      · rintro ⟨v, hv, hw⟩
        obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hw
        obtain ⟨rfl, rfl⟩ := List.cons.inj he
        obtain ⟨hl, hlt⟩ := ih.mp hv
        refine ⟨by simp [hl], ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Finset.mem_range.mp hb
        · exact hlt y hy
      · rintro ⟨hl, hlt⟩
        refine ⟨u, ih.mpr ⟨by simpa using hl, fun y hy => hlt y (List.mem_cons_of_mem i hy)⟩, ?_⟩
        exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (hlt i (by simp)), rfl⟩

open Classical in
/-- The red population `𝓡_{N,j}` at depth `j` (`eq:tree-process`). -/
def redSet {m H : ℕ} (a : Leaves m H) (j : ℕ) : Finset Word :=
  (wordsOfLength m j).filter (Red a)

/-- The population size `Z_{N,j} = #𝓡_{N,j}`. -/
def redPopulation {m H : ℕ} (a : Leaves m H) (j : ℕ) : ℕ := (redSet a j).card

theorem mem_redSet {m H : ℕ} {a : Leaves m H} {j : ℕ} {u : Word} :
    u ∈ redSet a j ↔ u.length = j ∧ Red a u := by
  classical
  rw [redSet, Finset.mem_filter, mem_wordsOfLength]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.2.1⟩, h.2⟩⟩

/-- The red vertices at depth `j + 1` are the red children of the red vertices at depth `j`. -/
theorem redSet_succ {m H : ℕ} (a : Leaves m H) (j : ℕ) :
    redSet a (j + 1) = (redSet a j).biUnion fun u => (posSlots a u).image (· :: u) := by
  ext v
  rw [Finset.mem_biUnion, mem_redSet]
  constructor
  · rintro ⟨hl, hv⟩
    cases v with
    | nil => simp at hl
    | cons i u =>
      refine ⟨u, mem_redSet.mpr ⟨by simpa using hl, Red.of_suffix (List.suffix_cons i u) hv⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨i, mem_posSlots_iff.mpr ⟨hv.2.1 i (by simp), hv⟩, rfl⟩
  · rintro ⟨u, hu, hv⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨by simp [(mem_redSet.mp hu).1], (mem_posSlots_iff.mp hi).2⟩

/-- `Z_{N,j+1}` is the total number of red children of the vertices of `𝓡_{N,j}`. -/
theorem redPopulation_succ {m H : ℕ} (a : Leaves m H) (j : ℕ) :
    redPopulation a (j + 1) = ∑ u ∈ redSet a j, (posSlots a u).card := by
  rw [redPopulation, redSet_succ, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun u _ =>
      Finset.card_image_of_injective _ fun i i' he => (List.cons.inj he).1
  · intro u _ v _ huv
    show Disjoint ((posSlots a u).image (· :: u)) ((posSlots a v).image (· :: v))
    refine Finset.disjoint_left.mpr fun w hwu hwv => huv ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hwu
    obtain ⟨i', _, he⟩ := Finset.mem_image.mp hwv
    exact (List.cons.inj he).2.symm

theorem posSlots_card_le {m H : ℕ} (a : Leaves m H) (u : Word) : (posSlots a u).card ≤ m := by
  classical
  unfold posSlots
  exact (Finset.card_filter_le _ _).trans (Finset.card_range m).le

theorem childPositiveCount_le {m : ℕ} (x : Fin m → ℕ) : childPositiveCount x ≤ m := by
  unfold childPositiveCount
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- A red vertex has mass at most the root mass plus its depth (`X(w) ≤ X(v) + 1` per edge). -/
theorem vertexMass_le_root_add_length_of_red {m H : ℕ} {a : Leaves m H} :
    ∀ (u : Word), Red a u → vertexMass a u ≤ vertexMass a [] + u.length
  | [], _ => by simp
  | i :: u, hred => by
    have hu : Red a u := Red.of_suffix (List.suffix_cons i u) hred
    have hd : u.length < H := by
      have := hred.1
      simp only [List.length_cons] at this
      omega
    have hi : i < m := hred.2.1 i (by simp)
    have h1 : vertexMass a (i :: u) ≤ vertexMass a u + 1 :=
      childMass_le_parent_add_one hu hd ⟨i, hi⟩
    have h2 := vertexMass_le_root_add_length_of_red u hu
    simp only [List.length_cons]
    omega

/-- Below the leaves, the red population is nondecreasing. -/
theorem redPopulation_le_succ {m H : ℕ} (a : Leaves m H) {j : ℕ} (hj : j < H) :
    redPopulation a j ≤ redPopulation a (j + 1) := by
  rw [redPopulation_succ, redPopulation, Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun u hu => ?_
  obtain ⟨hl, hred⟩ := mem_redSet.mp hu
  obtain ⟨i, hi⟩ := Red.exists_red_child hred (by omega)
  exact Finset.card_pos.mpr ⟨i.val, mem_posSlots_iff.mpr ⟨i.isLt, hi⟩⟩

theorem redPopulation_mono {m H : ℕ} (a : Leaves m H) {j : ℕ} :
    ∀ d, j + d ≤ H → redPopulation a j ≤ redPopulation a (j + d)
  | 0, _ => le_rfl
  | d + 1, hd => (redPopulation_mono a d (by omega)).trans (redPopulation_le_succ a (by omega))

theorem redPopulation_zero_le {m H : ℕ} (a : Leaves m H) : redPopulation a 0 ≤ 1 := by
  classical
  rw [redPopulation, redSet]
  exact (Finset.card_filter_le _ _).trans (by simp [wordsOfLength])

/-! ## Events determined by the masses down to a depth -/

/-- `G` is determined by the masses of the legal vertices of depth at most `j`, that is,
`G ∈ 𝓕_j`. -/
def DepthDetermined (m H j : ℕ) (G : Set (Leaves m H)) : Prop :=
  ∀ a b : Leaves m H, (∀ v : Word, LegalVertex m H v → v.length ≤ j →
    vertexMass a v = vertexMass b v) → (a ∈ G ↔ b ∈ G)

theorem depthDetermined_univ {m H j : ℕ} : DepthDetermined m H j Set.univ :=
  fun _ _ _ => Iff.rfl

theorem DepthDetermined.inter {m H j : ℕ} {G G' : Set (Leaves m H)}
    (hG : DepthDetermined m H j G) (hG' : DepthDetermined m H j G') :
    DepthDetermined m H j (G ∩ G') := fun a b hab =>
  and_congr (hG a b hab) (hG' a b hab)

theorem depthDetermined_rootEvent {m H : ℕ} (j : ℕ) (event : ℕ → Prop) :
    DepthDetermined m H j {a | event (vertexMass a [])} := by
  intro a b hab
  have he : vertexMass a [] = vertexMass b [] :=
    hab [] ⟨Nat.zero_le _, by simp⟩ (Nat.zero_le _)
  simp only [Set.mem_ofPred_eq, he]

theorem depthDetermined_red {m H j : ℕ} {u : Word} (hu : u.length ≤ j) :
    DepthDetermined m H j {a | Red a u} := by
  have key : ∀ a b : Leaves m H, (∀ v : Word, LegalVertex m H v → v.length ≤ j →
      vertexMass a v = vertexMass b v) → Red a u → Red b u := by
    intro a b hab ha
    refine ⟨ha.1, ha.2.1, fun v hv => ?_⟩
    have hlegal : LegalVertex m H v :=
      ⟨hv.sublist.length_le.trans ha.1, fun i hi => ha.2.1 i (hv.sublist.subset hi)⟩
    rw [← hab v hlegal (hv.sublist.length_le.trans hu)]
    exact ha.2.2 v hv
  intro a b hab
  exact ⟨key a b hab, key b a fun v hv hl => (hab v hv hl).symm⟩

/-- An event in `𝓕_{|u|}` is visible from the singleton frontier at `u`. -/
theorem DepthDetermined.factorsThrough {m H : ℕ} (hm : 1 ≤ m) {u : Word}
    (hu : LegalVertex m H u) {G : Set (Leaves m H)} (hG : DepthDetermined m H u.length G) :
    (fun a => a ∈ G).FactorsThrough ((singletonFrontier hu).visible hm) := by
  intro a b hab
  apply propext
  apply hG a b
  intro v hv hl
  apply (singletonFrontier hu).mass_factors_through_visible hm hv _ hab
  intro i hi
  exact hi.eq_of_length (le_antisymm hi.sublist.length_le hl)

/-! ## The child kernel at an actual vertex -/

/-- The conditional child kernel at depth `j` and parent mass `k` in the tree of height `H`. -/
abbrev childKernel (m H : ℕ) (Y : PMF ℕ) (p : ℝ) (j k : ℕ) : Measure (Fin m → ℕ) :=
  cond (Measure.pi fun _ : Fin m => (law m Y p (H - (j + 1))).toMeasure)
    {x | childArrayRoot x = k}

/-- The exact root conditioning of the actual exploration. -/
abbrev rootConditioned (m H : ℕ) (Y : PMF ℕ) (p : ℝ) (k : ℕ) : Measure (Leaves m H) :=
  cond (leafLaw m H Y p) {a | vertexMass a [] = k}

/-- `rootConditioned` is the measure of the `discrete` experiment with exact root conditioning. -/
theorem discrete_measure_eq_rootConditioned (Y : PMF ℕ) (p N : ℝ) (k : ℕ) :
    (discrete m Y p N h (· = k)).measure = rootConditioned m ⌊N * h⌋₊ Y p k :=
  rfl

instance (F : LocalLimitFamily m h f) (q j k : ℕ) :
    IsZeroOrProbabilityMeasure (divisionKernel F q j k) := by
  dsimp only [divisionKernel]
  infer_instance

/-- The child kernel of the actual array of row `q` is `divisionKernel`. -/
theorem childKernel_eq_divisionKernel (F : LocalLimitFamily m h f) {q : ℕ} {Y : PMF ℕ}
    {p : ℝ} (hY : initLaw Y p = F.init q) (j k : ℕ) :
    childKernel m ⌊F.scale q * h⌋₊ Y p j k = divisionKernel F q j k := by
  have hlaw (n : ℕ) : law m Y p n = recursionLaw m (F.init q) n := by
    rw [← hY]
    rfl
  simp only [childKernel, divisionKernel, remainingHeight, hlaw, Nat.sub_sub]

/-- The unary continuation probability of the actual root chain is the probability of exactly
one positive child under `divisionKernel`. -/
theorem unaryStepProbability_eq_divisionKernel (F : LocalLimitFamily m h f) {q : ℕ}
    {Y : PMF ℕ} {p : ℝ} (hY : initLaw Y p = F.init q) (k j : ℕ) :
    unaryStepProbability m ⌊F.scale q * h⌋₊ Y p k j =
      divisionKernel F q j (k + j) {y | childPositiveCount y = 1} := by
  rw [← childKernel_eq_divisionKernel F hY]
  rfl

/-- Slicing a visible history by the current mass: a test of the child vector has conditional
probability at most `b` if this holds at every realized current mass. -/
theorem leafLaw_childTest_le {m H : ℕ} (hm : 1 ≤ m) (Y : PMF ℕ) (p : ℝ) {u : Word}
    (hu : LegalVertex m H u) (hd : u.length < H) (hist : Set (Leaves m H))
    (hvis : (fun a => a ∈ hist).FactorsThrough ((singletonFrontier hu).visible hm))
    (S : Set (Fin m → ℕ)) (b : ℝ≥0∞)
    (hb : ∀ a ∈ hist, childKernel m H Y p u.length (vertexMass a u) S ≤ b) :
    leafLaw m H Y p (hist ∩ vertexChildMasses u ⁻¹' S) ≤ b * leafLaw m H Y p hist := by
  have hslice (B : Set (Leaves m H)) :
      leafLaw m H Y p B = ∑' k : ℕ, leafLaw m H Y p (B ∩ {a | vertexMass a u = k}) := by
    have hdisj : Pairwise (Function.onFun Disjoint
        fun k : ℕ => B ∩ {a : Leaves m H | vertexMass a u = k}) := by
      intro k k' hkk'
      exact Set.disjoint_left.mpr fun a h1 h2 => hkk' (h1.2.symm.trans h2.2)
    rw [← measure_iUnion hdisj fun _ => (Set.to_countable _).measurableSet,
      ← Set.inter_iUnion]
    congr 1
    ext a
    simp
  rw [hslice (hist ∩ _), hslice hist, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  by_cases h0 : leafLaw m H Y p (hist ∩ {a | vertexMass a u = k}) = 0
  · rw [h0, mul_zero]
    exact (measure_mono_null (Set.inter_subset_inter_left _ Set.inter_subset_left) h0).le
  · obtain ⟨a₀, ha₀⟩ := nonempty_of_measure_ne_zero h0
    have hc := vertexChildMasses_cond_on_visible hm Y p hu hd k hist hvis h0 S
    have heq : leafLaw m H Y p (hist ∩ vertexChildMasses u ⁻¹' S ∩ {a | vertexMass a u = k}) =
        leafLaw m H Y p (hist ∩ {a | vertexMass a u = k}) *
          cond (leafLaw m H Y p) (hist ∩ {a | vertexMass a u = k})
            (vertexChildMasses u ⁻¹' S) := by
      rw [cond_apply' (Set.to_countable _).measurableSet, ← mul_assoc,
        ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul, Set.inter_right_comm]
    rw [heq, hc]
    change _ * childKernel m H Y p u.length k S ≤ _
    have hk : vertexMass a₀ u = k := ha₀.2
    have hbk := hb a₀ ha₀.1
    rw [hk] at hbk
    calc _ ≤ leafLaw m H Y p (hist ∩ {a | vertexMass a u = k}) * b := by gcongr
      _ = _ := mul_comm _ _

/-- The same slicing bound under a root-conditioned law. -/
theorem cond_childTest_le {m H : ℕ} (hm : 1 ≤ m) (Y : PMF ℕ) (p : ℝ) {u : Word}
    (hu : LegalVertex m H u) (hd : u.length < H) (A hist : Set (Leaves m H))
    (hvis : (fun a => a ∈ A ∩ hist).FactorsThrough ((singletonFrontier hu).visible hm))
    (S : Set (Fin m → ℕ)) (b : ℝ≥0∞)
    (hb : ∀ a ∈ A ∩ hist, childKernel m H Y p u.length (vertexMass a u) S ≤ b) :
    cond (leafLaw m H Y p) A (hist ∩ vertexChildMasses u ⁻¹' S) ≤
      b * cond (leafLaw m H Y p) A hist := by
  rw [cond_apply' (Set.to_countable _).measurableSet,
    cond_apply' (Set.to_countable _).measurableSet, ← Set.inter_assoc, mul_left_comm]
  gcongr
  exact leafLaw_childTest_le hm Y p hu hd (A ∩ hist) hvis S b hb

/-! ## Expected population as a sum over vertices -/

private theorem setLIntegral_ite_one {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (ν : Measure α) (G : Set α) (P : α → Prop) [DecidablePred P] :
    ∫⁻ a in G, (if P a then (1 : ℝ≥0∞) else 0) ∂ν = ν ({a | P a} ∩ G) := by
  have hfun : (fun a => if P a then (1 : ℝ≥0∞) else 0) = ({a | P a} : Set α).indicator 1 := by
    funext a
    by_cases hp : P a <;> simp [hp]
  rw [hfun, lintegral_indicator_one (Set.to_countable _).measurableSet,
    Measure.restrict_apply (Set.to_countable _).measurableSet]

/-- The expected population on an event is the sum of the vertex probabilities. -/
theorem setLIntegral_redPopulation {m H : ℕ} (ν : Measure (Leaves m H))
    (G : Set (Leaves m H)) (j : ℕ) :
    ∫⁻ a in G, (redPopulation a j : ℝ≥0∞) ∂ν =
      ∑ u ∈ wordsOfLength m j, ν ({a | Red a u} ∩ G) := by
  classical
  have hpt : ∀ a : Leaves m H, (redPopulation a j : ℝ≥0∞) =
      ∑ u ∈ wordsOfLength m j, (if Red a u then (1 : ℝ≥0∞) else 0) := by
    intro a
    rw [redPopulation, redSet, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hr : Red a u <;> simp [hr]
  simp_rw [hpt]
  rw [lintegral_finsetSum _ fun _ _ => measurable_of_countable _]
  exact Finset.sum_congr rfl fun u _ => setLIntegral_ite_one ν G (fun a => Red a u)

open Classical in
private theorem redPopulation_succ_le_nat {m H : ℕ} (a : Leaves m H) (j : ℕ) :
    redPopulation a (j + 1) ≤ redPopulation a j + (m - 1) *
      ∑ u ∈ wordsOfLength m j, (if Red a u ∧ 2 ≤ (posSlots a u).card then 1 else 0) := by
  classical
  have hsum : redPopulation a (j + 1) =
      ∑ u ∈ wordsOfLength m j, if Red a u then (posSlots a u).card else 0 := by
    rw [redPopulation_succ, redSet, Finset.sum_filter]
  have hZ : redPopulation a j = ∑ u ∈ wordsOfLength m j, if Red a u then 1 else 0 := by
    rw [redPopulation, redSet, Finset.card_filter]
  rw [hsum, hZ, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  have hc := posSlots_card_le a u
  by_cases hr : Red a u <;> by_cases h2 : 2 ≤ (posSlots a u).card <;> simp [hr, h2] <;> omega

/-- Pointwise `Z_{j+1} ≤ Z_j + (m - 1) D_j`, where `D_j` counts the dividing red vertices at
depth `j`; integrated over an event. -/
theorem setLIntegral_redPopulation_succ_le {m H : ℕ} (ν : Measure (Leaves m H))
    (G : Set (Leaves m H)) (j : ℕ) :
    ∫⁻ a in G, (redPopulation a (j + 1) : ℝ≥0∞) ∂ν ≤
      ∫⁻ a in G, (redPopulation a j : ℝ≥0∞) ∂ν + ((m - 1 : ℕ) : ℝ≥0∞) *
        ∑ u ∈ wordsOfLength m j, ν ({a | Red a u ∧ 2 ≤ (posSlots a u).card} ∩ G) := by
  classical
  have hpt : ∀ a : Leaves m H, (redPopulation a (j + 1) : ℝ≥0∞) ≤
      (redPopulation a j : ℝ≥0∞) + ((m - 1 : ℕ) : ℝ≥0∞) *
        ∑ u ∈ wordsOfLength m j,
          (if Red a u ∧ 2 ≤ (posSlots a u).card then (1 : ℝ≥0∞) else 0) := by
    intro a
    have hnat := redPopulation_succ_le_nat a j
    have hD : ((∑ u ∈ wordsOfLength m j,
        (if Red a u ∧ 2 ≤ (posSlots a u).card then 1 else 0 : ℕ) : ℕ) : ℝ≥0∞) =
        ∑ u ∈ wordsOfLength m j,
          (if Red a u ∧ 2 ≤ (posSlots a u).card then (1 : ℝ≥0∞) else 0) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs <;> simp
    rw [← hD]
    exact_mod_cast hnat
  calc ∫⁻ a in G, (redPopulation a (j + 1) : ℝ≥0∞) ∂ν
      ≤ ∫⁻ a in G, ((redPopulation a j : ℝ≥0∞) + ((m - 1 : ℕ) : ℝ≥0∞) *
          ∑ u ∈ wordsOfLength m j,
            (if Red a u ∧ 2 ≤ (posSlots a u).card then (1 : ℝ≥0∞) else 0)) ∂ν :=
        lintegral_mono hpt
    _ = _ := by
      rw [lintegral_add_left (f := fun a => (redPopulation a j : ℝ≥0∞))
          (measurable_of_countable _),
        lintegral_const_mul _ (measurable_of_countable _),
        lintegral_finsetSum _ fun _ _ => measurable_of_countable _]
      congr 2
      exact Finset.sum_congr rfl fun u _ =>
        setLIntegral_ite_one ν G (fun a => Red a u ∧ 2 ≤ (posSlots a u).card)

/-- If every vertex of depth `j` divides with conditional probability at most `c` on `G`, then
`E[Z_{j+1}; G] ≤ (1 + (m - 1) c) E[Z_j; G]`. -/
theorem setLIntegral_redPopulation_succ_le_of_vertex {m H : ℕ} (ν : Measure (Leaves m H))
    (G : Set (Leaves m H)) (j : ℕ) (c : ℝ≥0∞)
    (hv : ∀ u ∈ wordsOfLength m j,
      ν ({a | Red a u ∧ 2 ≤ (posSlots a u).card} ∩ G) ≤ c * ν ({a | Red a u} ∩ G)) :
    ∫⁻ a in G, (redPopulation a (j + 1) : ℝ≥0∞) ∂ν ≤
      (1 + ((m - 1 : ℕ) : ℝ≥0∞) * c) * ∫⁻ a in G, (redPopulation a j : ℝ≥0∞) ∂ν := by
  refine (setLIntegral_redPopulation_succ_le ν G j).trans ?_
  calc _ ≤ ∫⁻ a in G, (redPopulation a j : ℝ≥0∞) ∂ν + ((m - 1 : ℕ) : ℝ≥0∞) *
        ∑ u ∈ wordsOfLength m j, c * ν ({a | Red a u} ∩ G) := by
        gcongr with u hu
        exact hv u hu
    _ = _ := by
      rw [← Finset.mul_sum, ← setLIntegral_redPopulation]
      ring

/-! ## Row estimates -/

private theorem divisionKernel_le_ofReal (F : LocalLimitFamily m h f) {q j k r : ℕ} {b : ℝ}
    (hb : (divisionKernel F q j k {y | r ≤ childPositiveCount y}).toReal ≤ b) :
    divisionKernel F q j k {y | r ≤ childPositiveCount y} ≤ ENNReal.ofReal b :=
  (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (ENNReal.toReal_nonneg.trans hb)).mpr hb

/-- At a red vertex `u` of depth `j`, under the exact root conditioning, the conditional
probability of at least `r` red children on an event of `𝓕_j` is at most any bound `b` on the
kernel at the masses `1 ≤ k' ≤ K + j` which the vertex can carry. -/
theorem rootConditioned_vertex_le (F : LocalLimitFamily m h f) {q : ℕ} {Y : PMF ℕ} {p : ℝ}
    (hY : initLaw Y p = F.init q) (K : ℕ) {j : ℕ} (hjH : j < ⌊F.scale q * h⌋₊)
    {u : Word} (hu : u ∈ wordsOfLength m j) {G : Set (Leaves m ⌊F.scale q * h⌋₊)}
    (hG : DepthDetermined m ⌊F.scale q * h⌋₊ j G) (r : ℕ) (b : ℝ≥0∞)
    (hb : ∀ k', 1 ≤ k' → k' ≤ K + j →
      divisionKernel F q j k' {y | r ≤ childPositiveCount y} ≤ b) :
    rootConditioned m ⌊F.scale q * h⌋₊ Y p K
        ({a | Red a u ∧ r ≤ (posSlots a u).card} ∩ G) ≤
      b * rootConditioned m ⌊F.scale q * h⌋₊ Y p K ({a | Red a u} ∩ G) := by
  obtain ⟨hl, hlt⟩ := mem_wordsOfLength.mp hu
  have hd : u.length < ⌊F.scale q * h⌋₊ := by omega
  have hlegal : LegalVertex m ⌊F.scale q * h⌋₊ u := ⟨hd.le, hlt⟩
  have hm : 1 ≤ m := le_trans (by norm_num) F.two_le
  have hset : {a | Red a u ∧ r ≤ (posSlots a u).card} ∩ G =
      ({a | Red a u} ∩ G) ∩ vertexChildMasses u ⁻¹' {y | r ≤ childPositiveCount y} := by
    ext a
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨⟨hr, h2⟩, hg⟩
      exact ⟨⟨hr, hg⟩, by rwa [← posSlots_card_eq_childPositiveCount hr hd]⟩
    · rintro ⟨⟨hr, hg⟩, h2⟩
      exact ⟨⟨hr, by rwa [posSlots_card_eq_childPositiveCount hr hd]⟩, hg⟩
  rw [hset]
  refine cond_childTest_le hm Y p hlegal hd _ _ ?_ _ b ?_
  · apply DepthDetermined.factorsThrough hm hlegal
    rw [hl]
    exact (depthDetermined_rootEvent j (· = K)).inter ((depthDetermined_red hl.le).inter hG)
  · rintro a ⟨ha0, hr, -⟩
    have ha0' : vertexMass a [] = K := ha0
    have hmass := vertexMass_le_root_add_length_of_red u hr
    rw [hl, childKernel_eq_divisionKernel F hY]
    apply hb
    · exact Red.vertexMass_pos hr
    · omega

private theorem root_eventually_le (F : LocalLimitFamily m h f) {x : ℝ} {k : ℕ → ℕ}
    (hk : Tendsto (fun q => (k q : ℝ) / F.scale q) atTop (𝓝 x)) :
    ∀ᶠ q in atTop, 0 < F.scale q ∧ (k q : ℝ) ≤ (|x| + 1) * F.scale q := by
  filter_upwards [F.tendsto_scale.eventually (eventually_gt_atTop 0),
    hk.eventually_lt_const (show x < |x| + 1 by linarith [le_abs_self x])] with q hN hq
  exact ⟨hN, ((div_lt_iff₀ hN).mp hq).le⟩

private theorem grid_of_mass_le {N T x : ℝ} (hN : 0 < N) (hT0 : 0 ≤ T) {K j k' : ℕ}
    (hK : (K : ℝ) ≤ (|x| + 1) * N) (hj : j < ⌊N * T⌋₊) (hk1 : 1 ≤ k') (hk : k' ≤ K + j) :
    DivisionGrid N T (|x| + 1 + T) j k' := by
  refine ⟨hj, hk1, ?_⟩
  have hjN : (j : ℝ) ≤ N * T :=
    (by exact_mod_cast hj.le : (j : ℝ) ≤ ⌊N * T⌋₊).trans (Nat.floor_le (mul_nonneg hN.le hT0))
  have hk' : (k' : ℝ) ≤ K + j := by exact_mod_cast hk
  nlinarith

/-- **Item 11 (`one_step_population_expectation`).** Under exact root conditioning with
`k_N / N → x`, for every event `G ∈ 𝓕_j` with `j < j_T`,
`E[Z_{N,j+1}; G] ≤ (1 + C/N) E[Z_{N,j}; G]`, i.e. `E[Z_{N,j+1} | 𝓕_j] ≤ (1 + C/N) Z_{N,j}`.
The constant absorbs `E[J - 1 | k] ≤ (m - 1) σ_j(k)`. -/
theorem one_step_population_expectation (F : LocalLimitFamily m h f) {T x : ℝ}
    (hT : T < h) (hT0 : 0 ≤ T) {k : ℕ → ℕ}
    (hk : Tendsto (fun q => (k q : ℝ) / F.scale q) atTop (𝓝 x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in atTop, ∀ (Y : PMF ℕ) (p : ℝ), initLaw Y p = F.init q →
      ∀ j < ⌊F.scale q * T⌋₊, ∀ G : Set (Leaves m ⌊F.scale q * h⌋₊),
        DepthDetermined m ⌊F.scale q * h⌋₊ j G →
        ∫⁻ a in G, (redPopulation a (j + 1) : ℝ≥0∞)
            ∂rootConditioned m ⌊F.scale q * h⌋₊ Y p (k q) ≤
          ENNReal.ofReal (1 + C / F.scale q) *
            ∫⁻ a in G, (redPopulation a j : ℝ≥0∞)
              ∂rootConditioned m ⌊F.scale q * h⌋₊ Y p (k q) := by
  have hR : 0 ≤ |x| + 1 + T := by have := abs_nonneg x; linarith
  obtain ⟨C₀, hC₀, hσ⟩ := uniform_sigma_small_and_log_product F hT hT0 hR
  have hm1 : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := F.two_le; omega)
  refine ⟨((m - 1 : ℕ) : ℝ) * C₀, mul_pos hm1 hC₀, ?_⟩
  filter_upwards [hσ, root_eventually_le F hk] with q hq hroot Y p hY j hj G hG
  obtain ⟨hN, hσq, -⟩ := hq
  have hjH : j < ⌊F.scale q * h⌋₊ :=
    hj.trans_le (Nat.floor_mono (mul_le_mul_of_nonneg_left hT.le hN.le))
  have hc : ENNReal.ofReal (1 + ((m - 1 : ℕ) : ℝ) * C₀ / F.scale q) =
      1 + ((m - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (C₀ / F.scale q) := by
    rw [mul_div_assoc, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [hc]
  apply setLIntegral_redPopulation_succ_le_of_vertex
  intro u hu
  refine rootConditioned_vertex_le F hY (k q) hjH hu hG 2 _ fun k' hk1 hk2 => ?_
  apply divisionKernel_le_ofReal
  exact (hσq j k' (grid_of_mass_le hN hT0 hroot.2 hj hk1 hk2)).2.1

/-- The iterated population bound in `ℝ≥0∞`, with the exponential bound on the factor. -/
theorem population_lintegral_bound (F : LocalLimitFamily m h f) {T x : ℝ}
    (hT : T < h) (hT0 : 0 ≤ T) {k : ℕ → ℕ}
    (hk : Tendsto (fun q => (k q : ℝ) / F.scale q) atTop (𝓝 x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in atTop, 0 < F.scale q ∧
      ∀ (Y : PMF ℕ) (p : ℝ), initLaw Y p = F.init q → ∀ j ≤ ⌊F.scale q * T⌋₊,
        ∫⁻ a, (redPopulation a j : ℝ≥0∞) ∂rootConditioned m ⌊F.scale q * h⌋₊ Y p (k q) ≤
          ENNReal.ofReal ((1 + C / F.scale q) ^ j) ∧
        (1 + C / F.scale q) ^ j ≤ Real.exp (C * T) := by
  obtain ⟨C, hC, hstep⟩ := one_step_population_expectation F hT hT0 hk
  refine ⟨C, hC, ?_⟩
  filter_upwards [hstep, F.tendsto_scale.eventually (eventually_gt_atTop 0)] with q hq hN
  refine ⟨hN, fun Y p hY => ?_⟩
  have hexp : ∀ j ≤ ⌊F.scale q * T⌋₊, (1 + C / F.scale q) ^ j ≤ Real.exp (C * T) := by
    intro j hj
    have hjN : (j : ℝ) ≤ F.scale q * T :=
      (by exact_mod_cast hj : (j : ℝ) ≤ ⌊F.scale q * T⌋₊).trans
        (Nat.floor_le (mul_nonneg hN.le hT0))
    calc (1 + C / F.scale q) ^ j ≤ Real.exp (C / F.scale q) ^ j :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (C / F.scale q)]) j
      _ = Real.exp (j * (C / F.scale q)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (C * T) := by
          apply Real.exp_le_exp.mpr
          rw [mul_div_assoc', div_le_iff₀ hN]
          nlinarith
  have hint : ∀ j, j ≤ ⌊F.scale q * T⌋₊ →
      ∫⁻ a, (redPopulation a j : ℝ≥0∞) ∂rootConditioned m ⌊F.scale q * h⌋₊ Y p (k q) ≤
        ENNReal.ofReal (1 + C / F.scale q) ^ j := by
    intro j
    induction j with
    | zero =>
      intro _
      calc ∫⁻ a, (redPopulation a 0 : ℝ≥0∞) ∂rootConditioned m ⌊F.scale q * h⌋₊ Y p (k q)
          ≤ ∫⁻ _a, 1 ∂rootConditioned m ⌊F.scale q * h⌋₊ Y p (k q) :=
            lintegral_mono fun a => by
              show (redPopulation a 0 : ℝ≥0∞) ≤ 1
              exact_mod_cast redPopulation_zero_le a
        _ = rootConditioned m ⌊F.scale q * h⌋₊ Y p (k q) Set.univ := lintegral_one
        _ ≤ 1 := MeasureTheory.prob_le_one
        _ = _ := (pow_zero _).symm
    | succ j ih =>
      intro hj
      have h1 := hq Y p hY j (by omega) Set.univ depthDetermined_univ
      rw [setLIntegral_univ, setLIntegral_univ] at h1
      calc _ ≤ _ := h1
        _ ≤ ENNReal.ofReal (1 + C / F.scale q) * ENNReal.ofReal (1 + C / F.scale q) ^ j := by
          gcongr
          exact ih (by omega)
        _ = _ := (pow_succ' _ _).symm
  intro j hj
  refine ⟨?_, hexp j hj⟩
  rw [ENNReal.ofReal_pow (by positivity)]
  exact hint j hj

/-- **Item 12 (`eq:tree-population`).** Under exact root conditioning with `k_N / N → x`,
`E Z_{N,j} ≤ (1 + C/N)^j ≤ e^{CT}` for `j ≤ j_T`, and
`P(max_{j ≤ j_T} Z_{N,j} > L) ≤ e^{CT} / L` for every `L > 0`. -/
theorem population_expectation_and_maximum (F : LocalLimitFamily m h f) {T x : ℝ}
    (hT : T < h) (hT0 : 0 ≤ T) {k : ℕ → ℕ}
    (hk : Tendsto (fun q => (k q : ℝ) / F.scale q) atTop (𝓝 x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in atTop, ∀ (Y : PMF ℕ) (p : ℝ), initLaw Y p = F.init q →
      (∀ j ≤ ⌊F.scale q * T⌋₊,
        ∫ a, (redPopulation a j : ℝ) ∂rootConditioned m ⌊F.scale q * h⌋₊ Y p (k q) ≤
          (1 + C / F.scale q) ^ j ∧ (1 + C / F.scale q) ^ j ≤ Real.exp (C * T)) ∧
      ∀ L : ℝ, 0 < L →
        (rootConditioned m ⌊F.scale q * h⌋₊ Y p (k q)
          {a | ∃ j ≤ ⌊F.scale q * T⌋₊, L < (redPopulation a j : ℝ)}).toReal ≤
            Real.exp (C * T) / L := by
  obtain ⟨C, hC, hb⟩ := population_lintegral_bound F hT hT0 hk
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb] with q hq Y p hY
  obtain ⟨hN, hq⟩ := hq
  have hq := hq Y p hY
  have hjTH : ⌊F.scale q * T⌋₊ ≤ ⌊F.scale q * h⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left hT.le hN.le)
  refine ⟨fun j hj => ⟨?_, (hq j hj).2⟩, fun L hL => ?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun a => Nat.cast_nonneg _)
      (measurable_of_countable _).aestronglyMeasurable]
    simp only [ENNReal.ofReal_natCast]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hq j hj).1
  · generalize hjT : ⌊F.scale q * T⌋₊ = jT at hq hjTH ⊢
    have hsub : {a : Leaves m ⌊F.scale q * h⌋₊ | ∃ j ≤ jT, L < (redPopulation a j : ℝ)} ⊆
        {a | ENNReal.ofReal L ≤ (redPopulation a jT : ℝ≥0∞)} := by
      rintro a ⟨j, hj, hL'⟩
      have hmono : redPopulation a j ≤ redPopulation a jT := by
        have := redPopulation_mono a (j := j) (jT - j) (by omega)
        rwa [Nat.add_sub_cancel' hj] at this
      show ENNReal.ofReal L ≤ (redPopulation a jT : ℝ≥0∞)
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (hL'.le.trans (by exact_mod_cast hmono))
    have hL0 : ENNReal.ofReal L ≠ 0 := (ENNReal.ofReal_pos.mpr hL).ne'
    have hmk := meas_ge_le_lintegral_div (μ := rootConditioned m ⌊F.scale q * h⌋₊ Y p (k q))
      (f := fun a => (redPopulation a jT : ℝ≥0∞)) (measurable_of_countable _).aemeasurable
      hL0 ENNReal.ofReal_ne_top
    apply ENNReal.toReal_le_of_le_ofReal (div_nonneg (Real.exp_pos _).le hL.le)
    calc _ ≤ rootConditioned m ⌊F.scale q * h⌋₊ Y p (k q)
          {a | ENNReal.ofReal L ≤ (redPopulation a jT : ℝ≥0∞)} := measure_mono hsub
      _ ≤ (∫⁻ a, (redPopulation a jT : ℝ≥0∞)
            ∂rootConditioned m ⌊F.scale q * h⌋₊ Y p (k q)) / ENNReal.ofReal L := hmk
      _ ≤ ENNReal.ofReal (Real.exp (C * T)) / ENNReal.ofReal L := by
          apply ENNReal.div_le_div_right
          exact (hq jT le_rfl).1.trans (ENNReal.ofReal_le_ofReal (hq jT le_rfl).2)
      _ = ENNReal.ofReal (Real.exp (C * T) / L) := (ENNReal.ofReal_div_of_pos hL).symm

/-- **Item 13.** Under exact root conditioning with `k_N / N → x`, the probability of a
division into three or more daughters at a depth below `j_T` is `O(1/N)`. -/
theorem no_high_arity_before_T (F : LocalLimitFamily m h f) {T x : ℝ}
    (hT : T < h) (hT0 : 0 ≤ T) {k : ℕ → ℕ}
    (hk : Tendsto (fun q => (k q : ℝ) / F.scale q) atTop (𝓝 x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in atTop, ∀ (Y : PMF ℕ) (p : ℝ), initLaw Y p = F.init q →
      (rootConditioned m ⌊F.scale q * h⌋₊ Y p (k q)
        {a | ∃ u : Word, u.length < ⌊F.scale q * T⌋₊ ∧ Red a u ∧
          3 ≤ (posSlots a u).card}).toReal ≤ C / F.scale q := by
  have hR : 0 ≤ |x| + 1 + T := by have := abs_nonneg x; linarith
  obtain ⟨a₀, C₁, ha₀, hC₁, hrates⟩ := division_rates_and_three_given_multi F hT hT0 hR
  obtain ⟨C, hC, hpop⟩ := population_lintegral_bound F hT hT0 hk
  have hK0 : 0 ≤ T * C₁ * (|x| + 1 + T) ^ 2 * Real.exp (C * T) :=
    mul_nonneg (mul_nonneg (mul_nonneg hT0 hC₁.le) (sq_nonneg _)) (Real.exp_pos _).le
  refine ⟨T * C₁ * (|x| + 1 + T) ^ 2 * Real.exp (C * T) + 1, by linarith, ?_⟩
  filter_upwards [hrates, hpop, root_eventually_le F hk] with q hq hb hroot Y p hY
  obtain ⟨hN, hb⟩ := hb
  have hb := hb Y p hY
  have hjTH : ⌊F.scale q * T⌋₊ ≤ ⌊F.scale q * h⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left hT.le hN.le)
  have hβ : 0 ≤ C₁ * (|x| + 1 + T) ^ 2 / F.scale q ^ 2 := by positivity
  have hvert : ∀ j < ⌊F.scale q * T⌋₊, ∀ u ∈ wordsOfLength m j,
      rootConditioned m ⌊F.scale q * h⌋₊ Y p (k q)
          ({a | Red a u ∧ 3 ≤ (posSlots a u).card} ∩ Set.univ) ≤
        ENNReal.ofReal (C₁ * (|x| + 1 + T) ^ 2 / F.scale q ^ 2) *
          rootConditioned m ⌊F.scale q * h⌋₊ Y p (k q) ({a | Red a u} ∩ Set.univ) := by
    intro j hj u hu
    refine rootConditioned_vertex_le F hY (k q) (hj.trans_le hjTH) hu depthDetermined_univ 3 _
      fun k' hk1 hk2 => ?_
    apply divisionKernel_le_ofReal
    have hgrid := grid_of_mass_le hN hT0 hroot.2 hj hk1 hk2
    have hhigh := (hq j k' hgrid).2.2.1
    have hk'R : (k' : ℝ) ≤ (|x| + 1 + T) * F.scale q := hgrid.2.2
    calc (divisionKernel F q j k' {y | 3 ≤ childPositiveCount y}).toReal =
          divisionHigher F q j k' := rfl
      _ ≤ C₁ * (k' : ℝ) ^ 2 / F.scale q ^ 4 := hhigh
      _ ≤ C₁ * ((|x| + 1 + T) * F.scale q) ^ 2 / F.scale q ^ 4 := by gcongr
      _ = C₁ * (|x| + 1 + T) ^ 2 / F.scale q ^ 2 := by
          rw [div_eq_div_iff (by positivity) (by positivity)]
          ring
  have hsub : {a : Leaves m ⌊F.scale q * h⌋₊ | ∃ u : Word, u.length < ⌊F.scale q * T⌋₊ ∧
      Red a u ∧ 3 ≤ (posSlots a u).card} ⊆
      ⋃ j ∈ Finset.range ⌊F.scale q * T⌋₊, ⋃ u ∈ wordsOfLength m j,
        ({a | Red a u ∧ 3 ≤ (posSlots a u).card} ∩ Set.univ) := by
    rintro a ⟨u, hlen, hr, h3⟩
    simp only [Set.mem_iUnion]
    exact ⟨u.length, Finset.mem_range.mpr hlen, u, mem_wordsOfLength.mpr ⟨rfl, hr.2.1⟩,
      ⟨hr, h3⟩, Set.mem_univ _⟩
  apply ENNReal.toReal_le_of_le_ofReal (div_nonneg (by linarith) hN.le)
  calc _ ≤ _ := measure_mono hsub
    _ ≤ ∑ j ∈ Finset.range ⌊F.scale q * T⌋₊, rootConditioned m ⌊F.scale q * h⌋₊ Y p (k q)
          (⋃ u ∈ wordsOfLength m j, ({a | Red a u ∧ 3 ≤ (posSlots a u).card} ∩ Set.univ)) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.range ⌊F.scale q * T⌋₊, ∑ u ∈ wordsOfLength m j,
          rootConditioned m ⌊F.scale q * h⌋₊ Y p (k q)
            ({a | Red a u ∧ 3 ≤ (posSlots a u).card} ∩ Set.univ) :=
        Finset.sum_le_sum fun j _ => measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.range ⌊F.scale q * T⌋₊, ∑ u ∈ wordsOfLength m j,
          ENNReal.ofReal (C₁ * (|x| + 1 + T) ^ 2 / F.scale q ^ 2) *
            rootConditioned m ⌊F.scale q * h⌋₊ Y p (k q) ({a | Red a u} ∩ Set.univ) := by
        gcongr with j hj u hu
        exact hvert j (Finset.mem_range.mp hj) u hu
    _ = ∑ j ∈ Finset.range ⌊F.scale q * T⌋₊,
          ENNReal.ofReal (C₁ * (|x| + 1 + T) ^ 2 / F.scale q ^ 2) *
            ∫⁻ a, (redPopulation a j : ℝ≥0∞) ∂rootConditioned m ⌊F.scale q * h⌋₊ Y p (k q) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, ← setLIntegral_redPopulation, setLIntegral_univ]
    _ ≤ ∑ j ∈ Finset.range ⌊F.scale q * T⌋₊,
          ENNReal.ofReal (C₁ * (|x| + 1 + T) ^ 2 / F.scale q ^ 2) *
            ENNReal.ofReal (Real.exp (C * T)) := by
        gcongr with j hj
        have hj' := (Finset.mem_range.mp hj).le
        exact (hb j hj').1.trans (ENNReal.ofReal_le_ofReal (hb j hj').2)
    _ = ENNReal.ofReal ((⌊F.scale q * T⌋₊ : ℝ) *
          (C₁ * (|x| + 1 + T) ^ 2 / F.scale q ^ 2 * Real.exp (C * T))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_mul hβ]
    _ ≤ ENNReal.ofReal ((T * C₁ * (|x| + 1 + T) ^ 2 * Real.exp (C * T) + 1) / F.scale q) := by
        apply ENNReal.ofReal_le_ofReal
        have hjN : (⌊F.scale q * T⌋₊ : ℝ) ≤ F.scale q * T :=
          Nat.floor_le (mul_nonneg hN.le hT0)
        have hE : 0 ≤ C₁ * (|x| + 1 + T) ^ 2 * Real.exp (C * T) := by positivity
        calc (⌊F.scale q * T⌋₊ : ℝ) * (C₁ * (|x| + 1 + T) ^ 2 / F.scale q ^ 2 *
              Real.exp (C * T))
            = (⌊F.scale q * T⌋₊ : ℝ) * (C₁ * (|x| + 1 + T) ^ 2 * Real.exp (C * T)) /
                F.scale q ^ 2 := by ring
          _ ≤ (F.scale q * T) * (C₁ * (|x| + 1 + T) ^ 2 * Real.exp (C * T)) /
                F.scale q ^ 2 := by gcongr
          _ = T * C₁ * (|x| + 1 + T) ^ 2 * Real.exp (C * T) / F.scale q := by
              rw [div_eq_div_iff (by positivity) (by positivity)]
              ring
          _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hN.le

/-- The expected excess number of positive children, `E[J - 1 | k] ≤ (m - 1) σ_j(k)`: the
finitely many higher arities are absorbed into the factor `m - 1`. -/
theorem divisionKernel_excess_le (F : LocalLimitFamily m h f) (q j k : ℕ) :
    ∫⁻ y, ((childPositiveCount y - 1 : ℕ) : ℝ≥0∞) ∂divisionKernel F q j k ≤
      ((m - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (divisionSigma F q j k) := by
  have hpt : ∀ y : Fin m → ℕ, ((childPositiveCount y - 1 : ℕ) : ℝ≥0∞) ≤
      ((m - 1 : ℕ) : ℝ≥0∞) *
        ({y | 2 ≤ childPositiveCount y} : Set (Fin m → ℕ)).indicator 1 y := by
    intro y
    have hc := childPositiveCount_le y
    by_cases h2 : 2 ≤ childPositiveCount y
    · have hle : ((childPositiveCount y - 1 : ℕ) : ℝ≥0∞) ≤ ((m - 1 : ℕ) : ℝ≥0∞) := by
        exact_mod_cast (by omega : childPositiveCount y - 1 ≤ m - 1)
      simpa [Set.indicator_apply, h2] using hle
    · have h0 : childPositiveCount y - 1 = 0 := by omega
      simp [h0]
  calc _ ≤ ∫⁻ y, ((m - 1 : ℕ) : ℝ≥0∞) *
        ({y | 2 ≤ childPositiveCount y} : Set (Fin m → ℕ)).indicator 1 y
          ∂divisionKernel F q j k := lintegral_mono hpt
    _ = ((m - 1 : ℕ) : ℝ≥0∞) * divisionKernel F q j k {y | 2 ≤ childPositiveCount y} := by
        rw [lintegral_const_mul _ (measurable_of_countable _),
          lintegral_indicator_one (Set.to_countable _).measurableSet]
    _ = _ := by rw [divisionSigma, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-! ## Unary survival along the actual root chain -/

private theorem cond_unary_eq_one_sub {P : Measure (Fin m → ℕ)} [IsFiniteMeasure P] {k : ℕ}
    (hk : 0 < k) (hne : cond P {y | childArrayRoot y = k} ≠ 0) :
    (cond P {y | childArrayRoot y = k} {y | childPositiveCount y = 1}).toReal =
      1 - (cond P {y | childArrayRoot y = k} {y | 2 ≤ childPositiveCount y}).toReal := by
  have hE : P {y | childArrayRoot y = k} ≠ 0 := fun h0 => hne (cond_eq_zero_of_meas_eq_zero h0)
  have := cond_isProbabilityMeasure (μ := P) hE
  have h0 : cond P {y | childArrayRoot y = k} {y | childPositiveCount y = 0} = 0 := by
    rw [cond_apply' (Set.to_countable _).measurableSet]
    have hempty : {y : Fin m → ℕ | childArrayRoot y = k} ∩ {y | childPositiveCount y = 0} = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hroot hcount
      have hzero : ∀ i, y i = 0 := by
        intro i
        by_contra hi
        have hmem : i ∈ Finset.univ.filter (fun i => 0 < y i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hi⟩
        rw [childPositiveCount, Finset.card_eq_zero] at hcount
        rw [hcount] at hmem
        simp at hmem
      have hr : childArrayRoot y = 0 := by simp [childArrayRoot, childArraySum, hzero]
      omega
    rw [hempty, measure_empty, mul_zero]
  have hcompl : {y : Fin m → ℕ | 2 ≤ childPositiveCount y}ᶜ =
      {y | childPositiveCount y = 1} ∪ {y | childPositiveCount y = 0} := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro hy
      omega
    · intro hy
      omega
  have hdisj : Disjoint {y : Fin m → ℕ | childPositiveCount y = 1}
      {y | childPositiveCount y = 0} :=
    Set.disjoint_left.mpr fun y h1 h0 => by
      simp only [Set.mem_ofPred_eq] at h1 h0
      omega
  have h1 : cond P {y | childArrayRoot y = k} {y | childPositiveCount y = 1} =
      1 - cond P {y | childArrayRoot y = k} {y | 2 ≤ childPositiveCount y} := by
    rw [← prob_compl_eq_one_sub (Set.to_countable _).measurableSet, hcompl,
      measure_union hdisj (Set.to_countable _).measurableSet, h0, add_zero]
  rw [h1, ENNReal.toReal_sub_of_le MeasureTheory.prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_one]

/-- For a positive parent mass and a nondegenerate kernel, the no-division probability is
`1 - σ_j(k)`. -/
theorem divisionKernel_unary_toReal (F : LocalLimitFamily m h f) {q j k : ℕ} (hk : 0 < k)
    (hne : divisionKernel F q j k ≠ 0) :
    (divisionKernel F q j k {y | childPositiveCount y = 1}).toReal =
      1 - divisionSigma F q j k :=
  cond_unary_eq_one_sub (P := Measure.pi fun _ : Fin m =>
    (recursionLaw m (F.init q) (remainingHeight h (F.scale q) j)).toMeasure) hk hne

private theorem root_mass_pos (F : LocalLimitFamily m h f) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ q in atTop, ∀ (Y : PMF ℕ) (p : ℝ), initLaw Y p = F.init q → ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) ≤ R * F.scale q →
      leafLaw m ⌊F.scale q * h⌋₊ Y p {a | vertexMass a [] = k} ≠ 0 := by
  have hh := F.h_pos
  obtain ⟨a, A, ha, -, hc⟩ :=
    scaled_coefficients_bilateral_bounds F (half_pos hh) (by linarith) hR
  filter_upwards [hc, F.tendsto_scale.eventually (eventually_ge_atTop (2 / h))] with
    q hq hN Y p hY k hk hkR
  have hN0 : 0 < F.scale q := lt_of_lt_of_le (by positivity) hN
  have hNh : 2 ≤ F.scale q * h := by rwa [div_le_iff₀ hh] at hN
  have hfloor : h / 2 * F.scale q ≤ (⌊F.scale q * h⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (F.scale q * h)
    nlinarith
  obtain ⟨-, hcoef⟩ := hq _ hfloor le_rfl
  have hpos := (hcoef k hk hkR).1
  have hrc : 0 < recursionCoeff m (F.init q) ⌊F.scale q * h⌋₊ k := by
    have hmul : 0 < F.scale q ^ 2 * recursionCoeff m (F.init q) ⌊F.scale q * h⌋₊ k :=
      ha.trans_le hpos
    exact pos_of_mul_pos_right hmul (by positivity)
  intro h0
  have hm : 1 ≤ m := le_trans (by norm_num) F.two_le
  have hreal := discrete_root_mass_probability m ⌊F.scale q * h⌋₊ hm Y p k
  have hzero : prob m Y p ⌊F.scale q * h⌋₊ k = 0 := by
    rw [← hreal]
    exact (congrArg ENNReal.toReal h0).trans ENNReal.toReal_zero
  have hprob : (recursionLaw m (F.init q) ⌊F.scale q * h⌋₊ k).toReal =
      prob m Y p ⌊F.scale q * h⌋₊ k := by
    rw [← hY]
    rfl
  have hcoef0 : recursionCoeff m (F.init q) ⌊F.scale q * h⌋₊ k = 0 := by
    rw [recursionCoeff, hprob, hzero, mul_zero]
  linarith

/-- **Item 14 (`unary_survival_exact_product`).** For the actual root chain, started from root
mass `k`, the probability of remaining unary through depth `j - 1` is the finite product
`S^N_{0,k}(j) = ∏_{i < j} (1 - σ_i(k + i))`, uniformly over grid paths. The first statement is
the unnormalized identity, the second the root-conditioned probability. -/
theorem unary_survival_exact_product (F : LocalLimitFamily m h f) {T R : ℝ}
    (hT : T < h) (hT0 : 0 ≤ T) (hR : 0 ≤ R) :
    ∀ᶠ q in atTop, ∀ (Y : PMF ℕ) (p : ℝ), initLaw Y p = F.init q →
      ∀ k j : ℕ, UnaryDivisionGrid (F.scale q) T R 0 k j →
        leafLaw m ⌊F.scale q * h⌋₊ Y p (unaryReach k j) =
          leafLaw m ⌊F.scale q * h⌋₊ Y p {a | vertexMass a [] = k} *
            ENNReal.ofReal (unarySurvivalProduct F q 0 k j) ∧
        (rootConditioned m ⌊F.scale q * h⌋₊ Y p k (unaryReach k j)).toReal =
          unarySurvivalProduct F q 0 k j := by
  obtain ⟨a, C, ha, -, hrates⟩ := division_rates_and_three_given_multi F hT hT0 hR
  filter_upwards [hrates, root_mass_pos F hR, F.tendsto_scale.eventually (eventually_gt_atTop 0)]
    with q hq hroot hN Y p hY k j hg
  obtain ⟨-, hjT, hk1, hkR⟩ := hg
  have hm : 1 ≤ m := le_trans (by norm_num) F.two_le
  have hjH : j ≤ ⌊F.scale q * h⌋₊ :=
    hjT.trans (Nat.floor_mono (mul_le_mul_of_nonneg_left hT.le hN.le))
  have hstep : ∀ i ∈ Finset.range j,
      unaryStepProbability m ⌊F.scale q * h⌋₊ Y p k i =
        ENNReal.ofReal (1 - divisionSigma F q i (k + i)) ∧
      0 ≤ 1 - divisionSigma F q i (k + i) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hgrid : DivisionGrid (F.scale q) T R i (k + i) := by
      refine ⟨hi'.trans_le hjT, by omega, le_trans ?_ hkR⟩
      exact_mod_cast (by omega : k + i ≤ k + j - 0)
    have hne : divisionKernel F q i (k + i) ≠ 0 := by
      intro h0
      have hc := (hq i (k + i) hgrid).1
      have hcount : divisionCount F q i (k + i) 2 = 0 := by simp [divisionCount, h0]
      have hki : (0 : ℝ) < ((k + i : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + i)
      have hpos : 0 < a * ((k + i : ℕ) : ℝ) / F.scale q ^ 2 :=
        div_pos (mul_pos ha hki) (by positivity)
      linarith
    have hu := divisionKernel_unary_toReal F (by omega : 0 < k + i) hne
    refine ⟨?_, by rw [← hu]; exact ENNReal.toReal_nonneg⟩
    rw [unaryStepProbability_eq_divisionKernel F hY, ← hu,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hprod : ∏ i ∈ Finset.range j, unaryStepProbability m ⌊F.scale q * h⌋₊ Y p k i =
      ENNReal.ofReal (unarySurvivalProduct F q 0 k j) := by
    rw [Finset.prod_congr rfl fun i hi => (hstep i hi).1,
      ← ENNReal.ofReal_prod_of_nonneg fun i hi => (hstep i hi).2]
    congr 1
    rw [unarySurvivalProduct, Finset.range_eq_Ico]
    simp only [Nat.sub_zero]
  have hnn : 0 ≤ unarySurvivalProduct F q 0 k j := by
    unfold unarySurvivalProduct
    refine Finset.prod_nonneg fun i hi => ?_
    have := (hstep i (Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)).2
    simpa using this
  have hunnorm := discrete_unary_chain_ordered_probability hm Y p k j hjH
  rw [unaryReach_zero (by omega : 0 < k), hprod] at hunnorm
  refine ⟨hunnorm, ?_⟩
  have hne := hroot Y p hY k hk1
    (le_trans (by exact_mod_cast (by omega : k ≤ k + j - 0)) hkR)
  change (cond (leafLaw m ⌊F.scale q * h⌋₊ Y p) {a | vertexMass a [] = k}
    (unaryReach k j)).toReal = _
  rw [discrete_unary_chain_cond_probability hm Y p k j (by omega) hjH hne, hprod,
    ENNReal.toReal_ofReal hnn]

/-- The actual root-chain survival probability converges uniformly to the continuum survival
function, including the empty product. -/
theorem unary_survival_actual_limit (F : LocalLimitFamily m h f) {T R ε : ℝ}
    (hT : T < h) (hT0 : 0 ≤ T) (hR : 0 ≤ R) (hε : 0 < ε) :
    ∀ᶠ q in atTop, ∀ (Y : PMF ℕ) (p : ℝ), initLaw Y p = F.init q →
      ∀ k j : ℕ, UnaryDivisionGrid (F.scale q) T R 0 k j →
        |(rootConditioned m ⌊F.scale q * h⌋₊ Y p k (unaryReach k j)).toReal -
          TransferProfile.survival h f 0 (k / F.scale q) (j / F.scale q)| ≤ ε := by
  filter_upwards [unary_survival_exact_product F hT hT0 hR,
    unary_survival_riemann_limit F hT hT0 hR hε] with q hex hlim Y p hY k j hg
  rw [(hex Y p hY k j hg).2]
  have := hlim 0 k j hg
  rwa [Nat.cast_zero, zero_div] at this

/-! ## Unary survival of a cell started at an arbitrary vertex -/

theorem _root_.DerridaRetaux.LocalLimitFamily.one_le (F : LocalLimitFamily m h f) : 1 ≤ m :=
  le_trans (by norm_num) F.two_le

private theorem index_lt_pow_of_legal {m : ℕ} :
    ∀ (u : Word), (∀ i ∈ u, i < m) → index m u < m ^ u.length
  | [], _ => by simp [index]
  | i :: u, hu => by
    have hi := hu i (by simp)
    have ht := index_lt_pow_of_legal u (fun j hj => hu j (by simp [hj]))
    simp only [index, List.length_cons, pow_succ]
    calc
      index m u * m + i < index m u * m + m := Nat.add_lt_add_left hi _
      _ = (index m u + 1) * m := by rw [Nat.succ_mul]
      _ ≤ m ^ u.length * m := Nat.mul_le_mul_right _ ht

private theorem index_append_eq (m : ℕ) (u v : Word) :
    index m (u ++ v) = index m v * m ^ u.length + index m u := by
  induction u with
  | nil => simp [index]
  | cons i u ih => simp only [List.cons_append, index, List.length_cons, pow_succ, ih]; ring

/-- Every leaf slot of a descendant's block lies in the block of its ancestor. -/
theorem vertexLeafSlot_of_suffix {m H : ℕ} (hm : 1 ≤ m) {u v : Word}
    (hu : LegalVertex m H u) (hv : LegalVertex m H v) (huv : u <:+ v)
    (z : Fin (H - v.length) → Fin m) :
    ∃ w : Fin (H - u.length) → Fin m, vertexLeafSlot hm hu w = vertexLeafSlot hm hv z := by
  obtain ⟨t, rfl⟩ := huv
  have htlegal : ∀ i ∈ t, i < m := fun i hi => hv.2 i (List.mem_append_left _ hi)
  have hH : H - u.length = t.length + (H - (t ++ u).length) := by
    have := hv.1
    simp only [List.length_append] at this ⊢
    omega
  obtain ⟨c, hc⟩ : ∃ c, c = index m t * m ^ (H - (t ++ u).length) + leafCode m _ z :=
    ⟨_, rfl⟩
  have hclt : c < m ^ (H - u.length) := by
    have hz := leafCode_lt m hm _ z
    have ht := index_lt_pow_of_legal t htlegal
    rw [hH, pow_add, hc]
    calc index m t * m ^ (H - (t ++ u).length) + leafCode m _ z
        < index m t * m ^ (H - (t ++ u).length) + m ^ (H - (t ++ u).length) :=
          Nat.add_lt_add_left hz _
      _ = (index m t + 1) * m ^ (H - (t ++ u).length) := by ring
      _ ≤ m ^ t.length * m ^ (H - (t ++ u).length) := Nat.mul_le_mul_right _ ht
  let w := (leafIndexEquiv m (H - u.length) hm).symm ⟨c, hclt⟩
  have hw : leafCode m (H - u.length) w = c :=
    congrArg Fin.val ((leafIndexEquiv m (H - u.length) hm).apply_symm_apply ⟨c, hclt⟩)
  refine ⟨w, Fin.ext ?_⟩
  change index m u * m ^ (H - u.length) + leafCode m (H - u.length) w =
    index m (t ++ u) * m ^ (H - (t ++ u).length) + leafCode m (H - (t ++ u).length) z
  rw [hw, hc, index_append_eq, hH, pow_add]
  ring

/-- The information visible at a descendant determines the information visible at an ancestor. -/
theorem visible_eq_of_suffix {m H : ℕ} (hm : 1 ≤ m) {u v : Word}
    (hu : LegalVertex m H u) (hv : LegalVertex m H v) (huv : u <:+ v) {a b : Leaves m H}
    (hab : (singletonFrontier hv).visible hm a = (singletonFrontier hv).visible hm b) :
    (singletonFrontier hu).visible hm a = (singletonFrontier hu).visible hm b := by
  have hmass : vertexMass a u = vertexMass b u :=
    (singletonFrontier hv).mass_factors_through_visible hm hu
      (fun _ hs => hs.eq_of_length (le_antisymm hs.sublist.length_le huv.sublist.length_le)) hab
  have hext : ∀ s : (singletonFrontier hu).Exterior hm, a s.val = b s.val := by
    intro s
    have hs' : s.val ∉ Set.range ((singletonFrontier hv).blockSlots hm) := by
      rintro ⟨⟨i, z⟩, hz⟩
      obtain ⟨w, hw⟩ := vertexLeafSlot_of_suffix hm hu hv huv z
      exact s.property ⟨⟨(), w⟩, hw.trans hz⟩
    have h2 := congrArg (fun x => x.2 ⟨s.val, hs'⟩) hab
    simpa [LeafFrontier.visible] using h2
  unfold LeafFrontier.visible
  refine Prod.ext (funext fun _ => hmass) (funext fun s => ?_)
  show ((singletonFrontier hu).split hm a).2 s = ((singletonFrontier hu).split hm b).2 s
  rw [LeafFrontier.split_exterior, LeafFrontier.split_exterior]
  exact hext s

/-- A history visible at an ancestor is visible at each of its legal descendants. -/
theorem factorsThrough_visible_of_suffix {m H : ℕ} (hm : 1 ≤ m) {u v : Word}
    (hu : LegalVertex m H u) (hv : LegalVertex m H v) (huv : u <:+ v) {γ : Sort*}
    {g : Leaves m H → γ} (hg : g.FactorsThrough ((singletonFrontier hu).visible hm)) :
    g.FactorsThrough ((singletonFrontier hv).visible hm) :=
  fun _ _ hab => hg (visible_eq_of_suffix hm hu hv huv hab)

private theorem factorsThrough_inter {α β : Type*} {S T : Set α} {g : α → β}
    (hS : (fun a => a ∈ S).FactorsThrough g) (hT : (fun a => a ∈ T).FactorsThrough g) :
    (fun a => a ∈ S ∩ T).FactorsThrough g := fun a b hab => by
  have h1 : (a ∈ S) = (b ∈ S) := hS hab
  have h2 : (a ∈ T) = (b ∈ T) := hT hab
  show (a ∈ S ∧ a ∈ T) = (b ∈ S ∧ b ∈ T)
  rw [h1, h2]

theorem depthDetermined_mass {m H j : ℕ} {z : Word} (hz : LegalVertex m H z)
    (hzj : z.length ≤ j) (P : ℕ → Prop) : DepthDetermined m H j {a | P (vertexMass a z)} := by
  intro a b hab
  have he : vertexMass a z = vertexMass b z := hab z hz hzj
  simp only [Set.mem_ofPred_eq, he]

/-- The unary chain started at `u` reaches `v`: `v` is red and every vertex from `u` to the
parent of `v` has exactly one red child. -/
def UnaryPathFrom {m H : ℕ} (a : Leaves m H) (u v : Word) : Prop :=
  u <:+ v ∧ Red a v ∧ ∀ w : Word, u <:+ w → w <:+ v → w ≠ v → (posSlots a w).card = 1

/-- The unary chain from `u` remains unary for `d` further depths and reaches `v`. -/
def unaryFromSlice {m H : ℕ} (u : Word) (d : ℕ) (v : Word) : Set (Leaves m H) :=
  {a | v.length = u.length + d ∧ UnaryPathFrom a u v}

/-- The cell started at `u` remains unary through depth `u.length + d`, i.e. it has not divided
at the depths `u.length, …, u.length + d - 1`. -/
def unaryFrom {m H : ℕ} (u : Word) (d : ℕ) : Set (Leaves m H) :=
  ⋃ v : Word, unaryFromSlice u d v

theorem unaryPathFrom_self {m H : ℕ} {a : Leaves m H} {u : Word} (hu : Red a u) :
    UnaryPathFrom a u u :=
  ⟨List.suffix_refl u, hu, fun _ h1 h2 hne =>
    (hne (h2.eq_of_length (le_antisymm h2.sublist.length_le h1.sublist.length_le))).elim⟩

theorem unaryPathFrom_cons {m H : ℕ} {a : Leaves m H} {u v : Word} {i : ℕ}
    (hlen : u.length < (i :: v).length) :
    UnaryPathFrom a u (i :: v) ↔
      Red a (i :: v) ∧ UnaryPathFrom a u v ∧ (posSlots a v).card = 1 := by
  have hne : u ≠ i :: v := fun h => by simp [h] at hlen
  have hv : v <:+ i :: v := List.suffix_cons i v
  have hvne : v ≠ i :: v := fun h => by simpa using congrArg List.length h
  constructor
  · rintro ⟨hs, hred, hone⟩
    have huv : u <:+ v := (List.suffix_cons_iff.mp hs).resolve_left hne
    refine ⟨hred, ⟨huv, Red.of_suffix hv hred, fun w h1 h2 hw => ?_⟩, hone v huv hv hvne⟩
    refine hone w h1 (h2.trans hv) fun h => ?_
    have := h2.sublist.length_le
    rw [h] at this
    simp at this
  · rintro ⟨hred, ⟨huv, _, hone⟩, hv1⟩
    refine ⟨huv.trans hv, hred, fun w h1 h2 hw => ?_⟩
    rcases List.suffix_cons_iff.mp h2 with h | h
    · exact (hw h).elim
    · by_cases hwv : w = v
      · rw [hwv]
        exact hv1
      · exact hone w h1 h hwv

/-- Along a unary chain the mass grows by one per depth. -/
theorem unaryPathFrom_mass {m H : ℕ} {a : Leaves m H} {u : Word} :
    ∀ (v : Word), UnaryPathFrom a u v →
      vertexMass a v = vertexMass a u + (v.length - u.length)
  | [], hp => by
    have hu := List.suffix_nil.mp hp.1
    subst hu
    simp
  | i :: v, hp => by
    by_cases he : u = i :: v
    · subst he
      simp
    · have hlen : u.length < (i :: v).length := by
        rcases hp.1.sublist.length_le.lt_or_eq with h | h
        · exact h
        · exact (he (hp.1.eq_of_length h)).elim
      obtain ⟨hred, hpv, hone⟩ := (unaryPathFrom_cons hlen).mp hp
      have hd : v.length < H := by
        have := hred.1
        simp only [List.length_cons] at this
        omega
      have hi : i < m := hred.2.1 i (by simp)
      have h1 : vertexMass a (i :: v) = vertexMass a v + 1 :=
        unary_child_mass hpv.2.1 hd ⟨i, hi⟩ hred hone
      have h2 := unaryPathFrom_mass v hpv
      have hlen' := hpv.1.sublist.length_le
      simp only [List.length_cons] at hlen ⊢
      omega

/-- A unary chain has at most one vertex at each depth. -/
theorem unaryPathFrom_unique {m H : ℕ} {a : Leaves m H} {u : Word} :
    ∀ (v v' : Word), UnaryPathFrom a u v → UnaryPathFrom a u v' → v.length = v'.length →
      v = v'
  | [], v', _, _, hl => by
    cases v' with
    | nil => rfl
    | cons _ _ => simp at hl
  | _ :: _, [], _, _, hl => by simp at hl
  | i :: w, i' :: w', hp, hp', hl => by
    rcases hp.1.sublist.length_le.lt_or_eq with hlt | heq
    · have hlt' : u.length < (i' :: w').length := lt_of_lt_of_eq hlt hl
      obtain ⟨hr, hw, h1⟩ := (unaryPathFrom_cons hlt).mp hp
      obtain ⟨hr', hw', -⟩ := (unaryPathFrom_cons hlt').mp hp'
      have htail : w = w' := unaryPathFrom_unique w w' hw hw' (by simpa using hl)
      subst htail
      have hi : i ∈ posSlots a w := mem_posSlots_iff.mpr ⟨hr.2.1 i (by simp), hr⟩
      have hi' : i' ∈ posSlots a w := mem_posSlots_iff.mpr ⟨hr'.2.1 i' (by simp), hr'⟩
      rw [Finset.card_le_one.mp h1.le i hi i' hi']
    · have hv : u = i :: w := hp.1.eq_of_length heq
      have hv' : u = i' :: w' := hp'.1.eq_of_length (heq.trans hl)
      rw [← hv, ← hv']

theorem depthDetermined_unaryPathFrom {m H : ℕ} {u v : Word} :
    DepthDetermined m H v.length {a | UnaryPathFrom a u v} := by
  have key : ∀ a b : Leaves m H, (∀ z : Word, LegalVertex m H z → z.length ≤ v.length →
      vertexMass a z = vertexMass b z) → UnaryPathFrom a u v → UnaryPathFrom b u v := by
    rintro a b hab ⟨hs, hred, hone⟩
    have hredb : ∀ z : Word, z.length ≤ v.length → (Red a z ↔ Red b z) := fun z hz =>
      depthDetermined_red hz a b hab
    refine ⟨hs, (hredb v le_rfl).mp hred, fun w h1 h2 hw => ?_⟩
    have hlt : w.length < v.length :=
      lt_of_le_of_ne h2.sublist.length_le (fun h => hw (h2.eq_of_length h))
    have hslots : posSlots a w = posSlots b w := by
      ext i
      simp only [mem_posSlots_iff]
      exact and_congr_right fun _ => hredb (i :: w) (by simp only [List.length_cons]; omega)
    rw [← hslots]
    exact hone w h1 h2 hw
  intro a b hab
  exact ⟨key a b hab, key b a fun z hz hl => (hab z hz hl).symm⟩

/-- One more unary step of a cell started at `u`, given any history visible at `u` and the
starting mass: the factor is the no-division probability at the current depth and mass. -/
theorem unaryFrom_measure_succ {m H : ℕ} (hm : 1 ≤ m) (Y : PMF ℕ) (p : ℝ) {u : Word}
    (hu : LegalVertex m H u) (hist : Set (Leaves m H))
    (hvis : (fun a => a ∈ hist).FactorsThrough ((singletonFrontier hu).visible hm))
    (k₀ d : ℕ) (hd : u.length + d < H) :
    leafLaw m H Y p (hist ∩ {a | vertexMass a u = k₀} ∩ unaryFrom u (d + 1)) =
      leafLaw m H Y p (hist ∩ {a | vertexMass a u = k₀} ∩ unaryFrom u d) *
        childKernel m H Y p (u.length + d) (k₀ + d) {y | childPositiveCount y = 1} := by
  obtain ⟨B, hB⟩ : ∃ B : Set (Leaves m H), B = hist ∩ {a | vertexMass a u = k₀} := ⟨_, rfl⟩
  rw [← hB]
  have hdisj : Pairwise (Function.onFun Disjoint
      fun v : Word => B ∩ unaryFromSlice (m := m) (H := H) u d v) := by
    intro v v' hvv'
    refine Set.disjoint_left.mpr fun a ha ha' => hvv' ?_
    exact unaryPathFrom_unique v v' ha.2.2 ha'.2.2 (ha.2.1.trans ha'.2.1.symm)
  have hsub : unaryFrom (m := m) (H := H) u (d + 1) ⊆ unaryFrom u d := by
    intro a ha
    obtain ⟨v, hvl, hp⟩ := Set.mem_iUnion.mp ha
    cases v with
    | nil => simp at hvl
    | cons i w =>
      have hlt : u.length < (i :: w).length := by
        simp only [List.length_cons] at hvl ⊢
        omega
      obtain ⟨-, hw, -⟩ := (unaryPathFrom_cons hlt).mp hp
      exact Set.mem_iUnion.mpr ⟨w, by simp only [List.length_cons] at hvl; omega, hw⟩
  have hcover : B ∩ unaryFrom u (d + 1) =
      ⋃ v, B ∩ unaryFromSlice u d v ∩ unaryFrom u (d + 1) := by
    ext a
    simp only [Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨hBa, hU⟩
      obtain ⟨v, hv⟩ := Set.mem_iUnion.mp (hsub hU)
      exact ⟨v, ⟨hBa, hv⟩, hU⟩
    · rintro ⟨v, ⟨hBa, -⟩, hU⟩
      exact ⟨hBa, hU⟩
  have hstep (v : Word) : leafLaw m H Y p (B ∩ unaryFromSlice u d v ∩ unaryFrom u (d + 1)) =
      leafLaw m H Y p (B ∩ unaryFromSlice u d v) *
        childKernel m H Y p (u.length + d) (k₀ + d) {y | childPositiveCount y = 1} := by
    by_cases h0 : leafLaw m H Y p (B ∩ unaryFromSlice u d v) = 0
    · rw [h0, zero_mul]
      exact measure_mono_null Set.inter_subset_left h0
    · obtain ⟨a₀, ha₀⟩ := nonempty_of_measure_ne_zero h0
      have hvl : v.length = u.length + d := ha₀.2.1
      have hpath : UnaryPathFrom a₀ u v := ha₀.2.2
      have hv : LegalVertex m H v := ⟨hpath.2.1.1, hpath.2.1.2.1⟩
      have hdv : v.length < H := by omega
      have hvis' : (fun a => a ∈ B ∩ unaryFromSlice u d v).FactorsThrough
          ((singletonFrontier hv).visible hm) := by
        rw [hB]
        refine factorsThrough_inter (factorsThrough_inter
          (factorsThrough_visible_of_suffix hm hu hv hpath.1 hvis) ?_) ?_
        · exact DepthDetermined.factorsThrough hm hv
            (depthDetermined_mass hu hpath.1.sublist.length_le (· = k₀))
        · exact DepthDetermined.factorsThrough hm hv fun a b hab =>
            and_congr Iff.rfl (depthDetermined_unaryPathFrom (u := u) (v := v) a b hab)
      have hmass : ∀ a ∈ B ∩ unaryFromSlice u d v, vertexMass a v = k₀ + d := by
        intro a ha
        rw [hB] at ha
        have h1 : vertexMass a u = k₀ := ha.1.2
        have h2 := unaryPathFrom_mass v ha.2.2
        have h3 : v.length = u.length + d := ha.2.1
        omega
      have hslice_eq : B ∩ unaryFromSlice u d v ∩ {a | vertexMass a v = k₀ + d} =
          B ∩ unaryFromSlice u d v := by
        ext a
        exact ⟨fun h => h.1, fun h => ⟨h, hmass a h⟩⟩
      have hne : leafLaw m H Y p
          (B ∩ unaryFromSlice u d v ∩ {a | vertexMass a v = k₀ + d}) ≠ 0 := by
        rwa [hslice_eq]
      have hc := vertexChildMasses_cond_on_visible hm Y p hv hdv (k₀ + d) _ hvis' hne
        {y | childPositiveCount y = 1}
      rw [hslice_eq] at hc
      have hκ : childKernel m H Y p (u.length + d) (k₀ + d) {y | childPositiveCount y = 1} =
          cond (leafLaw m H Y p) (B ∩ unaryFromSlice u d v)
            (vertexChildMasses v ⁻¹' {y | childPositiveCount y = 1}) := by
        rw [hc, ← hvl]
      have htest : B ∩ unaryFromSlice u d v ∩ unaryFrom u (d + 1) =
          (B ∩ unaryFromSlice u d v) ∩
            vertexChildMasses v ⁻¹' {y | childPositiveCount y = 1} := by
        ext a
        constructor
        · rintro ⟨ha, hU⟩
          refine ⟨ha, ?_⟩
          obtain ⟨v', hv'l, hp'⟩ := Set.mem_iUnion.mp hU
          cases v' with
          | nil => simp at hv'l
          | cons i w =>
            have hlt : u.length < (i :: w).length := by
              simp only [List.length_cons] at hv'l ⊢
              omega
            obtain ⟨-, hw, hone⟩ := (unaryPathFrom_cons hlt).mp hp'
            have hwv : w = v := unaryPathFrom_unique w v hw ha.2.2 (by
              simp only [List.length_cons] at hv'l
              omega)
            have hone' : (posSlots a v).card = 1 := hwv ▸ hone
            show childPositiveCount (vertexChildMasses v a) = 1
            rw [← posSlots_card_eq_childPositiveCount ha.2.2.2.1 hdv]
            exact hone'
        · rintro ⟨ha, hc1⟩
          refine ⟨ha, ?_⟩
          have hcard : (posSlots a v).card = 1 := by
            rw [posSlots_card_eq_childPositiveCount ha.2.2.2.1 hdv]
            exact hc1
          obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
          have him : i ∈ posSlots a v := by
            rw [hi]
            exact Finset.mem_singleton_self i
          have hri := (mem_posSlots_iff.mp him).2
          have hlt : u.length < (i :: v).length := by
            simp only [List.length_cons]
            omega
          exact Set.mem_iUnion.mpr ⟨i :: v, by simp only [List.length_cons]; omega,
            (unaryPathFrom_cons hlt).mpr ⟨hri, ha.2.2, hcard⟩⟩
      rw [htest, hκ, cond_apply' (Set.to_countable _).measurableSet, ← mul_assoc,
        ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul]
  have hdisj' : Pairwise (Function.onFun Disjoint
      fun v : Word => B ∩ unaryFromSlice (m := m) (H := H) u d v ∩ unaryFrom u (d + 1)) :=
    fun v v' hvv' => (hdisj hvv').mono Set.inter_subset_left Set.inter_subset_left
  calc leafLaw m H Y p (B ∩ unaryFrom u (d + 1))
      = ∑' v : Word, leafLaw m H Y p (B ∩ unaryFromSlice u d v ∩ unaryFrom u (d + 1)) := by
        rw [hcover, measure_iUnion hdisj' fun _ => (Set.to_countable _).measurableSet]
    _ = ∑' v : Word, leafLaw m H Y p (B ∩ unaryFromSlice u d v) *
          childKernel m H Y p (u.length + d) (k₀ + d) {y | childPositiveCount y = 1} :=
        tsum_congr hstep
    _ = (∑' v : Word, leafLaw m H Y p (B ∩ unaryFromSlice u d v)) *
          childKernel m H Y p (u.length + d) (k₀ + d) {y | childPositiveCount y = 1} :=
        ENNReal.tsum_mul_right
    _ = _ := by
        rw [← measure_iUnion hdisj fun _ => (Set.to_countable _).measurableSet,
          ← Set.inter_iUnion]
        rfl

/-- **Adaptive unary-chain factorization at an arbitrary cell start.** Given any history
visible at `u` (for instance the preceding cell generations, the root event, and the event that
`u` starts a cell) on which `u` is red, and its mass `k₀`, the probability that the chain from
`u` stays unary for `d` depths is the ordered product of the one-vertex no-division kernels
along the deterministic mass path `k₀ + i`. -/
theorem unaryFrom_measure {m H : ℕ} (hm : 1 ≤ m) (Y : PMF ℕ) (p : ℝ) {u : Word}
    (hu : LegalVertex m H u) (hist : Set (Leaves m H))
    (hvis : (fun a => a ∈ hist).FactorsThrough ((singletonFrontier hu).visible hm))
    (hred : ∀ a ∈ hist, Red a u) (k₀ d : ℕ) (hd : u.length + d ≤ H) :
    leafLaw m H Y p (hist ∩ {a | vertexMass a u = k₀} ∩ unaryFrom u d) =
      leafLaw m H Y p (hist ∩ {a | vertexMass a u = k₀}) *
        ∏ i ∈ Finset.range d,
          childKernel m H Y p (u.length + i) (k₀ + i) {y | childPositiveCount y = 1} := by
  induction d with
  | zero =>
    rw [Finset.prod_range_zero, mul_one]
    congr 1
    ext a
    constructor
    · exact fun h => h.1
    · intro h
      exact ⟨h, Set.mem_iUnion.mpr ⟨u, by simp, unaryPathFrom_self (hred a h.1)⟩⟩
  | succ d ih =>
    rw [unaryFrom_measure_succ hm Y p hu hist hvis k₀ d (by omega), ih (by omega),
      Finset.prod_range_succ, mul_assoc]

private theorem divisionKernel_ne_zero_of_lower {F : LocalLimitFamily m h f} {q j k : ℕ}
    {a : ℝ} (ha : 0 < a) (hk : 0 < k) (hN : 0 < F.scale q)
    (hlow : a * k / F.scale q ^ 2 ≤ divisionCount F q j k 2) :
    divisionKernel F q j k ≠ 0 := by
  intro h0
  have hcount : divisionCount F q j k 2 = 0 := by simp [divisionCount, h0]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hpos : 0 < a * (k : ℝ) / F.scale q ^ 2 := div_pos (mul_pos ha hk') (by positivity)
  linarith

/-- **Item 14 at an arbitrary cell start.** For a cell born at a legal vertex `u` of depth
`j₀ = u.length` with mass `k₀`, given any history visible at `u` on which `u` is red, the
probability of remaining unary through depth `j - 1` is `S^N_{j₀,k₀}(j)`, uniformly over grid
paths. -/
theorem cell_unary_survival_exact_product (F : LocalLimitFamily m h f) {T R : ℝ}
    (hT : T < h) (hT0 : 0 ≤ T) (hR : 0 ≤ R) :
    ∀ᶠ q in atTop, ∀ (Y : PMF ℕ) (p : ℝ), initLaw Y p = F.init q →
      ∀ (u : Word) (hu : LegalVertex m ⌊F.scale q * h⌋₊ u)
        (hist : Set (Leaves m ⌊F.scale q * h⌋₊)),
        (fun a => a ∈ hist).FactorsThrough ((singletonFrontier hu).visible F.one_le) →
        (∀ a ∈ hist, Red a u) →
        ∀ k₀ j : ℕ, UnaryDivisionGrid (F.scale q) T R u.length k₀ j →
          leafLaw m ⌊F.scale q * h⌋₊ Y p
              (hist ∩ {a | vertexMass a u = k₀} ∩ unaryFrom u (j - u.length)) =
            leafLaw m ⌊F.scale q * h⌋₊ Y p (hist ∩ {a | vertexMass a u = k₀}) *
              ENNReal.ofReal (unarySurvivalProduct F q u.length k₀ j) := by
  obtain ⟨a, C, ha, -, hrates⟩ := division_rates_and_three_given_multi F hT hT0 hR
  filter_upwards [hrates, F.tendsto_scale.eventually (eventually_gt_atTop 0)] with
    q hq hN Y p hY u hu hist hvis hred k₀ j hg
  obtain ⟨hj₀, hjT, hk1, hkR⟩ := hg
  have hjH : j ≤ ⌊F.scale q * h⌋₊ :=
    hjT.trans (Nat.floor_mono (mul_le_mul_of_nonneg_left hT.le hN.le))
  rw [unaryFrom_measure F.one_le Y p hu hist hvis hred k₀ (j - u.length) (by omega)]
  congr 1
  have hstep : ∀ i ∈ Finset.range (j - u.length),
      childKernel m ⌊F.scale q * h⌋₊ Y p (u.length + i) (k₀ + i)
          {y | childPositiveCount y = 1} =
        ENNReal.ofReal (1 - divisionSigma F q (u.length + i) (k₀ + i)) ∧
      0 ≤ 1 - divisionSigma F q (u.length + i) (k₀ + i) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hgrid : DivisionGrid (F.scale q) T R (u.length + i) (k₀ + i) := by
      refine ⟨by omega, by omega, le_trans ?_ hkR⟩
      exact_mod_cast (by omega : k₀ + i ≤ k₀ + j - u.length)
    have hne := divisionKernel_ne_zero_of_lower ha (by omega) hN (hq _ _ hgrid).1
    have hu' := divisionKernel_unary_toReal F (by omega : 0 < k₀ + i) hne
    refine ⟨?_, by rw [← hu']; exact ENNReal.toReal_nonneg⟩
    rw [childKernel_eq_divisionKernel F hY, ← hu', ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [Finset.prod_congr rfl fun i hi => (hstep i hi).1,
    ← ENNReal.ofReal_prod_of_nonneg fun i hi => (hstep i hi).2, unarySurvivalProduct,
    Finset.prod_Ico_eq_prod_range]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [show k₀ + (u.length + i) - u.length = k₀ + i by omega]

/-- The conditional form of `cell_unary_survival_exact_product`, and its uniform convergence to
the continuum survival function `S_{j₀/N, k₀/N}(j/N)` (`lem:tree-survival`). -/
theorem cell_unary_survival_limit (F : LocalLimitFamily m h f) {T R ε : ℝ}
    (hT : T < h) (hT0 : 0 ≤ T) (hR : 0 ≤ R) (hε : 0 < ε) :
    ∀ᶠ q in atTop, ∀ (Y : PMF ℕ) (p : ℝ), initLaw Y p = F.init q →
      ∀ (u : Word) (hu : LegalVertex m ⌊F.scale q * h⌋₊ u)
        (hist : Set (Leaves m ⌊F.scale q * h⌋₊)),
        (fun a => a ∈ hist).FactorsThrough ((singletonFrontier hu).visible F.one_le) →
        (∀ a ∈ hist, Red a u) →
        ∀ k₀ j : ℕ, UnaryDivisionGrid (F.scale q) T R u.length k₀ j →
          leafLaw m ⌊F.scale q * h⌋₊ Y p (hist ∩ {a | vertexMass a u = k₀}) ≠ 0 →
          (cond (leafLaw m ⌊F.scale q * h⌋₊ Y p) (hist ∩ {a | vertexMass a u = k₀})
              (unaryFrom u (j - u.length))).toReal = unarySurvivalProduct F q u.length k₀ j ∧
          |(cond (leafLaw m ⌊F.scale q * h⌋₊ Y p) (hist ∩ {a | vertexMass a u = k₀})
              (unaryFrom u (j - u.length))).toReal -
            TransferProfile.survival h f (u.length / F.scale q) (k₀ / F.scale q)
              (j / F.scale q)| ≤ ε := by
  obtain ⟨C, -, hsmall⟩ := uniform_sigma_small_and_log_product F hT hT0 hR
  filter_upwards [cell_unary_survival_exact_product F hT hT0 hR,
    unary_survival_riemann_limit F hT hT0 hR hε, hsmall] with
    q hex hlim hpos Y p hY u hu hist hvis hred k₀ j hg hne
  have hnn := (hpos.2.2 u.length k₀ j hg).1.le
  have hexact : (cond (leafLaw m ⌊F.scale q * h⌋₊ Y p) (hist ∩ {a | vertexMass a u = k₀})
      (unaryFrom u (j - u.length))).toReal = unarySurvivalProduct F q u.length k₀ j := by
    rw [cond_apply' (Set.to_countable _).measurableSet,
      hex Y p hY u hu hist hvis hred k₀ j hg, ← mul_assoc,
      ENNReal.inv_mul_cancel hne (measure_ne_top _ _), one_mul, ENNReal.toReal_ofReal hnn]
  exact ⟨hexact, hexact ▸ hlim u.length k₀ j hg⟩

/-- Information visible at a frontier is visible at each of its vertices. -/
theorem LeafFrontier.factorsThrough_singleton {m H : ℕ} {ι : Type*} (G : LeafFrontier m H ι)
    (hm : 1 ≤ m) (i₀ : ι) {γ : Sort*} {g : Leaves m H → γ}
    (hg : g.FactorsThrough (G.visible hm)) :
    g.FactorsThrough ((singletonFrontier (G.legal i₀)).visible hm) := by
  intro a b hab
  apply hg
  have hmass : ∀ i, vertexMass a (G.word i) = vertexMass b (G.word i) := by
    intro i
    apply (singletonFrontier (G.legal i₀)).mass_factors_through_visible hm (G.legal i) _ hab
    intro _ hs
    by_cases hi : i = i₀
    · show G.word i₀ = G.word i
      rw [hi]
    · exact (G.incomparable (Ne.symm hi) hs).elim
  have hext : ∀ s : G.Exterior hm, a s.val = b s.val := by
    intro s
    have hs' : s.val ∉ Set.range ((singletonFrontier (G.legal i₀)).blockSlots hm) := by
      rintro ⟨⟨_, w⟩, hw⟩
      exact s.property ⟨⟨i₀, w⟩, hw⟩
    have h2 := congrArg (fun x => x.2 ⟨s.val, hs'⟩) hab
    simpa [LeafFrontier.visible] using h2
  unfold LeafFrontier.visible
  refine Prod.ext (funext hmass) (funext fun s => ?_)
  show (G.split hm a).2 s = (G.split hm b).2 s
  rw [LeafFrontier.split_exterior, LeafFrontier.split_exterior]
  exact hext s

/-- The roots of the current cell generation are red on its history. -/
theorem red_of_mem_cellGenerationHistory {m H : ℕ} {ι : Type*} (G : LeafFrontier m H ι)
    {g : ℕ} {N : ℝ} {previous : Cells} {event : ℕ → Prop} (i₀ : ι) :
    ∀ a ∈ cellGenerationHistory G g N previous event, Red a (G.word i₀) := by
  intro a ha
  have hmem : G.word i₀ ∈ CellGenerationRoots a g := ha.1 ▸ ⟨i₀, rfl⟩
  exact hmem.1.1

/-- `cell_unary_survival_exact_product` for the root of a cell in the current generation, given
the locations of the generation, the preceding cell table and the root event. -/
theorem cellGeneration_unary_survival_exact_product (F : LocalLimitFamily m h f) {T R : ℝ}
    (hT : T < h) (hT0 : 0 ≤ T) (hR : 0 ≤ R) :
    ∀ᶠ q in atTop, ∀ (Y : PMF ℕ) (p : ℝ), initLaw Y p = F.init q →
      ∀ {ι : Type*} (G : LeafFrontier m ⌊F.scale q * h⌋₊ ι) (g : ℕ) (N : ℝ)
        (previous : Cells) (event : ℕ → Prop) (i₀ : ι) (k₀ j : ℕ),
        UnaryDivisionGrid (F.scale q) T R (G.word i₀).length k₀ j →
        leafLaw m ⌊F.scale q * h⌋₊ Y p
            (cellGenerationHistory G g N previous event ∩
              {a | vertexMass a (G.word i₀) = k₀} ∩
              unaryFrom (G.word i₀) (j - (G.word i₀).length)) =
          leafLaw m ⌊F.scale q * h⌋₊ Y p
              (cellGenerationHistory G g N previous event ∩
                {a | vertexMass a (G.word i₀) = k₀}) *
            ENNReal.ofReal (unarySurvivalProduct F q (G.word i₀).length k₀ j) := by
  filter_upwards [cell_unary_survival_exact_product F hT hT0 hR] with
    q hq Y p hY ι G g N previous event i₀ k₀ j hg
  exact hq Y p hY (G.word i₀) (G.legal i₀) _
    (G.factorsThrough_singleton F.one_le i₀
      (cellGenerationHistory_factors_through_visible G F.one_le g N previous event))
    (red_of_mem_cellGenerationHistory G i₀) k₀ j hg

end DerridaRetaux.Genealogy

end
