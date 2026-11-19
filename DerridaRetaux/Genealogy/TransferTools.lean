module

public import DerridaRetaux.Genealogy.SkeletonOf
public import DerridaRetaux.Genealogy.ClassMetric
public import DerridaRetaux.Genealogy.Population
public import DerridaRetaux.Genealogy.SkeletonPolish
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Deterministic geometry and probability tools for the local-limit transfer. -/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BoundedContinuousFunction

namespace DerridaRetaux.Genealogy

open TransferProfile

/-- The last generation lies in the time range of the coefficient LLT eventually. -/
private theorem eventually_root_height {m : ℕ} {h : ℝ} {f : ℝ → ℝ → ℝ}
    (F : LocalLimitFamily m h f) :
    ∀ᶠ q in atTop, 0 < F.scale q ∧ h / 2 * F.scale q ≤ (⌊F.scale q * h⌋₊ : ℕ) := by
  filter_upwards [F.tendsto_scale.eventually (eventually_ge_atTop (2 / h))] with q hq
  have hN : 0 < F.scale q := (div_pos (by norm_num) F.h_pos).trans_le hq
  have hmul := (div_le_iff₀ F.h_pos).mp hq
  have hfloor := Nat.lt_floor_add_one (F.scale q * h)
  exact ⟨hN, by linarith⟩

/-- Exact-root conditioning has positive mass uniformly over each bounded rescaled mass range. -/
theorem exact_root_positive_on_compact {m : ℕ} {h : ℝ} {f : ℝ → ℝ → ℝ}
    (F : LocalLimitFamily m h f) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᶠ q in atTop, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ R * F.scale q →
      recursionLaw m (F.init q) ⌊F.scale q * h⌋₊ k ≠ 0 := by
  obtain ⟨a, _, ha, _, hb⟩ := scaled_coefficients_bilateral_bounds F
    (η := h / 2) (by linarith [F.h_pos]) (by linarith [F.h_pos]) hR
  filter_upwards [eventually_root_height F, hb] with q hq hb
  intro k hk hkR hzero
  have h := ((hb _ hq.2 le_rfl).2 k hk hkR).1
  simp [scaledCoeff, recursionCoeff, hzero] at h
  exact (not_le_of_gt ha) h

/-- Every deterministic positive root sequence with finite rescaled limit is eventually
a genuine conditioning event. -/
theorem exact_root_eventually_positive {m : ℕ} {h x : ℝ} {f : ℝ → ℝ → ℝ}
    (F : LocalLimitFamily m h f) (k : ℕ → ℕ) (hk : ∀ q, 0 < k q)
    (hlim : Tendsto (fun q => (k q : ℝ) / F.scale q) atTop (𝓝 x)) :
    ∀ᶠ q in atTop, 0 < recursionLaw m (F.init q) ⌊F.scale q * h⌋₊ (k q) := by
  have hR : x < max 0 x + 1 := by linarith [le_max_right 0 x]
  filter_upwards [eventually_root_height F,
    exact_root_positive_on_compact F (R := max 0 x + 1) (by positivity),
    hlim.eventually (gt_mem_nhds hR)] with q hq hpos hbound
  exact pos_iff_ne_zero.mpr (hpos _ (hk q) ((div_le_iff₀ hq.1).mp hbound.le))

/-- The grid cutoff is eventually strictly below the last generation. -/
theorem grid_cut_eventually_lt {N : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    {T h : ℝ} (hT : 0 ≤ T) (hTh : T < h) :
    ∀ᶠ q in atTop, ⌊N q * T⌋₊ < ⌊N q * h⌋₊ := by
  filter_upwards [hN.eventually (eventually_ge_atTop (1 / (h - T)))] with q hq
  have hp := sub_pos.mpr hTh
  have hq' := (div_le_iff₀ hp).mp hq
  have hn : 0 ≤ N q := (div_pos (by norm_num) hp).le.trans hq
  have hfloor := Nat.floor_le (mul_nonneg hn hT)
  have hfloor' := Nat.lt_floor_add_one (N q * h)
  exact_mod_cast (show (⌊N q * T⌋₊ : ℝ) < (⌊N q * h⌋₊ : ℝ) by linarith)

/-- The geometric reconstruction of each finite continuum cut has compact segments and
compact incident graph, and satisfies the four-point and midpoint properties. -/
theorem finite_truncations_are_compact_real_trees {T : ℝ} (S : Skeleton T) :
    IsCompact (univ : Set (continuousRep S).X) ∧
    IsCompact (continuousRep S).graph ∧
    (∀ a b c d : (continuousRep S).X, dist a b + dist c d ≤
      max (dist a c + dist b d) (dist a d + dist b c)) ∧
    (∀ a b : (continuousRep S).X, ∃ z, dist a z = dist a b / 2 ∧ dist z b = dist a b / 2) :=
  ⟨isCompact_univ, (continuousRep S).compact_graph, (continuousRep S).four_point,
    (continuousRep S).midpoints⟩

/-- An isometric rooted cut in a compact tree gives a rooted GH bound from a distance bound
to its image. -/
theorem unmarked_dist_le_of_cut {A B : Rep} {g : B.X → A.X} (hg : Isometry g)
    (hr : g B.root = A.root) {r : ℝ} (hr₀ : 0 ≤ r)
    (hcover : ∀ x : A.X, ∃ y : B.X, dist x (g y) ≤ r) :
    classDist (Quot.mk (Same false) A) (Quot.mk (Same false) B) ≤ r :=
  (classDist_le_commonCost (f := id) isometry_id hg).trans
    ((commonCost_le_iff continuous_id hg.continuous).mpr
      ⟨by simpa [hr] using hr₀, ⟨hcover, fun y => ⟨g y, by simpa using hr₀⟩⟩, by simp⟩)

private theorem exists_isometry_of_dist {P X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : P → X} {g : P → Y} (hf : Function.Surjective f)
    (hd : ∀ p q, dist (g p) (g q) = dist (f p) (f q)) :
    ∃ j : X → Y, Isometry j ∧ ∀ p, j (f p) = g p := by
  let j := g ∘ hf.hasRightInverse.choose
  have hr := hf.hasRightInverse.choose_spec
  refine ⟨j, Isometry.of_dist_eq (fun x y => ?_), fun p => ?_⟩
  · simp only [j, Function.comp_apply, hd, hr x, hr y]
  · apply eq_of_dist_eq_zero
    simp only [j, Function.comp_apply, hd, hr (f p), dist_self]

/-- The discrete rooted GH distance to its grid cutoff is at most the remaining
physical height, itself bounded by the remaining continuum height plus one mesh. -/
theorem discrete_unmarked_truncation_bound {m : ℕ} {h T N : ℝ}
    (hT : 0 ≤ T) (hTh : T ≤ h) (hN : 0 < N)
    {a : Leaves m ⌊N * h⌋₊} (hr : Red a []) :
    let S := discreteSkeletonOf (T := T) hT hN hr
    let U := discreteSkeletonOf (T := h) (hT.trans hTh) hN hr
    classDist (Quot.mk (Same false)
        (discreteRep U (discreteSkeletonOf_data _ _ _) (hT.trans hTh) hN))
      (Quot.mk (Same false) (discreteRep S (discreteSkeletonOf_data _ _ _) hT hN)) ≤
        h - T + 1 / N := by
  dsimp only
  let H := ⌊N * h⌋₊
  let J := ⌊N * T⌋₊
  have hJ : J ≤ H := Nat.floor_mono (mul_le_mul_of_nonneg_left hTh hN.le)
  let S := discreteSkeletonOf (T := T) hT hN hr
  let U := discreteSkeletonOf (T := h) (hT.trans hTh) hN hr
  let hS := discreteSkeletonOf_data hT hN hr
  let hU := discreteSkeletonOf_data (hT.trans hTh) hN hr
  let A := discreteRep U hU (hT.trans hTh) hN
  let B := discreteRep S hS hT hN
  let f : RedEdgePoint N T a → B.X := fun p =>
    Chronology.project (discreteEdgePoint S hS hT hN p)
  let g : RedEdgePoint N h a → A.X := fun p =>
    Chronology.project (discreteEdgePoint U hU (hT.trans hTh) hN p)
  let incl : RedEdgePoint N T a → RedEdgePoint N h a :=
    fun p => ⟨p.val, p.property.1, p.property.2.1.trans hJ, p.property.2.2⟩
  have hf := discrete_chronology_reconstruction S hS hT hN hJ
  have hg := discrete_chronology_reconstruction U hU (hT.trans hTh) hN le_rfl
  obtain ⟨j, hj, hcomm⟩ := exists_isometry_of_dist (f := f) (g := g ∘ incl) hf.1
    (fun p q => (hg.2.1 (incl p) (incl q)).trans (hf.2.1 p q).symm)
  obtain ⟨p, hp, hpr⟩ := discrete_reconstruction_root S hS hT hN hr
  obtain ⟨q, hq, hqr⟩ := discrete_reconstruction_root U hU (hT.trans hTh) hN hr
  have he : incl p = q := Subtype.ext (hp.trans hq.symm)
  have hroot : j B.root = A.root := by
    change f p = B.root at hpr
    change g q = A.root at hqr
    rw [← hpr, hcomm p, Function.comp_apply, he, hqr]
  have hheight : (H : ℝ) / N ≤ h :=
    (div_le_iff₀ hN).mpr (by simpa only [H, mul_comm h N] using Nat.floor_le (mul_nonneg hN.le (hT.trans hTh)))
  have hgap : T - 1 / N ≤ (J : ℝ) / N := by
    apply (le_div_iff₀ hN).mpr
    have ht := Nat.lt_floor_add_one (N * T)
    calc
      (T - 1 / N) * N = T * N - 1 := by field_simp
      _ ≤ (J : ℝ) := by dsimp [J]; linarith [mul_comm N T]
  apply unmarked_dist_le_of_cut hj hroot (show 0 ≤ h - T + 1 / N by positivity)
  intro x
  obtain ⟨p, rfl⟩ := hg.1 x
  by_cases hlen : p.val.1.length ≤ J
  · let z : RedEdgePoint N T a := ⟨p.val, p.property.1, hlen, p.property.2.2⟩
    refine ⟨f z, ?_⟩
    rw [hcomm z]
    change dist (g p) (g (incl z)) ≤ _
    have hz : incl z = p := Subtype.ext rfl
    rw [hz, dist_self]
    positivity
  · let w := p.val.1.drop (p.val.1.length - J)
    have hw : w <:+ p.val.1 := List.drop_suffix _ _
    have hwlen : w.length = J := by simp [w]; omega
    let z : RedEdgePoint N T a := ⟨(w, (J : ℝ) / N), p.property.1.of_suffix hw,
      hwlen.le, ⟨div_le_div_of_nonneg_right (by exact_mod_cast (show w.length - 1 ≤ J by omega))
        hN.le, by rw [hwlen]⟩⟩
    have hanc : commonAncestor p.val.1 w = w := by
      apply (show commonAncestor p.val.1 w <:+ w from
        ((suffix_commonAncestor _ _ _).mp List.suffix_rfl).2).eq_of_length_le
      exact ((suffix_commonAncestor _ _ _).mpr ⟨hw, List.suffix_rfl⟩).length_le
    have hmin : (J : ℝ) / N ≤ p.val.2 := le_trans
      (div_le_div_of_nonneg_right (by exact_mod_cast (show J ≤ p.val.1.length - 1 by omega))
        hN.le) p.property.2.2.1
    have hpmax : p.val.2 ≤ (H : ℝ) / N := p.property.2.2.2.trans
      (div_le_div_of_nonneg_right (by exact_mod_cast p.property.2.1) hN.le)
    refine ⟨f z, ?_⟩
    rw [hcomm z]
    change dist (g p) (g (incl z)) ≤ _
    have hdist := hg.2.1 p (incl z)
    change dist (g p) (g (incl z)) = _ at hdist
    rw [hdist]
    change p.val.2 + (J : ℝ) / N - 2 * min (min p.val.2 ((J : ℝ) / N))
      ((commonAncestor p.val.1 w).length / N) ≤ _
    rw [hanc, hwlen, min_eq_right hmin, min_self]
    linarith

/-- Deterministic full-tree comparison, wherever the finite shapes match and their chronological
endpoints have discrepancy at most the division-time error plus the grid correction. -/
theorem coupled_unmarked_full_bound {C D : Chronology} {o o' : Word → ℝ}
    (hm : C.MarkDomain o) (hm' : D.MarkDomain o')
    {discreteFull limitFull : TreeClass false} {h T N Δ : ℝ}
    (hN : 0 < N) (hΔ : 0 ≤ Δ) (hshape : C.nodes = D.nodes)
    (he : ∀ u ∈ C.nodes, |C.endpoint u - D.endpoint u| ≤ Δ + 1 / N)
    (hd : dist discreteFull (Quot.mk (Same false) (C.rep o hm)) ≤ h - T + 1 / N)
    (hl : dist limitFull (Quot.mk (Same false) (D.rep o' hm')) ≤ h - T) :
    dist discreteFull limitFull ≤ 2 * (h - T) + 2 * Δ + 3 / N := by
  have hcut := Chronology.same_shape_gh (add_nonneg hΔ (by positivity)) hshape he hm hm'
  let c : TreeClass false := Quot.mk (Same false) (C.rep o hm)
  let d : TreeClass false := Quot.mk (Same false) (D.rep o' hm')
  have hcd : dist c d ≤ 2 * (Δ + 1 / N) := hcut
  have hdl : dist d limitFull ≤ h - T := by simpa only [dist_comm d limitFull] using hl
  calc
    dist discreteFull limitFull ≤ dist discreteFull c + dist c limitFull :=
      dist_triangle _ _ _
    _ ≤ (h - T + 1 / N) + (2 * (Δ + 1 / N) + (h - T)) :=
      add_le_add hd ((dist_triangle c d limitFull).trans (add_le_add hcd hdl))
    _ = _ := by ring

/-- Sequential convergence for every deterministic small-root sequence is uniform on a
sufficiently small rescaled root interval. -/
theorem small_root_uniform_test_bound {N : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    {a : ℝ} (test : ℕ → ℕ → ℝ)
    (hlim : ∀ k : ℕ → ℕ, (∀ q, 0 < k q) →
      Tendsto (fun q => (k q : ℝ) / N q) atTop (𝓝 0) →
      Tendsto (fun q => test q (k q)) atTop (𝓝 a)) :
    ∀ ε > 0, ∃ δ > 0, ∀ᶠ q in atTop, ∀ k : ℕ, 0 < k → (k : ℝ) ≤ δ * N q →
      |test q k - a| ≤ ε := by
  classical
  intro ε hε
  by_contra! h
  have hbad (j : ℕ) : ∃ᶠ q in atTop, ∃ k : ℕ,
      0 < k ∧ (k : ℝ) ≤ (1 / ((j : ℝ) + 1)) * N q ∧ ε < |test q k - a| :=
    h _ (by positivity)
  obtain ⟨q, hq, hb⟩ := extraction_forall_of_frequently hbad
  choose k hk hkN hkbad using hb
  let mass (i : ℕ) : ℕ := if hi : ∃ j, q j = i then k hi.choose else 1
  have hmass (j : ℕ) : mass (q j) = k j := by
    have hex : ∃ l, q l = q j := ⟨j, rfl⟩
    simp only [mass, dite_eq_left hex]
    exact congrArg k (hq.injective hex.choose_spec)
  have hpos (i : ℕ) : 0 < mass i := by
    by_cases hi : ∃ j, q j = i
    · simpa [mass, hi] using hk hi.choose
    · simp [mass, hi]
  have hNpos : ∀ᶠ i in atTop, 0 < N i := hN.eventually (eventually_gt_atTop 0)
  have hbase : Tendsto (fun i => 1 / N i) atTop (𝓝 (0 : ℝ)) :=
    by simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hN
  have hseq : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hm : Tendsto (fun i => (mass i : ℝ) / N i) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro d hd
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (hseq.eventually (gt_mem_nhds hd))
    filter_upwards [hNpos, eventually_ge_atTop (q J),
      hbase.eventually (gt_mem_nhds hd)] with i hiN hiJ hiBase
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    by_cases hi : ∃ j, q j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [hmass]
      exact ((div_le_iff₀ hiN).mpr (hkN j)).trans_lt (hJ _ (hq.le_iff_le.mp hiJ))
    · simpa [mass, hi] using hiBase
  have hc := (hlim mass hpos hm).comp hq.tendsto_atTop
  have he := Metric.tendsto_nhds.mp hc ε hε
  obtain ⟨j, hj⟩ := he.exists
  rw [Function.comp_apply, hmass, Real.dist_eq] at hj
  exact (not_lt_of_ge (hkbad j).le) hj

/-- When the two finite skeletons have the same internal vertices, a division-time error
of at most Δ gives a physical endpoint error of at most Δ plus one mesh. -/
theorem discrete_continuum_endpoint_bound {m H : ℕ} {a : Leaves m H} {T N Δ : ℝ}
    (S D : Skeleton T) (hs : S.data = truncate (discreteCells N a) T)
    (hT : 0 ≤ T) (hN : 0 < N) (hΔ : 0 ≤ Δ) (hshape : S.nodes = D.nodes)
    (hd : ∀ u ∈ S.nodes, |(cell S.data u).division.getD T -
      (cell D.data u).division.getD T| ≤ Δ) :
    ∀ u ∈ S.nodes, |(discreteChronology S (discrete_birth_le_upper S hs hT hN) hN).endpoint u -
      (continuousChronology D).endpoint u| ≤ Δ + 1 / N := by
  intro u hu
  change |upper T ⟨S.data, some N⟩ u - (continuousChronology D).endpoint u| ≤ _
  rw [discrete_upper_cases, continuousChronology_endpoint]
  cases he : (cell S.data u).division with
  | none =>
    have hn : (cell D.data u).division = none := by
      cases h : (cell D.data u).division with
      | none => rfl
      | some t =>
        have hm := (D.internal u (hshape ▸ hu)).mp (by simp [h])
        have hc := (S.internal u hu).mpr (hshape.symm ▸ hm)
        simp [he] at hc
    rw [hn]
    simp only [Option.map_none, Option.getD_none]
    have hlo := Nat.lt_floor_add_one (N * T)
    have hhi := Nat.floor_le (mul_nonneg hN.le hT)
    have hleft : (⌊N * T⌋₊ : ℝ) / N ≤ T :=
      (div_le_iff₀ hN).mpr (by linarith [mul_comm N T])
    have hright : T - (⌊N * T⌋₊ : ℝ) / N ≤ 1 / N := by
      rw [sub_div' hN.ne']
      exact (div_le_div_iff_of_pos_right hN).mpr (by linarith [mul_comm N T])
    rw [abs_of_nonpos (sub_nonpos.mpr hleft), neg_sub]
    linarith
  | some s =>
    have herr := hd u hu
    rw [he] at herr
    simp only [Option.getD_some] at herr
    simp only [Option.map_some, Option.getD_some]
    calc
      _ = |(s - (cell D.data u).division.getD T) - 1 / N| := by congr 1; ring
      _ ≤ |s - (cell D.data u).division.getD T| + |1 / N| := abs_sub _ _
      _ ≤ Δ + 1 / N := by rw [abs_of_nonneg (by positivity : 0 ≤ 1 / N)]; gcongr

section DiscreteObservations

open ProbabilityTheory

/-- The class of the red tree, with an arbitrary value on arrays outside the red-root event. -/
def discreteFullClass {m : ℕ} {h N : ℝ} (hh : 0 ≤ h) (hN : 0 < N)
    (fallback : TreeClass false) (a : Leaves m ⌊N * h⌋₊) : TreeClass false := by
  classical
  exact if hr : Red a [] then
    Quot.mk (Same false)
      (discreteRep (discreteSkeletonOf hh hN hr) (discreteSkeletonOf_data hh hN hr) hh hN)
  else fallback

/-- Both grid truncations and the full red tree have compact carriers and compact incident graphs. -/
theorem discrete_truncations_are_compact {m H : ℕ} {T N : ℝ} {a : Leaves m H}
    (hT : 0 ≤ T) (hN : 0 < N) (hr : Red a []) :
    let A := discreteRep (discreteSkeletonOf hT hN hr) (discreteSkeletonOf_data hT hN hr) hT hN
    IsCompact (univ : Set A.X) ∧ IsCompact A.graph :=
  ⟨isCompact_univ, Rep.compact_graph _⟩

/-- Any row conditioned on a positive-root event realizes a Borel law of the full tree. -/
theorem discrete_full_completion_law {m : ℕ} {h N p : ℝ} (Y : PMF ℕ)
    (hh : 0 ≤ h) (hN : 0 < N) (fallback : TreeClass false) (event : ℕ → Prop)
    (he : ∀ k, event k → 0 < k)
    (hc : (Measure.pi fun _ : Fin (m ^ ⌊N * h⌋₊) => (initLaw Y p).toMeasure)
      {a : Leaves m ⌊N * h⌋₊ | event (vertexMass a [])} ≠ 0) :
    letI := borel (TreeClass false)
    ∃ ν : ProbabilityMeasure (TreeClass false),
      LawOf (discrete m Y p N h event) (IsCompletion false h) ν ∧
      ∀ C : Set (TreeClass false), IsClosed C →
        range (discreteFullClass (m := m) hh hN fallback) ⊆ C → ν.toMeasure C = 1 := by
  classical
  let : MeasurableSpace (TreeClass false) := borel _
  let A := discrete m Y p N h event
  let F : A.Ω → TreeClass false := discreteFullClass (m := m) hh hN fallback
  let : Countable A.Ω := inferInstanceAs (Countable (Leaves m ⌊N * h⌋₊))
  let : MeasurableSingletonClass A.Ω := inferInstanceAs (MeasurableSingletonClass (Leaves m ⌊N * h⌋₊))
  have hm : Measurable F := measurable_of_countable _
  let μ := Measure.pi fun _ : Fin (m ^ ⌊N * h⌋₊) => (initLaw Y p).toMeasure
  let : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  have hprob : IsProbabilityMeasure A.measure := cond_isProbabilityMeasure (μ := μ) hc
  have hmap := (Measure.isProbabilityMeasure_map_iff (μ := A.measure) hm.aemeasurable).mpr hprob
  refine ⟨⟨A.measure.map F, hmap⟩, ⟨F, hm.aemeasurable, ?_, rfl⟩, ?_⟩
  · let E : Set (Leaves m ⌊N * h⌋₊) := {a | event (vertexMass a [])}
    have hE : MeasurableSet E := (Set.to_countable E).measurableSet
    change ∀ᵐ a ∂ProbabilityTheory.cond μ E, IsCompletion false h ⟨discreteCells N a, some N⟩ (F a)
    apply Measure.ae_smul_measure
    filter_upwards [ae_restrict_mem hE] with a ha
    have hr : Red a [] := by simpa [Red] using he _ ha
    have hF : F a = Quot.mk (Same false)
        (discreteRep (discreteSkeletonOf hh hN hr) (discreteSkeletonOf_data hh hN hr) hh hN) := by
      unfold F discreteFullClass
      exact dite_eq_left hr
    rw [hF]
    exact discreteSkeletonOf_isCompletion hh hN hr false
  · intro C hC hsubset
    let : BorelSpace (TreeClass false) := ⟨rfl⟩
    change A.measure.map F C = 1
    have hpre : F ⁻¹' C = univ := eq_univ_of_forall (fun ω => hsubset ⟨ω, rfl⟩)
    calc
      _ = A.measure (F ⁻¹' C) := Measure.map_apply hm hC.measurableSet
      _ = A.measure univ := congrArg A.measure hpre
      _ = 1 := hprob.measure_univ

/-- Along the triangular family, the exact-root and survival experiments both have
probability measures for every sufficiently large row. -/
theorem exact_root_and_survival_conditioning {m : ℕ} {h x : ℝ} {f : ℝ → ℝ → ℝ}
    (F : LocalLimitFamily m h f) (k : ℕ → ℕ) (hk : ∀ q, 0 < k q)
    (hlim : Tendsto (fun q => (k q : ℝ) / F.scale q) atTop (𝓝 x)) :
    ∀ᶠ q in atTop,
      IsProbabilityMeasure (discrete m (F.init q) 1 (F.scale q) h (· = k q)).measure ∧
      IsProbabilityMeasure (discrete m (F.init q) 1 (F.scale q) h (0 < ·)).measure := by
  filter_upwards [exact_root_eventually_positive F k hk hlim] with q hq
  let H := ⌊F.scale q * h⌋₊
  have hinit : initLaw (F.init q) 1 = F.init q := by
    ext j
    cases j with
    | zero => simp [initLaw_apply_zero]
    | succ j => simp [initLaw_apply_succ]
  let μ := Measure.pi fun _ : Fin (m ^ H) => (initLaw (F.init q) 1).toMeasure
  let : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  let E : Set (Leaves m H) := {a | vertexMass a [] = k q}
  let S : Set (Leaves m H) := {a | 0 < vertexMass a []}
  have hE : μ E ≠ 0 := by
    have hm := discrete_root_mass_probability m H ((by decide : 1 ≤ 2).trans F.two_le) (F.init q) 1 (k q)
    have hprob : prob m (F.init q) 1 H (k q) =
        (recursionLaw m (F.init q) H (k q)).toReal := by
      rw [prob, ← recursionLaw_initLaw, hinit]
    exact fun he => (ENNReal.toReal_pos hq.ne' (PMF.apply_ne_top _ _)).ne'
      (hprob ▸ (hm.symm.trans (by simp [μ, E, he])))
  have hS : μ S ≠ 0 := (measure_pos_of_superset (fun a ha =>
    show 0 < vertexMass a [] from (show vertexMass a [] = k q from ha) ▸ hk q)
    hE).ne'
  exact ⟨cond_isProbabilityMeasure (μ := μ) hE, cond_isProbabilityMeasure (μ := μ) hS⟩

end DiscreteObservations

section Continuum

variable {h : ℝ} {a : Cells}

/-- The hypotheses on an individual continuum table used in the completion construction. -/
structure LocallyFiniteContinuum (h : ℝ) (a : Cells) : Prop where
  coherent : CellTableCoherent a
  finite_births : ∀ T < h, {u | ∃ v, a u = some v ∧ v.birth ≤ T}.Finite

private theorem continuum_lower_birth (ha : CellTableCoherent a) {u : Word} {v : Cell}
    (hv : a u = some v) :
    lower h ⟨a, none⟩ u = v.birth := by
  cases u with
  | nil =>
    obtain ⟨r, hr, hb⟩ := ha.root
    rw [hv, Option.some.injEq] at hr
    exact hr ▸ hb.symm
  | cons i u =>
    obtain ⟨⟨r, hr, hd⟩, _⟩ := ha.daughters hv
    simp [lower, upper, cell, hr, hd]

private theorem continuum_cut_record {T : ℝ} {S : Skeleton T}
    (hs : S.data = truncate a T) (u : Word) :
    u ∈ S.nodes ↔ ∃ v, a u = some v ∧ v.birth ≤ T := by
  rw [← S.support_eq u, hs]
  cases hv : a u with
  | none => simp [truncate, hv]
  | some v => by_cases hb : v.birth ≤ T <;> simp [truncate, hv, hb]

private theorem continuum_cut_interval {T : ℝ} (hTh : T < h)
    (ha : CellTableCoherent a) {S : Skeleton T} (hs : S.data = truncate a T)
    {u : Word} (hu : u ∈ S.nodes) :
    (continuousChronology S).start u = lower h ⟨a, none⟩ u ∧
    (continuousChronology S).endpoint u = min T (upper h ⟨a, none⟩ u) := by
  obtain ⟨v, hv, hb⟩ := (continuum_cut_record hs u).mp hu
  have hd : cell S.data u = {v with division := v.division.filter (· ≤ T)} := by
    simp [cell, hs, truncate, hv, hb]
  refine ⟨by rw [continuousChronology_start S hu, hd, continuum_lower_birth ha hv], ?_⟩
  rw [continuousChronology_endpoint, hd]
  cases he : v.division with
  | none => simp [upper, cell, hv, he, topHeight, min_eq_left hTh.le]
  | some t =>
    by_cases ht : t ≤ T
    · simp [upper, cell, hv, he, Option.filter, ht]
    · simp [upper, cell, hv, he, Option.filter, ht, min_eq_left (le_of_not_ge ht)]

private def pointFromCut {T : ℝ} (hTh : T < h) (ha : CellTableCoherent a)
    {S : Skeleton T} (hs : S.data = truncate a T) (p : (continuousChronology S).Point) :
    SegmentPoint h ⟨a, none⟩ := by
  refine ⟨p.val, ?_⟩
  obtain ⟨v, hv, _⟩ := (continuum_cut_record hs p.label).mp p.mem
  obtain ⟨hl, hu⟩ := continuum_cut_interval hTh ha hs p.mem
  exact ⟨by change (a p.label).isSome; simp [hv], ⟨hl ▸ p.start_le, p.le_endpoint.trans (hu.le.trans (min_le_right _ _))⟩,
    Or.inr ((p.le_endpoint.trans (hu.le.trans (min_le_left _ _))).trans_lt hTh)⟩

private def pointToCut {T : ℝ} (hTh : T < h) (ha : CellTableCoherent a)
    {S : Skeleton T} (hs : S.data = truncate a T) (p : SegmentPoint h ⟨a, none⟩)
    (hp : p.val.2 ≤ T) : (continuousChronology S).Point := by
  refine ⟨p.val, ?_⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp p.property.1
  have hu := (continuum_cut_record hs p.val.1).mpr
    ⟨v, hv, (continuum_lower_birth ha hv).symm.trans_le (p.property.2.1.1.trans hp)⟩
  obtain ⟨hl, he⟩ := continuum_cut_interval hTh ha hs hu
  exact ⟨hu, hl.symm ▸ p.property.2.1.1, he.symm ▸ le_min hp p.property.2.1.2⟩

private theorem pointFromCut_dist {T : ℝ} (hTh : T < h) (ha : CellTableCoherent a)
    {S : Skeleton T} (hs : S.data = truncate a T) (p q : (continuousChronology S).Point) :
    chronoDist (pointFromCut hTh ha hs p) (pointFromCut hTh ha hs q) =
      Chronology.pointDist p q := by
  let K : Set ℝ := {e | ∃ w : Word, w <:+ p.label ∧ w <:+ q.label ∧
    e = upper h ⟨a, none⟩ w}
  let w := commonAncestor p.label q.label
  have hw := (suffix_commonAncestor w p.label q.label).mp List.suffix_rfl
  have hwS := (continuousChronology S).ancestor_mem p.mem hw.1
  have hwEnd := (continuum_cut_interval hTh ha hs hwS).2
  have hT : min p.height q.height ≤ T :=
    (min_le_left _ _).trans (p.le_endpoint.trans
      ((continuum_cut_interval hTh ha hs p.mem).2.le.trans (min_le_left _ _)))
  have hK : K.Nonempty := ⟨_, w, hw.1, hw.2, rfl⟩
  have hB : BddAbove K := by
    let L := p.label.tails
    refine ((L.toFinset.finite_toSet.image (upper h ⟨a, none⟩)).bddAbove).mono ?_
    rintro e ⟨u, hup, _, rfl⟩
    exact ⟨u, by simpa [L, List.mem_tails] using hup, rfl⟩
  have hclamp : min (min p.height q.height) (sSup K) =
      min (min p.height q.height) ((continuousChronology S).endpoint w) := by
    apply le_antisymm
    · apply le_min (min_le_left _ _)
      by_cases he : T ≤ (continuousChronology S).endpoint w
      · exact (min_le_left _ _).trans (hT.trans he)
      · apply (min_le_right _ _).trans
        apply csSup_le hK
        rintro e ⟨u, hup, huq, rfl⟩
        have huS := (continuousChronology S).ancestor_mem p.mem hup
        have heU := (continuum_cut_interval hTh ha hs huS).2
        have hmono := (continuousChronology S).endpoint_mono hwS
          ((suffix_commonAncestor _ _ _).mpr ⟨hup, huq⟩)
        rw [heU] at hmono
        exact (min_le_iff.mp hmono).resolve_left he
    · apply min_le_min_left
      exact hwEnd.le.trans ((min_le_right _ _).trans (le_csSup hB ⟨w, hw.1, hw.2, rfl⟩))
  change p.height + q.height - 2 * min (min p.height q.height) (sSup K) =
    p.height + q.height - 2 * Chronology.meetHeight p q
  rw [hclamp]
  rfl

private theorem point_height_lt (p : SegmentPoint h ⟨a, none⟩) : p.val.2 < h :=
  p.property.2.2.resolve_left (by simp)

private def continuumCut (ha : LocallyFiniteContinuum h a) {T : ℝ}
    (hT : 0 ≤ T) (hTh : T < h) := truncate_valid hT ha.coherent (ha.finite_births T hTh)

/-- The manuscript pseudometric on the open union, computed in any cut containing the points. -/
@[instance_reducible] def continuumPseudometric (hh : 0 < h)
    (ha : LocallyFiniteContinuum h a) : PseudoMetricSpace (SegmentPoint h ⟨a, none⟩) where
  dist := chronoDist
  dist_self p := by
    let T := max 0 p.val.2
    have hTh : T < h := max_lt hh (point_height_lt p)
    let S := continuumCut ha (le_max_left 0 p.val.2) hTh
    let r := pointToCut hTh ha.coherent S.property p (le_max_right _ _)
    exact (pointFromCut_dist hTh ha.coherent S.property r r).trans (Chronology.pointDist_self r)
  dist_comm p q := by
    let T := max 0 (max p.val.2 q.val.2)
    have hTh : T < h := max_lt hh (max_lt (point_height_lt p) (point_height_lt q))
    let S := continuumCut ha (le_max_left 0 _) hTh
    let r := pointToCut hTh ha.coherent S.property p ((le_max_left _ _).trans (le_max_right 0 _))
    let s := pointToCut hTh ha.coherent S.property q ((le_max_right _ _).trans (le_max_right 0 _))
    exact (pointFromCut_dist hTh ha.coherent S.property r s).trans
      ((Chronology.pointDist_comm r s).trans (pointFromCut_dist hTh ha.coherent S.property s r).symm)
  dist_triangle p q r := by
    let T := max 0 (max p.val.2 (max q.val.2 r.val.2))
    have hTh : T < h := max_lt hh (max_lt (point_height_lt p)
      (max_lt (point_height_lt q) (point_height_lt r)))
    let S := continuumCut ha (le_max_left 0 _) hTh
    let f (x : SegmentPoint h ⟨a, none⟩) (hx : x.val.2 ≤ T) :=
      pointToCut hTh ha.coherent S.property x hx
    have hp : p.val.2 ≤ T := (le_max_left _ _).trans (le_max_right 0 _)
    have hq : q.val.2 ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right 0 _))
    have hr : r.val.2 ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right 0 _))
    have hd (x y : SegmentPoint h ⟨a, none⟩) (hx : x.val.2 ≤ T) (hy : y.val.2 ≤ T) :=
      pointFromCut_dist hTh ha.coherent S.property (f x hx) (f y hy)
    exact (hd _ _ hp hr).le.trans ((Chronology.pointDist_triangle _ _ _).trans
      (add_le_add (hd _ _ hp hq).ge (hd _ _ hq hr).ge))

/-- The open union has a compact rooted real-tree completion. Its finite cuts embed
isometrically, the rooted GH error is at most the remaining height, and all points
added by completion are at height h. -/
theorem limiting_tree_totally_bounded_and_compact (hh : 0 < h)
    (ha : LocallyFiniteContinuum h a) :
    letI := continuumPseudometric hh ha
    TotallyBounded (univ : Set (SegmentPoint h ⟨a, none⟩)) ∧
    ∃ (A : Rep) (f : SegmentPoint h ⟨a, none⟩ → A.X),
      DenseRange f ∧ (∀ p q, dist (f p) (f q) = chronoDist p q) ∧
      (∃ p, p.val = ([], 0) ∧ f p = A.root) ∧
      (∀ x ∉ range f, dist A.root x = h) ∧
      ∀ (T : ℝ) (_ : 0 ≤ T) (_ : T < h) (S : Skeleton T), S.data = truncate a T →
        classDist (Quot.mk (Same false) A) (Quot.mk (Same false) (continuousRep S)) ≤ h - T := by
  let := continuumPseudometric hh ha
  let X := UniformSpace.Completion (SegmentPoint h ⟨a, none⟩)
  let f : SegmentPoint h ⟨a, none⟩ → X := fun p => (p : X)
  have hf : DenseRange f := UniformSpace.Completion.denseRange_coe
  have hd (p q) : dist (f p) (f q) = chronoDist p q := UniformSpace.Completion.dist_eq p q
  let S₀ := continuumCut ha (T := 0) le_rfl hh
  let p₀ := pointFromCut hh ha.coherent S₀.property (continuousChronology S₀.val).rootPoint
  let root := f p₀
  have hheight (p : SegmentPoint h ⟨a, none⟩) : dist root (f p) = p.val.2 := by
    let T := max 0 p.val.2
    have hT : T < h := max_lt hh (point_height_lt p)
    let S := continuumCut ha (le_max_left 0 p.val.2) hT
    let q := pointToCut hT ha.coherent S.property p (le_max_right _ _)
    have hroot : pointFromCut hT ha.coherent S.property (continuousChronology S.val).rootPoint =
        p₀ := Subtype.ext rfl
    change dist (f p₀) (f p) = _
    rw [← hroot]
    change dist (f (pointFromCut hT ha.coherent S.property (continuousChronology S.val).rootPoint))
      (f (pointFromCut hT ha.coherent S.property q)) = _
    rw [hd, pointFromCut_dist]
    exact (continuousChronology S.val).height_project q
  have hcut (T : ℝ) (hT : 0 ≤ T) (hTh : T < h) (S : Skeleton T)
      (hs : S.data = truncate a T) :
      ∃ j : (continuousRep S).X → X, Isometry j ∧ j (continuousRep S).root = root ∧
        range j ⊆ range f ∧
        (∀ p, p.val.2 ≤ T → f p ∈ range j) ∧
        (∀ p, ∃ y, dist (f p) (j y) ≤ h - T) := by
    let g := f ∘ pointFromCut hTh ha.coherent hs
    obtain ⟨j, hj, hcomm⟩ := exists_isometry_of_dist
      (f := @Chronology.project (continuousChronology S)) (g := g)
      Chronology.project_surjective (fun p q =>
        (hd _ _).trans ((pointFromCut_dist hTh ha.coherent hs p q).trans
          (Chronology.dist_project p q).symm))
    refine ⟨j, hj, hcomm _, ?_, ?_, ?_⟩
    · rintro x ⟨y, rfl⟩
      obtain ⟨p, rfl⟩ := Chronology.project_surjective y
      exact ⟨pointFromCut hTh ha.coherent hs p, (hcomm p).symm⟩
    · intro p hp
      exact ⟨Chronology.project (pointToCut hTh ha.coherent hs p hp), hcomm _⟩
    · intro p
      let U := max T p.val.2
      have hU : U < h := max_lt hTh (point_height_lt p)
      let V := continuumCut ha (hT.trans (le_max_left T p.val.2)) hU
      let q := pointToCut hU ha.coherent V.property p (le_max_right _ _)
      let t := min T p.val.2
      have hnonneg : 0 ≤ t := le_min hT q.height_nonneg
      obtain ⟨r, hr, ht⟩ := (continuousChronology V.val).exists_ancestor_at q.label q.mem
        hnonneg ((min_le_right _ _).trans q.le_endpoint)
      let s := pointFromCut hU ha.coherent V.property r
      have hsT : s.val.2 ≤ T := ht.trans_le (min_le_left _ _)
      refine ⟨Chronology.project (pointToCut hTh ha.coherent hs s hsT), ?_⟩
      rw [hcomm]
      change dist (f (pointFromCut hU ha.coherent V.property q))
        (f (pointFromCut hU ha.coherent V.property r)) ≤ _
      rw [hd, pointFromCut_dist, Chronology.pointDist_comm,
        Chronology.pointDist_of_suffix r q hr, ht]
      change |min T p.val.2 - p.val.2| ≤ h - T
      rw [abs_of_nonpos (sub_nonpos.mpr (min_le_right T p.val.2)), neg_sub]
      rcases le_total T p.val.2 with hp | hp
      · rw [min_eq_left hp]
        exact sub_le_sub_right (point_height_lt p).le _
      · rw [min_eq_right hp, sub_self]
        exact sub_nonneg.mpr hTh.le
  have htb : TotallyBounded (range f) := by
    apply Metric.totallyBounded_iff.mpr
    intro ε hε
    let T := max 0 (h - ε / 2)
    have hT : 0 ≤ T := le_max_left _ _
    have hTh : T < h := max_lt hh (by linarith)
    let S := continuumCut ha hT hTh
    obtain ⟨j, hj, _, _, _, hcover⟩ := hcut T hT hTh S.val S.property
    have hcompact : IsCompact (range j) := isCompact_range hj.continuous
    obtain ⟨K, hK, hnet⟩ := Metric.totallyBounded_iff.mp hcompact.totallyBounded
      (ε / 2) (half_pos hε)
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨p, rfl⟩
    obtain ⟨y, hy⟩ := hcover p
    obtain ⟨z, hz, hz'⟩ := mem_iUnion₂.mp (hnet ⟨y, rfl⟩)
    refine mem_iUnion₂.mpr ⟨z, hz, ?_⟩
    have hgap : h - T ≤ ε / 2 := by linarith [le_max_right 0 (h - ε / 2)]
    exact (dist_triangle _ (j y) z).trans_lt (by linarith [Metric.mem_ball.mp hz'])
  have htball : TotallyBounded (univ : Set (SegmentPoint h ⟨a, none⟩)) := by
    have hi : Isometry f := Isometry.of_dist_eq hd
    rw [← totallyBounded_image_iff hi.isUniformInducing]
    rwa [image_univ]
  have hX : CompactSpace X := by
    refine ⟨?_⟩
    rw [← hf.closure_range]
    exact htb.closure.isCompact_of_isComplete isClosed_closure.isComplete
  let := hX
  have hmid (x y : X) : ∃ z, dist x z = dist x y / 2 ∧ dist z y = dist x y / 2 := by
    refine isClosed_property2 (p := fun x y => ∃ z,
      dist x z = dist x y / 2 ∧ dist z y = dist x y / 2) hf ?_ ?_ x y
    · let P : Set ((X × X) × X) := {q | dist q.1.1 q.2 = dist q.1.1 q.1.2 / 2 ∧
          dist q.2 q.1.2 = dist q.1.1 q.1.2 / 2}
      have hc : IsClosed P := (isClosed_eq (by fun_prop) (by fun_prop)).inter
        (isClosed_eq (by fun_prop) (by fun_prop))
      convert isClosedMap_fst_of_compactSpace P hc using 1
      ext q
      constructor
      · rintro ⟨z, hz⟩
        exact ⟨(q, z), hz, rfl⟩
      · rintro ⟨⟨q', z⟩, hz, rfl⟩
        exact ⟨z, hz⟩
    · intro p q
      let T := max 0 (max p.val.2 q.val.2)
      have hTh : T < h := max_lt hh (max_lt (point_height_lt p) (point_height_lt q))
      let S := continuumCut ha (le_max_left 0 _) hTh
      obtain ⟨j, hj, _, _, hmem, _⟩ := hcut T (le_max_left 0 _) hTh S.val S.property
      obtain ⟨u, hu⟩ := hmem p ((le_max_left _ _).trans (le_max_right 0 _))
      obtain ⟨v, hv⟩ := hmem q ((le_max_right _ _).trans (le_max_right 0 _))
      obtain ⟨z, hz, hz'⟩ := (continuousRep S.val).midpoints u v
      exact ⟨j z, by rw [← hu, ← hv, hj.dist_eq, hj.dist_eq, hz],
        by rw [← hu, ← hv, hj.dist_eq, hj.dist_eq, hz']⟩
  have hfour (x y z w : X) : dist x y + dist z w ≤
      max (dist x z + dist y w) (dist x w + dist y z) := by
    let e : _ × _ × _ × _ → X × X × X × X := Prod.map f (Prod.map f (Prod.map f f))
    have he : DenseRange e := hf.prodMap (hf.prodMap (hf.prodMap hf))
    refine isClosed_property (e := e) (p := fun q => dist q.1 q.2.1 + dist q.2.2.1 q.2.2.2 ≤
      max (dist q.1 q.2.2.1 + dist q.2.1 q.2.2.2)
        (dist q.1 q.2.2.2 + dist q.2.1 q.2.2.1)) he ?_ ?_ (x, y, z, w)
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · rintro ⟨p, q, r, s⟩
      let T := max 0 (max p.val.2 (max q.val.2 (max r.val.2 s.val.2)))
      have hT : T < h := max_lt hh (max_lt (point_height_lt p)
        (max_lt (point_height_lt q) (max_lt (point_height_lt r) (point_height_lt s))))
      let S := continuumCut ha (le_max_left 0 _) hT
      obtain ⟨j, hj, _, _, hm, _⟩ := hcut T (le_max_left 0 _) hT S.val S.property
      have hmax (v : ℝ) (hv : v ≤ max p.val.2 (max q.val.2 (max r.val.2 s.val.2))) :
          v ≤ T := hv.trans (le_max_right _ _)
      obtain ⟨p', hp⟩ := hm p (hmax _ (le_max_left _ _))
      obtain ⟨q', hq⟩ := hm q (hmax _ ((le_max_left _ _).trans (le_max_right _ _)))
      obtain ⟨r', hr⟩ := hm r (hmax _
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
      obtain ⟨s', hs⟩ := hm s (hmax _
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
      dsimp [e]
      rw [← hp, ← hq, ← hr, ← hs]
      simpa only [hj.dist_eq] using (continuousRep S.val).four_point p' q' r' s'
  let A : Rep :=
    { X := X
      root := root
      four_point := hfour
      midpoints := hmid
      graph := univ ×ˢ ({0} : Set ℝ≥0)
      compact_graph := isCompact_univ.prod isCompact_singleton
      nonempty_graph := ⟨(root, 0), by simp⟩
      covers := fun x => ⟨0, by simp⟩ }
  refine ⟨htball, A, f, hf, hd, ⟨p₀, rfl, rfl⟩, ?_, ?_⟩
  · intro x hx
    have hle : dist root x ≤ h := hf.induction_on x (isClosed_le (by fun_prop) continuous_const)
      (fun p => (hheight p).trans_le (point_height_lt p).le)
    apply le_antisymm hle
    by_contra! hlt
    let T := max 0 ((dist root x + h) / 2)
    have hT : T < h := max_lt hh (by linarith)
    have hgap : 0 < T - dist root x := by
      linarith [le_max_right 0 ((dist root x + h) / 2)]
    let S := continuumCut ha (le_max_left 0 _) hT
    obtain ⟨j, hj, _, hsub, hmem, _⟩ := hcut T (le_max_left 0 _) hT S.val S.property
    apply hx
    apply hsub
    rw [← (isCompact_range hj.continuous).isClosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨p, hp⟩ := Metric.denseRange_iff.mp hf x (min ε (T - dist root x)) (lt_min hε hgap)
    have hp' : dist x (f p) < min ε (T - dist root x) := hp
    have hpt : p.val.2 ≤ T := by
      linarith [dist_triangle root x (f p), hheight p, (lt_min_iff.mp hp').2]
    exact ⟨f p, hmem p hpt, (lt_min_iff.mp hp').1⟩
  · intro T hT hTh S hs
    obtain ⟨j, hj, hjroot, _, _, hcover⟩ := hcut T hT hTh S hs
    apply unmarked_dist_le_of_cut hj hjroot (sub_nonneg.mpr hTh.le)
    intro x
    refine isClosed_property (p := fun x => ∃ y, dist x (j y) ≤ h - T) hf ?_ hcover x
    let P : Set (X × (continuousRep S).X) := {z | dist z.1 (j z.2) ≤ h - T}
    have hc : IsClosed P := isClosed_le (continuous_fst.dist (hj.continuous.comp continuous_snd))
      continuous_const
    convert isClosedMap_fst_of_compactSpace P hc using 1
    ext y
    simp [P]

/-- The compact continuum completion realizes the frozen unmarked relation and its cuts
satisfy the exact rooted GH truncation bound. -/
theorem continuum_unmarked_truncation_bound (hh : 0 < h)
    (ha : LocallyFiniteContinuum h a) :
    ∃ q : TreeClass false, IsCompletion false h ⟨a, none⟩ q ∧
      ∀ {T : ℝ}, 0 ≤ T → T < h → ∀ S : Skeleton T, S.data = truncate a T →
        classDist q (Quot.mk (Same false) (continuousRep S)) ≤ h - T := by
  obtain ⟨_, A, f, hf, hd, hr, _, hc⟩ := limiting_tree_totally_bounded_and_compact hh ha
  exact ⟨Quot.mk (Same false) A, ⟨A, f, rfl, hf, hd, hr, by simp⟩, fun hT hTh S =>
    hc _ hT hTh S⟩

private theorem coherent_general_cells {f : ℝ → ℝ → ℝ} {x : ℝ}
    (P : TransferProfile h f) (hx : 0 ≤ x) (ω : GeneralSeeds)
    (hl : ∀ u v t, generalCells h f x ω u = some v → v.division = some t → v.birth < t) :
    CellTableCoherent (generalCells h f x ω) where
  root := ⟨_, rfl, rfl⟩
  bounds := fun {u v} hv =>
    let hv' := generalCells_valid P.h_pos hx f ω u v hv
    ⟨hv'.1, hv'.2.2.1⟩
  lifetime := fun {u v t} => hl u v t
  daughters := by
    intro i u w hw
    by_cases hi : 2 ≤ i
    · simp [generalCells, hi] at hw
    cases hv : generalCells h f x ω u with
    | none => simp [generalCells, hi, hv] at hw
    | some v =>
      cases ht : v.division with
      | none => simp [generalCells, hi, hv, ht] at hw
      | some t =>
        simp [generalCells, hi, hv, ht] at hw
        subst w
        refine ⟨⟨v, rfl, ht⟩, ?_⟩
        intro j hj
        have hj' : ¬ 2 ≤ j := by omega
        simp [generalCells, hj', hv, ht]
  divides := by
    intro u v t hv ht
    simp [generalCells, hv, ht]

/-- Almost every table of the general cell system satisfies the geometric construction hypotheses. -/
theorem ae_generalCells_locallyFiniteContinuum {f : ℝ → ℝ → ℝ} {x : ℝ}
    (P : TransferProfile h f) (hx : 0 ≤ x) :
    ∀ᵐ ω ∂generalSeedMeasure, LocallyFiniteContinuum h (generalCells h f x ω) := by
  filter_upwards [ae_generalCells_locallyFinite P hx, ae_generalCells_division_gt_birth P hx]
    with ω hf hl
  exact ⟨coherent_general_cells P hx ω hl, hf⟩

end Continuum

/-- The rooted class of a finite continuum skeleton. -/
abbrev continuumCutClass {T : ℝ} (S : Skeleton T) : TreeClass false :=
  Quot.mk (Same false) (continuousRep S)

/-- The finite continuum observation is continuous for the frozen skeleton metric. -/
theorem continuous_continuumCutClass (T : ℝ) :
    Continuous (continuumCutClass (T := T)) := by
  refine Metric.continuous_iff.2 fun S ε hε => ⟨min 1 (ε / 2),
    lt_min zero_lt_one (half_pos hε), fun D hDS => ?_⟩
  have hsmall := (lt_min_iff.mp hDS).1
  have hshape : D.nodes = S.nodes := by
    by_contra hn
    exact (lt_irrefl (1 : ℝ)) (skeletonDist_eq_one_of_nodes_ne hn ▸ hsmall)
  let z : D.nodes → ℝ := fun u =>
    |(cell D.data u).division.getD T - (cell S.data u).division.getD T|
  have hsum : (⨆ u, z u) ≤ dist D S := by
    change (⨆ u, z u) ≤ skeletonDist D S
    rw [skeletonDist, ite_eq_left hshape]
    have hmin : min 1
        ((⨆ u : D.nodes, |(cell D.data u).birth - (cell S.data u).birth| +
          |(cell D.data u).mass - (cell S.data u).mass|) + ⨆ u, z u) < 1 := by
      simpa only [skeletonDist, ite_eq_left hshape] using (show skeletonDist D S < 1 from
        (lt_min_iff.mp hDS).1)
    have hoff : 0 ≤ ⨆ u : D.nodes, |(cell D.data u).birth - (cell S.data u).birth| +
          |(cell D.data u).mass - (cell S.data u).mass| :=
      Real.iSup_nonneg fun _ => by positivity
    change (⨆ u, z u) ≤ min 1 (_ + ⨆ u, z u)
    rw [min_eq_right ((min_lt_iff.mp hmin).resolve_left (lt_irrefl _)).le]
    linarith
  have hc := Chronology.same_shape_gh (dist_nonneg (x := D) (y := S)) hshape
    (fun u hu => by
      rw [continuousChronology_endpoint, continuousChronology_endpoint]
      exact (le_ciSup (Finite.bddAbove_range z) ⟨u, hu⟩).trans hsum)
    (continuousChronology_markDomain D) (continuousChronology_markDomain S)
  exact (show dist (continuumCutClass D) (continuumCutClass S) ≤ 2 * dist D S from hc).trans_lt
    (by linarith [(lt_min_iff.mp hDS).2])

/-- Given Borel realizations of the finite skeletons along a countable exhaustion,
the completed observation is an almost-everywhere measurable random element. A common
closed separable subspace also contains every discrete observation in a countable range. -/
theorem completed_objects_are_random_elements {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {h : ℝ} (hh : 0 < h) (a : Ω → Cells)
    (T : ℕ → ℝ) (hT : ∀ q, 0 ≤ T q) (hTh : ∀ q, T q < h)
    (hlim : Tendsto T atTop (𝓝 h)) (S : ∀ q, Ω → Skeleton (T q))
    (hm : ∀ q, letI := borel (Skeleton (T q)); AEMeasurable (S q) μ)
    (ha : ∀ᵐ ω ∂μ, LocallyFiniteContinuum h (a ω) ∧
      ∀ q, (S q ω).data = truncate (a ω) (T q))
    (discreteRange : Set (TreeClass false)) (hd : discreteRange.Countable) :
    letI := borel (TreeClass false)
    ∃ (C : Set (TreeClass false)) (F : Ω → TreeClass false),
      IsClosed C ∧ TopologicalSpace.IsSeparable C ∧ discreteRange ⊆ C ∧
      AEMeasurable F μ ∧ (∀ ω, F ω ∈ C) ∧
      (∀ᵐ ω ∂μ, IsCompletion false h ⟨a ω, none⟩ (F ω)) := by
  classical
  let : MeasurableSpace (TreeClass false) := borel _
  let : BorelSpace (TreeClass false) := ⟨rfl⟩
  let B := ⋃ q, range (continuumCutClass (T := T q))
  let C := closure (B ∪ discreteRange)
  have hC : TopologicalSpace.IsSeparable C :=
    ((TopologicalSpace.IsSeparable.iUnion fun q =>
      TopologicalSpace.isSeparable_range (continuous_continuumCutClass (T q))).union
      hd.isSeparable).closure
  let P (ω : Ω) := ∃ b : TreeClass false, IsCompletion false h ⟨a ω, none⟩ b ∧
    ∀ q, dist b (continuumCutClass (S q ω)) ≤ h - T q
  have hP : ∀ᵐ ω ∂μ, P ω := by
    filter_upwards [ha] with ω hω
    obtain ⟨b, hb, hbcut⟩ := continuum_unmarked_truncation_bound hh hω.1
    exact ⟨b, hb, fun q => hbcut (hT q) (hTh q) _ (hω.2 q)⟩
  let L (ω : Ω) := if hw : P ω then hw.choose else continuumCutClass (S 0 ω)
  have hmem (q : ℕ) (ω : Ω) : continuumCutClass (S q ω) ∈ C :=
    subset_closure (Or.inl (mem_iUnion.mpr ⟨q, _, rfl⟩))
  have hconv (ω : Ω) : Tendsto (fun q => continuumCutClass (S q ω)) atTop (𝓝 (L ω)) ∨ ¬ P ω := by
    by_cases hw : P ω
    · left
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      have hh' : Tendsto (fun q => h - T q) atTop (𝓝 (0 : ℝ)) := by
        simpa only [sub_self] using (tendsto_const_nhds (x := h)).sub hlim
      filter_upwards [hh'.eventually (gt_mem_nhds hε)] with q hq
      rw [dist_comm]
      exact (show dist (L ω) (continuumCutClass (S q ω)) ≤ h - T q from
        by simpa only [L, dite_eq_left hw] using hw.choose_spec.2 q).trans_lt hq
    · exact Or.inr hw
  refine ⟨C, L, isClosed_closure, hC, fun _ hz => subset_closure (Or.inr hz), ?_, ?_, ?_⟩
  · apply aemeasurable_of_tendsto_metrizable_ae' (f := fun q ω => continuumCutClass (S q ω))
    · intro q
      let : MeasurableSpace (Skeleton (T q)) := borel _
      let : BorelSpace (Skeleton (T q)) := ⟨rfl⟩
      exact (continuous_continuumCutClass _).measurable.comp_aemeasurable (hm q)
    · exact hP.mono fun ω hw => (hconv ω).resolve_right (not_not_intro hw)
  · intro ω
    rcases hconv ω with hc | hc
    · exact isClosed_closure.mem_of_tendsto hc (Eventually.of_forall fun q => hmem q ω)
    · simpa only [L, dite_eq_right hc] using hmem 0 ω
  · exact hP.mono fun ω hw => by simpa only [L, dite_eq_left hw] using hw.choose_spec.1

section GeneralObservation

open scoped unitInterval

variable {h : ℝ} {f : ℝ → ℝ → ℝ}

-- The cell-system coordinate measurable structures are local to its proof.
-- Use the same representations here to read a measurable finite skeleton.
private local instance optionMeasurableSpace_transfer {α : Type*} [MeasurableSpace α] :
    MeasurableSpace (Option α) :=
  MeasurableSpace.comap (Equiv.optionEquivSumPUnit.{0, _} α) inferInstance

private lemma measurable_some_transfer {α : Type*} [MeasurableSpace α] :
    Measurable (some : α → Option α) :=
  measurable_comap_iff.mpr measurable_inl

private lemma measurable_optionElim_transfer {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {g : α → β} (hg : Measurable g) (d : β) :
    Measurable (fun a : Option α => a.elim d g) := by
  have he := (hg.sumElim (measurable_const : Measurable (fun _ : PUnit => d))).comp
    (comap_measurable (Equiv.optionEquivSumPUnit.{0, _} α))
  have hfun : (fun a : Option α => a.elim d g) =
      (Sum.elim g (fun _ : PUnit => d)) ∘ Equiv.optionEquivSumPUnit.{0, _} α := by
    funext a
    cases a <;> rfl
  rw [hfun]
  exact he

private def cellCoords_transfer (v : Cell) : ℝ × ℝ × Option ℝ := (v.birth, v.mass, v.division)

private local instance cellMeasurableSpace_transfer : MeasurableSpace Cell :=
  MeasurableSpace.comap cellCoords_transfer inferInstance

private lemma measurable_cellCoords : Measurable cellCoords_transfer := comap_measurable _

private lemma measurable_withTopOption_transfer : Measurable (withTopOption : WithTop ℝ → Option ℝ) :=
  WithTop.measurable_of_measurable_comp_coe measurable_some_transfer

private abbrev BirthSeedDomain_transfer := {p : (ℝ × ℝ) × unitInterval //
  0 ≤ p.1.1 ∧ p.1.1 < h ∧ 0 ≤ p.1.2}

set_option maxHeartbeats 400000 in
private lemma measurable_clockOnBirth_transfer (P : TransferProfile h f) :
    Measurable (fun p : BirthSeedDomain_transfer (h := h) =>
      divisionTimeGeneral h f p.1.1.1 p.1.1.2 p.1.2) := by
  let D : ℕ → Set ((ℝ × ℝ) × unitInterval) :=
    fun n => (Icc 0 h ×ˢ Icc 0 (n : ℝ)) ×ˢ univ
  have hcover : {p : (ℝ × ℝ) × unitInterval | 0 ≤ p.1.1 ∧ p.1.1 < h ∧ 0 ≤ p.1.2}
      ⊆ ⋃ n, D n := by
    intro p hp
    obtain ⟨n, hn⟩ := exists_nat_ge p.1.2
    exact mem_iUnion.mpr ⟨n, ⟨⟨⟨hp.1, hp.2.1.le⟩, ⟨hp.2.2, hn⟩⟩, mem_univ _⟩⟩
  let G (n : ℕ) (p : D n) := divisionTimeTop h f p.1.1.1 p.1.1.2 p.1.2
  have hG (n : ℕ) : Measurable (G n) :=
    (measurable_divisionTimeTop P (T := h) (R := (n : ℝ))).comp
      (measurable_subtype_coe.subtype_mk (h := fun p => p.2.1))
  have hm := measurable_iUnionLift (f := G) (fun _ _ _ _ _ => rfl) hcover
    (fun _ => (measurableSet_Icc.prod measurableSet_Icc).prod MeasurableSet.univ) hG
  have hfun : (fun p : BirthSeedDomain_transfer (h := h) =>
        divisionTimeGeneral h f p.1.1.1 p.1.1.2 p.1.2) =
      withTopOption ∘ (iUnionLift D G (fun _ _ _ _ _ => rfl) _ hcover) := by
    funext p
    exact (divisionTimeTop_eq_real P p.2.1 p.2.2.2 _).symm
  rw [hfun]
  exact measurable_withTopOption_transfer.comp hm

set_option maxHeartbeats 400000 in
private lemma measurable_splitOnBirth_transfer (P : TransferProfile h f) :
    Measurable (fun p : BirthSeedDomain_transfer (h := h) =>
      splitQuantile h f p.1.1.1 p.1.1.2 p.1.2) := by
  let T (n : ℕ) := h - 1 / ((n : ℝ) + 1)
  let D : ℕ → Set ((ℝ × ℝ) × unitInterval) :=
    fun n => (Icc 0 (T n) ×ˢ Ioc 0 (n : ℝ)) ×ˢ univ
  let E : Set (BirthSeedDomain_transfer (h := h)) := {p | 0 < p.1.1.2}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (by fun_prop)
  have hcover : {p : (ℝ × ℝ) × unitInterval |
      (0 ≤ p.1.1 ∧ p.1.1 < h ∧ 0 ≤ p.1.2) ∧ 0 < p.1.2} ⊆ ⋃ n, D n := by
    intro p hp
    obtain ⟨n, hn⟩ := exists_nat_ge (max p.1.2 (1 / (h - p.1.1)))
    have hpos : 0 < h - p.1.1 := sub_pos.mpr hp.1.2.1
    have hfrac : 1 / ((n : ℝ) + 1) ≤ h - p.1.1 := by
      have hn' := (le_max_right p.1.2 (1 / (h - p.1.1))).trans hn
      have hp' := (div_le_iff₀ hpos).mp hn'
      apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
      nlinarith
    exact mem_iUnion.mpr ⟨n, ⟨⟨⟨hp.1.1, by dsimp [T]; linarith⟩,
      ⟨hp.2, (le_max_left _ _).trans hn⟩⟩, mem_univ _⟩⟩
  let G (n : ℕ) (p : D n) := splitQuantile h f p.1.1.1 p.1.1.2 p.1.2
  have hG (n : ℕ) : Measurable (G n) :=
    (measurable_splitQuantile P (show T n < h from sub_lt_self _ (by positivity))
      (R := (n : ℝ))).comp (measurable_subtype_coe.subtype_mk (h := fun p => p.2.1))
  have hm := measurable_iUnionLift (f := G) (fun _ _ _ _ _ => rfl) hcover
    (fun _ => (measurableSet_Icc.prod measurableSet_Ioc).prod MeasurableSet.univ) hG
  apply measurable_of_measurable_union_cover E Eᶜ hE hE.compl (union_compl_self E).ge
  · let e (p : E) : {p : (ℝ × ℝ) × unitInterval |
        (0 ≤ p.1.1 ∧ p.1.1 < h ∧ 0 ≤ p.1.2) ∧ 0 < p.1.2} :=
      ⟨p.1.1, p.1.2, p.2⟩
    have he : Measurable e :=
      (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
    have hfun : (fun p : E => splitQuantile h f p.1.1.1.1 p.1.1.1.2 p.1.1.2) =
        (iUnionLift D G (fun _ _ _ _ _ => rfl) _ hcover) ∘ e := by
      funext p
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hcover (e p).2)
      simp only [Function.comp_apply, iUnionLift_of_mem (e p) hn, G, e]
    change Measurable (fun p : E => splitQuantile h f p.1.1.1.1 p.1.1.1.2 p.1.1.2)
    rw [hfun]
    exact hm.comp he
  · have hfun : (fun p : ↥(Eᶜ : Set (BirthSeedDomain_transfer (h := h))) => splitQuantile h f p.1.1.1.1 p.1.1.1.2 p.1.1.2) =
        fun _ => 0 := by
      funext p
      exact ite_eq_right (show ¬ 0 < p.1.1.1.2 from p.2)
    change Measurable (fun p : ↥(Eᶜ : Set (BirthSeedDomain_transfer (h := h))) => splitQuantile h f p.1.1.1.1 p.1.1.1.2 p.1.1.2)
    rw [hfun]
    exact measurable_const

private lemma measurable_clock_transfer (P : TransferProfile h f) {Ω : Type*} [MeasurableSpace Ω]
    {b y : Ω → ℝ} {U : Ω → unitInterval}
    (hb : Measurable b) (hy : Measurable y) (hU : Measurable U)
    (hp : ∀ ω, 0 ≤ b ω ∧ b ω < h ∧ 0 ≤ y ω) :
    Measurable (fun ω => divisionTimeGeneral h f (b ω) (y ω) (U ω)) :=
  (measurable_clockOnBirth_transfer P).comp (((hb.prodMk hy).prodMk hU).subtype_mk (h := hp))

private lemma measurable_split_transfer (P : TransferProfile h f) {Ω : Type*} [MeasurableSpace Ω]
    {t y : Ω → ℝ} {U : Ω → unitInterval}
    (ht : Measurable t) (hy : Measurable y) (hU : Measurable U)
    (hp : ∀ ω, 0 ≤ t ω ∧ t ω < h ∧ 0 ≤ y ω) :
    Measurable (fun ω => splitQuantile h f (t ω) (y ω) (U ω)) :=
  (measurable_splitOnBirth_transfer P).comp (((ht.prodMk hy).prodMk hU).subtype_mk (h := hp))

private lemma measurable_generalCells_transfer (P : TransferProfile h f) {x : ℝ} (hx : 0 ≤ x)
    {Ω : Type*} [MeasurableSpace Ω] {S : Ω → Seeds} (hS : Measurable S) (u : Word) :
    Measurable (fun ω => generalCells h f x (S ω, S ω) u) := by
  classical
  have hseed (i : Word × Bool) : Measurable (fun ω => S ω i) := (measurable_pi_apply i).comp hS
  induction u with
  | nil =>
    apply measurable_some_transfer.comp
    apply measurable_comap_iff.mpr
    exact (measurable_const (a := (0 : ℝ))).prodMk
      ((measurable_const (a := x)).prodMk
        (measurable_clock_transfer P measurable_const measurable_const (hseed ([], false))
          (fun _ => ⟨le_rfl, P.h_pos, hx⟩)))
  | cons i u ih =>
    by_cases hi : 2 ≤ i
    · simp [generalCells, hi]
    let c (ω : Ω) := generalCells h f x (S ω, S ω) u
    let d (ω : Ω) := (c ω).elim none Cell.division
    have hd : Measurable d :=
      (measurable_optionElim_transfer (measurable_snd.comp
        (measurable_snd.comp measurable_cellCoords)) none).comp ih
    let E : Set Ω := {ω | d ω ≠ none}
    have hE : MeasurableSet E := by
      apply MeasurableSet.compl
      have hn : MeasurableSet ({none} : Set (Option ℝ)) := by
        refine ⟨{Sum.inr PUnit.unit}, ?_, ?_⟩
        · rw [measurableSet_sum_iff]
          have hl : (Sum.inl : ℝ → ℝ ⊕ PUnit) ⁻¹' {Sum.inr PUnit.unit} = ∅ := by
            ext a
            simp
          rw [hl]
          simp
        · ext a
          cases a <;> simp
      exact hd hn
    let v (ω : E) := (c ω).elim ⟨0, 0, none⟩ id
    let t (ω : E) := (d ω).elim 0 id
    have hv : Measurable v :=
      ((measurable_optionElim_transfer measurable_id (⟨0, 0, none⟩ : Cell)).comp ih).comp
        measurable_subtype_coe
    have ht : Measurable t :=
      ((measurable_optionElim_transfer measurable_id (0 : ℝ)).comp hd).comp measurable_subtype_coe
    have hreal (ω : E) : c ω = some (v ω) ∧ (v ω).division = some (t ω) := by
      have hw := ω.2
      change d ω ≠ none at hw
      rcases hc : c ω with _ | w
      · simp [d, hc] at hw
      rcases hdiv : w.division with _ | r
      · simp [d, hc, hdiv] at hw
      · simp [v, t, d, hc, hdiv]
    let m (ω : E) := (v ω).mass + t ω - (v ω).birth
    have hm : Measurable m :=
      ((measurable_fst.comp (measurable_snd.comp (measurable_cellCoords.comp hv))).add ht).sub
        (measurable_fst.comp (measurable_cellCoords.comp hv))
    have htm (ω : E) : 0 ≤ t ω ∧ t ω < h ∧ 0 ≤ m ω := by
      have hv' := generalCells_valid P.h_pos hx f (S ω, S ω) u (v ω) (hreal ω).1
      obtain ⟨hle, hlt⟩ := hv'.2.2.2 _ (hreal ω).2
      exact ⟨hv'.1.trans hle, hlt, by dsimp [m]; linarith [hv'.2.2.1]⟩
    let z (ω : E) := splitQuantile h f (t ω) (m ω) (S ω (u, true))
    have hz : Measurable z := measurable_split_transfer P ht hm
      ((hseed (u, true)).comp measurable_subtype_coe) htm
    let y (ω : E) := if i = 0 then z ω else m ω - z ω
    have hy : Measurable y := by
      by_cases h0 : i = 0
      · simpa [y, h0] using hz
      · have hy' : y = fun ω => m ω - z ω := funext fun _ => ite_eq_right h0
        rw [hy']
        exact hm.sub hz
    have hy0 (ω : E) : 0 ≤ y ω := by
      have hmem := splitQuantile_mem_Icc h (t ω) (m ω) (S ω (u, true) : ℝ) f (htm ω).2.2
      by_cases h0 : i = 0
      · simpa [y, h0, z] using hmem.1
      · simpa [y, h0, z] using sub_nonneg.mpr hmem.2
    have hclock := measurable_clock_transfer P ht hy ((hseed (i :: u, false)).comp measurable_subtype_coe)
      (fun ω => ⟨(htm ω).1, (htm ω).2.1, hy0 ω⟩)
    apply measurable_of_measurable_union_cover E Eᶜ hE hE.compl (union_compl_self E).ge
    · have hcell : Measurable (fun ω : E => (⟨t ω, y ω,
          divisionTimeGeneral h f (t ω) (y ω) (S ω (i :: u, false))⟩ : Cell)) :=
        measurable_comap_iff.mpr (ht.prodMk (hy.prodMk hclock))
      have heq : (fun ω : E => generalCells h f x (S ω, S ω) (i :: u)) =
          fun ω => some ⟨t ω, y ω, divisionTimeGeneral h f (t ω) (y ω) (S ω (i :: u, false))⟩ := by
        funext ω
        simp [generalCells, hi, ← show c ω = generalCells h f x (S ω, S ω) u from rfl,
          (hreal ω).1, (hreal ω).2, y, z, m]
      change Measurable (fun ω : E => generalCells h f x (S ω, S ω) (i :: u))
      rw [heq]
      exact measurable_some_transfer.comp hcell
    · have heq : (fun ω : ↥(Eᶜ : Set Ω) => generalCells h f x (S ω, S ω) (i :: u)) = fun _ => none := by
        funext ω
        have hw : d ω = none := not_not.mp ω.2
        cases hc : c ω with
        | none =>
            simp [generalCells, hi, ← show c ω = generalCells h f x (S ω, S ω) u from rfl, hc]
        | some w =>
            have hdiv : w.division = none := by simpa [d, hc] using hw
            simp [generalCells, hi, ← show c ω = generalCells h f x (S ω, S ω) u from rfl, hc, hdiv]
      change Measurable (fun ω : ↥(Eᶜ : Set Ω) => generalCells h f x (S ω, S ω) (i :: u))
      rw [heq]
      exact measurable_const


private theorem measurable_general_truncated_cell {x T : ℝ}
    (P : TransferProfile h f) (hx : 0 ≤ x) (u : Word) :
    Measurable (fun ω : GeneralSeeds => truncate (generalCells h f x ω) T u) := by
  classical
  have hcell : Measurable (fun ω : GeneralSeeds => generalCells h f x ω u) := by
    convert measurable_generalCells_transfer P hx (S := Prod.fst) measurable_fst u using 1
    funext ω
    exact generalCells_eq_of_suffix_seeds u (fun _ _ _ => rfl)
  have hm : Measurable (fun v : Cell => v.division) :=
    measurable_snd.comp (measurable_snd.comp measurable_cellCoords)
  have hfilter : Measurable (fun v : Cell => v.division.filter (· ≤ T)) := by
    have hf : Measurable (fun t : ℝ => if t ≤ T then some t else none) :=
      Measurable.ite (measurableSet_le measurable_id measurable_const)
        measurable_some_transfer measurable_const
    have heq : (fun v : Cell => v.division.filter (· ≤ T)) =
        (fun d : Option ℝ => d.elim none (fun t => if t ≤ T then some t else none)) ∘ Cell.division := by
      funext v
      cases hd : v.division <;> simp [Option.filter, hd]
    rw [heq]
    exact (measurable_optionElim_transfer hf none).comp hm
  have hb : Measurable (fun v : Cell => v.birth) := measurable_fst.comp measurable_cellCoords
  have hy : Measurable (fun v : Cell => v.mass) :=
    measurable_fst.comp (measurable_snd.comp measurable_cellCoords)
  have hg : Measurable (fun v : Cell => {v with division := v.division.filter (· ≤ T)}) :=
    measurable_comap_iff.mpr (hb.prodMk (hy.prodMk hfilter))
  have hm' : Measurable (fun v : Cell => if v.birth ≤ T then
      some {v with division := v.division.filter (· ≤ T)} else none) := Measurable.ite (measurableSet_le hb (measurable_const (a := T)))
    (measurable_some_transfer.comp hg) (measurable_const (a := (none : Option Cell)))
  have heq : (fun ω : GeneralSeeds => truncate (generalCells h f x ω) T u) =
      (fun d : Option Cell => d.elim none (fun v : Cell => if v.birth ≤ T then
        some {v with division := v.division.filter (· ≤ T)} else none)) ∘
        fun ω => generalCells h f x ω u := by
    funext ω
    cases he : generalCells h f x ω u <;> simp [truncate, he]
  rw [heq]
  exact (measurable_optionElim_transfer hm' none).comp hcell

private theorem measurable_section_of_cover {Ω X ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [Countable ι] {g : Ω → X}
    (s : ι → Set Ω) (hs : ∀ i, MeasurableSet (s i)) (hc : ∀ ω, ∃ i, ω ∈ s i)
    (hm : ∀ i, Measurable fun ω : s i => g ω) : Measurable g := by
  intro U hU
  have he : g ⁻¹' U = ⋃ i, Subtype.val '' ((fun ω : s i => g ω) ⁻¹' U) := by
    ext ω
    constructor
    · intro h
      obtain ⟨i, hi⟩ := hc ω
      exact mem_iUnion.mpr ⟨i, ⟨⟨ω, hi⟩, h, rfl⟩⟩
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      obtain ⟨z, hz, rfl⟩ := hi
      exact hz
  rw [he]
  exact MeasurableSet.iUnion fun i =>
    ((MeasurableEmbedding.subtype_coe (hs i)).measurableSet_image).2 (hm i hU)

/-- The general continuum construction admits a Borel realization of each finite skeleton. -/
theorem general_cells_measurable_cut {x T : ℝ} (P : TransferProfile h f)
    (hx : 0 ≤ x) (hT : 0 ≤ T) (hTh : T < h) :
    letI := borel (Skeleton T)
    ∃ S : GeneralSeeds → Skeleton T, Measurable S ∧
      ∀ᵐ ω ∂generalSeedMeasure, (S ω).data = truncate (generalCells h f x ω) T := by
  classical
  let : MeasurableSpace (Skeleton T) := borel _
  let : BorelSpace (Skeleton T) := ⟨rfl⟩
  obtain ⟨G, hG, hGm, hgood⟩ := Filter.IsMeasurablyGenerated.exists_measurable_subset
    (ae_generalCells_locallyFiniteContinuum P hx)
  let S (ω : G) : Skeleton T := (continuumCut (hgood ω.property) hT hTh).val
  have hdata (ω : G) : (S ω).data = truncate (generalCells h f x ω) T :=
    (continuumCut (hgood ω.property) hT hTh).property
  let shape (n : Finset Word) : Set G := {ω | (S ω).nodes = n}
  have hshape (n : Finset Word) : MeasurableSet (shape n) := by
    have he : shape n = ⋂ u : Word, {ω : G |
        (truncate (generalCells h f x ω) T u).isSome ↔ u ∈ n} := by
      ext ω
      simp only [shape, mem_ofPred_eq, mem_iInter, ← hdata ω, (S ω).support_eq]
      exact Finset.ext_iff
    rw [he]
    apply MeasurableSet.iInter
    intro u
    have hp : MeasurableSet {ω : G | (truncate (generalCells h f x ω) T u).isSome} := by
      have hz : Measurable (fun o : Option Cell => o.elim (0 : ℕ) (fun _ => 1)) :=
        measurable_optionElim_transfer measurable_const _
      have hh := (hz.comp ((measurable_general_truncated_cell (T := T) P hx u).comp
        (measurable_subtype_coe : Measurable ((↑) : G → GeneralSeeds))))
        (measurableSet_singleton (1 : ℕ))
      convert hh using 1
      ext ω
      cases he : truncate (generalCells h f x (ω : GeneralSeeds)) T u <;> simp [he]
    by_cases hu : u ∈ n
    · simpa only [hu, iff_true] using hp
    · change MeasurableSet {ω : G | _ ↔ u ∈ n}
      simp only [hu, iff_false]
      exact hp.compl
  have hS : Measurable S := by
    refine measurable_section_of_cover shape hshape (fun ω => ⟨(S ω).nodes, rfl⟩) (fun n => ?_)
    let K := {v : Skeleton T // v.nodes = n}
    let k (ω : shape n) : K := ⟨S ω, ω.property⟩
    have hcoords := skeletonCoords_isUniformInducing (T := T) n
    have hclosed := skeletonCoords_isClosed_range (T := T) n
    have he := hcoords.isUniformEmbedding.isEmbedding.measurableEmbedding hclosed.measurableSet
    change Measurable (Subtype.val ∘ k)
    apply measurable_subtype_coe.comp
    apply he.measurable_comp_iff.mp
    apply measurable_pi_iff.mpr
    intro u
    let read (c : Cell) : ℝ × ℝ × ℝ := (c.birth, c.mass, c.division.getD T)
    have hEnd : Measurable (fun c : Cell => c.division.getD T) := by
      have heq : (fun c : Cell => c.division.getD T) =
          (fun d : Option ℝ => d.elim T id) ∘ Cell.division := by
        funext v
        cases he : v.division <;> simp [he]
      rw [heq]
      exact (measurable_optionElim_transfer measurable_id T).comp
        (measurable_snd.comp (measurable_snd.comp measurable_cellCoords))
    have hread : Measurable read :=
      measurable_fst.comp measurable_cellCoords |>.prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_cellCoords)).prodMk
          hEnd)
    have hget := (measurable_optionElim_transfer hread (read default)).comp
      (((measurable_general_truncated_cell (T := T) P hx (u : Word)).comp measurable_subtype_coe).comp
        (measurable_subtype_coe : Measurable ((↑) : shape n → G)))
    convert hget using 1
    funext ω
    change read (cell ((S ω).data) u) = _
    rw [hdata]
    simp only [Function.comp_apply, cell]
    cases truncate (generalCells h f x ((ω : G) : GeneralSeeds)) T (u : Word) <;> simp
  have hgAE : ∀ᵐ ω ∂generalSeedMeasure, ω ∈ G := hG
  obtain ⟨ω₀, hω₀⟩ := hgAE.exists
  let d := S ⟨ω₀, hω₀⟩
  let F (ω : GeneralSeeds) := if hω : ω ∈ G then S ⟨ω, hω⟩ else d
  refine ⟨F, ?_, hgAE.mono fun ω hω => ?_⟩
  · apply measurable_of_measurable_union_cover G Gᶜ hGm hGm.compl (union_compl_self G).ge
    · simpa only [F, dite_eq_left (Subtype.property _)] using hS
    · have hFc : (fun ω : ↥(Gᶜ : Set GeneralSeeds) => F ω) = fun _ => d := by
        funext ω
        exact dite_eq_right ω.property
      rw [hFc]
      exact measurable_const
  · simpa only [F, dite_eq_left hω] using hdata ⟨ω, hω⟩

/-- The general continuum experiment realizes the frozen unmarked completion law.
The realization shares a closed separable subspace with any prescribed countable
collection of discrete classes. -/
theorem continuum_full_completion_law {x : ℝ} (P : TransferProfile h f) (hx : 0 ≤ x)
    (D : Set (TreeClass false)) (hD : D.Countable) :
    letI := borel (TreeClass false)
    ∃ (C : Set (TreeClass false)) (ν : ProbabilityMeasure (TreeClass false)),
      IsClosed C ∧ TopologicalSpace.IsSeparable C ∧ D ⊆ C ∧ ν.toMeasure C = 1 ∧
      LawOf (generalExperiment h f x) (IsCompletion false h) ν := by
  let T (q : ℕ) : ℝ := h - h / ((q : ℝ) + 1)
  have hT (q : ℕ) : 0 ≤ T q := by
    apply sub_nonneg.mpr
    exact div_le_self P.h_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) q] : 1 ≤ (q : ℝ) + 1)
  have hTh (q : ℕ) : T q < h := sub_lt_self _ (div_pos P.h_pos (by positivity))
  have hc : Tendsto T atTop (𝓝 h) := by
    have hd := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul h
    simpa only [T, mul_zero, sub_zero, mul_one_div] using
      (tendsto_const_nhds (x := h)).sub hd
  choose S hm hS using fun q => general_cells_measurable_cut P hx (hT q) (hTh q)
  obtain ⟨C, F, hC, hsep, hsub, hF, hFC, hcomp⟩ := completed_objects_are_random_elements
    generalSeedMeasure P.h_pos (generalCells h f x) T hT hTh hc S
    (fun q => by
      let : MeasurableSpace (Skeleton (T q)) := borel _
      exact (hm q).aemeasurable)
    ((ae_generalCells_locallyFiniteContinuum P hx).and (ae_all_iff.mpr hS)) D hD
  let : MeasurableSpace (TreeClass false) := borel _
  let : BorelSpace (TreeClass false) := ⟨rfl⟩
  let : IsProbabilityMeasure (generalSeedMeasure.map F) :=
    (Measure.isProbabilityMeasure_map_iff hF).mpr inferInstance
  refine ⟨C, ⟨generalSeedMeasure.map F, inferInstance⟩, hC, hsep, hsub, ?_,
    F, hF, hcomp, rfl⟩
  change generalSeedMeasure.map F C = 1
  rw [Measure.map_apply_of_aemeasurable hF hC.measurableSet,
    show F ⁻¹' C = univ from eq_univ_of_forall hFC, measure_univ]


end GeneralObservation

/-- The full comparison for an actual red array and a locally finite continuum table,
under the deterministic same-shape division-time estimate at the chosen cutoff. -/
theorem discrete_continuum_full_bound {m : ℕ} {h T N Δ : ℝ}
    (hT : 0 ≤ T) (hTh : T < h) (hN : 0 < N) (hΔ : 0 ≤ Δ)
    {a : Leaves m ⌊N * h⌋₊} (hr : Red a []) {b : Cells}
    (hb : LocallyFiniteContinuum h b) (D : Skeleton T) (hD : D.data = truncate b T)
    (limitFull discreteFull : TreeClass false)
    (hl : IsCompletion false h ⟨b, none⟩ limitFull)
    (hd : IsCompletion false h ⟨discreteCells N a, some N⟩ discreteFull)
    (hshape : (discreteSkeletonOf hT hN hr).nodes = D.nodes)
    (he : ∀ u ∈ (discreteSkeletonOf hT hN hr).nodes,
      |(cell (discreteSkeletonOf hT hN hr).data u).division.getD T -
        (cell D.data u).division.getD T| ≤ Δ) :
    dist discreteFull limitFull ≤ 2 * (h - T) + 2 * Δ + 3 / N := by
  obtain ⟨q, hq, hcut⟩ := continuum_unmarked_truncation_bound (hT.trans_lt hTh) hb
  have hq' := completion_relation_unique hl hq
  have hd' := completion_relation_unique hd (discreteSkeletonOf_isCompletion (hT.trans hTh.le) hN hr false)
  let S := discreteSkeletonOf hT hN hr
  let hs := discreteSkeletonOf_data hT hN hr
  have hdiff := discrete_continuum_endpoint_bound S D hs hT hN hΔ hshape he
  apply coupled_unmarked_full_bound (discrete_markDomain S hs hT hN)
    (continuousChronology_markDomain D) hN hΔ hshape hdiff
  · rw [hd']
    exact discrete_unmarked_truncation_bound hT hTh.le hN hr
  · rw [hq']
    exact hcut hT hTh D hD

/-- A probability law carried by a closed subspace can be realized on that subspace
with the same observation relation and the same ambient pushforward. -/
theorem lawOf_on_closed_subspace {X : Type*} [MetricSpace X] (a : Experiment)
    (R : SampleTree → X → Prop) (C : Set X) (hC : IsClosed C) :
    letI := borel X
      ∀ ν : ProbabilityMeasure X, LawOf a R ν → ν.toMeasure C = 1 →
        letI := borel C
        ∃ ρ : ProbabilityMeasure C, LawOf a (fun s x => R s x.val) ρ ∧
          ρ.toMeasure.map ((↑) : C → X) = ν.toMeasure := by
  classical
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : MeasurableSpace C := borel C
  let : BorelSpace C := ⟨rfl⟩
  intro ν hν hνC
  obtain ⟨F, hF, hR, hmap⟩ := hν
  have hg : ∀ᵐ x ∂(ν : Measure X), x ∈ C := (mem_ae_iff_prob_eq_one hC.measurableSet).mpr hνC
  rw [← hmap] at hg
  have hFmem : ∀ᵐ ω ∂a.measure, F ω ∈ C :=
    (mem_ae_map_iff hF hC.measurableSet).mp hg
  have hne : C.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, measure_empty] at hνC
    exact zero_ne_one hνC
  let G (ω : a.Ω) : C := if h : F ω ∈ C then ⟨F ω, h⟩ else Classical.choice hne.to_subtype
  have hGF : ((↑) : C → X) ∘ G =ᵐ[a.measure] F := hFmem.mono fun ω hω => by
    simp [G, hω]
  have he := hC.isClosedEmbedding_subtypeVal.measurableEmbedding
  have hm : AEMeasurable G a.measure := he.aemeasurable_comp_iff.mp (hF.congr hGF.symm)
  have hprob : IsProbabilityMeasure (a.measure.map F) := hmap.symm ▸ inferInstanceAs (IsProbabilityMeasure ν.toMeasure)
  have hpa : IsProbabilityMeasure a.measure := (Measure.isProbabilityMeasure_map_iff hF).mp hprob
  have hpg : IsProbabilityMeasure (a.measure.map G) := (Measure.isProbabilityMeasure_map_iff hm).mpr hpa
  refine ⟨⟨a.measure.map G, hpg⟩, ⟨G, hm, ?_, rfl⟩, ?_⟩
  · filter_upwards [hR, hGF] with ω hω hG
    change ((G ω : C) : X) = F ω at hG
    rw [hG]
    exact hω
  · change (a.measure.map G).map ((↑) : C → X) = ν.toMeasure
    exact (he.measurable.aemeasurable.map_map_of_aemeasurable hm).trans
      ((Measure.map_congr hGF).trans hmap)


section Approximation

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A coupling bounds the closed-set error by the probability of a large displacement. -/
theorem event_le_thickening {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {F : Set X} (hF : IsClosed F) {A B : Ω → X}
    (ha : AEMeasurable A μ) (hb : AEMeasurable B μ) (r : ℝ) :
    μ.map A F ≤ μ.map B (Metric.cthickening r F) + μ {ω | r < dist (A ω) (B ω)} := by
  rw [Measure.map_apply_of_aemeasurable ha hF.measurableSet,
    Measure.map_apply_of_aemeasurable hb Metric.isClosed_cthickening.measurableSet]
  apply (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  by_cases h : r < dist (A ω) (B ω)
  · exact Or.inr h
  · exact Or.inl (Metric.mem_cthickening_of_dist_le _ _ _ _ hω
      (dist_comm (B ω) (A ω) ▸ le_of_not_gt h))

/-- Approximation in distribution by two families of truncations. For each requested
radius and probability error one can choose a cutoff with both bounds, the row bound
holding eventually. The couplings need only supply the displayed marginal inequalities. -/
theorem two_truncation_approximation_in_distribution
    {ι κ : Type*} {L : Filter ι} [L.IsCountablyGenerated]
    {μ : ι → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    {μcut : κ → ι → ProbabilityMeasure X} {νcut : κ → ProbabilityMeasure X}
    (hcut : ∀ j, Tendsto (μcut j) L (𝓝 (νcut j)))
    (happrox : ∀ r > (0 : ℝ), ∀ ε : ℝ≥0, 0 < ε → ∃ j,
      (∀ᶠ n in L, ∀ F : Set X, IsClosed F →
        (μ n : Measure X) F ≤ (μcut j n : Measure X) (Metric.cthickening r F) + ε) ∧
      (∀ F : Set X, IsClosed F →
        (νcut j : Measure X) F ≤ (ν : Measure X) (Metric.cthickening r F) + ε)) :
    Tendsto μ L (𝓝 ν) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro F hF
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε hfinite
  let η := ε / 4
  have hη : 0 < η := by dsimp [η]; positivity
  have hnear := tendsto_measure_cthickening_of_isClosed
    (μ := ν.toMeasure) (s := F) ⟨1, zero_lt_one, measure_ne_top _ _⟩ hF
  have hev : ∀ᶠ r : ℝ in 𝓝[Set.Ioi 0] 0,
      (ν : Measure X) (Metric.cthickening r F) < (ν : Measure X) F + η :=
    (hnear.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (ENNReal.lt_add_right hfinite.ne (ENNReal.coe_pos.mpr hη).ne'))
  obtain ⟨r, hnear', hr⟩ := (hev.and (self_mem_nhdsWithin (a := (0 : ℝ)))).exists
  change 0 < r at hr
  obtain ⟨j, hj, hj'⟩ := happrox (r / 3) (by positivity) η hη
  let G := Metric.cthickening (r / 3) F
  have hG : IsClosed G := Metric.isClosed_cthickening
  have hsub : Metric.cthickening (r / 3) G ⊆ Metric.cthickening r F := by
    have hlt : r / 3 < r / 2 := by linarith
    intro x hx
    have hx' := Metric.cthickening_subset_thickening' (by positivity) hlt G hx
    obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.mp hx'
    have hy' := Metric.cthickening_subset_thickening' (by positivity) hlt F hy
    obtain ⟨z, hz, hyz⟩ := Metric.mem_thickening_iff.mp hy'
    exact Metric.mem_cthickening_of_dist_le _ _ _ _ hz
      ((dist_triangle x y z).trans (by linarith))
  have hν : (νcut j : Measure X) G ≤ (ν : Measure X) F + η + η :=
    (hj' G hG).trans (add_le_add_left ((measure_mono hsub).trans hnear'.le) _)
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (hcut j) hG
  have hd : (ν : Measure X) F + (η : ℝ≥0∞) + η <
      (ν : Measure X) F + (η + η + η : ℝ≥0) := by
    rw [ENNReal.coe_add, ENNReal.coe_add, ← add_assoc, ← add_assoc]
    exact ENNReal.lt_add_right (by finiteness) (ENNReal.coe_pos.mpr hη).ne'
  have hevent := eventually_lt_of_limsup_lt (hlim.trans_lt (hν.trans_lt hd))
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hj, hevent] with n hn hn'
  calc
    (μ n : Measure X) F ≤ (μcut j n : Measure X) G + η := hn F hF
    _ ≤ ((ν : Measure X) F + (η + η + η : ℝ≥0)) + η := add_le_add_left hn'.le _
    _ = (ν : Measure X) F + ε := by
      rw [add_assoc, ← ENNReal.coe_add]
      congr 2
      exact NNReal.eq (by change ε.val / 4 + ε.val / 4 + ε.val / 4 + ε.val / 4 = ε.val; ring)

/-- Coupled form of the two-truncation lemma. One may use a different coupling at
each cutoff and row. The first marginals are the full row and the truncated limit
respectively, so the second coupling controls the final thickening of closed sets. -/
theorem two_truncation_approximation_of_couplings
    {ι κ : Type*} {L : Filter ι} [L.IsCountablyGenerated]
    {μ : ι → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    {μcut : κ → ι → ProbabilityMeasure X} {νcut : κ → ProbabilityMeasure X}
    (hcut : ∀ j, Tendsto (μcut j) L (𝓝 (νcut j)))
    (row : κ → ι → Measure (X × X)) (limit : κ → Measure (X × X))
    (hrow : ∀ j n, (row j n).map Prod.fst = (μ n).toMeasure ∧
      (row j n).map Prod.snd = (μcut j n).toMeasure)
    (hlimit : ∀ j, (limit j).map Prod.fst = (νcut j).toMeasure ∧
      (limit j).map Prod.snd = ν.toMeasure)
    (herror : ∀ r > (0 : ℝ), ∀ ε : ℝ≥0, 0 < ε → ∃ j,
      (∀ᶠ n in L, row j n {p | r < dist p.1 p.2} ≤ ε) ∧
      limit j {p | r < dist p.1 p.2} ≤ ε) :
    Tendsto μ L (𝓝 ν) := by
  apply two_truncation_approximation_in_distribution hcut
  intro r hr ε hε
  obtain ⟨j, hj, hj'⟩ := herror r hr ε hε
  refine ⟨j, ?_, ?_⟩
  · filter_upwards [hj] with n hn
    intro F hF
    have he := event_le_thickening (row j n) hF
      measurable_fst.aemeasurable measurable_snd.aemeasurable r
    rw [(hrow j n).1, (hrow j n).2] at he
    exact he.trans (add_le_add_right hn _)
  · intro F hF
    have he := event_le_thickening (limit j) hF
      measurable_fst.aemeasurable measurable_snd.aemeasurable r
    rw [(hlimit j).1, (hlimit j).2] at he
    exact he.trans (add_le_add_right hj' _)

end Approximation

section Survival

open ProbabilityTheory

/-- Disintegration over the small root atoms and a bound on the entire remaining tail. -/
theorem survival_conditioned_test_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (root : Ω → ℕ) (hroot : Measurable root)
    (hsurv : μ {ω | 0 < root ω} ≠ 0) (φ : Ω → ℝ) (hφ : Measurable φ)
    {M a b ε : ℝ} (hM : ∀ ω, |φ ω| ≤ M) (ha : |a| ≤ M) (hb : 0 ≤ b) (hε : 0 ≤ ε)
    (hsmall : ∀ k : ℕ, 0 < k → (k : ℝ) ≤ b →
      |(∫ ω, φ ω ∂cond μ {ω | root ω = k}) - a| ≤ ε) :
    let S := cond μ {ω | 0 < root ω}
    |(∫ ω, φ ω ∂S) - a| ≤ ε + 2 * M * S.real {ω | b < (root ω : ℝ)} := by
  classical
  dsimp only
  let surv : Set Ω := {ω | 0 < root ω}
  let S := cond μ surv
  let : IsProbabilityMeasure S := cond_isProbabilityMeasure hsurv
  have hsv : MeasurableSet surv := hroot (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℕ)))
  let G : Set Ω := {ω | 0 < root ω ∧ (root ω : ℝ) ≤ b}
  let B : Set Ω := {ω | b < (root ω : ℝ)}
  let ψ := fun ω => φ ω - a
  let E (k : ℕ) : Set Ω := {ω | root ω = k}
  have hE (k : ℕ) : MeasurableSet (E k) := hroot (measurableSet_singleton k)
  have hB : MeasurableSet B := measurableSet_lt measurable_const (measurable_of_countable _ |>.comp hroot)
  have hψ : Measurable ψ := hφ.sub measurable_const
  have hM₀ : 0 ≤ M := (abs_nonneg a).trans ha
  have hψb (ω : Ω) : ‖ψ ω‖ ≤ 2 * M := by
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith [hM ω])
  have hi : Integrable ψ S :=
    (integrable_const (2 * M)).mono' hψ.aestronglyMeasurable (Eventually.of_forall hψb)
  have hφint {ν : Measure Ω} [IsFiniteMeasure ν] : Integrable φ ν :=
    (integrable_const M).mono' hφ.aestronglyMeasurable
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hM ω)
  have hshift {ν : Measure Ω} [IsProbabilityMeasure ν] :
      (∫ ω, ψ ω ∂ν) = (∫ ω, φ ω ∂ν) - a := by
    rw [integral_sub hφint (integrable_const _)]
    simp
  let K := {k : ℕ // 0 < k ∧ (k : ℝ) ≤ b}
  have hGE : (⋃ k : K, E k) = G := by
    ext ω
    constructor
    · intro h
      obtain ⟨k, hk⟩ := mem_iUnion.mp h
      change root ω = (k : ℕ) at hk
      simpa only [G, mem_ofPred_eq, hk] using k.property
    · intro h
      exact mem_iUnion.mpr ⟨⟨root ω, h⟩, rfl⟩
  have hEd : Pairwise (fun i j : K => Disjoint (E i) (E j)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro ω hi hj
    exact hij (Subtype.ext (hi.symm.trans hj))
  have hslice (k : K) : ‖∫ ω in E k, ψ ω ∂S‖ ≤ ∫ _ in E k, ε ∂S := by
    have hweight : S.restrict (E k) = S (E k) • cond S (E k) := by
      ext V hV
      rw [Measure.restrict_apply hV, Measure.smul_apply, smul_eq_mul, mul_comm,
        cond_mul_eq_inter (hE k) V S, inter_comm]
    rw [integral_const]
    conv_lhs => rw [hweight, integral_smul_measure, norm_smul]
    rw [measureReal_def, Measure.restrict_apply_univ, smul_eq_mul]
    change ‖(S (E k)).toReal‖ * ‖∫ ω, ψ ω ∂cond S (E k)‖ ≤ (S (E k)).toReal * ε
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    by_cases hn : S (E k) = 0
    · simp [cond_eq_zero_of_meas_eq_zero hn, hε]
    · let : IsProbabilityMeasure (cond S (E k)) := cond_isProbabilityMeasure hn
      have he : surv ∩ E k = E k := inter_eq_right.mpr (fun ω hw =>
        show 0 < root ω from (show root ω = (k : ℕ) from hw) ▸ k.property.1)
      have he' : cond S (E k) = cond μ (E k) := by
        rw [show S = cond μ surv from rfl, cond_cond_eq_cond_inter hsv (hE k), he]
      rw [hshift, he', Real.norm_eq_abs]
      exact hsmall k k.property.1 k.property.2
  have hg : ‖∫ ω in G, ψ ω ∂S‖ ≤ ε := by
    have hsum := hasSum_integral_iUnion (μ := S) (f := ψ)
      (fun k : K => hE k) hEd hi.integrableOn
    have hsum' := hasSum_integral_iUnion (μ := S) (f := fun _ => ε)
      (fun k : K => hE k) hEd (integrable_const ε).integrableOn
    have hle := hsum.norm_le_of_bounded hsum' hslice
    rw [hGE, integral_const] at hle
    have hprob : S.real G ≤ 1 := measureReal_le_one
    exact hle.trans (by simpa using mul_le_mul_of_nonneg_right hprob hε)
  have hd : Disjoint B G := disjoint_left.mpr fun _ ht hg => (not_lt_of_ge hg.2) ht
  have hcov : B ∪ G = surv := by
    ext ω
    change (b < (root ω : ℝ) ∨ (0 < root ω ∧ (root ω : ℝ) ≤ b)) ↔ 0 < root ω
    constructor
    · rintro (hb' | ⟨hp, _⟩)
      · exact_mod_cast hb.trans_lt hb'
      · exact hp
    · intro hp
      exact (lt_or_ge b (root ω : ℝ)).imp_right (fun ht => ⟨hp, ht⟩)
  have hwhole : S.restrict surv = S := by
    change (cond μ surv).restrict surv = cond μ surv
    rw [ProbabilityTheory.cond, Measure.restrict_smul, Measure.restrict_restrict hsv, inter_self]
  have hG : MeasurableSet G := hGE ▸ MeasurableSet.iUnion (fun k : K => hE k)
  have hsplit : (∫ ω, ψ ω ∂S) = (∫ ω in B, ψ ω ∂S) + ∫ ω in G, ψ ω ∂S := by
    rw [← setIntegral_union hd hG hi.integrableOn hi.integrableOn, hcov, hwhole]
  rw [← hshift (ν := S), ← Real.norm_eq_abs, hsplit]
  calc
    _ ≤ ‖∫ ω in B, ψ ω ∂S‖ + ‖∫ ω in G, ψ ω ∂S‖ := norm_add_le _ _
    _ ≤ ε + 2 * M * S.real B := by
      rw [add_comm ε]
      exact add_le_add
        (norm_setIntegral_le_of_norm_le_const (measure_lt_top S B) fun ω _ => hψb ω) hg

/-- Small rescaled root mass in probability under survival and convergence along every
deterministic small-root sequence imply convergence of the survival-conditioned tests. -/
theorem survival_conditioned_mixing {Ω : ℕ → Type*} [∀ q, MeasurableSpace (Ω q)]
    (μ : ∀ q, Measure (Ω q)) [∀ q, IsFiniteMeasure (μ q)]
    (root : ∀ q, Ω q → ℕ) (hr : ∀ q, Measurable (root q))
    (φ : ∀ q, Ω q → ℝ) (hφ : ∀ q, Measurable (φ q))
    {N : ℕ → ℝ} (hN : Tendsto N atTop atTop) {a M : ℝ}
    (hM : ∀ q ω, |φ q ω| ≤ M) (ha : |a| ≤ M)
    (hs : ∀ᶠ q in atTop, μ q {ω | 0 < root q ω} ≠ 0)
    (htail : ∀ δ > 0, Tendsto (fun q =>
      (cond (μ q) {ω | 0 < root q ω}).real {ω | δ * N q < (root q ω : ℝ)})
      atTop (𝓝 0))
    (hexact : ∀ k : ℕ → ℕ, (∀ q, 0 < k q) →
      Tendsto (fun q => (k q : ℝ) / N q) atTop (𝓝 0) →
      Tendsto (fun q => ∫ ω, φ q ω ∂cond (μ q) {ω | root q ω = k q}) atTop (𝓝 a)) :
    Tendsto (fun q => ∫ ω, φ q ω ∂cond (μ q) {ω | 0 < root q ω}) atTop (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := small_root_uniform_test_bound hN
    (fun q k => ∫ ω, φ q ω ∂cond (μ q) {ω | root q ω = k}) hexact (ε / 2) (half_pos hε)
  have ht := (htail δ hδ).const_mul (2 * M)
  rw [mul_zero] at ht
  filter_upwards [hs, hb, hN.eventually (eventually_ge_atTop 0),
    ht.eventually (gt_mem_nhds (half_pos hε))] with q hsq hbq hNq htq
  rw [Real.dist_eq]
  exact (survival_conditioned_test_error (μ q) (root q) (hr q) hsq (φ q) (hφ q)
    (hM q) ha (mul_nonneg hδ.le hNq) (half_pos hε).le hbq).trans_lt (by linarith)

/-- Survival-conditioned weak convergence for any Borel observation. Exact and
survival laws need only agree with the conditional observations on the relevant
tails of rows. -/
theorem survival_conditioned_weak {Ω : ℕ → Type*} [∀ q, MeasurableSpace (Ω q)]
    {B : Type*} [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
    (μ : ∀ q, Measure (Ω q)) [∀ q, IsFiniteMeasure (μ q)]
    (root : ∀ q, Ω q → ℕ) (hr : ∀ q, Measurable (root q))
    (obs : ∀ q, Ω q → B) (hm : ∀ q, Measurable (obs q))
    {N : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    (exact : ℕ → ℕ → ProbabilityMeasure B) (surv : ℕ → ProbabilityMeasure B)
    (ν : ProbabilityMeasure B)
    (hs : ∀ᶠ q in atTop, (surv q).toMeasure =
      (cond (μ q) {ω | 0 < root q ω}).map (obs q))
    (htail : ∀ δ > 0, Tendsto (fun q =>
      (cond (μ q) {ω | 0 < root q ω}).real {ω | δ * N q < (root q ω : ℝ)}) atTop (𝓝 0))
    (he : ∀ k : ℕ → ℕ, (∀ q, 0 < k q) →
      Tendsto (fun q => (k q : ℝ) / N q) atTop (𝓝 0) →
      (∀ᶠ q in atTop, (exact q (k q)).toMeasure =
        (cond (μ q) {ω | root q ω = k q}).map (obs q)) ∧
      Tendsto (fun q => exact q (k q)) atTop (𝓝 ν)) :
    Tendsto surv atTop (𝓝 ν) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro φ
  let a := ∫ y, φ y ∂ν.toMeasure
  have hφ (y : B) : |φ y| ≤ ‖φ‖ := by
    simpa only [Real.norm_eq_abs] using φ.norm_coe_le_norm y
  have ha : |a| ≤ ‖φ‖ := by
    rw [← Real.norm_eq_abs]
    simpa only [a, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
      norm_integral_le_of_norm_le_const (μ := ν.toMeasure)
        (Eventually.of_forall φ.norm_coe_le_norm)
  have hpos : ∀ᶠ q in atTop, μ q {ω | 0 < root q ω} ≠ 0 := by
    filter_upwards [hs] with q hq
    intro hn
    rw [cond_eq_zero_of_meas_eq_zero hn, Measure.map_zero] at hq
    exact (zero_ne_one : (0 : ℝ≥0∞) ≠ 1)
      ((congrArg (fun ρ : Measure B => ρ univ) hq).symm.trans (measure_univ : (surv q).toMeasure univ = 1))
  have hc := survival_conditioned_mixing μ root hr
    (fun q ω => φ (obs q ω)) (fun q => φ.continuous.measurable.comp (hm q))
    hN (fun q ω => hφ (obs q ω)) ha hpos htail ?_
  · apply hc.congr'
    filter_upwards [hs] with q hq
    rw [hq, integral_map (hm q).aemeasurable φ.continuous.measurable.aestronglyMeasurable]
  · intro k hk hsmall
    obtain ⟨hm', ht⟩ := he k hk hsmall
    apply (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht φ).congr'
    filter_upwards [hm'] with q hq
    rw [hq, integral_map (hm q).aemeasurable φ.continuous.measurable.aestronglyMeasurable]

end Survival

end DerridaRetaux.Genealogy
