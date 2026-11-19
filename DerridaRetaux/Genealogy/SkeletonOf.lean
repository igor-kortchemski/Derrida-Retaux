module

public import DerridaRetaux.Genealogy.Chronology
public import DerridaRetaux.Genealogy.TreeBlocks
public import DerridaRetaux.Genealogy.CellSystem
public import DerridaRetaux.Genealogy.Population

/-! # Skeletons of discrete and continuum cell tables -/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped NNReal

namespace DerridaRetaux.Genealogy

open TransferProfile

/-- The source coherence conditions on an untruncated cell table. -/
structure CellTableCoherent (a : Cells) : Prop where
  root : ∃ v, a [] = some v ∧ v.birth = 0
  bounds : ∀ {u v}, a u = some v → 0 ≤ v.birth ∧ 0 ≤ v.mass
  lifetime : ∀ {u v t}, a u = some v → v.division = some t → v.birth < t
  daughters : ∀ {i u w}, a (i :: u) = some w →
    (∃ v, a u = some v ∧ v.division = some w.birth) ∧
      ∀ j < i, ∃ z, a (j :: u) = some z ∧ z.birth = w.birth
  divides : ∀ {u v t}, a u = some v → v.division = some t →
    ∃ w, a (0 :: u) = some w ∧ w.birth = t

private theorem truncate_eq_some_iff {a : Cells} {T : ℝ} {u : Word} {w : Cell} :
    truncate a T u = some w ↔ ∃ v, a u = some v ∧ v.birth ≤ T ∧
      w = {v with division := v.division.filter (· ≤ T)} := by
  cases h : a u with
  | none => simp [truncate, h]
  | some v =>
    by_cases hb : v.birth ≤ T <;> simp [truncate, h, hb, eq_comm]

private theorem division_filter_eq_some {d : Option ℝ} {T t : ℝ} :
    d.filter (· ≤ T) = some t ↔ d = some t ∧ t ≤ T := by
  cases d with
  | none => simp
  | some r => by_cases hr : r ≤ T <;> simp [Option.filter, hr] <;> aesop

/-- A coherent table with finitely many births through a nonnegative cutoff yields a skeleton. -/
@[no_expose] def truncate_valid {a : Cells} {T : ℝ} (hT : 0 ≤ T) (ha : CellTableCoherent a)
    (hf : {u | ∃ v, a u = some v ∧ v.birth ≤ T}.Finite) :
    {S : Skeleton T // S.data = truncate a T} := by
  classical
  let d := truncate a T
  let nodes := hf.toFinset
  have hm (u : Word) : u ∈ nodes ↔ ∃ v, a u = some v ∧ v.birth ≤ T :=
    hf.mem_toFinset
  have hget {u : Word} {v : Cell} (hv : a u = some v) (hb : v.birth ≤ T) :
      cell d u = {v with division := v.division.filter (· ≤ T)} := by
    have he := truncate_eq_some_iff.mpr ⟨v, hv, hb, rfl⟩
    simp [d, cell, he]
  have hdiv {u : Word} {v : Cell} {t : ℝ} (hv : a u = some v) (ht : v.division = some t)
      (htT : t ≤ T) : (cell d u).division = some t := by
    rw [hget hv ((ha.lifetime hv ht).le.trans htT)]
    exact division_filter_eq_some.mpr ⟨ht, htT⟩
  let r := ha.root.choose
  have hr := ha.root.choose_spec.1
  have hr0 := ha.root.choose_spec.2
  have hrT : r.birth ≤ T := hr0.symm ▸ hT
  refine ⟨⟨nodes, ?_, d, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · refine ⟨(hm []).mpr ⟨r, hr, hrT⟩, ?_⟩
    intro i u hi
    obtain ⟨w, hw, hwT⟩ := (hm _).mp hi
    obtain ⟨⟨v, hv, hd⟩, hs⟩ := ha.daughters hw
    refine ⟨(hm _).mpr ⟨v, hv, (ha.lifetime hv hd).le.trans hwT⟩, ?_⟩
    intro j hj
    obtain ⟨z, hz, hb⟩ := hs j hj
    exact (hm _).mpr ⟨z, hz, hb.le.trans hwT⟩
  · intro u
    rw [hm]
    constructor
    · intro h
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨v, hv, hb, _⟩ := truncate_eq_some_iff.mp hw
      exact ⟨v, hv, hb⟩
    · rintro ⟨v, hv, hb⟩
      exact Option.isSome_iff_exists.mpr ⟨_, truncate_eq_some_iff.mpr ⟨v, hv, hb, rfl⟩⟩
  · rw [hget hr hrT]
    exact hr0
  · intro u hu
    obtain ⟨v, hv, hb⟩ := (hm _).mp hu
    rw [hget hv hb]
    exact ⟨⟨(ha.bounds hv).1, hb⟩, (ha.bounds hv).2⟩
  · intro u hu
    constructor
    · intro hd
      obtain ⟨v, hv, hb⟩ := (hm _).mp hu
      rw [hget hv hb] at hd
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hd
      obtain ⟨hd, htT⟩ := division_filter_eq_some.mp ht
      obtain ⟨w, hw, hwt⟩ := ha.divides hv hd
      exact (hm _).mpr ⟨w, hw, hwt.le.trans htT⟩
    · intro hd
      obtain ⟨w, hw, hb⟩ := (hm _).mp hd
      obtain ⟨⟨v, hv, hd⟩, _⟩ := ha.daughters hw
      exact Option.isSome_iff_exists.mpr ⟨_, hdiv hv hd hb⟩
  · intro u t ht
    cases hd : d u with
    | none =>
      have hdefault : (default : Cell).division = none := rfl
      simp [cell, hd, hdefault] at ht
    | some w =>
      obtain ⟨v, hv, hb, rfl⟩ := truncate_eq_some_iff.mp hd
      rw [hget hv hb] at ht ⊢
      obtain ⟨ht, htT⟩ := division_filter_eq_some.mp ht
      exact ⟨(ha.lifetime hv ht).le, htT⟩
  · intro i u hu
    obtain ⟨w, hw, hb⟩ := (hm _).mp hu
    obtain ⟨⟨v, hv, hd⟩, _⟩ := ha.daughters hw
    rw [hget hw hb]
    exact hdiv hv hd hb

/-- A cell born exactly at the cutoff is retained with infinite division. -/
theorem truncate_birth_at_cut {a : Cells} (ha : CellTableCoherent a)
    {T : ℝ} {u : Word} {v : Cell} (hv : a u = some v) (hb : v.birth = T) :
    truncate a T u = some {v with division := none} := by
  apply truncate_eq_some_iff.mpr
  refine ⟨v, hv, hb.le, ?_⟩
  cases hd : v.division with
  | none => rfl
  | some t =>
    have ht := (ha.lifetime hv hd).not_ge
    simp [Option.filter, ← hb, ht]

private theorem generalCells_coherent {h x : ℝ} {f : ℝ → ℝ → ℝ}
    (P : TransferProfile h f) (hx : 0 ≤ x) (ω : GeneralSeeds)
    (hl : ∀ u v t, generalCells h f x ω u = some v → v.division = some t → v.birth < t) :
    CellTableCoherent (generalCells h f x ω) where
  root := ⟨_, rfl, rfl⟩
  bounds := fun {u v} hv =>
    let h := generalCells_valid P.h_pos hx f ω u v hv
    ⟨h.1, h.2.2.1⟩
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

/-- The limiting cell table admits a skeleton simultaneously at every cutoff below the horizon. -/
theorem ae_limitCells_skeleton {c h x : ℝ} (hc : Admissible c h) (hx : 0 ≤ x) :
    ∀ᵐ ω ∂seedMeasure, ∀ T ∈ Ico 0 h, ∃ S : Skeleton T,
      S.data = truncate (limitCells c h x ω) T := by
  let P := transferProfile_signed hc
  have hp : ∀ᵐ ω ∂generalSeedMeasure, ∀ T ∈ Ico 0 h, ∃ S : Skeleton T,
      S.data = truncate (limitCells c h x ω.1) T := by
    filter_upwards [ae_generalCells_locallyFinite P hx, ae_generalCells_division_gt_birth P hx,
      generalCells_ae_eq_limitCells hc hx] with ω hf hl he
    intro T hT
    rw [← he]
    let S := truncate_valid hT.1 (generalCells_coherent P hx ω hl) (hf T hT.2)
    exact ⟨S.val, S.property⟩
  change (∀ᵐ ω ∂seedMeasure.prod seedMeasure, _) at hp
  exact (Measure.ae_ae_of_ae_prod hp).mono fun _ hw => hw.exists.choose_spec

section Discrete

variable {m H : ℕ} {a : Leaves m H} {N T : ℝ}

/-- The stored division time is one grid step after the unique branching vertex. -/
private theorem cellDivision_some_iff {w : Word} {t : ℝ} :
    cellDivision N a w = some t ↔
      ∃ v, CellBranch a w v ∧ ((v.length : ℝ) + 1) / N = t := by
  classical
  unfold cellDivision
  split
  · rename_i hb
    constructor
    · intro ht
      exact ⟨hb.choose, hb.choose_spec, Option.some.inj ht⟩
    · rintro ⟨v, hv, ht⟩
      rw [cellBranch_unique hb.choose_spec hv, ht]
  · rename_i hb
    simp [show ¬ ∃ v, CellBranch a w v ∧ ((v.length : ℝ) + 1) / N = t from
      fun ⟨v, hv, _⟩ => hb ⟨v, hv⟩]

private theorem discreteCells_record {w : Word} {c : Cell}
    (hc : discreteCells N a w = some c) :
    ∃ v, StartsCell a v ∧ cellLabel a v = w ∧
      c = ⟨(v.length : ℝ) / N, (vertexMass a v : ℝ) / N, cellDivision N a w⟩ := by
  obtain ⟨v, hv, hl⟩ := (discreteCells_isSome_iff N a w).mp (by simp [hc])
  exact ⟨v, hv, hl, (Option.some.inj ((discreteCells_valid N a hv hl).symm.trans hc)).symm⟩

private theorem exists_slot_of_rank (s : Finset ℕ) (j : ℕ) (hj : j < s.card) :
    ∃ i ∈ s, (s.filter (· < i)).card = j := by
  let e := s.orderIsoOfFin (k := s.card) rfl
  let k : Fin s.card := ⟨j, hj⟩
  refine ⟨(e k).val, (e k).property, ?_⟩
  calc
    _ = (Finset.Iio k).card := by
      refine Finset.card_bij' (fun i hi => e.symm ⟨i, (Finset.mem_filter.mp hi).1⟩)
        (fun l _ => (e l).val) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_Iio, e.symm_apply_lt]
        exact (Finset.mem_filter.mp hi).2
      · intro l hl
        exact Finset.mem_filter.mpr ⟨(e l).property, e.strictMono (Finset.mem_Iio.mp hl)⟩
      · intro i hi
        simp
      · intro l hl
        change e.symm (e l) = l
        exact e.symm_apply_apply l
    _ = j := Fin.card_Iio k

private theorem branch_daughter {u w : Word} (hu : CellBranch a w u) {j : ℕ}
    (hj : j < (posSlots a u).card) :
    ∃ c, discreteCells N a (j :: w) = some c ∧ c.birth = ((u.length : ℝ) + 1) / N := by
  obtain ⟨i, hi, hr⟩ := exists_slot_of_rank _ _ hj
  have hs : StartsCell a (i :: u) := ⟨(mem_posSlots_iff.mp hi).2, Or.inr hu.2.2⟩
  have hl : cellLabel a (i :: u) = j :: w := by simp [cellLabel, hu.2.2, hu.2.1, hr]
  exact ⟨_, discreteCells_valid N a hs hl, by simp⟩

private theorem discreteCells_coherent (hN : 0 < N) (hr : Red a []) :
    CellTableCoherent (discreteCells N a) where
  root := ⟨_, discreteCells_valid N a ⟨hr, Or.inl rfl⟩ rfl, by simp⟩
  bounds := by
    intro w c hc
    obtain ⟨v, _, _, rfl⟩ := discreteCells_record hc
    exact ⟨by positivity, by positivity⟩
  lifetime := by
    intro w c t hc ht
    obtain ⟨v, hv, hl, rfl⟩ := discreteCells_record hc
    obtain ⟨b, hb, rfl⟩ := cellDivision_some_iff.mp ht
    obtain ⟨u, ⟨huv, hu, hul⟩, _⟩ := unary_chains_partition_red hb.1
    have he := cellLabel_unique_start hv hu (hl.trans (hul.trans hb.2.1).symm)
    have hlen : (v.length : ℝ) ≤ b.length := by
      exact_mod_cast he.symm ▸ huv.length_le
    exact div_lt_div_of_pos_right (by linarith) hN
  daughters := by
    intro i w c hc
    obtain ⟨v, hv, hl, rfl⟩ := discreteCells_record hc
    cases v with
    | nil => simp [cellLabel] at hl
    | cons k u =>
      have hb := hv.2.resolve_left (List.cons_ne_nil _ _)
      change 2 ≤ (posSlots a u).card at hb
      simp only [cellLabel, ite_eq_left hb, List.cons.injEq] at hl
      have hu : CellBranch a w u :=
        ⟨Red.of_suffix (List.suffix_cons _ _) hv.1, hl.2, hb⟩
      obtain ⟨r, ⟨_, hs, hrl⟩, _⟩ := unary_chains_partition_red hu.1
      refine ⟨⟨_, discreteCells_valid N a hs (hrl.trans hu.2.1), ?_⟩, ?_⟩
      · apply cellDivision_some_iff.mpr
        exact ⟨u, hu, by simp⟩
      · intro j hj
        have hk : k ∈ posSlots a u :=
          mem_posSlots_iff.mpr ⟨hv.1.2.1 k (by simp), hv.1⟩
        have hcard := Finset.card_le_card (Finset.filter_subset (· < k) (posSlots a u))
        obtain ⟨z, hz, hzb⟩ := branch_daughter (N := N) hu
          (show j < (posSlots a u).card from (hj.trans_le (le_of_eq hl.1.symm)).trans_le hcard)
        exact ⟨z, hz, by simpa using hzb⟩
  divides := by
    intro w c t hc ht
    obtain ⟨v, _, _, rfl⟩ := discreteCells_record hc
    obtain ⟨b, hb, rfl⟩ := cellDivision_some_iff.mp ht
    exact branch_daughter hb (by have := hb.2.2; omega)

private theorem discreteCells_finite_births :
    {w | ∃ v, discreteCells N a w = some v ∧ v.birth ≤ T}.Finite := by
  let words := (Finset.range (H + 1)).biUnion (wordsOfLength m)
  apply ((words.image (cellLabel a)).finite_toSet).subset
  rintro w ⟨c, hc, _⟩
  obtain ⟨v, hv, rfl, _⟩ := discreteCells_record hc
  exact Finset.mem_image.mpr ⟨v, Finset.mem_biUnion.mpr
    ⟨v.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hv.1.1),
      mem_wordsOfLength.mpr ⟨rfl, hv.1.2.1⟩⟩, rfl⟩

/-- Construct a truncated discrete skeleton for an array whose root is red. -/
@[no_expose] def discreteSkeletonOf (hT : 0 ≤ T) (hN : 0 < N) (hr : Red a []) : Skeleton T :=
  (truncate_valid hT (discreteCells_coherent hN hr) discreteCells_finite_births).val

@[simp] theorem discreteSkeletonOf_data (hT : 0 ≤ T) (hN : 0 < N) (hr : Red a []) :
    (discreteSkeletonOf (N := N) hT hN hr).data = truncate (discreteCells N a) T :=
  (truncate_valid hT (discreteCells_coherent hN hr) discreteCells_finite_births).property

/-- At a nonnegative cutoff and positive scale, skeleton existence is equivalent to a red root. -/
theorem discreteSkeletonOf_exists_iff (hT : 0 ≤ T) (hN : 0 < N) :
    (∃ S : Skeleton T, S.data = truncate (discreteCells N a) T) ↔ Red a [] := by
  constructor
  · rintro ⟨S, hs⟩
    have hd := (S.support_eq []).mpr S.plane.1
    rw [hs] at hd
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hd
    obtain ⟨v, hv, _, _⟩ := truncate_eq_some_iff.mp hw
    obtain ⟨u, hu, _, _⟩ := discreteCells_record hv
    exact Red.of_suffix List.nil_suffix hu.1
  · intro hr
    exact ⟨discreteSkeletonOf hT hN hr, discreteSkeletonOf_data hT hN hr⟩

/-- At a nonnegative grid cutoff the constructed skeleton recovers the red-edge tree,
its distance, and its incident marks. -/
theorem discreteSkeletonOf_chronology (hT : 0 ≤ T) (hN : 0 < N) (hr : Red a [])
    (hH : ⌊N * T⌋₊ ≤ H) :
    let S := discreteSkeletonOf hT hN hr
    let hs := discreteSkeletonOf_data hT hN hr
    let f := fun p : RedEdgePoint N T a => Chronology.project (discreteEdgePoint S hs hT hN p)
    Function.Surjective f ∧
      (∀ p q, dist (f p) (f q) = p.val.2 + q.val.2 - 2 * min (min p.val.2 q.val.2)
        (((commonAncestor p.val.1 q.val.1).length : ℝ) / N)) ∧
      (discreteRep S hs hT hN).graph = {z | ∃ p : RedEdgePoint N T a, f p = z.1 ∧
        (vertexMass a p.val.1 : ℝ) / N - ((p.val.1.length : ℝ) / N - p.val.2) = z.2.val} :=
  discrete_chronology_reconstruction _ _ hT hN hH

/-- The constructed skeleton satisfies the full discrete completion relation. -/
theorem discreteSkeletonOf_isCompletion {h : ℝ} (hh : 0 ≤ h) (hN : 0 < N)
    {a : Leaves m ⌊N * h⌋₊} (hr : Red a []) (marked : Bool) :
    IsCompletion marked h ⟨discreteCells N a, some N⟩
      (Quot.mk (Same marked)
        (discreteRep (discreteSkeletonOf hh hN hr) (discreteSkeletonOf_data hh hN hr) hh hN)) := by
  exact full_discrete_isCompletion hh hN _
    ((discreteSkeletonOf_data hh hN hr).trans (truncate_full_discreteCells hh hN a)) marked

end Discrete

section Reconstruction

variable {m H : ℕ} {a : Leaves m H} {N T : ℝ}

/-- Each red vertex determines a unique pair consisting of its cell label and its grid age. -/
theorem red_vertex_cell_age {u : Word} (hu : Red a u) :
    ∃! p : Word × ℕ, ∃ s : Word, s <:+ u ∧ StartsCell a s ∧
      cellLabel a s = cellLabel a u ∧ p = (cellLabel a s, u.length - s.length) := by
  obtain ⟨s, ⟨hsu, hs, hl⟩, huniq⟩ := unary_chains_partition_red hu
  refine ⟨_, ⟨s, hsu, hs, hl, rfl⟩, ?_⟩
  rintro p ⟨v, hvu, hv, hvl, rfl⟩
  rw [huniq v ⟨hvu, hv, hvl⟩]

private theorem red_same_label_inj {u v : Word} (hu : Red a u) (hv : Red a v)
    (hl : cellLabel a u = cellLabel a v) (hd : u.length = v.length) : u = v := by
  rcases cellLabel_suffix_comparable (u.length + v.length) u v le_rfl hu hv hl with h | h
  · exact h.eq_of_length hd
  · exact (h.eq_of_length hd.symm).symm

private theorem red_at_depth_of_start {u : Word} (hu : Red a u) (k : ℕ)
    (hk : u.length ≤ k) (hH : k ≤ H)
    (he : ∀ v, CellBranch a (cellLabel a u) v → k ≤ v.length) :
    ∃ v, Red a v ∧ cellLabel a v = cellLabel a u ∧ v.length = k := by
  induction k with
  | zero => exact ⟨u, hu, rfl, Nat.le_zero.mp hk⟩
  | succ k ih =>
    by_cases h : u.length ≤ k
    · obtain ⟨v, hv, hl, hd⟩ := ih h (by omega) (fun w hw => (Nat.le_succ _).trans (he w hw))
      have hn : ¬ 2 ≤ (posSlots a v).card := by
        intro hc
        have := he v ⟨hv, hl, hc⟩
        omega
      obtain ⟨i, hi⟩ := hv.exists_red_child (by omega)
      exact ⟨i.val :: v, hi, by simp [cellLabel, hn, hl], by simp [hd]⟩
    · exact ⟨u, hu, rfl, by omega⟩

/-- At every observation time, cell labels biject red vertices at the grid depth with living cells. -/
theorem discrete_red_slice_bijective (S : Skeleton T)
    (hs : S.data = truncate (discreteCells N a) T) (hN : 0 < N)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hH : ⌊N * T⌋₊ ≤ H) :
    Set.BijOn (cellLabel a) (↑(redSet a ⌊N * t⌋₊) : Set Word)
      {w | w ∈ S.nodes ∧ alive (cell S.data w) t} := by
  have hgrid (j : ℕ) := grid_birth_le hN ht.1 j
  have hlength : ⌊N * t⌋₊ ≤ H :=
    (Nat.floor_mono (mul_le_mul_of_nonneg_left ht.2 hN.le)).trans hH
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨hd, hr⟩ := mem_redSet.mp hu
    obtain ⟨v, ⟨hvu, hv, hl⟩, _⟩ := unary_chains_partition_red hr
    have hb := (hgrid _).mpr (hvu.length_le.trans_eq hd)
    have he := discrete_truncate_cell (N := N) hv (hb.trans ht.2)
    rw [hl, ← hs] at he
    refine ⟨(S.support_eq _).mp (by simp [he]), ?_⟩
    simp only [alive, cell, he, Option.getD_some]
    refine ⟨hb, ?_⟩
    intro r hdr
    obtain ⟨b, hbranch, htime⟩ := cellDivision_some_iff.mp (division_filter_eq_some.mp hdr).1
    have hle : u.length ≤ b.length := by
      rcases cellLabel_suffix_comparable (u.length + b.length) u b le_rfl
        (mem_redSet.mp hu).2 hbranch.1 hbranch.2.1.symm with h | h
      · exact h.length_le
      · by_cases hbu : b = u
        · rw [hbu]
        · have hlt := cellLabel_length_lt_of_branch hbranch.1 (mem_redSet.mp hu).2
            h hbu hbranch.2.2
          rw [hbranch.2.1] at hlt
          exact (lt_irrefl _ hlt).elim
    rw [← htime]
    have hnot : ¬ b.length + 1 ≤ ⌊N * t⌋₊ := by omega
    simpa only [Nat.cast_add, Nat.cast_one] using lt_of_not_ge (mt (hgrid _).mp hnot)
  · intro u hu v hv hl
    obtain ⟨hu', hur⟩ := mem_redSet.mp hu
    obtain ⟨hv', hvr⟩ := mem_redSet.mp hv
    exact red_same_label_inj hur hvr hl (hu'.trans hv'.symm)
  · intro w hw
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ((S.support_eq w).mpr hw.1)
    have halive := hw.2
    rw [hs] at hc
    obtain ⟨d, hd, _, rfl⟩ := truncate_eq_some_iff.mp hc
    obtain ⟨v, hv, hl, rfl⟩ := discreteCells_record hd
    have hread : cell S.data w =
        ⟨(v.length : ℝ) / N, (vertexMass a v : ℝ) / N,
          (cellDivision N a w).filter (· ≤ T)⟩ := by
      rw [cell, hs, hc]
      rfl
    rw [hread] at halive
    have hb : v.length ≤ ⌊N * t⌋₊ := (hgrid _).mp halive.1
    have hend (b : Word) (hbranch : CellBranch a (cellLabel a v) b) :
        ⌊N * t⌋₊ ≤ b.length := by
      by_contra! hlt
      have htime : ((b.length : ℝ) + 1) / N ≤ t := by
        simpa only [Nat.cast_add, Nat.cast_one] using (hgrid (b.length + 1)).mpr hlt
      have hdiv : cellDivision N a w = some (((b.length : ℝ) + 1) / N) :=
        cellDivision_some_iff.mpr ⟨b, hl ▸ hbranch, rfl⟩
      have hkept := division_filter_eq_some.mpr ⟨hdiv, htime.trans ht.2⟩
      exact (not_lt_of_ge htime) (halive.2 _ hkept)
    obtain ⟨u, hu, hlu, hdu⟩ := red_at_depth_of_start hv.1 _ hb hlength hend
    exact ⟨u, mem_redSet.mpr ⟨hdu, hu⟩, hlu.trans hl⟩

/-- The grid population is the multiset of scaled red-vertex masses at the observation depth. -/
theorem discrete_skeleton_reconstruction (S : Skeleton T)
    (hs : S.data = truncate (discreteCells N a) T) (hN : 0 < N)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hH : ⌊N * T⌋₊ ≤ H) :
    population ⟨discreteCells N a, some N⟩ S t =
      ⟨(redSet a ⌊N * t⌋₊).val.map fun u => ((vertexMass a u : ℝ) / N).toNNReal⟩ := by
  classical
  let R := redSet a ⌊N * t⌋₊
  let L := S.nodes.filter fun w => alive (cell S.data w) t
  have hj := discrete_red_slice_bijective S hs hN ht hH
  have hL : R.image (cellLabel a) = L := by
    ext w
    rw [Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨u, hu, h⟩ => h ▸ hj.mapsTo hu, fun hw => hj.surjOn hw⟩
  unfold population
  change Atoms.mk (L.val.map _) = _
  rw [← hL, Finset.image_val_of_injOn hj.injOn, Multiset.map_map]
  apply congrArg Atoms.mk
  apply Multiset.map_congr rfl
  intro u hu
  have huR : u ∈ redSet a ⌊N * t⌋₊ := hu
  obtain ⟨hd, hr⟩ := mem_redSet.mp huR
  have huT : u.length ≤ ⌊N * T⌋₊ :=
    hd.trans_le (Nat.floor_mono (mul_le_mul_of_nonneg_left ht.2 hN.le))
  have he := discrete_cut_offset_of_red (a := a) (T := T) (N := N) (le_trans ht.1 ht.2) hN hr huT
  rw [← hs] at he
  unfold cellOffset at he
  apply congrArg Real.toNNReal
  change (cell S.data (cellLabel a u)).mass + (⌊N * t⌋₊ : ℝ) / N -
    (cell S.data (cellLabel a u)).birth = (vertexMass a u : ℝ) / N
  rw [← hd]
  linarith

/-- The discrete skeleton built from a red-root array reconstructs its population on the cut. -/
theorem discreteSkeletonOf_population (hT : 0 ≤ T) (hN : 0 < N) (hr : Red a [])
    {t : ℝ} (ht : t ∈ Icc 0 T) (hH : ⌊N * T⌋₊ ≤ H) :
    population ⟨discreteCells N a, some N⟩ (discreteSkeletonOf hT hN hr) t =
      ⟨(redSet a ⌊N * t⌋₊).val.map fun u => ((vertexMass a u : ℝ) / N).toNNReal⟩ :=
  discrete_skeleton_reconstruction _ (discreteSkeletonOf_data hT hN hr) hN ht hH

end Reconstruction

/-- Matching atoms by living cell label, the grid moves each location by at most one grid step. -/
theorem skeleton_grid_location_gap {T N t : ℝ} (hN : 0 < N) (ht : 0 ≤ t)
    (S : Skeleton T) (u : Word) :
    let v := cell S.data u
    dist (v.mass + grid ⟨S.data, some N⟩ t - v.birth).toNNReal
      (v.mass + t - v.birth).toNNReal ≤ 1 / N := by
  have hl : (⌊N * t⌋₊ : ℝ) / N ≤ t :=
    (div_le_iff₀ hN).mpr (by simpa only [mul_comm t N] using Nat.floor_le (mul_nonneg hN.le ht))
  have hu : t - (⌊N * t⌋₊ : ℝ) / N < 1 / N := by
    rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hN, mul_comm t N]
    linarith [Nat.lt_floor_add_one (N * t)]
  dsimp [grid]
  refine (abs_max_sub_max_le_abs _ _ (0 : ℝ)).trans ?_
  rw [show (cell S.data u).mass + (⌊N * t⌋₊ : ℝ) / N - (cell S.data u).birth -
      ((cell S.data u).mass + t - (cell S.data u).birth) =
      (⌊N * t⌋₊ : ℝ) / N - t by ring, abs_of_nonpos (sub_nonpos.mpr hl)]
  linarith

/-- The matching of grid and continuous atoms yields the same bound in the population metric. -/
theorem skeleton_grid_population_gap {T N t : ℝ} (hN : 0 < N) (ht : 0 ≤ t)
    (S : Skeleton T) :
    atomDist (population ⟨S.data, some N⟩ S t) (population ⟨S.data, none⟩ S t) ≤ 1 / N := by
  unfold population
  exact atomDist_map_le _ _ _ (by positivity) (fun u _ => skeleton_grid_location_gap hN ht S u)

end DerridaRetaux.Genealogy
