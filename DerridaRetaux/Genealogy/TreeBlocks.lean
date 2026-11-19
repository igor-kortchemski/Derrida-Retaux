module

public import DerridaRetaux.Genealogy.TreeKernel

/-! # Leaf blocks and conditioning in the discrete tree -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace DerridaRetaux.Genealogy

/-- Legal vertices use reverse words, so ancestry is the suffix relation. -/
def LegalVertex (m H : ℕ) (u : Word) : Prop :=
  u.length ≤ H ∧ ∀ i ∈ u, i < m

private theorem index_lt_pow {m : ℕ} :
    ∀ (u : Word), (∀ i ∈ u, i < m) → index m u < m ^ u.length
  | [], _ => by simp [index]
  | i :: u, hu => by
    have hi := hu i (by simp)
    have ht := index_lt_pow u (fun j hj => hu j (by simp [hj]))
    simp only [index, List.length_cons, pow_succ]
    calc
      index m u * m + i < index m u * m + m := Nat.add_lt_add_left hi _
      _ = (index m u + 1) * m := by rw [Nat.succ_mul]
      _ ≤ m ^ u.length * m := Nat.mul_le_mul_right _ ht

private theorem index_append (m : ℕ) (u v : Word) :
    index m (u ++ v) = index m v * m ^ u.length + index m u := by
  induction u with
  | nil => simp [index]
  | cons i u ih => simp only [List.cons_append, index, List.length_cons, pow_succ, ih]; ring

private theorem index_inj_of_length {m : ℕ} (hm : 1 ≤ m) :
    ∀ (u v : Word), (∀ i ∈ u, i < m) → (∀ i ∈ v, i < m) →
      u.length = v.length → index m u = index m v → u = v
  | [], v, _, _, hl, _ => by simpa using hl.symm
  | i :: u, [], _, _, hl, _ => by simp at hl
  | i :: u, j :: v, hu, hv, hl, he => by
    have hi : i < m := hu i (by simp)
    have hj : j < m := hv j (by simp)
    have hmod := congrArg (· % m) he
    have hdiv := congrArg (· / m) he
    simp only [index, Nat.mul_comm (index m u) m, Nat.mul_comm (index m v) m,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
    have hm' : 0 < m := hm
    simp only [index, Nat.mul_comm (index m u) m, Nat.mul_comm (index m v) m,
      Nat.mul_add_div hm', Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj, Nat.add_zero] at hdiv
    rw [hmod, index_inj_of_length hm u v (fun t ht => hu t (by simp [ht]))
      (fun t ht => hv t (by simp [ht])) (by simpa using hl) hdiv]

theorem vertexBlock_end_le {m H : ℕ} {u : Word} (hu : LegalVertex m H u) :
    (index m u + 1) * m ^ (H - u.length) ≤ m ^ H := by
  calc
    _ ≤ m ^ u.length * m ^ (H - u.length) := Nat.mul_le_mul_right _ (index_lt_pow u hu.2)
    _ = m ^ H := by rw [← pow_add, Nat.add_sub_of_le hu.1]

/-- The slot of a leaf in the block of a legal vertex, indexed locally by a word. -/
def vertexLeafSlot {m H : ℕ} (hm : 1 ≤ m) {u : Word} (hu : LegalVertex m H u)
    (w : Fin (H - u.length) → Fin m) : Fin (m ^ H) :=
  ⟨index m u * m ^ (H - u.length) + leafCode m (H - u.length) w,
    leafCode_offset_lt m H _ _ hm w (vertexBlock_end_le hu)⟩

/-- Restriction of a leaf array to a legal vertex's block. -/
def vertexBlock {m H : ℕ} (hm : 1 ≤ m) (a : Leaves m H) {u : Word}
    (hu : LegalVertex m H u) : LeafArray m (H - u.length) :=
  fun w => a (vertexLeafSlot hm hu w)

theorem vertexMass_eq_blockRoot {m H : ℕ} (hm : 1 ≤ m) (a : Leaves m H)
    {u : Word} (hu : LegalVertex m H u) :
    vertexMass a u = treeRoot m (H - u.length) (vertexBlock hm a hu) :=
  subtreeMass_leafCode m H hm a _ _ (vertexBlock_end_le hu)

private theorem vertexLeafSlot_injective {m H : ℕ} (hm : 1 ≤ m)
    {u : Word} (hu : LegalVertex m H u) : Function.Injective (vertexLeafSlot hm hu) := by
  intro w z he
  apply leafCode_injective m hm
  have hv := congrArg Fin.val he
  change _ + leafCode m _ w = _ + leafCode m _ z at hv
  omega

private theorem vertexLeafSlot_div {m H : ℕ} (hm : 1 ≤ m) {u : Word}
    (hu : LegalVertex m H u) (w : Fin (H - u.length) → Fin m) :
    (vertexLeafSlot hm hu w).val / m ^ (H - u.length) = index m u := by
  have hp : 0 < m ^ (H - u.length) := Nat.pow_pos hm
  simp [vertexLeafSlot, Nat.mul_comm (index m u), Nat.mul_add_div hp,
    Nat.div_eq_of_lt (leafCode_lt m hm _ w)]

/-- If two blocks share a leaf, the shallower vertex is an ancestor of the deeper one. -/
theorem suffix_of_shared_slot {m H : ℕ} (hm : 1 ≤ m) {u v : Word}
    (hu : LegalVertex m H u) (hv : LegalVertex m H v) (hl : u.length ≤ v.length)
    {w : Fin (H - u.length) → Fin m} {z : Fin (H - v.length) → Fin m}
    (he : vertexLeafSlot hm hu w = vertexLeafSlot hm hv z) : u <:+ v := by
  let d := v.length - u.length
  let t := v.take d
  let s := v.drop d
  have hts : t ++ s = v := List.take_append_drop d v
  have ht : t.length = d := by simp [t, d]
  have hs : s.length = u.length := by simp [s, d, Nat.sub_sub_self hl]
  have hd : H - u.length = (H - v.length) + d := by
    have := hv.1
    dsimp [d]
    omega
  have hi : index m u = index m v / m ^ d := by
    rw [← vertexLeafSlot_div hm hu w, he, hd, pow_add, ← Nat.div_div_eq_div_mul,
      vertexLeafSlot_div]
  have htlegal : ∀ i ∈ t, i < m := by
    intro i hi
    apply hv.2 i
    rw [← hts]
    exact List.mem_append_left _ hi
  have hslegal : ∀ i ∈ s, i < m := by
    intro i hi
    apply hv.2 i
    rw [← hts]
    exact List.mem_append_right _ hi
  have hdiv : index m v / m ^ d = index m s := by
    have hp : 0 < m ^ d := Nat.pow_pos hm
    rw [← hts, index_append, ht, Nat.mul_comm (index m s), Nat.mul_add_div hp,
      Nat.div_eq_of_lt (by simpa [ht] using index_lt_pow t htlegal), Nat.add_zero]
  have hus := index_inj_of_length hm u s hu.2 hslegal hs.symm (hi.trans hdiv)
  exact ⟨t, by rw [hus, hts]⟩

/-- Finite antichain of legal vertices, with an index for each block. -/
structure LeafFrontier (m H : ℕ) (ι : Type*) where
  word : ι → Word
  legal : ∀ i, LegalVertex m H (word i)
  incomparable : ∀ ⦃i j⦄, i ≠ j → ¬ word i <:+ word j

namespace LeafFrontier

variable {m H : ℕ} {ι : Type*} (F : LeafFrontier m H ι)

abbrev height (i : ι) : ℕ := H - (F.word i).length

abbrev BlockIndex (i : ι) := Fin (F.height i) → Fin m

def blockSlots (hm : 1 ≤ m) : (Σ i, F.BlockIndex i) → Fin (m ^ H) :=
  fun x => vertexLeafSlot hm (F.legal x.1) x.2

theorem blockSlots_injective (hm : 1 ≤ m) : Function.Injective (F.blockSlots hm) := by
  rintro ⟨i, w⟩ ⟨j, z⟩ he
  have hslot : vertexLeafSlot hm (F.legal i) w = vertexLeafSlot hm (F.legal j) z := he
  by_cases hij : i = j
  · subst j
    rw [vertexLeafSlot_injective hm (F.legal i) hslot]
  · rcases le_total (F.word i).length (F.word j).length with hl | hl
    · exact (F.incomparable hij (suffix_of_shared_slot hm (F.legal i) (F.legal j) hl hslot)).elim
    · exact (F.incomparable (Ne.symm hij)
        (suffix_of_shared_slot hm (F.legal j) (F.legal i) hl hslot.symm)).elim

abbrev Exterior (hm : 1 ≤ m) := {s : Fin (m ^ H) // s ∉ Set.range (F.blockSlots hm)}

def slotEquiv (hm : 1 ≤ m) : (Σ i, F.BlockIndex i) ⊕ F.Exterior hm ≃ Fin (m ^ H) :=
  Equiv.ofBijective (Sum.elim (F.blockSlots hm) Subtype.val) (by
    constructor
    · intro s t h
      cases s with
      | inl s =>
        cases t with
        | inl t => exact congrArg Sum.inl (F.blockSlots_injective hm h)
        | inr t => exact (t.property ⟨s, h⟩).elim
      | inr s =>
        cases t with
        | inl t => exact (s.property ⟨t, h.symm⟩).elim
        | inr t => exact congrArg Sum.inr (Subtype.ext h)
    · intro s
      by_cases h : s ∈ Set.range (F.blockSlots hm)
      · obtain ⟨x, hx⟩ := h
        exact ⟨Sum.inl x, hx⟩
      · exact ⟨Sum.inr ⟨s, h⟩, rfl⟩)

/-- Split a leaf array into the frontier blocks and the remaining slots. -/
def split (hm : 1 ≤ m) :
    Leaves m H ≃ᵐ ((i : ι) → LeafArray m (F.height i)) × (F.Exterior hm → ℕ) :=
  (MeasurableEquiv.piCongrLeft (fun _ => ℕ) (F.slotEquiv hm).symm).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ => ℕ)).trans
      ((MeasurableEquiv.piCurry (fun _ _ => ℕ)).prodCongr (MeasurableEquiv.refl _)))

@[simp] theorem split_block (hm : 1 ≤ m) (a : Leaves m H) (i : ι) :
    (F.split hm a).1 i = vertexBlock hm a (F.legal i) := by
  funext w
  change (MeasurableEquiv.piCongrLeft (fun _ => ℕ) (F.slotEquiv hm).symm a)
    (Sum.inl ⟨i, w⟩) = _
  have he := MeasurableEquiv.piCongrLeft_apply_apply (F.slotEquiv hm).symm
    (β := fun _ => ℕ) a (F.slotEquiv hm (Sum.inl ⟨i, w⟩))
  rw [Equiv.symm_apply_apply] at he
  exact he

@[simp] theorem split_exterior (hm : 1 ≤ m) (a : Leaves m H) (s : F.Exterior hm) :
    (F.split hm a).2 s = a s.val := by
  change (MeasurableEquiv.piCongrLeft (fun _ => ℕ) (F.slotEquiv hm).symm a)
    (Sum.inr s) = _
  have he := MeasurableEquiv.piCongrLeft_apply_apply (F.slotEquiv hm).symm
    (β := fun _ => ℕ) a (F.slotEquiv hm (Sum.inr s))
  rw [Equiv.symm_apply_apply] at he
  exact he

abbrev blockLaw (Y : PMF ℕ) (p : ℝ) (i : ι) : Measure (LeafArray m (F.height i)) :=
  Measure.pi fun _ => (initLaw Y p).toMeasure

instance exteriorFintype (hm : 1 ≤ m) : Fintype (F.Exterior hm) :=
  Fintype.ofFinite _

abbrev exteriorLaw (hm : 1 ≤ m) (Y : PMF ℕ) (p : ℝ) : Measure (F.Exterior hm → ℕ) :=
  Measure.pi fun _ => (initLaw Y p).toMeasure

end LeafFrontier

/-- The leaf-array law before conditioning in the discrete experiment. -/
abbrev leafLaw (m H : ℕ) (Y : PMF ℕ) (p : ℝ) : Measure (Leaves m H) :=
  Measure.pi fun _ => (initLaw Y p).toMeasure

private theorem measurePreserving_curry {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    MeasurePreserving (MeasurableEquiv.piCurry (fun (i : ι) (_ : κ i) => ℕ))
      (Measure.pi fun _ => μ) (Measure.pi fun i => Measure.pi fun _ : κ i => μ) := by
  let e := MeasurableEquiv.piCurry (fun (i : ι) (_ : κ i) => ℕ)
  refine ⟨e.measurable, ?_⟩
  apply Measure.ext_of_singleton
  intro f
  have hf : e ⁻¹' {f} = {e.symm f} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h => e.injective (h.trans (e.apply_symm_apply f).symm),
      fun h => h ▸ e.apply_symm_apply f⟩
  change (Measure.pi fun _ => μ).map e _ = _
  rw [MeasurableEquiv.map_apply, hf]
  simp [Measure.pi_singleton, Fintype.prod_sigma, e, MeasurableEquiv.coe_piCurry_symm,
    Sigma.uncurry]

/-- The leaf-array splitting equivalence carries the product law to the block/exterior product. -/
theorem LeafFrontier.measurePreserving_split {m H : ℕ} {ι : Type*} [Fintype ι]
    (F : LeafFrontier m H ι) (hm : 1 ≤ m) (Y : PMF ℕ) (p : ℝ) :
    MeasurePreserving (F.split hm) (leafLaw m H Y p)
      ((Measure.pi (F.blockLaw Y p)).prod (F.exteriorLaw hm Y p)) := by
  classical
  let μ := (initLaw Y p).toMeasure
  let e := MeasurableEquiv.piCurry (fun (i : ι) (_ : F.BlockIndex i) => ℕ)
  let ν := F.exteriorLaw hm Y p
  have hc := measurePreserving_curry (κ := F.BlockIndex) μ
  have hp : MeasurePreserving (Prod.map e id)
      ((Measure.pi fun _ : Σ i, F.BlockIndex i => μ).prod ν)
      ((Measure.pi (F.blockLaw Y p)).prod ν) := by
    refine ⟨e.measurable.prodMap measurable_id, ?_⟩
    rw [← Measure.map_prod_map _ _ e.measurable measurable_id, hc.map_eq, Measure.map_id]
  exact hp.comp ((measurePreserving_sumPiEquivProdPi (fun _ => μ)).comp
      (measurePreserving_piCongrLeft (fun _ => μ) (F.slotEquiv hm).symm))

/-- All the frontier masses jointly have the product of their height-specific recursion laws. -/
theorem LeafFrontier.massVector_law {m H : ℕ} {ι : Type*} [Fintype ι]
    (F : LeafFrontier m H ι) (hm : 1 ≤ m) (Y : PMF ℕ) (p : ℝ) :
    MeasurePreserving (fun a i => vertexMass a (F.word i)) (leafLaw m H Y p)
      (Measure.pi fun i => (law m Y p (F.height i)).toMeasure) := by
  have hroot (i : ι) : MeasurePreserving (treeRoot m (F.height i)) (F.blockLaw Y p i)
      (law m Y p (F.height i)).toMeasure :=
    ⟨measurable_treeRoot _ _, treeRoot_law m hm (initLaw Y p) (F.height i)⟩
  have h := (measurePreserving_pi _ _ hroot).comp
    (measurePreserving_fst.comp (F.measurePreserving_split hm Y p))
  simpa [Function.comp_def, vertexMass_eq_blockRoot hm _ (F.legal _)] using h

def singletonFrontier {m H : ℕ} {u : Word} (hu : LegalVertex m H u) :
    LeafFrontier m H Unit where
  word := fun _ => u
  legal := fun _ => hu
  incomparable := fun _ _ h => (h (Subsingleton.elim _ _)).elim

/-- A legal vertex of remaining height `H - u.length` has the recursion law at that height. -/
theorem subtree_law_at_vertex {m H : ℕ} (hm : 1 ≤ m) (Y : PMF ℕ) (p : ℝ)
    {u : Word} (hu : LegalVertex m H u) :
    (leafLaw m H Y p).map (fun a => vertexMass a u) =
      (law m Y p (H - u.length)).toMeasure :=
  ((measurePreserving_eval _ ()).comp ((singletonFrontier hu).massVector_law hm Y p)).map_eq

/-- The information visible at a frontier consists of its masses and the exterior leaves. -/
def LeafFrontier.visible {m H : ℕ} {ι : Type*} (F : LeafFrontier m H ι) (hm : 1 ≤ m)
    (a : Leaves m H) : (ι → ℕ) × (F.Exterior hm → ℕ) :=
  (fun i => vertexMass a (F.word i), (F.split hm a).2)

/-- Every legal mass outside the strict descendants is determined by the visible information. -/
theorem LeafFrontier.mass_factors_through_visible {m H : ℕ} {ι : Type*}
    (F : LeafFrontier m H ι) (hm : 1 ≤ m) {u : Word} (hu : LegalVertex m H u)
    (hstrict : ∀ i, F.word i <:+ u → F.word i = u) :
    (fun a : Leaves m H => vertexMass a u).FactorsThrough (F.visible hm) := by
  intro a b hab
  change vertexMass a u = vertexMass b u
  have hmasses := congrArg Prod.fst hab
  have hleaves := congrArg Prod.snd hab
  generalize hn : H - u.length = n
  induction n generalizing u with
  | zero =>
      by_cases h : ∃ i, F.word i = u
      · obtain ⟨i, rfl⟩ := h
        exact congrFun hmasses i
      let w : Fin (H - u.length) → Fin m := fun j => Fin.elim0 (Fin.cast hn j)
      let s := vertexLeafSlot hm hu w
      have hs : s ∉ Set.range (F.blockSlots hm) := by
        rintro ⟨⟨i, z⟩, hz⟩
        have hd := (F.legal i).1
        have hlen : (F.word i).length ≤ u.length := by have := hu.1; omega
        exact h ⟨i, hstrict i (suffix_of_shared_slot hm (F.legal i) hu hlen hz)⟩
      have heq : a s = b s := by
        simpa [LeafFrontier.visible] using congrFun hleaves ⟨s, hs⟩
      have hi : index m u < m ^ H := by
        have := hu.1
        have hdepth : u.length = H := by omega
        simpa [hdepth] using index_lt_pow u hu.2
      have hslot : s = ⟨index m u, hi⟩ := by
        apply Fin.ext
        have hc := leafCode_lt m hm _ w
        have hp : m ^ (H - u.length) = 1 := by rw [hn, pow_zero]
        have hw : leafCode m (H - u.length) w = 0 := by omega
        simp [s, vertexLeafSlot, hp, hw]
      simpa [vertexMass, hn, subtreeMass, hi, hslot] using heq
  | succ n ih =>
      by_cases h : ∃ i, F.word i = u
      · obtain ⟨i, rfl⟩ := h
        exact congrFun hmasses i
      have hd : u.length < H := by omega
      rw [vertexMass_parent_eq m H a u hd, vertexMass_parent_eq m H b u hd]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply ih (u := i.val :: u)
      · refine ⟨by simpa using hd, ?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact i.isLt
        · exact hu.2 j hj
      · intro j hj
        rw [List.suffix_cons_iff] at hj
        exact hj.elim id (fun hj => (h ⟨j, hstrict j hj⟩).elim)
      · simp only [List.length_cons]
        omega

/-- The total root mass can be read from frontier masses and exterior leaves. -/
theorem LeafFrontier.root_factors_through_visible {m H : ℕ} {ι : Type*}
    (F : LeafFrontier m H ι) (hm : 1 ≤ m) :
    (fun a : Leaves m H => vertexMass a []).FactorsThrough (F.visible hm) :=
  F.mass_factors_through_visible hm (by simp [LegalVertex])
    (fun _ h => List.suffix_nil.mp h)

/-- Every root-conditioning event in the discrete experiment is determined by the visible data. -/
theorem LeafFrontier.rootEvent_factors_through_visible {m H : ℕ} {ι : Type*}
    (F : LeafFrontier m H ι) (hm : 1 ≤ m) (event : ℕ → Prop) :
    (fun a : Leaves m H => event (vertexMass a [])).FactorsThrough (F.visible hm) :=
  fun _ _ h => congrArg event (F.root_factors_through_visible hm h)

private theorem map_cond_preimage {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} (hf : Measurable f) {A : Set β} (hA : MeasurableSet A) :
    (cond μ (f ⁻¹' A)).map f = cond (μ.map f) A := by
  ext B hB
  rw [Measure.map_apply hf hB, cond_apply (hf hA), cond_apply hA,
    Measure.map_apply hf hA, Measure.map_apply hf (hA.inter hB), Set.preimage_inter]

/-- The frontier blocks have the product of their individual root-conditioned laws given
their masses and a positive-probability history determined by the visible information. -/
theorem LeafFrontier.cond_blocks {m H : ℕ} {ι : Type*} [Fintype ι]
    (F : LeafFrontier m H ι) (hm : 1 ≤ m) (Y : PMF ℕ) (p : ℝ) (k : ι → ℕ)
    (history : Set (Leaves m H))
    (hvis : (fun a => a ∈ history).FactorsThrough (F.visible hm))
    (hne : leafLaw m H Y p (history ∩ {a | ∀ i, vertexMass a (F.word i) = k i}) ≠ 0)
    (B : (i : ι) → Set (LeafArray m (F.height i))) (hB : ∀ i, MeasurableSet (B i)) :
    cond (leafLaw m H Y p) (history ∩ {a | ∀ i, vertexMass a (F.word i) = k i})
      {a | ∀ i, vertexBlock hm a (F.legal i) ∈ B i} =
      ∏ i, cond (F.blockLaw Y p i) {b | treeRoot m (F.height i) b = k i} (B i) := by
  let E : (ι → ℕ) → Set (F.Exterior hm → ℕ) := fun z =>
    {x | Function.extend (F.visible hm) (fun a => a ∈ history) (fun _ => False) (z, x)}
  let A : Set ((i : ι) → LeafArray m (F.height i)) :=
    Set.pi Set.univ fun i => {b | treeRoot m (F.height i) b = k i}
  have hA : MeasurableSet A := Set.to_countable A |>.measurableSet
  have hE : MeasurableSet (E k) := Set.to_countable (E k) |>.measurableSet
  have hslice : (F.split hm) ⁻¹' (A ×ˢ E k) =
      history ∩ {a | ∀ i, vertexMass a (F.word i) = k i} := by
    ext a
    change ((F.split hm a).1 ∈ A ∧ (F.split hm a).2 ∈ E k) ↔ _
    have hf : ((F.split hm a).1 ∈ A) ↔ ∀ i, vertexMass a (F.word i) = k i := by
      simp [A, vertexMass_eq_blockRoot hm a (F.legal _)]
    rw [hf]
    change ((∀ i, vertexMass a (F.word i) = k i) ∧
      Function.extend (F.visible hm) (fun x => x ∈ history) (fun _ => False)
        (k, (F.split hm a).2)) ↔
      a ∈ history ∧ (∀ i, vertexMass a (F.word i) = k i)
    by_cases hk : ∀ i, vertexMass a (F.word i) = k i
    · have hv : (k, (F.split hm a).2) = F.visible hm a := by
        exact Prod.ext (funext hk).symm rfl
      simp [hk, hv, hvis.extend_apply]
    · simp [hk]
  have he := F.measurePreserving_split hm Y p
  have hEn : F.exteriorLaw hm Y p (E k) ≠ 0 := by
    intro hzero
    apply hne
    rw [← hslice, ← Measure.map_apply he.measurable (hA.prod hE), he.map_eq,
      Measure.prod_prod, hzero, mul_zero]
  let D : Set (((i : ι) → LeafArray m (F.height i)) × (F.Exterior hm → ℕ)) :=
    Set.pi Set.univ B ×ˢ Set.univ
  have hD : MeasurableSet D := Set.to_countable D |>.measurableSet
  have htest : (F.split hm) ⁻¹' D = {a | ∀ i, vertexBlock hm a (F.legal i) ∈ B i} := by
    ext a
    simp [D]
  have hc := map_cond_preimage (leafLaw m H Y p) he.measurable (hA.prod hE)
  rw [he.map_eq, hslice] at hc
  rw [← htest, ← Measure.map_apply he.measurable hD, hc]
  exact fixed_frontier_factorization m Y p F.height k (F.exteriorLaw hm Y p) E B hB hEn

/-- The children of a legal nonleaf vertex in their original slot order. -/
def childrenFrontier {m H : ℕ} {u : Word} (hu : LegalVertex m H u)
    (hd : u.length < H) : LeafFrontier m H (Fin m) where
  word i := i.val :: u
  legal i := by
    refine ⟨by simpa using hd, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact i.isLt
    · exact hu.2 j hj
  incomparable := by
    intro i j hij hs
    rcases List.suffix_cons_iff.mp hs with he | hs
    · exact hij (Fin.ext ((List.cons.inj he).1))
    · have hlen := hs.sublist.length_le
      simp at hlen

/-- The vector of child masses from the actual array. -/
def vertexChildMasses {m H : ℕ} (u : Word) (a : Leaves m H) : Fin m → ℕ :=
  fun i => vertexMass a (i.val :: u)

/-- At a nonleaf vertex the child mass vector has the product law at its children's height. -/
theorem vertexChildMasses_law {m H : ℕ} (hm : 1 ≤ m) (Y : PMF ℕ) (p : ℝ)
    {u : Word} (hu : LegalVertex m H u) (hd : u.length < H) :
    MeasurePreserving (vertexChildMasses u) (leafLaw m H Y p)
      (Measure.pi fun _ : Fin m => (law m Y p (H - (u.length + 1))).toMeasure) :=
  (childrenFrontier hu hd).massVector_law hm Y p

/-- Conditioning the actual array on a vertex mass gives the root-conditioned child vector. -/
theorem vertexChildMasses_cond_law {m H : ℕ} (hm : 1 ≤ m) (Y : PMF ℕ) (p : ℝ)
    {u : Word} (hu : LegalVertex m H u) (hd : u.length < H) (k : ℕ) :
    (cond (leafLaw m H Y p) {a | vertexMass a u = k}).map (vertexChildMasses u) =
      cond (Measure.pi fun _ : Fin m => (law m Y p (H - (u.length + 1))).toMeasure)
        {x | childArrayRoot x = k} := by
  let A : Set (Fin m → ℕ) := {x | childArrayRoot x = k}
  have hA : MeasurableSet A := Set.to_countable A |>.measurableSet
  have hpre : vertexChildMasses u ⁻¹' A = {a : Leaves m H | vertexMass a u = k} := by
    ext a
    simp [A, childArrayRoot, childArraySum, vertexChildMasses, vertexMass_parent_eq m H a u hd]
  have h := vertexChildMasses_law hm Y p hu hd
  rw [← hpre, map_cond_preimage _ h.measurable hA, h.map_eq]

/-- Red-child slots and positive entries of the child vector have the same count at a red parent. -/
theorem posSlots_card_eq_childPositiveCount {m H : ℕ} {a : Leaves m H} {u : Word}
    (hu : Red a u) (hd : u.length < H) :
    (posSlots a u).card = childPositiveCount (vertexChildMasses u a) := by
  classical
  unfold childPositiveCount
  symm
  refine Finset.card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
  · intro i hi
    exact (mem_posSlots_iff_mass hu hd).mpr ⟨i.isLt, (Finset.mem_filter.mp hi).2⟩
  · intro i hi
    obtain ⟨him, hp⟩ := (mem_posSlots_iff_mass hu hd).mp hi
    exact ⟨⟨i, him⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩

/-- The convolution kernel for positive children of an actual legal vertex. -/
theorem vertex_positiveChildren_count_formula_conv {m H : ℕ} (hm : 2 ≤ m)
    (Y : PMF ℕ) (p : ℝ) {u : Word} (hu : LegalVertex m H u) (hd : u.length < H)
    (k r : ℕ) (hk : 0 < k) (hr : 1 ≤ r) (hrm : r ≤ m) :
    let n := H - (u.length + 1)
    (cond (leafLaw m H Y p) {a | vertexMass a u = k}
      {a | childPositiveCount (vertexChildMasses u a) = r}).toReal =
      ((m.choose r : ℝ) * (prob m Y p n 0) ^ (m - r)) /
        ((m : ℝ) * ((m : ℝ) - 1) ^ (r - 1) * wPos m Y p (n + 1) k) *
          convPow (wPos m Y p n) r (k + 1) := by
  dsimp only
  have hμ := vertexChildMasses_cond_law (show 1 ≤ m by omega) Y p hu hd k
  have hmeas := (vertexChildMasses_law (show 1 ≤ m by omega) Y p hu hd).measurable
  let B : Set (Fin m → ℕ) := {x | childPositiveCount x = r}
  have hB : MeasurableSet B := Set.to_countable B |>.measurableSet
  change (ProbabilityTheory.cond (leafLaw m H Y p) {a | vertexMass a u = k}
    (vertexChildMasses u ⁻¹' B)).toReal = _
  rw [← Measure.map_apply hmeas hB, hμ]
  exact positiveChildren_count_formula_conv hm Y p _ k r hk hr hrm

/-- The countable range of actual truncated cell tables, at fixed observation scales. -/
def DiscreteSkeleton (m H : ℕ) (N T : ℝ) :=
  Set.range (fun a : Leaves m H => truncate (discreteCells N a) T)

instance {m H : ℕ} {N T : ℝ} : Countable (DiscreteSkeleton m H N T) :=
  Set.countable_range _

instance {m H : ℕ} {N T : ℝ} : MeasurableSpace (DiscreteSkeleton m H N T) := ⊤

instance {m H : ℕ} {N T : ℝ} : MeasurableSingletonClass (DiscreteSkeleton m H N T) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The observed truncated cell table with its range as the observation space. -/
def discreteSkeleton {m H : ℕ} (N T : ℝ) (a : Leaves m H) : DiscreteSkeleton m H N T :=
  ⟨truncate (discreteCells N a) T, ⟨a, rfl⟩⟩

/-- Mixing the leaf laws conditional on the observed truncated cell table recovers the
root-conditioned array law of the discrete experiment. -/
theorem discrete_array_conditional_on_skeleton (m H : ℕ) (Y : PMF ℕ) (p N T : ℝ)
    (event : ℕ → Prop) {B : Set (Leaves m H)} (hB : MeasurableSet B) :
    let μ := leafLaw m H Y p
    let A := {a : Leaves m H | event (vertexMass a [])}
    (∑' s, cond μ A (discreteSkeleton N T ⁻¹' {s}) *
      arrayConditionalOnSkeleton μ A (discreteSkeleton N T) s B) = cond μ A B :=
  array_conditional_on_skeleton _ _ _ (measurable_of_countable _) hB


/-- The ordered positive-slot blocks retain their own root-conditioned laws, given the
entire child mass vector and a visible history. A zero slot carries no test. -/
theorem positiveChildBlocks_cond {m H : ℕ} (hm : 1 ≤ m) (Y : PMF ℕ) (p : ℝ)
    {u : Word} (hu : LegalVertex m H u) (hd : u.length < H)
    (x : Fin m → ℕ) (history : Set (Leaves m H))
    (hvis : (fun a => a ∈ history).FactorsThrough ((childrenFrontier hu hd).visible hm))
    (hne : leafLaw m H Y p (history ∩ {a | vertexChildMasses u a = x}) ≠ 0)
    (B : (i : Fin m) → Set (LeafArray m (H - (u.length + 1))))
    (hB : ∀ i, MeasurableSet (B i)) :
    cond (leafLaw m H Y p) (history ∩ {a | vertexChildMasses u a = x})
      {a | ∀ i, 0 < x i → vertexBlock hm a ((childrenFrontier hu hd).legal i) ∈ B i} =
      ∏ i ∈ Finset.univ.filter (fun i => 0 < x i),
        cond ((childrenFrontier hu hd).blockLaw Y p i)
          {b | treeRoot m (H - (u.length + 1)) b = x i} (B i) := by
  let F := childrenFrontier hu hd
  let A i : Set (LeafArray m (F.height i)) := {b | treeRoot m (F.height i) b = x i}
  let D (i : Fin m) : Set (LeafArray m (F.height i)) := if 0 < x i then B i else Set.univ
  have hD i : MeasurableSet (D i) := by
    by_cases hp : 0 < x i
    · exact (show D i = B i from ite_eq_left hp) ▸ hB i
    · exact (show D i = Set.univ from ite_eq_right hp) ▸ MeasurableSet.univ
  have hvec : {a : Leaves m H | ∀ i, vertexMass a (F.word i) = x i} =
      {a | vertexChildMasses u a = x} := by
    ext a
    exact ⟨fun h => funext h, fun h i => congrFun h i⟩
  have hcond := F.cond_blocks hm Y p x history hvis (by rwa [hvec]) D hD
  rw [hvec] at hcond
  have htest : {a | ∀ i, vertexBlock hm a (F.legal i) ∈ D i} =
      {a | ∀ i, 0 < x i → vertexBlock hm a (F.legal i) ∈ B i} := by
    ext a
    simp only [Set.mem_ofPred_eq]
    apply forall_congr'
    intro i
    by_cases hp : 0 < x i
    · rw [show D i = B i from ite_eq_left hp]
      exact ⟨fun h _ => h, fun h => h hp⟩
    · rw [show D i = Set.univ from ite_eq_right hp]
      exact ⟨fun _ h => (hp h).elim, fun _ => Set.mem_univ _⟩
  rw [htest] at hcond
  rw [hcond, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hp : 0 < x i
  · rw [ite_eq_left hp, show D i = B i from ite_eq_left hp]
    rfl
  · rw [ite_eq_right hp]
    have hcoord : F.blockLaw Y p i (A i) ≠ 0 := by
      intro hzero
      apply hne
      have hpre : (F.split hm) ⁻¹' (Set.pi Set.univ A ×ˢ Set.univ) =
          {a | vertexChildMasses u a = x} := by
        rw [← hvec]
        ext a
        simp [A, vertexMass_eq_blockRoot hm a (F.legal _)]
      apply measure_mono_null Set.inter_subset_right
      have hrect : MeasurableSet (Set.pi Set.univ A ×ˢ (Set.univ : Set (F.Exterior hm → ℕ))) :=
        ((Set.to_countable (Set.pi Set.univ A)).measurableSet).prod MeasurableSet.univ
      rw [← hpre, ← Measure.map_apply (F.split hm).measurable hrect,
        (F.measurePreserving_split hm Y p).map_eq, Measure.prod_prod,
        Measure.pi_pi, Finset.prod_eq_zero (Finset.mem_univ i) hzero, zero_mul]
    change cond (F.blockLaw Y p i) (A i) (D i) = 1
    rw [show D i = Set.univ by simp [D, hp], cond_apply' MeasurableSet.univ, Set.inter_univ,
      ENNReal.inv_mul_cancel hcoord (measure_ne_top _ _)]

private theorem leafCode_cast {m n h : ℕ} (e : n = h) (w : Fin h → Fin m) :
    leafCode m n (fun i => w (Fin.cast e i)) = leafCode m h w := by
  subst h
  rfl

private theorem parentBlock_childMasses {m H : ℕ} (hm : 1 ≤ m)
    (a : Leaves m H) {u : Word} (hu : LegalVertex m H u) (hd : u.length < H) :
    let n := H - (u.length + 1)
    let e : H - u.length = n + 1 := by dsimp [n]; omega
    vertexChildMasses u a = fun (i : Fin m) =>
      treeRoot m n (fun w => vertexBlock hm a hu (fun j => Fin.cons (α := fun _ => Fin m) i w (Fin.cast e j))) := by
  dsimp only
  funext i
  change vertexMass a ((childrenFrontier hu hd).word i) = _
  rw [vertexMass_eq_blockRoot hm a ((childrenFrontier hu hd).legal i)]
  congr 1
  funext w
  apply congrArg a
  apply Fin.ext
  have he : H - u.length = (H - (u.length + 1)) + 1 := by omega
  change (Fin (H - (u.length + 1)) → Fin m) at w
  simp only [vertexLeafSlot, childrenFrontier, index, List.length_cons, leafCode_cast]
  rw [leafCode_cons m (H - (u.length + 1)) i w,
    show m ^ (H - u.length) = m ^ (H - (u.length + 1)) * m by rw [he, pow_succ]]
  ring

/-- Before reaching a fixed vertex, a unary exploration sees the ancestor path and the
positive slots at its strict ancestors. -/
def UnaryHistory {m H : ℕ} (a : Leaves m H) (u : Word) : Prop :=
  Red a u ∧ ∀ v : Word, v <:+ u → v ≠ u → (posSlots a v).card = 1

private theorem red_eq_of_visible {m H : ℕ} {ι : Type*} (F : LeafFrontier m H ι)
    (hm : 1 ≤ m) {a b : Leaves m H} (hab : F.visible hm a = F.visible hm b)
    {u : Word} (h : ∀ i, F.word i <:+ u → F.word i = u) : Red a u ↔ Red b u := by
  have transfer (x y : Leaves m H) (hxy : F.visible hm x = F.visible hm y)
      (hx : Red x u) : Red y u := by
    refine ⟨hx.1, hx.2.1, ?_⟩
    intro v hv
    have hlegal : LegalVertex m H v := ⟨hv.sublist.length_le.trans hx.1,
      fun j hj => hx.2.1 j (hv.sublist.subset hj)⟩
    have hstrict i (hi : F.word i <:+ v) : F.word i = v := by
      have he := h i (hi.trans hv)
      apply List.Sublist.antisymm hi.sublist
      simpa only [he] using hv.sublist
    have he : vertexMass x v = vertexMass y v :=
      F.mass_factors_through_visible hm hlegal hstrict hxy
    exact he ▸ hx.2.2 v hv
  exact ⟨transfer a b hab, transfer b a hab.symm⟩

private theorem posSlots_eq_of_visible {m H : ℕ} {ι : Type*} (F : LeafFrontier m H ι)
    (hm : 1 ≤ m) {a b : Leaves m H} (hab : F.visible hm a = F.visible hm b)
    {u : Word} (h : ∀ i j, F.word i <:+ j :: u → F.word i = j :: u) :
    posSlots a u = posSlots b u := by
  ext j
  simp only [mem_posSlots_iff]
  exact and_congr_right fun _ => red_eq_of_visible F hm hab (fun i => h i j)

/-- The event of reaching a specified vertex by unary steps is determined by the mass there
and by the exterior leaves, even with an additional root-conditioning event. -/
theorem unaryHistory_factors_through_visible {m H : ℕ} (hm : 1 ≤ m)
    {u : Word} (hu : LegalVertex m H u) (event : ℕ → Prop) :
    (fun a : Leaves m H => event (vertexMass a []) ∧ UnaryHistory a u).FactorsThrough
      ((singletonFrontier hu).visible hm) := by
  intro a b hab
  have he := (singletonFrontier hu).rootEvent_factors_through_visible hm event hab
  apply propext
  refine and_congr (Iff.of_eq he) (and_congr ?_ ?_)
  · exact red_eq_of_visible _ hm hab (fun _ _ => rfl)
  · apply forall_congr'
    intro v
    apply imp_congr_right
    intro hv
    apply imp_congr_right
    intro hne
    have hlength : v.length < u.length := by
      obtain ⟨l, hl⟩ := hv
      cases l with
      | nil => simp at hl; exact (hne hl).elim
      | cons j l => simp [← hl]
    rw [posSlots_eq_of_visible (singletonFrontier hu) hm hab (u := v)]
    intro i j hs
    have hlen := hs.sublist.length_le
    change u.length ≤ (j :: v).length at hlen
    have hEq : u.length = (j :: v).length := by
      simp only [List.length_cons] at hlen ⊢
      omega
    exact (List.Sublist.eq_of_length hs.sublist hEq)


/-- A positive-probability visible history leaves the child kernel at a fixed vertex unchanged
once its mass has been specified. -/
theorem vertexChildMasses_cond_on_visible {m H : ℕ} (hm : 1 ≤ m) (Y : PMF ℕ) (p : ℝ)
    {u : Word} (hu : LegalVertex m H u) (hd : u.length < H) (k : ℕ)
    (history : Set (Leaves m H))
    (hvis : (fun a => a ∈ history).FactorsThrough ((singletonFrontier hu).visible hm))
    (hne : leafLaw m H Y p (history ∩ {a | vertexMass a u = k}) ≠ 0)
    (C : Set (Fin m → ℕ)) :
    cond (leafLaw m H Y p) (history ∩ {a | vertexMass a u = k})
      (vertexChildMasses u ⁻¹' C) =
      cond (Measure.pi fun _ : Fin m => (law m Y p (H - (u.length + 1))).toMeasure)
        {x | childArrayRoot x = k} C := by
  let F := singletonFrontier hu
  let n := H - (u.length + 1)
  let e : H - u.length = n + 1 := by dsimp [n]; omega
  let B : Set (LeafArray m (H - u.length)) :=
    {b | (fun (i : Fin m) => treeRoot m n (fun w => b (fun j => Fin.cons (α := fun _ => Fin m) i w (Fin.cast e j)))) ∈ C}
  have hB : MeasurableSet B := Set.to_countable B |>.measurableSet
  have hF (D : Set (Leaves m H))
      (hD : (fun a => a ∈ D).FactorsThrough (F.visible hm))
      (hDn : leafLaw m H Y p (D ∩ {a | vertexMass a u = k}) ≠ 0) :
      cond (leafLaw m H Y p) (D ∩ {a | vertexMass a u = k})
        (vertexChildMasses u ⁻¹' C) =
        cond (F.blockLaw Y p ()) {b | treeRoot m (F.height ()) b = k} B := by
    have hs : {a : Leaves m H | ∀ i, vertexMass a (F.word i) = (fun _ => k) i} =
        {a | vertexMass a u = k} := by ext a; simp [F, singletonFrontier]
    let B' (i : Unit) : Set (LeafArray m (F.height i)) := B
    have ht : {a : Leaves m H | ∀ i, vertexBlock hm a (F.legal i) ∈ B' i} =
        vertexChildMasses u ⁻¹' C := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      rw [parentBlock_childMasses hm a hu hd]
      exact ⟨fun h => h (), fun h ⟨⟩ => h⟩
    simpa only [hs, ht, Fintype.prod_unique] using
      F.cond_blocks hm Y p (fun _ => k) D hD (by rwa [hs]) B' (fun _ => hB)
  rw [hF history hvis hne, ← hF Set.univ (fun _ _ _ => rfl) (by
    rw [Set.univ_inter]
    intro hzero
    exact hne (measure_mono_null Set.inter_subset_right hzero)), Set.univ_inter]
  have hμ := vertexChildMasses_cond_law hm Y p hu hd k
  have hC : MeasurableSet C := Set.to_countable C |>.measurableSet
  rw [← Measure.map_apply (vertexChildMasses_law hm Y p hu hd).measurable hC, hμ]

private theorem cond_congr_test_on {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (μ : Measure α) {A B D : Set α}
    (h : ∀ a ∈ A, a ∈ B ↔ a ∈ D) : cond μ A B = cond μ A D := by
  have he : A ∩ B = A ∩ D := by
    ext a
    exact ⟨fun hx => ⟨hx.1, (h a hx.1).mp hx.2⟩, fun hx => ⟨hx.1, (h a hx.1).mpr hx.2⟩⟩
  rw [cond_apply' (Set.to_countable B).measurableSet,
    cond_apply' (Set.to_countable D).measurableSet, he]

/-- The convolution kernel for the cardinality of the actual red-child slots after a
visible history that reaches the red parent. -/
theorem red_posSlots_count_formula_conv {m H : ℕ} (hm : 2 ≤ m) (Y : PMF ℕ) (p : ℝ)
    {u : Word} (hu : LegalVertex m H u) (hd : u.length < H) (k r : ℕ)
    (history : Set (Leaves m H)) (hred : ∀ a ∈ history, Red a u)
    (hvis : (fun a => a ∈ history).FactorsThrough ((singletonFrontier hu).visible (by omega)))
    (hne : leafLaw m H Y p (history ∩ {a | vertexMass a u = k}) ≠ 0)
    (hk : 0 < k) (hr : 1 ≤ r) (hrm : r ≤ m) :
    let n := H - (u.length + 1)
    (cond (leafLaw m H Y p) (history ∩ {a | vertexMass a u = k})
      {a | (posSlots a u).card = r}).toReal =
      ((m.choose r : ℝ) * (prob m Y p n 0) ^ (m - r)) /
        ((m : ℝ) * ((m : ℝ) - 1) ^ (r - 1) * wPos m Y p (n + 1) k) *
          convPow (wPos m Y p n) r (k + 1) := by
  dsimp only
  let C : Set (Fin m → ℕ) := {x | childPositiveCount x = r}
  rw [cond_congr_test_on _ (D := vertexChildMasses u ⁻¹' C) (by
    intro a ha
    change (posSlots a u).card = r ↔ childPositiveCount (vertexChildMasses u a) = r
    rw [posSlots_card_eq_childPositiveCount (hred a ha.1) hd]),
    vertexChildMasses_cond_on_visible (by omega) Y p hu hd k history hvis hne C]
  exact positiveChildren_count_formula_conv hm Y p _ k r hk hr hrm

private theorem suffix_length_lt {u v : Word} (h : u <:+ v) (hne : u ≠ v) :
    u.length < v.length :=
  lt_of_le_of_ne h.sublist.length_le (fun he => hne (h.eq_of_length he))

private theorem outside_tail {m H : ℕ} {ι : Type*} (F : LeafFrontier m H ι)
    {i : ℕ} {u : Word} (h : ∀ j, F.word j <:+ i :: u → F.word j = i :: u)
    (j : ι) (k : ℕ) (hs : F.word j <:+ k :: u) : F.word j = k :: u := by
  rcases List.suffix_cons_iff.mp hs with he | hs
  · exact he
  · have he := h j (hs.trans (List.suffix_cons i u))
    have hl := hs.sublist.length_le
    simp [he] at hl

private theorem cellLabel_eq_of_visible {m H : ℕ} {ι : Type*} (F : LeafFrontier m H ι)
    (hm : 1 ≤ m) {a b : Leaves m H} (hab : F.visible hm a = F.visible hm b) :
    ∀ (u : Word), (∀ i, F.word i <:+ u → F.word i = u) →
      cellLabel a u = cellLabel b u
  | [], _ => rfl
  | i :: u, h => by
    have ht : ∀ j, F.word j <:+ u → F.word j = u := by
      intro j hs
      have he := h j (hs.trans (List.suffix_cons i u))
      have hl := hs.sublist.length_le
      simp [he] at hl
    rw [cellLabel, cellLabel, posSlots_eq_of_visible F hm hab (outside_tail F h),
      cellLabel_eq_of_visible F hm hab u ht]

private theorem startsCell_iff_of_visible {m H : ℕ} {ι : Type*} (F : LeafFrontier m H ι)
    (hm : 1 ≤ m) {a b : Leaves m H} (hab : F.visible hm a = F.visible hm b)
    (u : Word) (h : ∀ i, F.word i <:+ u → F.word i = u) :
    StartsCell a u ↔ StartsCell b u := by
  rw [StartsCell, StartsCell, red_eq_of_visible F hm hab h]
  cases u with
  | nil => simp
  | cons i u =>
      simp only [List.tail_cons, List.cons_ne_nil, false_or]
      rw [posSlots_eq_of_visible F hm hab (outside_tail F h)]

private theorem cellStart_labelLength_lt_of_suffix {m H : ℕ} {a : Leaves m H} {u v : Word}
    (hv : StartsCell a v) (hs : u <:+ v) (hne : u ≠ v) :
    (cellLabel a u).length < (cellLabel a v).length := by
  cases v with
  | nil => exact (hne (List.suffix_nil.mp hs)).elim
  | cons i v =>
    have ht := (List.suffix_cons_iff.mp hs).resolve_left hne
    have hle := cellLabel_length_mono (a := a) ht
    have hbranch : 2 ≤ (posSlots a v).card := hv.2.resolve_left (List.cons_ne_nil _ _)
    simpa [cellLabel, hbranch] using Nat.lt_succ_of_le hle

/-- The roots of the cells in a fixed generation, as vertices of the discrete tree. -/
def CellGenerationRoots {m H : ℕ} (a : Leaves m H) (g : ℕ) : Set Word :=
  {u | StartsCell a u ∧ (cellLabel a u).length = g}

/-- The roots of a generation form a finite type for every positive arity. -/
@[instance_reducible] def cellGenerationRootsFintype {m H : ℕ} (hm : 1 ≤ m) (a : Leaves m H) (g : ℕ) :
    Fintype (CellGenerationRoots a g) := by
  let legal (u : CellGenerationRoots a g) : LegalVertex m H u.val :=
    ⟨u.property.1.1.1, u.property.1.1.2.1⟩
  let encode (u : CellGenerationRoots a g) : Fin (H+1) × Fin (m ^ H) :=
    (⟨u.val.length, Nat.lt_succ_of_le (legal u).1⟩,
      vertexLeafSlot hm (legal u) (fun _ => ⟨0, hm⟩))
  apply Fintype.ofInjective encode
  intro u v h
  have hl : u.val.length = v.val.length := congrArg (fun p => p.1.val) h
  have hs := suffix_of_shared_slot hm (legal u) (legal v) hl.le (congrArg Prod.snd h)
  exact Subtype.ext (hs.eq_of_length hl)

/-- Cell starts in the same generation are incomparable. -/
def generationFrontier {m H : ℕ} (a : Leaves m H) (g : ℕ) :
    LeafFrontier m H (CellGenerationRoots a g) where
  word := Subtype.val
  legal i := ⟨i.property.1.1.1, i.property.1.1.2.1⟩
  incomparable := by
    intro i j hne hs
    have h := cellStart_labelLength_lt_of_suffix j.property.1 hs (fun he => hne (Subtype.ext he))
    have hi := i.property.2
    have hj := j.property.2
    change (cellLabel a i.val).length = g at hi
    change (cellLabel a j.val).length = g at hj
    omega

private theorem frontierWord_outside {m H : ℕ} {ι : Type*} (F : LeafFrontier m H ι)
    (i j : ι) (h : F.word j <:+ F.word i) : F.word j = F.word i := by
  by_contra hn
  exact F.incomparable (fun he => hn (congrArg F.word he)) h

/-- On a fixed generation slice, changing the hidden descendants cannot change any start
in that generation or its label. -/
theorem CellGenerationRoots_eq_of_visible {m H : ℕ} {ι : Type*}
    (F : LeafFrontier m H ι) (hm : 1 ≤ m) {a b : Leaves m H} {g : ℕ}
    (hF : Set.range F.word = CellGenerationRoots a g)
    (hab : F.visible hm a = F.visible hm b) :
    CellGenerationRoots a g = CellGenerationRoots b g := by
  ext u
  change (StartsCell a u ∧ (cellLabel a u).length = g) ↔
    (StartsCell b u ∧ (cellLabel b u).length = g)
  by_cases hout : ∀ i, F.word i <:+ u → F.word i = u
  · rw [startsCell_iff_of_visible F hm hab u hout, cellLabel_eq_of_visible F hm hab u hout]
  · push Not at hout
    obtain ⟨i, hs, hne⟩ := hout
    have hi : F.word i ∈ CellGenerationRoots a g := hF ▸ ⟨i, rfl⟩
    have hia : (cellLabel a (F.word i)).length = g := hi.2
    have hib : (cellLabel b (F.word i)).length = g := by
      rw [← cellLabel_eq_of_visible F hm hab _ (frontierWord_outside F i), hia]
    constructor <;> rintro ⟨hst, hlabel⟩
    · have hlt := cellStart_labelLength_lt_of_suffix hst hs hne
      omega
    · have hlt := cellStart_labelLength_lt_of_suffix hst hs hne
      omega


private theorem earlier_start_iff_of_visible {m H : ℕ} {ι : Type*}
    (F : LeafFrontier m H ι) (hm : 1 ≤ m) {a b : Leaves m H} {g : ℕ}
    (hF : Set.range F.word = CellGenerationRoots a g)
    (hab : F.visible hm a = F.visible hm b) {label : Word} (hl : label.length < g) (u : Word) :
    (StartsCell a u ∧ cellLabel a u = label) ↔ (StartsCell b u ∧ cellLabel b u = label) := by
  by_cases hout : ∀ i, F.word i <:+ u → F.word i = u
  · rw [startsCell_iff_of_visible F hm hab u hout, cellLabel_eq_of_visible F hm hab u hout]
  · push Not at hout
    obtain ⟨i, hs, _⟩ := hout
    have hi : F.word i ∈ CellGenerationRoots a g := hF ▸ ⟨i, rfl⟩
    have ha : (cellLabel a (F.word i)).length = g := hi.2
    have hb : (cellLabel b (F.word i)).length = g :=
      (congrArg List.length (cellLabel_eq_of_visible F hm hab _ (frontierWord_outside F i))).symm.trans ha
    constructor <;> rintro ⟨_, he⟩
    · exact ((not_le_of_gt hl) (ha ▸ he ▸ cellLabel_length_mono (a := a) hs)).elim
    · exact ((not_le_of_gt hl) (hb ▸ he ▸ cellLabel_length_mono (a := b) hs)).elim

private theorem earlier_branch_iff_of_visible {m H : ℕ} {ι : Type*}
    (F : LeafFrontier m H ι) (hm : 1 ≤ m) {a b : Leaves m H} {g : ℕ}
    (hF : Set.range F.word = CellGenerationRoots a g)
    (hab : F.visible hm a = F.visible hm b) {label : Word} (hl : label.length < g) (u : Word) :
    CellBranch a label u ↔ CellBranch b label u := by
  by_cases hout : ∀ i, ¬F.word i <:+ u
  · have hroot i (h : F.word i <:+ u) : F.word i = u := (hout i h).elim
    have hchild i j (h : F.word i <:+ j :: u) : F.word i = j :: u :=
      (List.suffix_cons_iff.mp h).resolve_right (hout i)
    unfold CellBranch
    rw [red_eq_of_visible F hm hab hroot, cellLabel_eq_of_visible F hm hab u hroot,
      posSlots_eq_of_visible F hm hab hchild]
  · push Not at hout
    obtain ⟨i, hs⟩ := hout
    have hi : F.word i ∈ CellGenerationRoots a g := hF ▸ ⟨i, rfl⟩
    have ha : (cellLabel a (F.word i)).length = g := hi.2
    have hb : (cellLabel b (F.word i)).length = g :=
      (congrArg List.length (cellLabel_eq_of_visible F hm hab _ (frontierWord_outside F i))).symm.trans ha
    constructor <;> rintro ⟨_, he, _⟩
    · exact ((not_le_of_gt hl) (ha ▸ he ▸ cellLabel_length_mono (a := a) hs)).elim
    · exact ((not_le_of_gt hl) (hb ▸ he ▸ cellLabel_length_mono (a := b) hs)).elim

/-- With a cell generation fixed, the entire preceding cell table is determined by the
frontier root masses and exterior leaves. -/
theorem discreteCells_earlier_eq_of_visible {m H : ℕ} {ι : Type*}
    (F : LeafFrontier m H ι) (hm : 1 ≤ m) {a b : Leaves m H} {g : ℕ}
    (hF : Set.range F.word = CellGenerationRoots a g)
    (hab : F.visible hm a = F.visible hm b) (N : ℝ) {label : Word}
    (hl : label.length < g) : discreteCells N a label = discreteCells N b label := by
  classical
  have hstart := earlier_start_iff_of_visible F hm hF hab hl
  have hbranch := earlier_branch_iff_of_visible F hm hF hab hl
  by_cases h : ∃ u, StartsCell a u ∧ cellLabel a u = label
  · obtain ⟨u, hsu, hlu⟩ := h
    obtain ⟨hsb, hlb⟩ := (hstart u).mp ⟨hsu, hlu⟩
    have hout i (hf : F.word i <:+ u) : F.word i = u := by
      have hi : F.word i ∈ CellGenerationRoots a g := hF ▸ ⟨i, rfl⟩
      have hle := cellLabel_length_mono (a := a) hf
      rw [hi.2, hlu] at hle
      exact (not_le_of_gt hl hle).elim
    have hmass : vertexMass a u = vertexMass b u :=
      F.mass_factors_through_visible hm ⟨hsu.1.1, hsu.1.2.1⟩ hout hab
    rw [discreteCells_of_start N a hsu hlu, discreteCells_of_start N b hsb hlb, hmass]
    have hdivision : cellDivision N a label = cellDivision N b label := by
      unfold cellDivision
      by_cases ha : ∃ v, CellBranch a label v
      · have hb : ∃ v, CellBranch b label v := ⟨ha.choose, (hbranch _).mp ha.choose_spec⟩
        rw [dite_eq_left ha, dite_eq_left hb,
          cellBranch_unique ((hbranch _).mp ha.choose_spec) hb.choose_spec]
      · have hb : ¬∃ v, CellBranch b label v := fun ⟨v, hv⟩ => ha ⟨v, (hbranch _).mpr hv⟩
        rw [dite_eq_right ha, dite_eq_right hb]
    rw [hdivision]
  · rw [(discreteCells_eq_none_iff N a label).mpr h]
    symm
    exact (discreteCells_eq_none_iff N b label).mpr fun ⟨u, hu⟩ => h ⟨u, (hstart u).mpr hu⟩

/-- The event fixing the generation locations, the earlier cell table, and the root
conditioning predicate. The masses of the generation roots are specified separately. -/
def cellGenerationHistory {m H : ℕ} {ι : Type*} (F : LeafFrontier m H ι)
    (g : ℕ) (N : ℝ) (previous : Cells) (event : ℕ → Prop) : Set (Leaves m H) :=
  {a | Set.range F.word = CellGenerationRoots a g ∧
    (∀ l : Word, l.length < g → discreteCells N a l = previous l) ∧ event (vertexMass a [])}

theorem cellGenerationHistory_factors_through_visible {m H : ℕ} {ι : Type*}
    (F : LeafFrontier m H ι) (hm : 1 ≤ m) (g : ℕ) (N : ℝ) (previous : Cells)
    (event : ℕ → Prop) :
    (fun a => a ∈ cellGenerationHistory F g N previous event).FactorsThrough (F.visible hm) := by
  intro a b hab
  apply propext
  have transfer (x y : Leaves m H) (hxy : F.visible hm x = F.visible hm y)
      (hx : x ∈ cellGenerationHistory F g N previous event) :
      y ∈ cellGenerationHistory F g N previous event := by
    refine ⟨hx.1.trans (CellGenerationRoots_eq_of_visible F hm hx.1 hxy), ?_, ?_⟩
    · exact fun l hl => (discreteCells_earlier_eq_of_visible F hm hx.1 hxy N hl).symm.trans (hx.2.1 l hl)
    · have he : event (vertexMass x []) = event (vertexMass y []) :=
        F.rootEvent_factors_through_visible hm event hxy
      exact he ▸ hx.2.2
  exact ⟨transfer a b hab, transfer b a hab.symm⟩

/-- The actual next generation subtrees have their respective conditional subtree laws
given the preceding cell table, their own locations and masses, and the root event. -/
theorem cellGeneration_cond_blocks {m H : ℕ} {ι : Type*} [Fintype ι]
    (F : LeafFrontier m H ι) (hm : 1 ≤ m) (Y : PMF ℕ) (p N : ℝ)
    (g : ℕ) (previous : Cells) (event : ℕ → Prop) (k : ι → ℕ)
    (hne : leafLaw m H Y p (cellGenerationHistory F g N previous event ∩
      {a | ∀ i, vertexMass a (F.word i) = k i}) ≠ 0)
    (B : (i : ι) → Set (LeafArray m (F.height i))) (hB : ∀ i, MeasurableSet (B i)) :
    cond (leafLaw m H Y p) (cellGenerationHistory F g N previous event ∩
      {a | ∀ i, vertexMass a (F.word i) = k i})
      {a | ∀ i, vertexBlock hm a (F.legal i) ∈ B i} =
      ∏ i, cond (F.blockLaw Y p i) {b | treeRoot m (F.height i) b = k i} (B i) :=
  F.cond_blocks hm Y p k _ (cellGenerationHistory_factors_through_visible F hm g N previous event)
    hne B hB


private theorem unaryHistory_cons {m H : ℕ} {a : Leaves m H} {i : ℕ} {u : Word} :
    UnaryHistory a (i :: u) ↔ Red a (i :: u) ∧ UnaryHistory a u ∧ (posSlots a u).card = 1 := by
  constructor
  · intro h
    refine ⟨h.1, ⟨Red.of_suffix (List.suffix_cons i u) h.1, ?_⟩,
      h.2 u (List.suffix_cons i u) (by simp)⟩
    intro v hv _
    exact h.2 v (hv.trans (List.suffix_cons i u)) (by
      have := hv.sublist.length_le
      intro he
      simp [he] at this)
  · rintro ⟨hred, h, hone⟩
    refine ⟨hred, ?_⟩
    intro v hv hvne
    have hvu := (List.suffix_cons_iff.mp hv).resolve_left hvne
    by_cases he : v = u
    · exact he.symm ▸ hone
    · exact h.2 v hvu he

private theorem unaryHistory_mass {m H : ℕ} {a : Leaves m H} :
    ∀ u : Word, UnaryHistory a u → vertexMass a u = vertexMass a [] + u.length
  | [], _ => by simp
  | i :: u, h => by
    obtain ⟨hred, ht, hone⟩ := unaryHistory_cons.mp h
    have hd : u.length < H := by simpa using hred.1
    let j : Fin m := ⟨i, hred.2.1 i (by simp)⟩
    rw [show vertexMass a (i :: u) = vertexMass a u + 1 from
      unary_child_mass ht.1 hd j hred hone, unaryHistory_mass u ht]
    simp [Nat.add_assoc]

private theorem unaryHistory_unique {m H : ℕ} {a : Leaves m H} :
    ∀ (u v : Word), UnaryHistory a u → UnaryHistory a v → u.length = v.length → u = v
  | [], v, _, _, h => by simpa using h.symm
  | i :: u, [], _, _, h => by simp at h
  | i :: u, j :: v, hu, hv, hl => by
    obtain ⟨hri, hu, h1⟩ := unaryHistory_cons.mp hu
    obtain ⟨hrj, hv, _⟩ := unaryHistory_cons.mp hv
    have ht := unaryHistory_unique u v hu hv (by simpa using hl)
    subst v
    have hi : i ∈ posSlots a u := mem_posSlots_iff.mpr ⟨hri.2.1 i (by simp), hri⟩
    have hj : j ∈ posSlots a u := mem_posSlots_iff.mpr ⟨hrj.2.1 j (by simp), hrj⟩
    exact congrArg (· :: u) ((Finset.card_le_one.mp h1.le) i hi j hj)

/-- An actual unary-history slice, with a particular current vertex of depth `j`. -/
def unarySlice {m H : ℕ} (k j : ℕ) (u : Word) : Set (Leaves m H) :=
  {a | u.length = j ∧ vertexMass a [] = k ∧ UnaryHistory a u}

/-- The chain from the positive root has reached depth `j` using unary steps. -/
def unaryReach {m H : ℕ} (k j : ℕ) : Set (Leaves m H) := ⋃ u : Word, unarySlice k j u

/-- The unary continuation probability at depth `j`, with current mass `k+j`. -/
def unaryStepProbability (m H : ℕ) (Y : PMF ℕ) (p : ℝ) (k j : ℕ) : ℝ≥0∞ :=
  cond (Measure.pi fun _ : Fin m => (law m Y p (H - (j + 1))).toMeasure)
    {x | childArrayRoot x = k + j} {x | childPositiveCount x = 1}

private theorem unarySlice_disjoint {m H : ℕ} (k j : ℕ) :
    Pairwise (Function.onFun Disjoint (unarySlice (m := m) (H := H) k j)) := by
  intro u v huv
  apply Set.disjoint_left.mpr
  intro a hu hv
  exact huv (unaryHistory_unique u v hu.2.2 hv.2.2 (hu.1.trans hv.1.symm))

private theorem unarySlice_inter_reach {m H : ℕ} (k j : ℕ) (u : Word) :
    unarySlice (m := m) (H := H) k j u ∩ unaryReach k (j+1) =
    unarySlice k j u ∩ {a | (posSlots a u).card = 1} := by
  ext a
  constructor
  · rintro ⟨hu, hn⟩
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hn
    cases v with
    | nil => simp [unarySlice] at hv
    | cons i v =>
      obtain ⟨_, ht, hone⟩ := unaryHistory_cons.mp hv.2.2
      have hd : v.length = j := by
        have hh := hv.1
        simpa using hh
      have he := unaryHistory_unique u v hu.2.2 ht (hu.1.trans hd.symm)
      exact ⟨hu, he.symm ▸ hone⟩
  · rintro ⟨hu, hone⟩
    have hs : (posSlots a u).card = 1 := hone
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hs
    have him : i ∈ posSlots a u := by simp [hi]
    exact ⟨hu, Set.mem_iUnion.mpr ⟨i :: u, by
      exact ⟨by simp [hu.1], hu.2.1,
        unaryHistory_cons.mpr ⟨(mem_posSlots_iff.mp him).2, hu.2.2, hone⟩⟩⟩⟩

private theorem unaryReach_succ_subset {m H : ℕ} (k j : ℕ) :
    unaryReach (m := m) (H := H) k (j+1) ⊆ unaryReach k j := by
  intro a ha
  obtain ⟨v, hv⟩ := Set.mem_iUnion.mp ha
  cases v with
  | nil => simp [unarySlice] at hv
  | cons i v =>
    exact Set.mem_iUnion.mpr ⟨v, ⟨by simpa using hv.1,
      hv.2.1, (unaryHistory_cons.mp hv.2.2).2.1⟩⟩

/-- Given that the unary chain has reached a specified current vertex at a nonterminal
depth, the continuation law is the one-vertex kernel at its current mass. -/
theorem unarySlice_cond_next {m H : ℕ} (hm : 1 ≤ m) (Y : PMF ℕ) (p : ℝ)
    (k j : ℕ) (hd : j < H) (u : Word)
    (hne : leafLaw m H Y p (unarySlice k j u) ≠ 0) :
    cond (leafLaw m H Y p) (unarySlice k j u) (unaryReach k (j+1)) =
      unaryStepProbability m H Y p k j := by
  obtain ⟨a₀, ha₀⟩ := nonempty_of_measure_ne_zero hne
  have hu : LegalVertex m H u := ⟨ha₀.2.2.1.1, ha₀.2.2.1.2.1⟩
  have hdu : u.length < H := ha₀.1.symm ▸ hd
  let history : Set (Leaves m H) := {a | vertexMass a [] = k ∧ UnaryHistory a u}
  have hs : history ∩ {a | vertexMass a u = k + j} = unarySlice k j u := by
    ext a
    constructor
    · intro h
      exact ⟨ha₀.1, h.1⟩
    · intro h
      have he := unaryHistory_mass u h.2.2
      rw [h.2.1, h.1] at he
      exact ⟨h.2, he⟩
  let C : Set (Fin m → ℕ) := {x | childPositiveCount x = 1}
  have ht : ∀ a ∈ unarySlice (m := m) (H := H) k j u,
      a ∈ unaryReach k (j+1) ↔ a ∈ vertexChildMasses u ⁻¹' C := by
    intro a ha
    have he : a ∈ unarySlice (m := m) (H := H) k j u ∩ unaryReach k (j+1) ↔
        a ∈ unarySlice k j u ∩ {a | (posSlots a u).card = 1} := by
      rw [unarySlice_inter_reach]
    change a ∈ unaryReach k (j+1) ↔ childPositiveCount (vertexChildMasses u a) = 1
    rw [← posSlots_card_eq_childPositiveCount ha.2.2.1 hdu]
    exact ⟨fun hx => (he.mp ⟨ha, hx⟩).2, fun hx => (he.mpr ⟨ha, hx⟩).2⟩
  rw [cond_congr_test_on _ ht, ← hs, vertexChildMasses_cond_on_visible hm Y p hu hdu _ history
    (unaryHistory_factors_through_visible hm hu (· = k)) (by rwa [hs]) C]
  unfold unaryStepProbability
  rw [ha₀.1]

private theorem unaryReach_measure_succ {m H : ℕ} (hm : 1 ≤ m)
    (Y : PMF ℕ) (p : ℝ) (k d : ℕ) (hd : d < H) :
    leafLaw m H Y p (unaryReach k (d+1)) =
      leafLaw m H Y p (unaryReach k d) * unaryStepProbability m H Y p k d := by
  let μ := leafLaw m H Y p
  let C : Set (Leaves m H) := unaryReach k (d+1)
  have hC : MeasurableSet C := (Set.to_countable C).measurableSet
  have hstep (u : Word) : μ (unarySlice k d u ∩ C) =
      μ (unarySlice k d u) * unaryStepProbability m H Y p k d := by
    by_cases h : μ (unarySlice k d u) = 0
    · rw [h, zero_mul]
      exact measure_mono_null Set.inter_subset_left h
    · exact measure_inter_eq_mul_cond_finite μ hC _
        (unarySlice_cond_next hm Y p k d hd u h)
  have hdis : Pairwise (Function.onFun Disjoint
      (fun u : Word => unarySlice k d u ∩ C)) := by
    intro u v huv
    exact (unarySlice_disjoint (m := m) (H := H) k d huv).mono
      Set.inter_subset_left Set.inter_subset_left
  have hcover : (⋃ u : Word, unarySlice k d u ∩ C) = C := by
    rw [← Set.iUnion_inter]
    exact Set.inter_eq_right.mpr (unaryReach_succ_subset k d)
  change μ C = _
  calc
    μ C = ∑' u : Word, μ (unarySlice k d u ∩ C) := by
      exact (congrArg μ hcover.symm).trans
        (measure_iUnion hdis (fun _ => (Set.to_countable _).measurableSet))
    _ = (∑' u : Word, μ (unarySlice k d u)) * unaryStepProbability m H Y p k d := by
      simp_rw [hstep, ENNReal.tsum_mul_right]
    _ = _ := by
      rw [unaryReach, measure_iUnion (unarySlice_disjoint k d)
        (fun _ => (Set.to_countable _).measurableSet)]

/-- The countable mixture of unary location slices gives the same continuation kernel
after the current location is forgotten. -/
theorem unaryReach_cond_next {m H : ℕ} (hm : 1 ≤ m) (Y : PMF ℕ) (p : ℝ)
    (k j : ℕ) (hd : j < H) (hne : leafLaw m H Y p (unaryReach k j) ≠ 0) :
    cond (leafLaw m H Y p) (unaryReach k j) (unaryReach k (j+1)) =
      unaryStepProbability m H Y p k j := by
  let μ := leafLaw m H Y p
  rw [cond_apply' (Set.to_countable (unaryReach (m := m) (H := H) k (j+1))).measurableSet,
    Set.inter_eq_right.mpr (unaryReach_succ_subset k j),
    unaryReach_measure_succ hm Y p k j hd, ← mul_assoc,
    ENNReal.inv_mul_cancel hne (measure_ne_top μ _), one_mul]

/-- The finite unary exploration is an instance of the ordered exploration interface.
This version uses positive conditioning events at every stage of the given prefix. -/
theorem unary_chain_ordered_on_positive_prefix {m H : ℕ} (hm : 1 ≤ m)
    (Y : PMF ℕ) (p : ℝ) (k d : ℕ) (hd : d ≤ H)
    (hne : ∀ j ≤ d, leafLaw m H Y p (unaryReach k j) ≠ 0) :
    leafLaw m H Y p (unaryReach k d) =
      leafLaw m H Y p (unaryReach k 0) *
        ∏ j ∈ Finset.range d, unaryStepProbability m H Y p k j := by
  let μ := leafLaw m H Y p
  let E (j : ℕ) (_ : Unit) : Set (Leaves m H) := unaryReach k (min j d)
  let C (j : ℕ) : Set (Leaves m H) := if j < d then unaryReach k (j+1) else Set.univ
  let P (j : ℕ) := if j < d then unaryStepProbability m H Y p k j else 1
  have hUnion (j : ℕ) : (⋃ g, E j g) = unaryReach k (min j d) := by
    change (⋃ _ : Unit, unaryReach k (min j d)) = unaryReach k (min j d)
    exact Set.iUnion_const _
  have hf (j : ℕ) (g : Unit) : cond μ (E j g) (C j) = P j := by
    by_cases hj : j < d
    · simpa [E, C, P, hj, min_eq_left hj.le] using
        unaryReach_cond_next hm Y p k j (hj.trans_le hd) (hne j hj.le)
    · simp only [E, C, P, hj, ite_false]
      have hn := hne (min j d) (min_le_right j d)
      rw [cond_apply' MeasurableSet.univ, Set.inter_univ,
        ENNReal.inv_mul_cancel hn (measure_ne_top μ _)]
  have hnext (j : ℕ) : (⋃ g, E (j+1) g) = (⋃ g, E j g) ∩ C j := by
    rw [hUnion, hUnion]
    by_cases hj : j < d
    · simp only [C, hj, ite_true, min_eq_left hj.le, min_eq_left (Nat.succ_le_of_lt hj)]
      exact (Set.inter_eq_right.mpr (unaryReach_succ_subset k j)).symm
    · simp [C, hj, min_eq_right (le_of_not_gt hj),
        min_eq_right ((le_of_not_gt hj).trans (Nat.le_succ j))]
  have h := unary_chain_ordered_probability μ (fun _ => Unit) E C P
    (fun _ _ => (Set.to_countable _).measurableSet)
    (fun _ => (Set.to_countable _).measurableSet)
    (fun _ _ _ h => (h (Subsingleton.elim _ _)).elim) hf
    (fun j => by rw [hUnion]; exact hne _ (min_le_right _ _)) hnext d
  rw [hUnion, hUnion, min_self, zero_min] at h
  rw [h]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  exact ite_eq_left (Finset.mem_range.mp hj)

/-- The ordered product of the one-vertex continuation kernels along the actual root chain,
including slices of probability zero. -/
theorem discrete_unary_chain_ordered_probability {m H : ℕ} (hm : 1 ≤ m)
    (Y : PMF ℕ) (p : ℝ) (k d : ℕ) (hd : d ≤ H) :
    leafLaw m H Y p (unaryReach k d) =
      leafLaw m H Y p (unaryReach k 0) *
        ∏ j ∈ Finset.range d, unaryStepProbability m H Y p k j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [unaryReach_measure_succ hm Y p k d (by omega), ih (by omega),
      Finset.prod_range_succ, mul_assoc]

private theorem cond_block_cast {m n n' : ℕ} (e : n = n') (μ : Measure ℕ) (k : ℕ)
    (B : Set (LeafArray m n')) :
    cond (Measure.pi fun _ : Fin n → Fin m => μ) {b | treeRoot m n b = k}
        {b | (e ▸ b : LeafArray m n') ∈ B} =
      cond (Measure.pi fun _ : Fin n' → Fin m => μ) {b | treeRoot m n' b = k} B := by
  subst n'
  rfl

/-- For prescribed, compatible generation observations, the actual cell-table slices satisfy
the ordered product law. The observations at a step are rectangle tests on the current
cells' subtree arrays, with common depths and masses across the possible locations. -/
theorem discrete_cell_generations_ordered_probability {m H : ℕ} (hm : 1 ≤ m)
    (Y : PMF ℕ) (p N : ℝ) (event : ℕ → Prop)
    (ι γ : ℕ → Type*) [∀ j, Fintype (ι j)] [∀ j, Countable (γ j)]
    (F : (j : ℕ) → γ j → LeafFrontier m H (ι j))
    (height mass : (j : ℕ) → ι j → ℕ) (previous : ℕ → Cells)
    (hheight : ∀ j g i, (F j g).height i = height j i)
    (B : (j : ℕ) → (i : ι j) → Set (LeafArray m (height j i)))
    (C : ℕ → Set (Leaves m H)) (n : ℕ) :
    let μ := leafLaw m H Y p
    let E (j : ℕ) (g : γ j) := cellGenerationHistory (F j g) j N (previous j) event ∩
      {a | ∀ i, vertexMass a ((F j g).word i) = mass j i}
    (∀ j, Function.Injective (fun g => Set.range (F j g).word)) →
    (∀ j g, μ (E j g) ≠ 0) →
    (∀ j, μ (⋃ g, E j g) ≠ 0) →
    (∀ j g a, a ∈ E j g → (a ∈ C j ↔ ∀ i,
      (hheight j g i ▸ vertexBlock hm a ((F j g).legal i) : LeafArray m (height j i)) ∈ B j i)) →
    (∀ j, (⋃ g, E (j+1) g) = (⋃ g, E j g) ∩ C j) →
    μ (⋃ g, E n g) = μ (⋃ g, E 0 g) *
      ∏ j ∈ Finset.range n, ∏ i : ι j,
        cond (Measure.pi fun _ : Fin (height j i) → Fin m => (initLaw Y p).toMeasure)
          {b | treeRoot m (height j i) b = mass j i} (B j i) := by
  dsimp only
  intro hinj hpositive hne hread hnext
  apply cell_generations_ordered_probability (leafLaw m H Y p) γ _
    C _
  · intro j g
    exact (Set.to_countable _).measurableSet
  · intro j
    exact (Set.to_countable _).measurableSet
  · intro j g g' hne
    apply Set.disjoint_left.mpr
    intro a ha hb
    exact hne (hinj j (ha.1.1.trans hb.1.1.symm))
  · intro j g
    let D (i : ι j) : Set (LeafArray m ((F j g).height i)) :=
      {b | (hheight j g i ▸ b : LeafArray m (height j i)) ∈ B j i}
    rw [cond_congr_test_on _ (D := {a | ∀ i, vertexBlock hm a ((F j g).legal i) ∈ D i})
      (hread j g),
      cellGeneration_cond_blocks (F j g) hm Y p N j (previous j) event (mass j)
        (hpositive j g) D (fun i => (Set.to_countable (D i)).measurableSet)]
    apply Finset.prod_congr rfl
    intro i _
    exact cond_block_cast (hheight j g i) _ _ _
  · exact hne
  · exact hnext


private theorem vertexMass_eq_of_block_eq {m H : ℕ} (hm : 1 ≤ m)
    {a b : Leaves m H} {u : Word} (hu : LegalVertex m H u)
    (hab : vertexBlock hm a hu = vertexBlock hm b hu) {v : Word}
    (hv : LegalVertex m H v) (hs : u <:+ v) : vertexMass a v = vertexMass b v := by
  generalize hn : H - v.length = n
  induction n generalizing v with
  | zero =>
    obtain ⟨t, rfl⟩ := hs
    have hl := hv.1
    have ht : t.length = H - u.length := by
      simp only [List.length_append] at hl hn
      omega
    have htlegal : ∀ i ∈ t, i < m := fun i hi => hv.2 i (List.mem_append_left _ hi)
    have hi : index m t < m ^ (H - u.length) := ht ▸ index_lt_pow t htlegal
    let w := (leafIndexEquiv m (H - u.length) hm).symm ⟨index m t, hi⟩
    have hw : leafCode m (H - u.length) w = index m t := by
      exact congrArg Fin.val ((leafIndexEquiv m (H - u.length) hm).apply_symm_apply ⟨_, hi⟩)
    have hidx : index m (t ++ u) < m ^ H := by
      have he : (t ++ u).length = H := by
        simp only [List.length_append] at hl hn ⊢
        omega
      simpa [he] using index_lt_pow (t ++ u) hv.2
    have hslot : vertexLeafSlot hm hu w = ⟨index m (t ++ u), hidx⟩ := by
      apply Fin.ext
      change index m u * m ^ (H - u.length) + leafCode m (H - u.length) w = index m (t ++ u)
      rw [hw, ← ht, index_append]
    have h := congrFun hab w
    change a (vertexLeafSlot hm hu w) = b (vertexLeafSlot hm hu w) at h
    unfold vertexMass
    rw [hn]
    simpa only [subtreeMass, dite_eq_left hidx, hslot] using h
  | succ n ih =>
    have hd : v.length < H := by omega
    rw [vertexMass_parent_eq m H a v hd, vertexMass_parent_eq m H b v hd]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact ih ((childrenFrontier hv hd).legal i) (hs.trans (List.suffix_cons i.val v))
      (by simp only [List.length_cons]; omega)

private theorem red_iff_of_block_eq {m H : ℕ} (hm : 1 ≤ m)
    {a b : Leaves m H} {u : Word} (ha : Red a u) (hb : Red b u)
    (hab : vertexBlock hm a ⟨ha.1, ha.2.1⟩ = vertexBlock hm b ⟨ha.1, ha.2.1⟩)
    {v : Word} (hs : u <:+ v) :
    Red a v ↔ Red b v := by
  have transfer (x y : Leaves m H) (hy : Red y u)
      (hxy : vertexBlock hm x ⟨ha.1, ha.2.1⟩ = vertexBlock hm y ⟨ha.1, ha.2.1⟩)
      (hx : Red x v) : Red y v := by
    refine ⟨hx.1, hx.2.1, ?_⟩
    intro z hz
    rcases List.suffix_or_suffix_of_suffix hs hz with huz | hzu
    · have hlegal : LegalVertex m H z :=
        ⟨hz.sublist.length_le.trans hx.1, fun i hi => hx.2.1 i (hz.sublist.subset hi)⟩
      rw [← vertexMass_eq_of_block_eq hm ⟨ha.1, ha.2.1⟩ hxy hlegal huz]
      exact hx.2.2 z hz
    · exact hy.2.2 z hzu
  exact ⟨transfer _ _ hb hab, transfer _ _ ha hab.symm⟩

private theorem slots_eq_of_block_eq {m H : ℕ} (hm : 1 ≤ m)
    {a b : Leaves m H} {u : Word} (ha : Red a u) (hb : Red b u)
    (hab : vertexBlock hm a ⟨ha.1, ha.2.1⟩ = vertexBlock hm b ⟨ha.1, ha.2.1⟩)
    {v : Word} (hs : u <:+ v) :
    posSlots a v = posSlots b v := by
  ext i
  simp only [mem_posSlots_iff]
  exact and_congr_right fun _ => red_iff_of_block_eq hm ha hb hab (hs.trans (List.suffix_cons i v))

private theorem label_eq_of_block_eq {m H : ℕ} (hm : 1 ≤ m)
    {a b : Leaves m H} {u : Word} (ha : Red a u) (hb : Red b u)
    (hab : vertexBlock hm a ⟨ha.1, ha.2.1⟩ = vertexBlock hm b ⟨ha.1, ha.2.1⟩)
    (hlabel : cellLabel a u = cellLabel b u) {v : Word} (hs : u <:+ v) :
    cellLabel a v = cellLabel b v := by
  obtain ⟨t, rfl⟩ := hs
  induction t with
  | nil => exact hlabel
  | cons i t ih =>
    rw [List.cons_append, cellLabel, cellLabel, slots_eq_of_block_eq hm ha hb hab (List.suffix_append t u), ih]

private theorem cell_branch_below_start {m H : ℕ} {a : Leaves m H} {u v label : Word}
    (hu : StartsCell a u) (hlabel : cellLabel a u = label) (hv : CellBranch a label v) :
    u <:+ v := by
  have hl := hlabel.trans hv.2.1.symm
  rcases cellLabel_suffix_comparable (u.length + v.length) u v (le_refl _) hu.1 hv.1 hl with hs | hs
  · exact hs
  · by_cases he : v = u
    · simp [he]
    · have hlt := cellStart_labelLength_lt_of_suffix hu hs he
      rw [hl] at hlt
      exact (lt_irrefl _ hlt).elim

/-- A cell record, including its first division, is determined by the leaf block at its
start when the start vertex and cell label have been fixed. -/
theorem discreteCells_eq_of_start_block_eq {m H : ℕ} (hm : 1 ≤ m) (N : ℝ)
    {a b : Leaves m H} {u label : Word} (ha : StartsCell a u) (hb : StartsCell b u)
    (hla : cellLabel a u = label) (hlb : cellLabel b u = label)
    (hab : vertexBlock hm a ⟨ha.1.1, ha.1.2.1⟩ = vertexBlock hm b ⟨ha.1.1, ha.1.2.1⟩) :
    discreteCells N a label = discreteCells N b label := by
  classical
  have hmass : vertexMass a u = vertexMass b u :=
    vertexMass_eq_of_block_eq hm ⟨ha.1.1, ha.1.2.1⟩ hab ⟨ha.1.1, ha.1.2.1⟩ (List.suffix_refl _)
  rw [discreteCells_of_start N a ha hla, discreteCells_of_start N b hb hlb, hmass]
  have transfer (x y : Leaves m H) (hx : StartsCell x u) (hy : StartsCell y u)
      (hlx : cellLabel x u = label) (hly : cellLabel y u = label)
      (hxy : vertexBlock hm x ⟨ha.1.1, ha.1.2.1⟩ = vertexBlock hm y ⟨ha.1.1, ha.1.2.1⟩)
      (v : Word) (hv : CellBranch x label v) : CellBranch y label v := by
    have hs := cell_branch_below_start hx hlx hv
    exact ⟨(red_iff_of_block_eq hm hx.1 hy.1 hxy hs).mp hv.1,
      (label_eq_of_block_eq hm hx.1 hy.1 hxy (hlx.trans hly.symm) hs).symm.trans hv.2.1,
      (slots_eq_of_block_eq hm hx.1 hy.1 hxy hs) ▸ hv.2.2⟩
  have hdiv : cellDivision N a label = cellDivision N b label := by
    unfold cellDivision
    by_cases h : ∃ v, CellBranch a label v
    · have h' : ∃ v, CellBranch b label v :=
        ⟨h.choose, transfer _ _ ha hb hla hlb hab _ h.choose_spec⟩
      rw [dite_eq_left h, dite_eq_left h',
        cellBranch_unique (transfer _ _ ha hb hla hlb hab _ h.choose_spec) h'.choose_spec]
    · have h' : ¬∃ v, CellBranch b label v := by
        rintro ⟨v, hv⟩
        exact h ⟨v, transfer _ _ hb ha hlb hla hab.symm v hv⟩
      rw [dite_eq_right h, dite_eq_right h']
  rw [hdiv]

/-- Including the labels of the current roots in a fixed generation history leaves the
subtree law unchanged. The next row of actual cell records is a coordinatewise observation
of those subtrees. -/
theorem cellGeneration_cond_next_row {m H : ℕ} {ι : Type*} [Fintype ι]
    (F : LeafFrontier m H ι) (hm : 1 ≤ m) (Y : PMF ℕ) (p N : ℝ)
    (g : ℕ) (previous : Cells) (event : ℕ → Prop) (k : ι → ℕ) (label : ι → Word)
    (D : ι → Set (Option Cell)) :
    let history := cellGenerationHistory F g N previous event ∩
      {a | ∀ i, cellLabel a (F.word i) = label i}
    let E := history ∩ {a | ∀ i, vertexMass a (F.word i) = k i}
    leafLaw m H Y p E ≠ 0 →
    ∃ read : (i : ι) → LeafArray m (F.height i) → Option Cell,
      (∀ a ∈ E, ∀ i, read i (vertexBlock hm a (F.legal i)) = discreteCells N a (label i)) ∧
      cond (leafLaw m H Y p) E {a | ∀ i, discreteCells N a (label i) ∈ D i} =
        ∏ i, cond (F.blockLaw Y p i) {b | treeRoot m (F.height i) b = k i} (read i ⁻¹' D i) := by
  let history := cellGenerationHistory F g N previous event ∩
    {a | ∀ i, cellLabel a (F.word i) = label i}
  let E := history ∩ {a | ∀ i, vertexMass a (F.word i) = k i}
  change leafLaw m H Y p E ≠ 0 → _
  intro hne
  let block (i : ι) (x : E) := vertexBlock hm x.val (F.legal i)
  let obs (i : ι) (x : E) := discreteCells N x.val (label i)
  have hobs (i : ι) : (obs i).FactorsThrough (block i) := by
    intro a b hab
    have ha : F.word i ∈ CellGenerationRoots a.val g := a.property.1.1.1 ▸ ⟨i, rfl⟩
    have hb : F.word i ∈ CellGenerationRoots b.val g := b.property.1.1.1 ▸ ⟨i, rfl⟩
    exact discreteCells_eq_of_start_block_eq hm N ha.1 hb.1
      (a.property.1.2 i) (b.property.1.2 i) hab
  let read (i : ι) := Function.extend (block i) (obs i) (fun _ => none)
  have hre (a : Leaves m H) (ha : a ∈ E) (i : ι) :
      read i (vertexBlock hm a (F.legal i)) = discreteCells N a (label i) :=
    (hobs i).extend_apply _ ⟨a, ha⟩
  refine ⟨read, hre, ?_⟩
  have hvis : (fun a => a ∈ history).FactorsThrough (F.visible hm) := by
    intro a b hab
    apply propext
    change (a ∈ cellGenerationHistory F g N previous event ∧ _) ↔
      (b ∈ cellGenerationHistory F g N previous event ∧ _)
    refine and_congr (Iff.of_eq (cellGenerationHistory_factors_through_visible F hm g N previous event hab)) ?_
    apply forall_congr'
    intro i
    rw [cellLabel_eq_of_visible F hm hab _ (frontierWord_outside F i)]
  let B (i : ι) := read i ⁻¹' D i
  have htest (a : Leaves m H) (ha : a ∈ E) :
      (∀ i, discreteCells N a (label i) ∈ D i) ↔
      ∀ i, vertexBlock hm a (F.legal i) ∈ B i := by
    constructor <;> intro h i
    · show read i (vertexBlock hm a (F.legal i)) ∈ D i
      rw [hre a ha]
      exact h i
    · rw [← hre a ha i]
      exact h i
  exact (cond_congr_test_on _ htest).trans
    (F.cond_blocks hm Y p k history hvis hne B (fun i => (Set.to_countable (B i)).measurableSet))


/-- A choice of the positive slots, in their increasing order. -/
def positiveSlotFrontier {m H r : ℕ} {u : Word} (hu : LegalVertex m H u)
    (hd : u.length < H) (s : Finset (Fin m)) (hs : s.card = r) :
    LeafFrontier m H (Fin r) where
  word t := (childrenFrontier hu hd).word (s.orderIsoOfFin hs t)
  legal t := (childrenFrontier hu hd).legal (s.orderIsoOfFin hs t)
  incomparable := by
    intro i j hij
    apply (childrenFrontier hu hd).incomparable
    intro he
    exact hij ((s.orderIsoOfFin hs).injective (Subtype.ext he))

/-- Given the ordered positive masses, the slot-ordered subtrees have the product of
their root-conditioned laws, with the actual slot set allowed to vary. -/
theorem ordered_positiveChildBlocks_cond {m H r : ℕ} (hm : 1 ≤ m) (Y : PMF ℕ) (p : ℝ)
    {u : Word} (hu : LegalVertex m H u) (hd : u.length < H)
    (k : Fin r → ℕ) (hk : ∀ t, 0 < k t)
    (B : Fin r → Set (LeafArray m (H - (u.length + 1)))) :
    let μ := leafLaw m H Y p
    let E (s : {s : Finset (Fin m) // s.card = r}) :=
      {a : Leaves m H | vertexChildMasses u a = padPositiveComposition s.val s.property k}
    let C (s : {s : Finset (Fin m) // s.card = r}) :=
      {a : Leaves m H | ∀ t, vertexBlock hm a
        ((positiveSlotFrontier hu hd s.val s.property).legal t) ∈ B t}
    μ (⋃ s, E s) ≠ 0 →
    cond μ (⋃ s, E s) (⋃ s, E s ∩ C s) =
      ∏ t, cond (Measure.pi fun _ : Fin (H - (u.length + 1)) → Fin m =>
        (initLaw Y p).toMeasure) {b | treeRoot m (H - (u.length + 1)) b = k t} (B t) := by
  let μ := leafLaw m H Y p
  let S := {s : Finset (Fin m) // s.card = r}
  let E (s : S) : Set (Leaves m H) :=
    {a | vertexChildMasses u a = padPositiveComposition s.val s.property k}
  let C (s : S) : Set (Leaves m H) :=
    {a | ∀ t, vertexBlock hm a ((positiveSlotFrontier hu hd s.val s.property).legal t) ∈ B t}
  let P := ∏ t, cond (Measure.pi fun _ : Fin (H - (u.length + 1)) → Fin m =>
    (initLaw Y p).toMeasure) {b | treeRoot m (H - (u.length + 1)) b = k t} (B t)
  change μ (⋃ s, E s) ≠ 0 → cond μ (⋃ s, E s) (⋃ s, E s ∩ C s) = P
  intro hne
  have hdj : Pairwise (Function.onFun Disjoint E) := by
    intro s t hst
    apply Set.disjoint_left.mpr
    intro a ha hb
    have ha' : childSupport (vertexChildMasses u a) = s.val :=
      (congrArg childSupport ha).trans (childSupport_padPositiveComposition s.property hk)
    have hb' : childSupport (vertexChildMasses u a) = t.val :=
      (congrArg childSupport hb).trans (childSupport_padPositiveComposition t.property hk)
    exact hst (Subtype.ext (ha'.symm.trans hb'))
  have hf (s : S) (hs : μ (E s) ≠ 0) : cond μ (E s) (C s) = P := by
    let F := positiveSlotFrontier hu hd s.val s.property
    let history : Set (Leaves m H) :=
      {a | ∀ j : Fin m, j ∉ s.val → vertexChildMasses u a j = 0}
    have hvis : (fun a => a ∈ history).FactorsThrough (F.visible hm) := by
      intro a b hab
      apply propext
      change (∀ j : Fin m, j ∉ s.val → vertexChildMasses u a j = 0) ↔
        (∀ j : Fin m, j ∉ s.val → vertexChildMasses u b j = 0)
      apply forall_congr'
      intro j
      apply imp_congr_right
      intro _
      have hout (t : Fin r) (h : F.word t <:+ j.val :: u) : F.word t = j.val :: u :=
        h.eq_of_length rfl
      have he : vertexChildMasses u a j = vertexChildMasses u b j :=
        F.mass_factors_through_visible hm ((childrenFrontier hu hd).legal j) hout hab
      rw [he]
    have hE : E s = history ∩ {a | ∀ t, vertexMass a (F.word t) = k t} := by
      ext a
      constructor
      · intro h
        refine ⟨fun j hj => (congrFun h j).trans (padPositiveComposition_of_not_mem _ _ hj), ?_⟩
        intro t
        exact (congrFun h (s.val.orderIsoOfFin s.property t)).trans
          (padPositiveComposition_orderIso s.property k t)
      · intro h
        apply funext
        intro j
        by_cases hj : j ∈ s.val
        · let t := (s.val.orderIsoOfFin s.property).symm ⟨j, hj⟩
          have ht : (s.val.orderIsoOfFin s.property t : Fin m) = j :=
            congrArg Subtype.val ((s.val.orderIsoOfFin s.property).apply_symm_apply ⟨j, hj⟩)
          rw [padPositiveComposition_of_mem s.property k hj]
          have he : vertexChildMasses u a (s.val.orderIsoOfFin s.property t) = k t := h.2 t
          exact (congrArg (vertexChildMasses u a) ht.symm).trans he
        · exact (h.1 j hj).trans (padPositiveComposition_of_not_mem _ _ hj).symm
    rw [hE]
    exact F.cond_blocks hm Y p k history hvis (hE ▸ hs) B
      (fun t => (Set.to_countable (B t)).measurableSet)
  have htest (s : S) : μ (E s ∩ C s) = μ (E s) * P := by
    by_cases hs : μ (E s) = 0
    · rw [hs, zero_mul]
      exact measure_mono_null Set.inter_subset_left hs
    · exact measure_inter_eq_mul_cond_finite μ (Set.to_countable (C s)).measurableSet P (hf s hs)
  have hsub : (⋃ s, E s ∩ C s) ⊆ ⋃ s, E s := by
    intro a ha
    obtain ⟨s, hs⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨s, hs.1⟩
  have hdj' : Pairwise (Function.onFun Disjoint (fun s : S => E s ∩ C s)) :=
    fun _ _ h => (hdj h).mono Set.inter_subset_left Set.inter_subset_left
  have hsum : μ (⋃ s, E s ∩ C s) = μ (⋃ s, E s) * P := by
    rw [measure_iUnion hdj' (fun _ => (Set.to_countable _).measurableSet),
      measure_iUnion hdj (fun _ => (Set.to_countable _).measurableSet)]
    simp_rw [htest, ENNReal.tsum_mul_right]
  rw [cond_apply' (Set.to_countable (⋃ s, E s ∩ C s)).measurableSet,
    Set.inter_eq_right.mpr hsub, hsum, ← mul_assoc,
    ENNReal.inv_mul_cancel hne (measure_ne_top μ _), one_mul]


/-- For positive mass, the starting unary slice is exactly the root-mass event. -/
theorem unaryReach_zero {m H k : ℕ} (hk : 0 < k) :
    unaryReach (m := m) (H := H) k 0 = {a | vertexMass a [] = k} := by
  ext a
  constructor
  · intro ha
    obtain ⟨u, hu⟩ := Set.mem_iUnion.mp ha
    exact hu.2.1
  · intro ha
    refine Set.mem_iUnion.mpr ⟨[], rfl, ha, ?_⟩
    refine ⟨⟨Nat.zero_le _, by simp, ?_⟩, ?_⟩
    · intro v hv
      have hnil := List.suffix_nil.mp hv
      subst v
      change vertexMass a [] = k at ha
      rwa [ha]
    · intro v hv hne
      exact (hne (List.suffix_nil.mp hv)).elim

/-- Given a positive root of mass `k`, the probability of a unary chain of length at least
`d` is the ordered product of the continuation probabilities. -/
theorem discrete_unary_chain_cond_probability {m H : ℕ} (hm : 1 ≤ m)
    (Y : PMF ℕ) (p : ℝ) (k d : ℕ) (hk : 0 < k) (hd : d ≤ H)
    (hne : leafLaw m H Y p {a | vertexMass a [] = k} ≠ 0) :
    cond (leafLaw m H Y p) {a | vertexMass a [] = k} (unaryReach k d) =
      ∏ j ∈ Finset.range d, unaryStepProbability m H Y p k j := by
  have hs : unaryReach (m := m) (H := H) k d ⊆ {a | vertexMass a [] = k} := by
    intro a ha
    obtain ⟨u, hu⟩ := Set.mem_iUnion.mp ha
    exact hu.2.1
  have hp := discrete_unary_chain_ordered_probability hm Y p k d hd
  rw [unaryReach_zero hk] at hp
  rw [cond_apply' (Set.to_countable (unaryReach (m := m) (H := H) k d)).measurableSet,
    Set.inter_eq_right.mpr hs, hp, ← mul_assoc,
    ENNReal.inv_mul_cancel hne (measure_ne_top _ _), one_mul]


/-- An ordered product law for actual cell-table row tests at specified generation
locations. A compatible next slice is the current slice intersected with its row test. -/
theorem discrete_cell_rows_ordered_probability {m H : ℕ} (hm : 1 ≤ m)
    (Y : PMF ℕ) (p N : ℝ) (event : ℕ → Prop) (ι : ℕ → Type*) [∀ j, Fintype (ι j)]
    (F : (j : ℕ) → LeafFrontier m H (ι j)) (previous : ℕ → Cells)
    (mass : (j : ℕ) → ι j → ℕ) (label : (j : ℕ) → ι j → Word)
    (D : (j : ℕ) → ι j → Set (Option Cell)) (n : ℕ) :
    let μ := leafLaw m H Y p
    let E (j : ℕ) := (cellGenerationHistory (F j) j N (previous j) event ∩
      {a | ∀ i, cellLabel a ((F j).word i) = label j i}) ∩
      {a | ∀ i, vertexMass a ((F j).word i) = mass j i}
    let C (j : ℕ) := {a : Leaves m H | ∀ i, discreteCells N a (label j i) ∈ D j i}
    (∀ j, μ (E j) ≠ 0) →
    (∀ j, E (j+1) = E j ∩ C j) →
    ∃ read : (j : ℕ) → (i : ι j) → LeafArray m ((F j).height i) → Option Cell,
      (∀ j a, a ∈ E j → ∀ i,
        read j i (vertexBlock hm a ((F j).legal i)) = discreteCells N a (label j i)) ∧
      μ (E n) = μ (E 0) * ∏ j ∈ Finset.range n, ∏ i : ι j,
        cond ((F j).blockLaw Y p i)
          {b | treeRoot m ((F j).height i) b = mass j i} (read j i ⁻¹' D j i) := by
  dsimp only
  intro hne hnext
  let μ := leafLaw m H Y p
  let E (j : ℕ) := (cellGenerationHistory (F j) j N (previous j) event ∩
    {a | ∀ i, cellLabel a ((F j).word i) = label j i}) ∩
    {a | ∀ i, vertexMass a ((F j).word i) = mass j i}
  let C (j : ℕ) := {a : Leaves m H | ∀ i, discreteCells N a (label j i) ∈ D j i}
  have hrow (j : ℕ) := cellGeneration_cond_next_row (F j) hm Y p N j (previous j) event
    (mass j) (label j) (D j) (hne j)
  choose read hread hfixed using hrow
  refine ⟨read, hread, ?_⟩
  let P (j : ℕ) := ∏ i : ι j, cond ((F j).blockLaw Y p i)
    {b | treeRoot m ((F j).height i) b = mass j i} (read j i ⁻¹' D j i)
  let slices (j : ℕ) (_ : Unit) := E j
  have hu (j : ℕ) : (⋃ u : Unit, slices j u) = E j := Set.iUnion_const _
  have h := cell_generations_ordered_probability μ (fun _ => Unit) slices C P
    (fun _ _ => (Set.to_countable _).measurableSet)
    (fun _ => (Set.to_countable _).measurableSet)
    (fun _ _ _ h => (h (Subsingleton.elim _ _)).elim)
    (fun j _ => hfixed j)
    (fun j => by rw [hu]; exact hne j)
    (fun j => by rw [hu, hu]; exact hnext j) n
  simpa only [hu] using h

end DerridaRetaux.Genealogy

end
