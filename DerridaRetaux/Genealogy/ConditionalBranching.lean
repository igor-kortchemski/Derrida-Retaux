module

public import DerridaRetaux.Genealogy.DiscreteTree
public import DerridaRetaux.Discrete.Coefficients

/-!
# Conditional branching and cell frontiers

This module develops the conditional branching kernel of the discrete ordered tree, the
cell-label bookkeeping for its unary chains, and conditional factorization interfaces for
frontiers.  Product laws are stated only after conditioning on the exploration event and
on the exposed root masses.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace DerridaRetaux.Genealogy

open DerridaRetaux

/-- The support of a child-mass vector. -/
def childSupport {m : ℕ} (x : Fin m → ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i => x i ≠ 0

@[simp] theorem mem_childSupport {m : ℕ} {x : Fin m → ℕ} {i : Fin m} :
    i ∈ childSupport x ↔ x i ≠ 0 := by
  simp [childSupport]

@[simp] theorem childSupport_card {m : ℕ} (x : Fin m → ℕ) :
    (childSupport x).card = childPositiveCount x := by
  unfold childSupport childPositiveCount
  congr 1
  ext i
  simp [Nat.pos_iff_ne_zero]

/-- The product probability of one prescribed child vector. -/
theorem child_array_atom_probability {m : ℕ} (μ : PMF ℕ) (x : Fin m → ℕ) :
    ((Measure.pi fun _ : Fin m => μ.toMeasure) {x}).toReal = ∏ i, (μ (x i)).toReal := by
  rw [Measure.pi_singleton, ENNReal.toReal_prod]
  simp [PMF.toMeasure_apply_singleton]

/-- A child vector with prescribed support and prescribed positive masses has the product
law `ζ^(m-r) ∏ prob`. -/
theorem prescribed_slots_masses_probability {m : ℕ} (μ : PMF ℕ) (x : Fin m → ℕ) :
    ((Measure.pi fun _ : Fin m => μ.toMeasure) {x}).toReal =
      (μ 0).toReal ^ (m - (childSupport x).card) *
        ∏ i ∈ childSupport x, (μ (x i)).toReal := by
  classical
  rw [child_array_atom_probability]
  have hout : ∀ i ∈ (Finset.univ : Finset (Fin m)) \ childSupport x, x i = 0 := by
    intro i hi
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
    exact not_ne_iff.mp (mt mem_childSupport.mpr hi)
  have hprod : (∏ i ∈ (Finset.univ : Finset (Fin m)) \ childSupport x,
      (μ (x i)).toReal) = (μ 0).toReal ^ ((Finset.univ \ childSupport x).card) := by
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    rw [hout i hi]
  calc
    (∏ i, (μ (x i)).toReal) =
        (∏ i ∈ (Finset.univ : Finset (Fin m)) \ childSupport x, (μ (x i)).toReal) *
          ∏ i ∈ childSupport x, (μ (x i)).toReal :=
      (Finset.prod_sdiff (Finset.subset_univ (childSupport x))).symm
    _ = (μ 0).toReal ^ (m - (childSupport x).card) *
        ∏ i ∈ childSupport x, (μ (x i)).toReal := by
      rw [hprod, Finset.card_sdiff]
      simp


/-- Positive masses are recovered from their tilted coefficients by dividing by `βm^k`. -/
theorem prob_eq_wPos_div {m : ℕ} (hm : 2 ≤ m) (Y : PMF ℕ) (p : ℝ) (n k : ℕ)
    (hk : k ≠ 0) :
    prob m Y p n k = wPos m Y p n k /
      (((m : ℝ) - 1) * (m : ℝ) ^ k) := by
  have hβ : (m : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    linarith
  have hmR : (m : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by positivity)
  rw [eq_div_iff (mul_ne_zero hβ hmR)]
  simp [wPos, tiltedCoeff_of_ne_zero _ _ hk, prob]
  ring

/-- The product probability at prescribed positive slots and masses in terms of `w_n`. -/
theorem prescribed_slots_masses_probability_wPos {m : ℕ} (hm : 2 ≤ m) (Y : PMF ℕ)
    (p : ℝ) (n : ℕ) (x : Fin m → ℕ) :
    ((Measure.pi fun _ : Fin m => (law m Y p n).toMeasure) {x}).toReal =
      (prob m Y p n 0) ^ (m - (childSupport x).card) /
        (((m : ℝ) - 1) ^ (childSupport x).card * (m : ℝ) ^ childArraySum x) *
          ∏ i ∈ childSupport x, wPos m Y p n (x i) := by
  classical
  rw [prescribed_slots_masses_probability]
  have hprod : (∏ i ∈ childSupport x, (law m Y p n (x i)).toReal) =
      (∏ i ∈ childSupport x, wPos m Y p n (x i)) /
        (((m : ℝ) - 1) ^ (childSupport x).card *
          (m : ℝ) ^ (∑ i ∈ childSupport x, x i)) := by
    calc
      (∏ i ∈ childSupport x, (law m Y p n (x i)).toReal) =
          ∏ i ∈ childSupport x, (wPos m Y p n (x i) /
            (((m : ℝ) - 1) * (m : ℝ) ^ (x i))) := by
        apply Finset.prod_congr rfl
        intro i hi
        exact prob_eq_wPos_div hm Y p n (x i) (mem_childSupport.mp hi)
      _ = (∏ i ∈ childSupport x, wPos m Y p n (x i)) /
          ∏ i ∈ childSupport x, (((m : ℝ) - 1) * (m : ℝ) ^ (x i)) :=
        by rw [Finset.prod_div_distrib]
      _ = (∏ i ∈ childSupport x, wPos m Y p n (x i)) /
        (((m : ℝ) - 1) ^ (childSupport x).card *
          (m : ℝ) ^ (∑ i ∈ childSupport x, x i)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
  have hsum : (∑ i ∈ childSupport x, x i) = childArraySum x := by
    unfold childArraySum
    apply Finset.sum_subset (Finset.subset_univ (childSupport x))
    intro i _ hnot
    have hx : x i = 0 := not_ne_iff.mp (mt mem_childSupport.mpr hnot)
    simp [hx]
  rw [hprod, hsum]
  simp only [prob]
  ring

/-- The prescribed-slot formula on the event that the positive masses sum to `k + 1`. -/
theorem prescribed_slots_masses_probability_wPos_sum {m : ℕ} (hm : 2 ≤ m) (Y : PMF ℕ)
    (p : ℝ) (n k : ℕ) (x : Fin m → ℕ) (hx : childArraySum x = k + 1) :
    ((Measure.pi fun _ : Fin m => (law m Y p n).toMeasure) {x}).toReal =
      (prob m Y p n 0) ^ (m - (childSupport x).card) /
        (((m : ℝ) - 1) ^ (childSupport x).card * (m : ℝ) ^ (k + 1)) *
          ∏ i ∈ childSupport x, wPos m Y p n (x i) := by
  rw [prescribed_slots_masses_probability_wPos hm, hx]


/-- Redness at a vertex includes positivity of its own mass. -/
theorem Red.vertexMass_pos {m H : ℕ} {a : Leaves m H} {u : Word} (hu : Red a u) :
    0 < vertexMass a u :=
  hu.2.2 u (List.suffix_refl u)

/-- Every ancestor of a red vertex, written as a suffix, is red. -/
theorem Red.of_suffix {m H : ℕ} {a : Leaves m H} {v u : Word}
    (hv : v <:+ u) (hu : Red a u) : Red a v := by
  refine ⟨?_, ?_, ?_⟩
  · exact hv.sublist.length_le.trans hu.1
  · intro i hi
    exact hu.2.1 i (hv.sublist.subset hi)
  · intro w hw
    exact hu.2.2 w (hw.trans hv)

/-- A red child at legal depth is exactly a positive-mass child of a red parent. -/
theorem red_cons_iff {m H : ℕ} {a : Leaves m H} {u : Word} (hu : Red a u)
    (hdepth : u.length < H) (i : ℕ) (hi : i < m) :
    Red a (i :: u) ↔ 0 < vertexMass a (i :: u) := by
  constructor
  · exact Red.vertexMass_pos
  · intro hmass
    refine ⟨by simpa using hdepth, ?_, ?_⟩
    · intro j hj
      simp only [List.mem_cons] at hj
      rcases hj with rfl | hj
      · exact hi
      · exact hu.2.1 j hj
    · intro v hv
      rw [List.suffix_cons_iff] at hv
      rcases hv with rfl | hv
      · exact hmass
      · exact hu.2.2 v hv

@[simp] theorem mem_posSlots_iff {m H : ℕ} {a : Leaves m H} {u : Word} {i : ℕ} :
    i ∈ posSlots a u ↔ i < m ∧ Red a (i :: u) := by
  classical
  simp [posSlots]

theorem mem_posSlots_iff_mass {m H : ℕ} {a : Leaves m H} {u : Word} (hu : Red a u)
    (hdepth : u.length < H) {i : ℕ} :
    i ∈ posSlots a u ↔ i < m ∧ 0 < vertexMass a (i :: u) := by
  rw [mem_posSlots_iff]
  exact and_congr_right fun hi => red_cons_iff hu hdepth i hi

/-- A red nonleaf vertex has a red child. -/
theorem Red.exists_red_child {m H : ℕ} {a : Leaves m H} {u : Word} (hu : Red a u)
    (hdepth : u.length < H) : ∃ i : Fin m, Red a (i.val :: u) := by
  classical
  have hsum := positive_children_sum m H a u hdepth hu.vertexMass_pos
  by_contra! hnone
  have hmasszero : ∀ i : Fin m, vertexMass a (i.val :: u) = 0 := by
    intro i
    by_contra hne
    exact hnone i ((red_cons_iff hu hdepth i i.isLt).mpr (Nat.pos_of_ne_zero hne))
  have hfilter : (Finset.univ.filter fun i : Fin m => 0 < vertexMass a (i.val :: u)) = ∅ := by
    ext i
    simp [hmasszero i]
  rw [hfilter] at hsum
  simp at hsum

/-- A child mass is at most its positive parent's mass plus one. -/
theorem childMass_le_parent_add_one {m H : ℕ} {a : Leaves m H} {u : Word}
    (hu : Red a u) (hdepth : u.length < H) (i : Fin m) :
    vertexMass a (i.val :: u) ≤ vertexMass a u + 1 := by
  have hparent : (∑ j : Fin m, vertexMass a (j.val :: u)) = vertexMass a u + 1 := by
    have h := vertexMass_parent_eq m H a u hdepth
    have hpos := hu.vertexMass_pos
    omega
  rw [← hparent]
  exact Finset.single_le_sum (f := fun j : Fin m => vertexMass a (j.val :: u))
    (fun j _ => Nat.zero_le _) (Finset.mem_univ i)

/-- Along a unary red edge the child mass is exactly the parent mass plus one. -/
theorem unary_child_mass {m H : ℕ} {a : Leaves m H} {u : Word}
    (hu : Red a u) (hdepth : u.length < H) (i : Fin m)
    (hi : Red a (i.val :: u)) (hunary : (posSlots a u).card = 1) :
    vertexMass a (i.val :: u) = vertexMass a u + 1 := by
  classical
  have hislot : i.val ∈ posSlots a u := mem_posSlots_iff.mpr ⟨i.isLt, hi⟩
  have hfiltered : (Finset.univ.filter fun j : Fin m => 0 < vertexMass a (j.val :: u)) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hj
      have hjslot : j.val ∈ posSlots a u :=
        (mem_posSlots_iff_mass hu hdepth).mpr ⟨j.isLt, hj⟩
      have : j.val = i.val := Finset.card_le_one.mp (le_of_eq hunary) j.val hjslot i.val hislot
      exact Fin.ext this
    · rintro rfl
      exact hi.vertexMass_pos
  have hsum := positive_children_sum m H a u hdepth hu.vertexMass_pos
  rwa [hfiltered, Finset.sum_singleton] at hsum

/-- One parent-to-child step never decreases the length of the cell label. -/
theorem cellLabel_length_parent_le {m H : ℕ} (a : Leaves m H) (i : ℕ) (u : Word) :
    (cellLabel a u).length ≤ (cellLabel a (i :: u)).length := by
  rw [cellLabel]
  split <;> simp

/-- Cell-label length is monotone along any ancestor/descendant suffix relation. -/
theorem cellLabel_length_mono {m H : ℕ} {a : Leaves m H} {u v : Word}
    (hv : v <:+ u) : (cellLabel a v).length ≤ (cellLabel a u).length := by
  obtain ⟨w, rfl⟩ := hv
  induction w with
  | nil => simp
  | cons i w ih =>
      rw [List.cons_append]
      exact ih.trans (cellLabel_length_parent_le a i (w ++ v))

/-- Every red vertex lies on a unique-candidate maximal unary chain: a cell start is an
ancestor with the same label.  Uniqueness is proved below. -/
theorem exists_cell_start {m H : ℕ} {a : Leaves m H} : ∀ {u : Word},
    Red a u → ∃ s : Word, s <:+ u ∧ StartsCell a s ∧ cellLabel a s = cellLabel a u := by
  intro u
  induction u with
  | nil =>
      intro hu
      exact ⟨[], List.suffix_refl _, ⟨hu, Or.inl rfl⟩, rfl⟩
  | cons i u ih =>
      intro hu
      have hparent : Red a u := Red.of_suffix (List.suffix_cons i u) hu
      by_cases hbranch : 2 ≤ (posSlots a u).card
      · exact ⟨i :: u, List.suffix_refl _, ⟨hu, Or.inr (by simpa using hbranch)⟩, rfl⟩
      · obtain ⟨s, hs, hstart, hlabel⟩ := ih hparent
        refine ⟨s, hs.trans (List.suffix_cons i u), hstart, ?_⟩
        rw [hlabel, cellLabel]
        simp [hbranch]

/-- A strict descendant of a red vertex has a child of that vertex as an ancestor. -/
theorem exists_child_suffix_of_strict_suffix {u v : Word} (hv : v <:+ u) (hne : v ≠ u) :
    ∃ i : ℕ, i :: v <:+ u := by
  obtain ⟨w, rfl⟩ := hv
  induction w using List.reverseRecOn with
  | nil => simp at hne
  | append_singleton w i =>
      exact ⟨i, by simp [List.suffix_append]⟩

/-- A strict red descendant of a branching vertex has a strictly longer cell label. -/
theorem cellLabel_length_lt_of_branch {m H : ℕ} {a : Leaves m H} {u v : Word}
    (_hu : Red a u) (hv : Red a v) (hvstrict : u <:+ v) (hne : u ≠ v)
    (hbranch : 2 ≤ (posSlots a u).card) :
    (cellLabel a u).length < (cellLabel a v).length := by
  obtain ⟨i, hi⟩ := exists_child_suffix_of_strict_suffix hvstrict hne
  have hchild : Red a (i :: u) := Red.of_suffix hi hv
  have hislot : i ∈ posSlots a u := by
    apply mem_posSlots_iff.mpr
    refine ⟨?_, hchild⟩
    exact hchild.2.1 i (by simp)
  have hstep : (cellLabel a u).length < (cellLabel a (i :: u)).length := by
    rw [cellLabel, if_pos hbranch]
    simp
  exact hstep.trans_le (cellLabel_length_mono hi)

/-- On one red unary chain there is only one cell start with a given label. -/
theorem cellLabel_unique_start_on_suffix {m H : ℕ} {a : Leaves m H} : ∀ {u : Word},
    Red a u → ∀ {s t : Word}, s <:+ u → t <:+ u →
      StartsCell a s → StartsCell a t → cellLabel a s = cellLabel a t → s = t := by
  intro u
  induction u with
  | nil =>
      intro hu s t hs ht hss hst hlabel
      have : s = [] := List.eq_nil_of_suffix_nil hs
      have : t = [] := List.eq_nil_of_suffix_nil ht
      simp_all
  | cons i u ih =>
      intro hu s t hs ht hss hst hlabel
      have hparent : Red a u := Red.of_suffix (List.suffix_cons i u) hu
      rw [List.suffix_cons_iff] at hs ht
      rcases hs with rfl | hs <;> rcases ht with rfl | ht
      · rfl
      · exfalso
        have hbranch : 2 ≤ (posSlots a u).card := by
          rcases hss.2 with hnil | hb
          · simp at hnil
          · simpa using hb
        have hredt : Red a t := Red.of_suffix ht hparent
        have hstep : (cellLabel a u).length < (cellLabel a (i :: u)).length := by
          rw [cellLabel, if_pos hbranch]
          simp
        have hle : (cellLabel a (i :: u)).length ≤ (cellLabel a u).length := by
          rw [hlabel]
          exact cellLabel_length_mono ht
        omega
      · exfalso
        have hbranch : 2 ≤ (posSlots a u).card := by
          rcases hst.2 with hnil | hb
          · simp at hnil
          · simpa using hb
        have hreds : Red a s := Red.of_suffix hs hparent
        have hstep : (cellLabel a u).length < (cellLabel a (i :: u)).length := by
          rw [cellLabel, if_pos hbranch]
          simp
        have hle : (cellLabel a (i :: u)).length ≤ (cellLabel a u).length := by
          rw [← hlabel]
          exact cellLabel_length_mono hs
        omega
      · exact ih hparent hs ht hss hst hlabel


/-- The rank of a member in a finite linearly ordered set is injective. -/
theorem card_filter_lt_inj {s : Finset ℕ} {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s)
    (hrank : (s.filter (· < i)).card = (s.filter (· < j)).card) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hss : s.filter (· < i) ⊂ s.filter (· < j) := by
      apply (Finset.ssubset_iff_of_subset (s₁ := s.filter (· < i))
        (s₂ := s.filter (· < j)) ?_).mpr
      · exact ⟨i, Finset.mem_filter.mpr ⟨hi, hij⟩, by simp⟩
      · intro x hx
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hx.2.trans hij⟩
    have hlt := Finset.card_lt_card hss
    omega
  · have hss : s.filter (· < j) ⊂ s.filter (· < i) := by
      apply (Finset.ssubset_iff_of_subset (s₁ := s.filter (· < j))
        (s₂ := s.filter (· < i)) ?_).mpr
      · exact ⟨j, Finset.mem_filter.mpr ⟨hj, hji⟩, by simp⟩
      · intro x hx
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hx.2.trans hji⟩
    have hlt := Finset.card_lt_card hss
    omega

/-- On a unary edge, a strict red descendant passes through the same red child. -/
theorem cons_suffix_of_unary {m H : ℕ} {a : Leaves m H} {u v : Word} {i : ℕ}
    (huv : u <:+ v) (hne : u ≠ v) (hv : Red a v) (hi : Red a (i :: u))
    (hunary : ¬2 ≤ (posSlots a u).card) : i :: u <:+ v := by
  obtain ⟨j, hj⟩ := exists_child_suffix_of_strict_suffix huv hne
  have hjred : Red a (j :: u) := Red.of_suffix hj hv
  have hislot : i ∈ posSlots a u := mem_posSlots_iff.mpr ⟨hi.2.1 i (by simp), hi⟩
  have hjslot : j ∈ posSlots a u := mem_posSlots_iff.mpr ⟨hjred.2.1 j (by simp), hjred⟩
  have hcard : (posSlots a u).card ≤ 1 := by omega
  have : i = j := Finset.card_le_one.mp hcard i hislot j hjslot
  simpa [this] using hj

/-- Same-label red vertices lie on one ancestor chain.  This is the combinatorial content
of the unary-chain decomposition. -/
theorem cellLabel_suffix_comparable {m H : ℕ} {a : Leaves m H} : ∀ (n : ℕ) (u v : Word),
    u.length + v.length ≤ n → Red a u → Red a v →
      cellLabel a u = cellLabel a v → u <:+ v ∨ v <:+ u := by
  intro n
  induction n with
  | zero =>
      intro u v hn hu hv hlabel
      have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [hu0, hv0]
  | succ n ih =>
      intro u v hn hu hv hlabel
      cases u with
      | nil => exact Or.inl List.nil_suffix
      | cons i u =>
          cases v with
          | nil => exact Or.inr List.nil_suffix
          | cons j v =>
              have hup : Red a u := Red.of_suffix (List.suffix_cons i u) hu
              have hvp : Red a v := Red.of_suffix (List.suffix_cons j v) hv
              have huvn : u.length + v.length ≤ n := by simp only [List.length_cons] at hn; omega
              have humn : (i :: u).length + v.length ≤ n := by
                simp only [List.length_cons] at hn ⊢; omega
              have hvmn : u.length + (j :: v).length ≤ n := by
                simp only [List.length_cons] at hn ⊢; omega
              by_cases hub : 2 ≤ (posSlots a u).card <;> by_cases hvb : 2 ≤ (posSlots a v).card
              · rw [cellLabel, if_pos hub, cellLabel, if_pos hvb] at hlabel
                obtain ⟨hrank, hparents⟩ := List.cons.inj hlabel
                rcases ih u v huvn hup hvp hparents with hcomp | hcomp
                · have huv : u = v := by
                    by_contra hne
                    have := cellLabel_length_lt_of_branch hup hvp hcomp hne hub
                    rw [hparents] at this
                    exact (lt_irrefl _ this)
                  subst v
                  have hislot : i ∈ posSlots a u :=
                    mem_posSlots_iff.mpr ⟨hu.2.1 i (by simp), hu⟩
                  have hjslot : j ∈ posSlots a u :=
                    mem_posSlots_iff.mpr ⟨hv.2.1 j (by simp), hv⟩
                  have hij : i = j := card_filter_lt_inj hislot hjslot hrank
                  subst j
                  exact Or.inl (List.suffix_refl _)
                · have hvu : v = u := by
                    by_contra hne
                    have := cellLabel_length_lt_of_branch hvp hup hcomp hne hvb
                    rw [← hparents] at this
                    exact (lt_irrefl _ this)
                  subst v
                  have hislot : i ∈ posSlots a u :=
                    mem_posSlots_iff.mpr ⟨hu.2.1 i (by simp), hu⟩
                  have hjslot : j ∈ posSlots a u :=
                    mem_posSlots_iff.mpr ⟨hv.2.1 j (by simp), hv⟩
                  have hij : i = j := card_filter_lt_inj hislot hjslot hrank
                  subst j
                  exact Or.inl (List.suffix_refl _)
              · have hlabel' : cellLabel a (i :: u) = cellLabel a v := by
                  simpa [cellLabel, hvb] using hlabel
                rcases ih (i :: u) v humn hu hvp hlabel' with hcomp | hcomp
                · exact Or.inl (hcomp.trans (List.suffix_cons j v))
                · by_cases hva : v = i :: u
                  · exact Or.inl (hva ▸ List.suffix_cons j (i :: u))
                  · exact Or.inr (cons_suffix_of_unary hcomp hva hu hv hvb)
              · have hlabel' : cellLabel a u = cellLabel a (j :: v) := by
                  simpa [cellLabel, hub] using hlabel
                rcases ih u (j :: v) hvmn hup hv hlabel' with hcomp | hcomp
                · by_cases hua : u = j :: v
                  · exact Or.inr (hua ▸ List.suffix_cons i (j :: v))
                  · exact Or.inl (cons_suffix_of_unary hcomp hua hv hu hub)
                · exact Or.inr (hcomp.trans (List.suffix_cons i u))
              · have hparents : cellLabel a u = cellLabel a v := by
                  simpa [cellLabel, hub, hvb] using hlabel
                rcases ih u v huvn hup hvp hparents with hcomp | hcomp
                · by_cases huv : u = v
                  · subst v
                    have hislot : i ∈ posSlots a u :=
                      mem_posSlots_iff.mpr ⟨hu.2.1 i (by simp), hu⟩
                    have hjslot : j ∈ posSlots a u :=
                      mem_posSlots_iff.mpr ⟨hv.2.1 j (by simp), hv⟩
                    have hij : i = j := Finset.card_le_one.mp (by omega) i hislot j hjslot
                    subst j
                    exact Or.inl (List.suffix_refl _)
                  · exact Or.inl ((cons_suffix_of_unary hcomp huv hvp hu hub).trans
                      (List.suffix_cons j v))
                · by_cases hvu : v = u
                  · subst v
                    have hislot : i ∈ posSlots a u :=
                      mem_posSlots_iff.mpr ⟨hu.2.1 i (by simp), hu⟩
                    have hjslot : j ∈ posSlots a u :=
                      mem_posSlots_iff.mpr ⟨hv.2.1 j (by simp), hv⟩
                    have hij : i = j := Finset.card_le_one.mp (by omega) i hislot j hjslot
                    subst j
                    exact Or.inl (List.suffix_refl _)
                  · exact Or.inr ((cons_suffix_of_unary hcomp hvu hup hv hvb).trans
                      (List.suffix_cons i u))


/-- There is at most one branching vertex with a given realized cell label. -/
theorem cellLabel_unique_branch {m H : ℕ} {a : Leaves m H} {u v : Word}
    (hu : Red a u) (hv : Red a v) (hlabel : cellLabel a u = cellLabel a v)
    (hub : 2 ≤ (posSlots a u).card) (hvb : 2 ≤ (posSlots a v).card) : u = v := by
  rcases cellLabel_suffix_comparable (u.length + v.length) u v (le_refl _) hu hv hlabel with
    hcomp | hcomp
  · by_contra hne
    have := cellLabel_length_lt_of_branch hu hv hcomp hne hub
    rw [hlabel] at this
    exact lt_irrefl _ this
  · by_contra hne
    have := cellLabel_length_lt_of_branch hv hu hcomp (Ne.symm hne) hvb
    rw [← hlabel] at this
    exact lt_irrefl _ this

/-- Every realized cell label has exactly one legal cell start. -/
theorem cellLabel_unique_start {m H : ℕ} {a : Leaves m H} {u v : Word}
    (hu : StartsCell a u) (hv : StartsCell a v) (hlabel : cellLabel a u = cellLabel a v) :
    u = v := by
  rcases cellLabel_suffix_comparable (u.length + v.length) u v (le_refl _) hu.1 hv.1 hlabel with
    hcomp | hcomp
  · exact cellLabel_unique_start_on_suffix hv.1 hcomp (List.suffix_refl _) hu hv hlabel
  · exact (cellLabel_unique_start_on_suffix hu.1 hcomp (List.suffix_refl _) hv hu hlabel.symm).symm

/-- Maximal unary chains partition the red vertices and each chain has a unique start. -/
theorem unary_chains_partition_red {m H : ℕ} {a : Leaves m H} {u : Word} (hu : Red a u) :
    ∃! s : Word, s <:+ u ∧ StartsCell a s ∧ cellLabel a s = cellLabel a u := by
  obtain ⟨s, hs, hstart, hlabel⟩ := exists_cell_start hu
  refine ⟨s, ⟨hs, hstart, hlabel⟩, ?_⟩
  intro t ht
  exact cellLabel_unique_start ht.2.1 hstart (ht.2.2.trans hlabel.symm)


/-- A branching vertex carrying a specified cell label. -/
def CellBranch {m H : ℕ} (a : Leaves m H) (label v : Word) : Prop :=
  Red a v ∧ cellLabel a v = label ∧ 2 ≤ (posSlots a v).card

/-- The branching witness in a cell table is unique. -/
theorem cellBranch_unique {m H : ℕ} {a : Leaves m H} {label u v : Word}
    (hu : CellBranch a label u) (hv : CellBranch a label v) : u = v :=
  cellLabel_unique_branch hu.1 hv.1 (hu.2.1.trans hv.2.1.symm) hu.2.2 hv.2.2

/-- The uniquely determined optional division time of a realized cell. -/
noncomputable def cellDivision {m H : ℕ} (N : ℝ) (a : Leaves m H) (label : Word) : Option ℝ :=
  letI (P : Prop) : Decidable P := Classical.propDecidable P
  if split : ∃ v, CellBranch a label v then
    some (((split.choose.length : ℝ) + 1) / N) else none

/-- `discreteCells` is defined, using any legal cell-start witness. -/
theorem discreteCells_of_start {m H : ℕ} (N : ℝ) (a : Leaves m H) {label u : Word}
    (hu : StartsCell a u) (hlabel : cellLabel a u = label) :
    discreteCells N a label = some {
      birth := (u.length : ℝ) / N
      mass := (vertexMass a u : ℝ) / N
      division := cellDivision N a label } := by
  classical
  have born : ∃ v, StartsCell a v ∧ cellLabel a v = label := ⟨u, hu, hlabel⟩
  rw [discreteCells, dif_pos born]
  have hchoose : born.choose = u := by
    apply cellLabel_unique_start born.choose_spec.1 hu
    exact born.choose_spec.2.trans hlabel.symm
  rw [hchoose]
  rfl

/-- The stored division time is the depth after the unique branch, as in the manuscript. -/
theorem discreteCells_division_of_branch {m H : ℕ} (N : ℝ) (a : Leaves m H)
    {label u v : Word} (hu : StartsCell a u) (hlabel : cellLabel a u = label)
    (hv : CellBranch a label v) :
    (discreteCells N a label).map Cell.division = some (some (((v.length : ℝ) + 1) / N)) := by
  classical
  rw [discreteCells_of_start N a hu hlabel]
  simp only [Option.map_some]
  have split : ∃ w, CellBranch a label w := ⟨v, hv⟩
  rw [cellDivision, dif_pos split]
  have hchoose : split.choose = v := cellBranch_unique split.choose_spec hv
  rw [hchoose]

/-- With no branch on the cell, the stored division is `none`. -/
theorem discreteCells_division_of_no_branch {m H : ℕ} (N : ℝ) (a : Leaves m H)
    {label u : Word} (hu : StartsCell a u) (hlabel : cellLabel a u = label)
    (hnone : ¬∃ v, CellBranch a label v) :
    (discreteCells N a label).map Cell.division = some none := by
  classical
  rw [discreteCells_of_start N a hu hlabel]
  simp [cellDivision, hnone]

/-- A label is present in the discrete cell table exactly when it has a legal cell start. -/
theorem discreteCells_isSome_iff {m H : ℕ} (N : ℝ) (a : Leaves m H) (label : Word) :
    (discreteCells N a label).isSome ↔
      ∃ u, StartsCell a u ∧ cellLabel a u = label := by
  constructor
  · intro hs
    by_contra hb
    simp [discreteCells, hb] at hs
  · rintro ⟨u, hu, hlabel⟩
    rw [discreteCells_of_start N a hu hlabel]
    simp

/-- Absence from the cell table is absence of a legal start. -/
theorem discreteCells_eq_none_iff {m H : ℕ} (N : ℝ) (a : Leaves m H) (label : Word) :
    discreteCells N a label = none ↔
      ¬∃ u, StartsCell a u ∧ cellLabel a u = label := by
  classical
  by_cases hb : ∃ u, StartsCell a u ∧ cellLabel a u = label
  · obtain ⟨u, hu, hlabel⟩ := hb
    constructor
    · intro heq
      rw [discreteCells_of_start N a hu hlabel] at heq
      contradiction
    · intro hn
      exact (hn ⟨u, hu, hlabel⟩).elim
  · simp [discreteCells, hb]

/-- All birth and mass data of a label follow from any one of its cell starts. -/
theorem discreteCells_birth_mass {m H : ℕ} (N : ℝ) (a : Leaves m H) {label u : Word}
    (hu : StartsCell a u) (hlabel : cellLabel a u = label) :
    ∃ c : Cell, discreteCells N a label = some c ∧
      c.birth = (u.length : ℝ) / N ∧ c.mass = (vertexMass a u : ℝ) / N := by
  refine ⟨_, discreteCells_of_start N a hu hlabel, rfl, rfl⟩

/-- Source-facing alias: `discreteCells` is well defined independently of its witnesses. -/
alias discreteCells_valid := discreteCells_of_start


/-- On each slice, a conditional atom can be cleared to an unnormalised atom.  This also
handles zero-probability slices, where both sides vanish. -/
theorem measure_inter_eq_mul_cond {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {E B : Set Ω} (hB : MeasurableSet B) (c : ℝ≥0∞)
    (hc : ProbabilityTheory.cond μ E B = c) : μ (E ∩ B) = μ E * c := by
  rw [ProbabilityTheory.cond_apply' hB] at hc
  by_cases hE : μ E = 0
  · have hEB : μ (E ∩ B) = 0 := measure_mono_null Set.inter_subset_left hE
    simp [hE, hEB]
  · calc
      μ (E ∩ B) = (μ E * (μ E)⁻¹) * μ (E ∩ B) := by
        rw [ENNReal.mul_inv_cancel hE (measure_ne_top μ E), one_mul]
      _ = μ E * ((μ E)⁻¹ * μ (E ∩ B)) := by rw [mul_assoc]
      _ = μ E * c := by rw [← hc]

/-- Countable disintegration of a constant conditional law across disjoint exploration slices.
The union on the left is the full exploration event; no unconditional product assertion is
made. -/
theorem cond_iUnion_disjoint_of_const {Ω γ : Type*} [MeasurableSpace Ω] [Countable γ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : γ → Set Ω) (B : Set Ω)
    (hE : ∀ g, MeasurableSet (E g)) (hB : MeasurableSet B)
    (hdisjoint : Pairwise (Function.onFun Disjoint E)) (c : ℝ≥0∞)
    (hslice : ∀ g, ProbabilityTheory.cond μ (E g) B = c)
    (hne : μ (⋃ g, E g) ≠ 0) :
    ProbabilityTheory.cond μ (⋃ g, E g) B = c := by
  have hinterdisjoint : Pairwise (Function.onFun Disjoint (fun g => E g ∩ B)) := by
    intro g g' hgg'
    exact (hdisjoint hgg').mono Set.inter_subset_left Set.inter_subset_left
  rw [ProbabilityTheory.cond_apply' hB, Set.iUnion_inter,
    measure_iUnion hinterdisjoint (fun g => (hE g).inter hB)]
  have hslice' (g : γ) : μ (E g ∩ B) = μ (E g) * c :=
    measure_inter_eq_mul_cond μ hB c (hslice g)
  simp_rw [hslice']
  rw [ENNReal.tsum_mul_right, measure_iUnion hdisjoint hE]
  have hne' : (∑' g, μ (E g)) ≠ 0 := by
    rwa [← measure_iUnion hdisjoint hE]
  have htop' : (∑' g, μ (E g)) ≠ ∞ := by
    rw [← measure_iUnion hdisjoint hE]
    exact measure_ne_top μ _
  rw [← mul_assoc, ENNReal.inv_mul_cancel hne' htop', one_mul]

/-- Conditional law of an adaptive frontier: its countably many realized configurations are
`E k g`, where `k` records the exposed depths and masses.  The fixed-configuration hypothesis
depends only on `k`, exactly the no-strict-descendant disintegration input; averaging over the
forgotten vertex locations gives the conditional product law after exploration. -/
theorem stopping_frontier_factorization {Ω κ : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (γ : κ → Type*)
    [∀ k, Countable (γ k)] (E : (k : κ) → γ k → Set Ω)
    (B : κ → Set Ω) (P : κ → ℝ≥0∞) (hE : ∀ k g, MeasurableSet (E k g))
    (hB : ∀ k, MeasurableSet (B k))
    (hdisjoint : ∀ k, Pairwise (Function.onFun Disjoint (E k)))
    (hfixed : ∀ k g,
      ProbabilityTheory.cond μ (E k g) (B k) = P k)
    (hne : ∀ k, μ (⋃ g, E k g) ≠ 0) (k : κ) :
    ProbabilityTheory.cond μ (⋃ g, E k g) (B k) = P k :=
  cond_iUnion_disjoint_of_const μ (E k) (B k) (hE k) (hB k)
    (hdisjoint k) (P k) (hfixed k) (hne k)

/-- The interface for successive unary steps.  Each slice is the complete preceding unary
exploration together with its exposed next-frontier masses, so the conclusion is conditional
on that exploration event. -/
theorem unary_chain_factorization {Ω κ : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (γ : κ → Type*)
    [∀ k, Countable (γ k)] (E : (k : κ) → γ k → Set Ω)
    (B : κ → Set Ω) (P : κ → ℝ≥0∞) (hE : ∀ k g, MeasurableSet (E k g))
    (hB : ∀ k, MeasurableSet (B k))
    (hdisjoint : ∀ k, Pairwise (Function.onFun Disjoint (E k)))
    (hfixed : ∀ k g, ProbabilityTheory.cond μ (E k g) (B k) = P k)
    (hne : ∀ k, μ (⋃ g, E k g) ≠ 0) (k : κ) :
    ProbabilityTheory.cond μ (⋃ g, E k g) (B k) = P k :=
  stopping_frontier_factorization μ γ E B P hE hB hdisjoint hfixed hne k

/-- The corresponding interface after all preceding cell generations have been explored.  No
unconditional independence of cell generations is asserted. -/
theorem cell_generations_factorization {Ω κ : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (γ : κ → Type*)
    [∀ k, Countable (γ k)] (E : (k : κ) → γ k → Set Ω)
    (B : κ → Set Ω) (P : κ → ℝ≥0∞) (hE : ∀ k g, MeasurableSet (E k g))
    (hB : ∀ k, MeasurableSet (B k))
    (hdisjoint : ∀ k, Pairwise (Function.onFun Disjoint (E k)))
    (hfixed : ∀ k g, ProbabilityTheory.cond μ (E k g) (B k) = P k)
    (hne : ∀ k, μ (⋃ g, E k g) ≠ 0) (k : κ) :
    ProbabilityTheory.cond μ (⋃ g, E k g) (B k) = P k :=
  stopping_frontier_factorization μ γ E B P hE hB hdisjoint hfixed hne k


/-- Conditioning an independent product on a coordinate rectangle gives the product of the
coordinatewise conditional measures. -/
theorem cond_pi_condition {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : (i : ι) → Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] (A : (i : ι) → Set (α i))
    (_hA : ∀ i, MeasurableSet (A i)) :
    ProbabilityTheory.cond (Measure.pi μ) (Set.pi Set.univ A) =
      Measure.pi (fun i => ProbabilityTheory.cond (μ i) (A i)) := by
  symm
  apply MeasureTheory.Measure.pi_eq
  intro B hB
  rw [conditional_pi_rectangle μ A B hB]


/-- Real conditional probability of a measurable atom is the ratio of intersection mass to
conditioning mass. -/
theorem cond_toReal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A B : Set Ω} (hB : MeasurableSet B) :
    (ProbabilityTheory.cond μ A B).toReal = (μ (A ∩ B)).toReal / (μ A).toReal := by
  rw [ProbabilityTheory.cond_apply' hB, ENNReal.toReal_mul, ENNReal.toReal_inv]
  ring

/-- The conditional joint atom of prescribed positive slots and their masses, using the root
probability at the next recursion level. -/
theorem positiveChildren_joint_kernel {m : ℕ} (hm : 2 ≤ m) (Y : PMF ℕ) (p : ℝ)
    (n k : ℕ) (hk : 0 < k) (x : Fin m → ℕ) (hx : childArrayRoot x = k) :
    (ProbabilityTheory.cond
      (Measure.pi fun _ : Fin m => (law m Y p n).toMeasure)
      {y | childArrayRoot y = k} {x}).toReal =
      (prob m Y p (n + 1) k)⁻¹ *
        (prob m Y p n 0) ^ (m - (childSupport x).card) /
          (((m : ℝ) - 1) ^ (childSupport x).card * (m : ℝ) ^ childArraySum x) *
            ∏ i ∈ childSupport x, wPos m Y p n (x i) := by
  rw [conditional_child_array_atom m (law m Y p n) hk x hx]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv]
  have hatom := prescribed_slots_masses_probability_wPos hm Y p n x
  have hpmfat : (∏ i, law m Y p n (x i)).toReal =
      ((Measure.pi fun _ : Fin m => (law m Y p n).toMeasure) {x}).toReal := by
    rw [child_array_atom_probability]
    simp
  rw [hpmfat, hatom]
  simp only [prob, law_succ]
  ring

/-- `P(X_{n+1}=k)` is exactly `w_{n+1}(k)/(βm^k)` for positive `k`. -/
theorem next_prob_eq_wPos_div {m : ℕ} (hm : 2 ≤ m) (Y : PMF ℕ) (p : ℝ)
    (n k : ℕ) (hk : k ≠ 0) :
    prob m Y p (n + 1) k = wPos m Y p (n + 1) k /
      (((m : ℝ) - 1) * (m : ℝ) ^ k) :=
  prob_eq_wPos_div hm Y p (n + 1) k hk

/-- The same joint kernel on the exact event `sum_i x_i = k + 1`; no cast to integer
subtraction is used. -/
theorem positiveChildren_joint_kernel_sum {m : ℕ} (hm : 2 ≤ m) (Y : PMF ℕ) (p : ℝ)
    (n k : ℕ) (hk : 0 < k) (x : Fin m → ℕ) (hx : childArraySum x = k + 1) :
    (ProbabilityTheory.cond
      (Measure.pi fun _ : Fin m => (law m Y p n).toMeasure)
      {y | childArrayRoot y = k} {x}).toReal =
      (prob m Y p (n + 1) k)⁻¹ *
        (prob m Y p n 0) ^ (m - (childSupport x).card) /
          (((m : ℝ) - 1) ^ (childSupport x).card * (m : ℝ) ^ (k + 1)) *
            ∏ i ∈ childSupport x, wPos m Y p n (x i) := by
  have hroot : childArrayRoot x = k := by
    unfold childArrayRoot
    rw [hx]
    exact Nat.add_sub_cancel_right k 1
  rw [positiveChildren_joint_kernel hm Y p n k hk x hroot, hx]


end DerridaRetaux.Genealogy

end
