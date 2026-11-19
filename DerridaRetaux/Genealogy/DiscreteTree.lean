module

public import DerridaRetaux.Defs
public import DerridaRetaux.Model.FiniteTree
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Finite conditioned trees

The finite leaf array in `Defs.discrete` is indexed by base-`m` integers.  This file relates
that indexing to the word-indexed tree recursion and develops its conditioned branching law.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace DerridaRetaux.Genealogy

/-- The root-first base-`m` code of a word of length `H`. -/
def leafCode (m : ℕ) : ∀ H : ℕ, (Fin H → Fin m) → ℕ
  | 0, _ => 0
  | H + 1, w => w 0 * m ^ H + leafCode m H (fun i => w i.succ)

/-- Every root-first code lies in the `m^H` leaf slots. -/
theorem leafCode_lt (m : ℕ) (hm : 1 ≤ m) :
    ∀ H (w : Fin H → Fin m), leafCode m H w < m ^ H
  | 0, _ => by simp [leafCode]
  | H + 1, w => by
      have htail := leafCode_lt m hm H (fun i => w i.succ)
      have hw : w 0 + 1 ≤ m := Nat.succ_le_of_lt (w 0).isLt
      rw [leafCode, Nat.pow_succ]
      calc
        w 0 * m ^ H + leafCode m H (fun i => w i.succ) <
            w 0 * m ^ H + m ^ H := Nat.add_lt_add_left htail _
        _ = (w 0 + 1) * m ^ H := by rw [Nat.succ_mul]
        _ ≤ m * m ^ H := Nat.mul_le_mul_right _ hw
        _ = m ^ H * m := Nat.mul_comm _ _

/- The slot-valued form of `leafCode`. -/
def leafIndex (m H : ℕ) (hm : 1 ≤ m) (w : Fin H → Fin m) : Fin (m ^ H) :=
  ⟨leafCode m H w, leafCode_lt m hm H w⟩

/-- The base-`m` code is injective on words of fixed length. -/
theorem leafCode_injective (m : ℕ) (hm : 1 ≤ m) :
    ∀ H, Function.Injective (leafCode m H)
  | 0 => by
      intro x y _
      exact Subsingleton.elim _ _
  | H + 1 => by
      intro x y hxy
      have hn : 0 < m ^ H := Nat.pow_pos (by omega)
      have hxTail := leafCode_lt m hm H (fun i => x i.succ)
      have hyTail := leafCode_lt m hm H (fun i => y i.succ)
      have hxdiv : leafCode m (H + 1) x / m ^ H = (x 0).val := by
        change ((x 0).val * m ^ H + leafCode m H (fun i => x i.succ)) / m ^ H = _
        rw [show (x 0).val * m ^ H + leafCode m H (fun i => x i.succ) =
          leafCode m H (fun i => x i.succ) + m ^ H * (x 0).val by ac_rfl]
        rw [Nat.add_mul_div_left _ _ hn]
        simp [Nat.div_eq_of_lt hxTail]
      have hydiv : leafCode m (H + 1) y / m ^ H = (y 0).val := by
        change ((y 0).val * m ^ H + leafCode m H (fun i => y i.succ)) / m ^ H = _
        rw [show (y 0).val * m ^ H + leafCode m H (fun i => y i.succ) =
          leafCode m H (fun i => y i.succ) + m ^ H * (y 0).val by ac_rfl]
        rw [Nat.add_mul_div_left _ _ hn]
        simp [Nat.div_eq_of_lt hyTail]
      have hxmod : leafCode m (H + 1) x % m ^ H = leafCode m H (fun i => x i.succ) := by
        change ((x 0).val * m ^ H + leafCode m H (fun i => x i.succ)) % m ^ H = _
        rw [show (x 0).val * m ^ H + leafCode m H (fun i => x i.succ) =
          leafCode m H (fun i => x i.succ) + m ^ H * (x 0).val by ac_rfl]
        rw [Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt hxTail
      have hymod : leafCode m (H + 1) y % m ^ H = leafCode m H (fun i => y i.succ) := by
        change ((y 0).val * m ^ H + leafCode m H (fun i => y i.succ)) % m ^ H = _
        rw [show (y 0).val * m ^ H + leafCode m H (fun i => y i.succ) =
          leafCode m H (fun i => y i.succ) + m ^ H * (y 0).val by ac_rfl]
        rw [Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt hyTail
      have hhead : x 0 = y 0 := by
        apply Fin.ext
        rw [← hxdiv, hxy, hydiv]
      have htail : (fun i : Fin H => x i.succ) = (fun i : Fin H => y i.succ) := by
        apply leafCode_injective m hm H
        rw [← hxmod, hxy, hymod]
      funext i
      refine Fin.cases ?_ ?_ i
      · exact hhead
      · intro i
        exact congrFun htail i

/-- The base-`m` correspondence between length-`H` words and leaf slots. -/
def leafIndexEquiv (m H : ℕ) (hm : 1 ≤ m) : (Fin H → Fin m) ≃ Fin (m ^ H) := by
  let f := leafIndex m H hm
  have hinj : Function.Injective f := by
    intro x y hxy
    apply leafCode_injective m hm H
    exact congrArg Fin.val hxy
  have ecard : (Fin H → Fin m) ≃ Fin (m ^ H) :=
    Fintype.equivOfCardEq (by simp)
  have hsurj : Function.Surjective f :=
    (Finite.injective_iff_surjective_of_equiv ecard).mp hinj
  exact Equiv.ofBijective f ⟨hinj, hsurj⟩

@[simp] theorem leafIndexEquiv_apply (m H : ℕ) (hm : 1 ≤ m) (w : Fin H → Fin m) :
    leafIndexEquiv m H hm w = leafIndex m H hm w := by
  rfl

theorem leafCode_offset_lt (m H n j : ℕ) (hm : 1 ≤ m) (w : Fin n → Fin m)
    (hblock : (j + 1) * m ^ n ≤ m ^ H) :
    j * m ^ n + leafCode m n w < m ^ H := by
  calc
    j * m ^ n + leafCode m n w < j * m ^ n + m ^ n :=
      Nat.add_lt_add_left (leafCode_lt m hm n w) _
    _ = (j + 1) * m ^ n := by rw [Nat.succ_mul]
    _ ≤ m ^ H := hblock

theorem leafCode_cons (m H : ℕ) (i : Fin m) (w : Fin H → Fin m) :
    leafCode m (H + 1) (Fin.cons i w) = i * m ^ H + leafCode m H w := by
  simp [leafCode, Fin.cons]

theorem subtreeMass_leafCode (m H : ℕ) (hm : 1 ≤ m) (a : Leaves m H) :
    ∀ (n j : ℕ) (hblock : (j + 1) * m ^ n ≤ m ^ H),
      subtreeMass a n j = treeRoot m n
        (fun w => a ⟨j * m ^ n + leafCode m n w,
          leafCode_offset_lt m H n j hm w hblock⟩) := by
  intro n
  induction n with
  | zero =>
      intro j hblock
      have hjlt : j < m ^ H := by
        simpa using hblock
      simp [subtreeMass, leafCode, hjlt]
  | succ n ih =>
      intro j hblock
      have hchild (i : Fin m) : ((j * m + i + 1) * m ^ n ≤ m ^ H) := by
        have hi : i + 1 ≤ m := Nat.succ_le_of_lt i.isLt
        have hmul : (j * m + i + 1) * m ^ n ≤ (j * m + m) * m ^ n := by
          exact Nat.mul_le_mul_right _ (Nat.add_le_add_left hi (j * m))
        calc
          (j * m + i + 1) * m ^ n ≤ (j * m + m) * m ^ n := hmul
          _ = (j + 1) * m ^ (n + 1) := by
            rw [Nat.pow_succ]
            ring
          _ ≤ m ^ H := by simpa [Nat.pow_succ] using hblock
      have hsum :
          (∑ i : Fin m, subtreeMass a n (j * m + i)) =
            ∑ i : Fin m, treeRoot m n
              (fun w => a ⟨(j * m + i) * m ^ n + leafCode m n w,
                leafCode_offset_lt m H n (j * m + i) hm w (hchild i)⟩) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact ih (j * m + i) (hchild i)
      rw [subtreeMass, hsum, treeRoot_succ]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      funext w
      apply congrArg a
      apply Fin.ext
      simp only [leafCode_cons]
      have heq : (j * m + i) * m ^ n + leafCode m n w =
          j * m ^ (n + 1) + (i * m ^ n + leafCode m n w) := by
        rw [Nat.pow_succ]
        ring
      exact heq

theorem subtreeMass_root_leafCode (m H : ℕ) (hm : 1 ≤ m) (a : Leaves m H) :
    subtreeMass a H 0 = treeRoot m H (fun w => a (leafIndex m H hm w)) := by
  have h := subtreeMass_leafCode m H hm a H 0 (by simp)
  simpa [leafIndex, leafCode, Nat.zero_mul] using h

theorem vertexMass_root_eq_treeRoot (m H : ℕ) (hm : 1 ≤ m) (a : Leaves m H) :
    vertexMass a [] = treeRoot m H (fun w => a (leafIndex m H hm w)) := by
  simpa [vertexMass, index] using subtreeMass_root_leafCode m H hm a

/-- The root of the approved base-`m` leaf array is distributed according to the recursion law. -/
theorem vertexMass_root_law (m H : ℕ) (hm : 1 ≤ m) (Y : PMF ℕ) (p : ℝ) :
    (Measure.pi fun _ : Fin (m ^ H) => (initLaw Y p).toMeasure).map
        (fun a => vertexMass a []) = (law m Y p H).toMeasure := by
  let μ := (initLaw Y p).toMeasure
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin H → Fin m => ℕ)
    (leafIndexEquiv m H hm).symm
  have he : MeasurePreserving e
      (Measure.pi fun _ : Fin (m ^ H) => μ)
      (Measure.pi fun _ : Fin H → Fin m => μ) := by
    simpa [e, μ] using
      (measurePreserving_piCongrLeft
        (α := fun _ : Fin H → Fin m => ℕ)
        (μ := fun _ : Fin H → Fin m => μ)
        (leafIndexEquiv m H hm).symm)
  have hroot : (fun a : Leaves m H => vertexMass a []) =
      fun a => treeRoot m H (e a) := by
    funext a
    rw [vertexMass_root_eq_treeRoot m H hm a]
    congr 1
    funext w
    have heval := MeasurableEquiv.piCongrLeft_apply_apply
      (leafIndexEquiv m H hm).symm (β := fun _ : Fin H → Fin m => ℕ)
      a (leafIndex m H hm w)
    have hidx : (leafIndexEquiv m H hm).symm (leafIndex m H hm w) = w := by
      rw [← leafIndexEquiv_apply]
      exact Equiv.symm_apply_apply (leafIndexEquiv m H hm) w
    calc
      a (leafIndex m H hm w) = e a ((leafIndexEquiv m H hm).symm (leafIndex m H hm w)) :=
        heval.symm
      _ = e a w := by rw [hidx]
  rw [hroot]
  calc
    (Measure.pi fun _ : Fin (m ^ H) => μ).map (treeRoot m H ∘ e) =
        ((Measure.pi fun _ : Fin (m ^ H) => μ).map e).map (treeRoot m H) := by
          rw [Measure.map_map (measurable_treeRoot m H) e.measurable]
    _ = (Measure.pi fun _ : Fin H → Fin m => μ).map (treeRoot m H) := by rw [he.map_eq]
    _ = (law m Y p H).toMeasure := by
      simpa [μ, law] using treeRoot_law m hm (initLaw Y p) H

/-- Exact-root conditioning events in `discrete` have the stated one-point probabilities. -/
theorem discrete_root_mass_probability (m H : ℕ) (hm : 1 ≤ m) (Y : PMF ℕ) (p : ℝ)
    (k : ℕ) :
    ((Measure.pi fun _ : Fin (m ^ H) => (initLaw Y p).toMeasure)
      {a | vertexMass a [] = k}).toReal = prob m Y p H k := by
  have hset : {a : Leaves m H | vertexMass a [] = k} =
      (fun a : Leaves m H => vertexMass a []) ⁻¹' ({k} : Set ℕ) := by
    ext a
    simp
  rw [hset, ← Measure.map_apply (measurable_of_countable _) (measurableSet_singleton k)]
  rw [vertexMass_root_law m H hm Y p]
  rw [PMF.toMeasure_apply_singleton (law m Y p H) k (measurableSet_singleton k)]
  rfl

/-- The survival conditioning event in `discrete` has probability `survival`. -/
theorem discrete_root_positive_probability (m H : ℕ) (hm : 1 ≤ m) (Y : PMF ℕ) (p : ℝ) :
    ((Measure.pi fun _ : Fin (m ^ H) => (initLaw Y p).toMeasure)
      {a | 0 < vertexMass a []}).toReal = survival m Y p H := by
  have hset : {a : Leaves m H | 0 < vertexMass a []} =
      (fun a : Leaves m H => vertexMass a []) ⁻¹' (Set.Ioi 0) := by
    ext a
    simp
  rw [hset, ← Measure.map_apply (measurable_of_countable _) measurableSet_Ioi]
  rw [vertexMass_root_law m H hm Y p]
  rw [show Set.Ioi (0 : ℕ) = ({0}ᶜ) by ext k; simp [Nat.pos_iff_ne_zero]]
  rw [measure_compl (MeasurableSet.singleton 0) (by simp)]
  rw [PMF.toMeasure_apply_singleton (law m Y p H) 0 (MeasurableSet.singleton 0)]
  rw [show (law m Y p H).toMeasure Set.univ = 1 by simp]
  rw [ENNReal.toReal_sub_of_le (PMF.coe_le_one (law m Y p H) 0) (by simp)]
  simp [survival, prob]

/-- The recursive mass at a nonleaf vertex is the natural subtraction of one from its children. -/
theorem vertexMass_parent_eq (m H : ℕ) (a : Leaves m H) (u : Word)
    (hu : u.length < H) :
    vertexMass a u = (∑ i : Fin m, vertexMass a (i.val :: u)) - 1 := by
  have hheight : H - u.length = (H - (u.length + 1)) + 1 := by omega
  simp only [vertexMass, List.length_cons, index]
  rw [hheight, subtreeMass]

/-- The positive children of a positive parent have total mass exactly one more than the parent. -/
theorem positive_children_sum (m H : ℕ) (a : Leaves m H) (u : Word)
    (hu : u.length < H) (hpos : 0 < vertexMass a u) :
    (Finset.univ.filter (fun i : Fin m => 0 < vertexMass a (i.val :: u))).sum
      (fun i => vertexMass a (i.val :: u)) = vertexMass a u + 1 := by
  let child : Fin m → ℕ := fun i => vertexMass a (i.val :: u)
  have hparent : vertexMass a u = (∑ i : Fin m, child i) - 1 := by
    simpa [child] using vertexMass_parent_eq m H a u hu
  have htotal : (∑ i : Fin m, child i) = vertexMass a u + 1 := by omega
  have hfilter :
      (Finset.univ.filter (fun i : Fin m => 0 < child i)).sum child =
        ∑ i : Fin m, child i := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : 0 < child i
    · simp [child, h]
    · have hz : child i = 0 := Nat.eq_zero_of_not_pos h
      simp [child, hz]
  rw [show (Finset.univ.filter (fun i : Fin m => 0 < vertexMass a (i.val :: u))).sum
      (fun i => vertexMass a (i.val :: u)) =
      (Finset.univ.filter (fun i : Fin m => 0 < child i)).sum child by simp [child]]
  rw [hfilter, htotal]

/-- The sum of the child masses before the final natural subtraction. -/
def childArraySum {m : ℕ} (x : Fin m → ℕ) : ℕ := ∑ i, x i

/-- The parent mass generated by a complete vector of child masses. -/
def childArrayRoot {m : ℕ} (x : Fin m → ℕ) : ℕ := childArraySum x - 1

/-- The number of positive coordinates in a child-mass vector. -/
def childPositiveCount {m : ℕ} (x : Fin m → ℕ) : ℕ :=
  (Finset.univ.filter fun i => 0 < x i).card

private theorem childArrayRoot_event_measure (m : ℕ) (μ : PMF ℕ) (k : ℕ) (hk : 0 < k) :
    (Measure.pi fun _ : Fin m => μ.toMeasure) {x | childArrayRoot x = k} = step m μ k := by
  cases k with
  | zero => omega
  | succ k =>
      let S : (Fin m → ℕ) → ℕ := fun x => ∑ i, x i
      have hpre : {x : Fin m → ℕ | childArrayRoot x = k + 1} =
          S ⁻¹' ({k + 2} : Set ℕ) := by
        ext x
        simp [childArrayRoot, childArraySum, S]
      have hS : Measurable S := by fun_prop
      calc
        (Measure.pi fun _ : Fin m => μ.toMeasure) {x | childArrayRoot x = k + 1} =
            ((Measure.pi fun _ : Fin m => μ.toMeasure).map S) {k + 2} := by
              rw [hpre]
              exact (Measure.map_apply hS (measurableSet_singleton (k + 2))).symm
        _ = (sumLaw μ m).toMeasure {k + 2} := by rw [← sumLaw_toMeasure μ m]
        _ = sumLaw μ m (k + 2) :=
          PMF.toMeasure_apply_singleton (sumLaw μ m) (k + 2)
            (measurableSet_singleton (k + 2))
        _ = step m μ (k + 1) := by rw [step_apply_succ]

/-- Exact conditional atom law of the ordered child vector given its positive parent mass.

This formula determines, by summing over vectors with a prescribed positive-slot set and masses,
the conditional law of the positive children in slot order. -/
theorem conditional_child_array_atom (m : ℕ) (μ : PMF ℕ) {k : ℕ} (hk : 0 < k)
    (x : Fin m → ℕ) (hx : childArrayRoot x = k) :
    ProbabilityTheory.cond (Measure.pi fun _ : Fin m => μ.toMeasure)
        {y | childArrayRoot y = k} {x} =
      (step m μ k)⁻¹ * ∏ i : Fin m, μ (x i) := by
  let π : Measure (Fin m → ℕ) := Measure.pi fun _ : Fin m => μ.toMeasure
  rw [ProbabilityTheory.cond_apply' (measurableSet_singleton x) π]
  have hinter : {y : Fin m → ℕ | childArrayRoot y = k} ∩ ({x} : Set (Fin m → ℕ)) = {x} := by
    ext y
    simp [hx]
  rw [childArrayRoot_event_measure m μ k hk, hinter, Measure.pi_singleton]
  simp [PMF.toMeasure_apply_singleton]

/-- Exact conditional law of the number of positive children, written as a sum over ordered child
vectors. In particular, the summands retain the positive slots and their ordered masses. -/
theorem conditional_positive_child_count (m : ℕ) (μ : PMF ℕ) {k : ℕ} (hk : 0 < k)
    (r : ℕ) :
    ProbabilityTheory.cond (Measure.pi fun _ : Fin m => μ.toMeasure)
        {x | childArrayRoot x = k} {x | childPositiveCount x = r} =
      (step m μ k)⁻¹ *
        ∑' x : Fin m → ℕ,
          ({x | childArrayRoot x = k} ∩ {x | childPositiveCount x = r}).indicator
            (fun x => ∏ i : Fin m, μ (x i)) x := by
  let π : Measure (Fin m → ℕ) := Measure.pi fun _ : Fin m => μ.toMeasure
  let C : Set (Fin m → ℕ) := {x | childArrayRoot x = k} ∩ {x | childPositiveCount x = r}
  have hcount : Measurable (childPositiveCount (m := m)) := measurable_of_countable _
  have hroot : Measurable (childArrayRoot (m := m)) := measurable_of_countable _
  have hC : MeasurableSet C := by
    exact (hroot (measurableSet_singleton k)).inter
      (hcount (measurableSet_singleton r))
  have hcountSet : {x : Fin m → ℕ | childPositiveCount x = r} =
      childPositiveCount ⁻¹' ({r} : Set ℕ) := by
    ext x
    simp
  rw [hcountSet]
  rw [ProbabilityTheory.cond_apply' (hcount (measurableSet_singleton r)) π]
  rw [childArrayRoot_event_measure m μ k hk]
  change (step m μ k)⁻¹ * π C = _
  have hsum := Measure.tsum_indicator_apply_singleton π C hC
  rw [← hsum]
  congr 1
  apply tsum_congr
  intro x
  simp [π, C, hcountSet, Measure.pi_singleton, PMF.toMeasure_apply_singleton]

/-- Conditional probabilities of product rectangles factor into the coordinatewise conditional
probabilities. This is the finite product statement used at a deterministic exploration frontier. -/
theorem conditional_pi_rectangle {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : (i : ι) → Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] (A B : (i : ι) → Set (α i))
    (hB : ∀ i, MeasurableSet (B i)) :
    ProbabilityTheory.cond (Measure.pi μ) (Set.pi Set.univ A) (Set.pi Set.univ B) =
      ∏ i, ProbabilityTheory.cond (μ i) (A i) (B i) := by
  have hBpi : MeasurableSet (Set.pi Set.univ B) := by
    simpa [Set.pi] using (MeasurableSet.univ_pi' hB)
  have hAB : Set.pi Set.univ A ∩ Set.pi Set.univ B =
      Set.pi Set.univ (fun i => A i ∩ B i) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ]
    constructor
    · rintro ⟨ha, hb⟩ i hi
      exact ⟨ha i hi, hb i hi⟩
    · intro h
      constructor
      · intro i hi
        exact (h i hi).1
      · intro i hi
        exact (h i hi).2
  rw [ProbabilityTheory.cond_apply' hBpi (Measure.pi μ)]
  rw [Measure.pi_pi, hAB, Measure.pi_pi]
  have hcoord (i : ι) : ProbabilityTheory.cond (μ i) (A i) (B i) =
      (μ i (A i))⁻¹ * μ i (A i ∩ B i) :=
    ProbabilityTheory.cond_apply' (hB i) (μ i)
  have hpair : ((Finset.univ : Finset ι) : Set ι).Pairwise
      (fun i j => μ i (A i) ≠ 0 ∨ μ j (A j) ≠ ∞) := by
    intro i hi j hj hij
    exact Or.inr (measure_ne_top (μ j) (A j))
  calc
    (∏ i, μ i (A i))⁻¹ * ∏ i, μ i (A i ∩ B i) =
        (∏ i, (μ i (A i))⁻¹) * ∏ i, μ i (A i ∩ B i) := by
          rw [ENNReal.prod_inv_distrib hpair]
    _ = ∏ i, (μ i (A i))⁻¹ * μ i (A i ∩ B i) := by
          rw [← Finset.prod_mul_distrib]
    _ = ∏ i, ProbabilityTheory.cond (μ i) (A i) (B i) := by
          symm
          apply Finset.prod_congr rfl
          intro i hi
          exact hcoord i

/-- Independent finite subtree arrays, conditioned on their individual root masses, retain the
product of the root-conditioned subtree laws. This is the product-block interface used after the
disjoint descendant blocks of a deterministic frontier have been identified. -/
theorem fixed_frontier_subtrees_factorization {ι : Type*} [Fintype ι]
    (m : ℕ) (Y : PMF ℕ) (p : ℝ) (H k : ι → ℕ)
    (B : (i : ι) → Set (DerridaRetaux.LeafArray m (H i)))
    (hB : ∀ i, MeasurableSet (B i)) :
    ProbabilityTheory.cond
        (Measure.pi fun i =>
          Measure.pi fun _ : Fin (H i) → Fin m => (initLaw Y p).toMeasure)
        (Set.pi Set.univ fun i => {a | treeRoot m (H i) a = k i})
        (Set.pi Set.univ B) =
      ∏ i, ProbabilityTheory.cond
        (Measure.pi fun _ : Fin (H i) → Fin m => (initLaw Y p).toMeasure)
        {a | treeRoot m (H i) a = k i} (B i) := by
  apply conditional_pi_rectangle
  intro i
  exact hB i

/- Kernel and conditioning aliases for the finite product API above. -/
alias tree_kernel_positive_count := conditional_positive_child_count
alias tree_kernel_child_vector := conditional_child_array_atom
alias tree_stopping_factorization := conditional_pi_rectangle
alias tree_chain_factorization := conditional_pi_rectangle
alias tree_generations_factorization := conditional_pi_rectangle

end DerridaRetaux.Genealogy

end
