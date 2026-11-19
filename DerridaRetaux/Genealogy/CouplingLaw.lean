module

public import DerridaRetaux.Genealogy.Coupling
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Probability laws for the common-seed genealogy

The one-event law factors into unary survival and the ordered child kernel.
For the actual leaf arrays, an observed generation prefix is partitioned by its physical
start vertices. Its next row is read independently from their descendant blocks on each slice.
The row weights depend only on the recorded birth data, so summing over the physical start
vertices gives the same product as on the seeded side.

The resulting table law identifies the discrete marginals of Proposition 7.7.
The full-array extension uses the skeleton-conditional distributions on a common probability
space and retains the marked limit observations and the almost-sure coupling error.
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology unitInterval

namespace DerridaRetaux.Genealogy

open TransferProfile (generalSeedMeasure seedMeasure)

variable {m : ℕ} {h : ℝ} {f : ℝ → ℝ → ℝ}

private theorem measurableSet_pickByWeight_eq {Ω α : Type*} [MeasurableSpace Ω]
    {t : Ω → ℝ} (ht : Measurable t) (d a : α) (w : α → ℝ) (L : List α) :
    MeasurableSet {x | pickByWeight d w L (t x) = a} := by
  classical
  induction L generalizing t with
  | nil =>
    by_cases he : d = a <;> simp [pickByWeight, he]
  | cons b L ih =>
    have hs := measurableSet_le ht (measurable_const (a := w b))
    have hr := ih (ht.sub (measurable_const (a := w b)))
    by_cases he : b = a
    · subst b
      convert hs.union (hs.compl.inter hr) using 1
      ext x
      by_cases hx : t x ≤ w a
      · simp [pickByWeight, hx]
      · simp [pickByWeight, hx, lt_of_not_ge hx]
    · convert hs.compl.inter hr using 1
      ext x
      by_cases hx : t x ≤ w b <;> simp [pickByWeight, hx, he]

private theorem pickByWeight_append_atom {α : Type*} (d a : α) (w : α → ℝ)
    (L R : List α) (hd : d ≠ a) (ha : a ∉ L) (hr : a ∉ R)
    (hn : ∀ b ∈ L, 0 ≤ w b) {t : ℝ} (ht : 0 < t) :
    pickByWeight d w (L ++ a :: R) t = a ↔
      (L.map w).sum < t ∧ t ≤ (L.map w).sum + w a := by
  induction L generalizing t with
  | nil =>
    simp only [List.nil_append, List.map_nil, List.sum_nil, zero_add, ht, true_and]
    rw [pickByWeight]
    by_cases hta : t ≤ w a
    · simp [hta]
    · rcases pickByWeight_mem d w R (t - w a) with he | he
      · simp [hta, he, hd]
      · have hne : pickByWeight d w R (t - w a) ≠ a := fun h => hr (h ▸ he)
        simp [hta, hne]
  | cons b L ih =>
    have hba : b ≠ a := fun e => ha (by simp [e])
    have ha' : a ∉ L := fun e => ha (by simp [e])
    have hn' : ∀ c ∈ L, 0 ≤ w c := fun c hc => hn c (by simp [hc])
    simp only [List.cons_append, pickByWeight, List.map_cons, List.sum_cons]
    by_cases hb : t ≤ w b
    · have hsum : 0 ≤ (L.map w).sum :=
        List.sum_nonneg (fun x hx => by
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
          exact hn' c hc)
      simp [hb, hba, show ¬ w b + (L.map w).sum < t by linarith]
    · rw [ite_eq_right hb, ih ha' hn' (by linarith)]
      exact and_congr (by constructor <;> intro hh <;> linarith)
        (by constructor <;> intro hh <;> linarith)

private theorem volume_pickByWeight_eq {α : Type*} (d a : α) (w : α → ℝ)
    (L R : List α) (hd : d ≠ a) (ha : a ∉ L) (hr : a ∉ R)
    (hn : ∀ b ∈ L ++ a :: R, 0 ≤ w b)
    (hW : 0 < ((L ++ a :: R).map w).sum) :
    volume {U : unitInterval |
      pickByWeight d w (L ++ a :: R) ((U : ℝ) * ((L ++ a :: R).map w).sum) = a} =
      ENNReal.ofReal (w a / ((L ++ a :: R).map w).sum) := by
  let W := ((L ++ a :: R).map w).sum
  let s := (L.map w).sum
  have hL : ∀ b ∈ L, 0 ≤ w b := fun b hb => hn b (by simp [hb])
  have hs : 0 ≤ s := List.sum_nonneg (fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact hL c hc)
  have ha0 : 0 ≤ w a := hn a (by simp)
  have hR : 0 ≤ (R.map w).sum := List.sum_nonneg (fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact hn c (by simp [hc]))
  have hW' : W = s + (w a + (R.map w).sum) := by simp [W, s]
  have hsW : s + w a ≤ W := by linarith
  let lo : unitInterval := ⟨s / W, div_nonneg hs hW.le, (div_le_one hW).2 (by linarith)⟩
  let hi : unitInterval := ⟨(s + w a) / W, div_nonneg (by linarith) hW.le, (div_le_one hW).2 hsW⟩
  have he : {U : unitInterval |
      pickByWeight d w (L ++ a :: R) ((U : ℝ) * W) = a} =ᵐ[volume] Ioc lo hi := by
    filter_upwards [(volume : Measure unitInterval).ae_ne (0 : unitInterval)] with U hU
    have hU' : 0 < (U : ℝ) := lt_of_le_of_ne U.2.1
      (fun e => hU (Subtype.ext e.symm))
    apply propext
    change (pickByWeight d w (L ++ a :: R) ((U : ℝ) * W) = a) ↔ lo < U ∧ U ≤ hi
    rw [pickByWeight_append_atom d a w L R hd ha hr hL (mul_pos hU' hW)]
    exact and_congr (div_lt_iff₀ hW).symm (le_div_iff₀ hW).symm
  rw [measure_congr he, unitInterval.volume_Ioc]
  congr 1
  change (s + w a) / W - s / W = w a / W
  rw [add_div, add_sub_cancel_left]

/-- Candidate lists have no repetitions, since lists in different arities have different lengths. -/
theorem higherCandidates_nodup (m k : ℕ) : (higherCandidates m k).Nodup := by
  classical
  unfold higherCandidates
  rw [List.nodup_flatMap]
  refine ⟨fun r _ => ?_, ?_⟩
  · split_ifs
    · exact Finset.nodup_toList _
    · exact List.nodup_nil
  · apply List.Pairwise.imp (R := (· ≠ ·))
    · intro r s hrs
      change List.Disjoint _ _
      simp only [List.disjoint_left]
      intro a ha hb
      split_ifs at ha with h₁
      · split_ifs at hb with h₂
        · obtain ⟨u, -, hu⟩ := Finset.mem_image.mp (Finset.mem_toList.mp ha)
          obtain ⟨v, -, hv⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hb)
          exact hrs (by simpa using congrArg List.length (hu.trans hv.symm))
        · simp at hb
      · simp at ha
    · exact List.nodup_range

private theorem higherCandidates_mem_length {m k : ℕ} {a : List ℕ}
    (ha : a ∈ higherCandidates m k) :
    a.length ≤ m ∧ a.get ∈ positiveCompositions a.length (k + 1) := by
  unfold higherCandidates at ha
  obtain ⟨r, hr, ha⟩ := List.mem_flatMap.mp ha
  split_ifs at ha with h3
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp ha)
    have he := (List.equivSigmaTuple (α := ℕ)).apply_symm_apply ⟨r, u⟩
    change (⟨(List.ofFn u).length, (List.ofFn u).get⟩ : Σ n, Fin n → ℕ) = ⟨r, u⟩ at he
    let P (v : Σ n, Fin n → ℕ) := v.1 ≤ m ∧ v.2 ∈ positiveCompositions v.1 (k + 1)
    exact (congrArg P he).mpr ⟨Nat.lt_succ_iff.mp (List.mem_range.mp hr), hu⟩
  · simp at ha

private theorem nonneg_higherCandidate (F : LocalLimitFamily m h f) {q l k : ℕ}
    (hk : 0 < k) {a : List ℕ} (ha : a ∈ higherCandidates m k) :
    0 ≤ divisionCompositionWeight F q l k a.get := by
  rw [← divisionCompositionWeight_eq_probability F hk
    (by have := length_of_mem_higherCandidates ha; omega) (higherCandidates_mem_length ha).2]
  exact ENNReal.toReal_nonneg

/-- The fourth seed samples each ordered higher-arity composition with its normalized weight. -/
theorem volume_higherDaughters_eq (F : LocalLimitFamily m h f) {q l k : ℕ}
    (hk : 0 < k) {a : List ℕ} (ha : a ∈ higherCandidates m k)
    (hW : 0 < ((higherCandidates m k).map
      (fun b => divisionCompositionWeight F q l k b.get)).sum) :
    volume {U : unitInterval | higherDaughters F q l k U = a} =
      ENNReal.ofReal (divisionCompositionWeight F q l k a.get /
        ((higherCandidates m k).map (fun b => divisionCompositionWeight F q l k b.get)).sum) := by
  have hn := higherCandidates_nodup m k
  have hlen := length_of_mem_higherCandidates ha
  obtain ⟨L, R, he⟩ := List.append_of_mem ha
  have hnd := he ▸ hn
  have hR := (List.nodup_append.mp hnd).2.1
  have hL : a ∉ L := fun hm => (List.nodup_append.mp hnd).2.2 a hm a (by simp) rfl
  unfold higherDaughters
  rw [he] at hW ⊢
  apply volume_pickByWeight_eq [] a _ L R (by intro e; simp [← e] at hlen)
    hL (List.nodup_cons.mp hR).1 _ hW
  intro b hb
  exact nonneg_higherCandidate F hk (he.symm ▸ hb)

private theorem weight_ofFn (F : LocalLimitFamily m h f) (q l k : ℕ) {r : ℕ}
    (u : Fin r → ℕ) : divisionCompositionWeight F q l k (List.ofFn u).get =
      divisionCompositionWeight F q l k u := by
  let w (v : Σ n, Fin n → ℕ) := divisionCompositionWeight F q l k v.2
  exact congrArg w ((List.equivSigmaTuple (α := ℕ)).apply_symm_apply ⟨r, u⟩)

private theorem count_eq_weight_sum (F : LocalLimitFamily m h f) {q l k r : ℕ}
    (hk : 0 < k) (hr : 1 ≤ r) (hm : r ≤ m) :
    divisionCount F q l k r =
      ∑ u ∈ positiveCompositions r (k + 1), divisionCompositionWeight F q l k u := by
  let n := remainingHeight h (F.scale q) l
  let μ := F.init q
  have hμ : initLaw μ 1 = μ := by
    ext k'
    cases k' with
    | zero => simp [initLaw_apply_zero μ (by norm_num : (0 : ℝ) ≤ 1) le_rfl]
    | succ k' => simp [initLaw_apply_succ μ (by norm_num : (0 : ℝ) ≤ 1) le_rfl]
  have hpos (t v : ℕ) (hv : 0 < v) :
      wPos m μ 1 t v = recursionCoeff m μ t v := by
    simp [wPos, tiltedCoeff_of_ne_zero _ _ hv.ne', recursionCoeff, recursionLaw, law, hμ]
  have hc := positiveChildren_count_formula F.two_le μ 1 n k r hk hr hm
  simp only [hpos (n + 1) k hk] at hc
  have hs : (∑ i ∈ positiveCompositions r (k + 1), ∏ t, wPos m μ 1 n (i t)) =
      ∑ i ∈ positiveCompositions r (k + 1), ∏ t, recursionCoeff m μ n (i t) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact Finset.prod_congr rfl fun t _ => hpos _ _ ((mem_positiveCompositions.mp hi).1 t)
  rw [hs] at hc
  simpa [divisionCount, divisionKernel, n, μ, prob, law, recursionLaw, recursionZero, hμ,
    divisionCompositionWeight, Finset.mul_sum] using hc

/-- The inverse sampler's total weight is the conditional probability of at least three children. -/
theorem higherCandidates_weight_sum (F : LocalLimitFamily m h f) {q l k : ℕ}
    (hk : 0 < k) :
    ((higherCandidates m k).map (fun b => divisionCompositionWeight F q l k b.get)).sum =
      divisionHigher F q l k := by
  classical
  let w (L : List ℕ) := divisionCompositionWeight F q l k L.get
  let c (r : ℕ) := if 3 ≤ r then
    ((positiveCompositions r (k + 1)).image fun u => List.ofFn u).toList else []
  change ((List.range (m + 1)).flatMap c |>.map w).sum = _
  have hsum : ∀ (L : List ℕ), ((L.flatMap c).map w).sum =
      (L.map fun r => ((c r).map w).sum).sum := by
    intro L
    induction L with
    | nil => rfl
    | cons r L ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
  rw [hsum, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, division_higher_eq_sum]
  have hI : Finset.Icc 3 m = (Finset.range (m + 1)).filter (3 ≤ ·) := by
    ext r
    simp
    omega
  rw [hI, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r hr
  have hrm : r ≤ m := by simpa using Finset.mem_range.mp hr
  by_cases h3 : 3 ≤ r
  · rw [ite_eq_left h3, count_eq_weight_sum F hk (by omega) hrm]
    dsimp [c]
    rw [ite_eq_left h3, ← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset,
      Finset.sum_image (fun _ _ _ _ hab => List.ofFn_injective hab)]
    exact Finset.sum_congr rfl fun u _ => weight_ofFn F q l k u
  · simp [c, h3]

/-- The seeded probability of an ordered higher-arity atom is survival to its depth times
the atom probability under the conditional child kernel. -/
theorem generalSeedMeasure_seededEventAt_higher (F : LocalLimitFamily m h f) {T : ℝ}
    {q j₀ k₀ l : ℕ} (u : Word) (hl₀ : j₀ ≤ l) (hlT : l < ⌊F.scale q * T⌋₊)
    (hk : 0 < k₀ + l - j₀) {a : List ℕ} (ha : a ∈ higherCandidates m (k₀ + l - j₀)) :
    generalSeedMeasure {ω | seededEventAt F T q ω u (j₀, k₀) = some (l, a)} =
      ENNReal.ofReal (unarySurvivalProduct F q j₀ k₀ l) *
        divisionKernel F q l (k₀ + l - j₀) (orderedDivisionAtom m a.get) := by
  let k := k₀ + l - j₀
  let total := divisionSigma F q l k
  let H := divisionHigher F q l k
  let w := divisionCompositionWeight F q l k a.get
  let A := {U : unitInterval | seededBranch F T q j₀ k₀ U = some l}
  let B := {U : unitInterval | (U : ℝ) < H / total}
  let C := {U : unitInterval | higherDaughters F q l k U = a}
  have h3 := length_of_mem_higherCandidates ha
  have hset : {ω | seededEventAt F T q ω u (j₀, k₀) = some (l, a)} =
      {s : Seeds | s (u, false) ∈ A} ×ˢ
      {s : Seeds | s (u, false) ∈ B ∧ s (u, true) ∈ C} := by
    ext ω
    change seededEvent F T q j₀ k₀ (ω.1 (u, false)) (ω.2 (u, false)) (ω.1 (u, true))
      (ω.2 (u, true)) = some (l, a) ↔ ω.1 (u, false) ∈ A ∧
        ω.2 (u, false) ∈ B ∧ ω.2 (u, true) ∈ C
    simp only [seededEvent, A, B, C, Set.mem_ofPred_eq]
    cases he : seededBranch F T q j₀ k₀ (ω.1 (u, false)) with
    | none => simp
    | some l' =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
      by_cases hl : l' = l
      · subst l'
        unfold seededDaughters
        change (l = l ∧ (if H / total ≤ (ω.2 (u, false) : ℝ) then _ else _) = a) ↔ _
        split_ifs with hh
        · have hb : [seededFirstMass F q l k (ω.1 (u, true)),
              k + 1 - seededFirstMass F q l k (ω.1 (u, true))] ≠ a := by
            intro hb
            rw [← hb] at h3
            simp at h3
          simpa [hh.not_gt] using hb
        · simp [lt_of_not_ge hh, k]
      · simp [hl]
  have hA : MeasurableSet A := measurableSet_seededBranch_some hl₀ hlT
  have hB : MeasurableSet B := measurableSet_lt measurable_subtype_coe measurable_const
  have hC : MeasurableSet C := by
    unfold C higherDaughters
    exact measurableSet_pickByWeight_eq (measurable_subtype_coe.mul measurable_const) _ _ _ _
  have heval (i : Word × Bool) (S : Set unitInterval) (hS : MeasurableSet S) :
      seedMeasure {s : Seeds | s i ∈ S} = volume S := by
    rw [← seedMeasure_map_eval i, Measure.map_apply (by fun_prop) hS]
    rfl
  have hind := (iIndepFun_infinitePi (P := fun _ : Word × Bool => (volume : Measure unitInterval))
    (X := fun _ => id) (fun _ => measurable_id)).indepFun (i := (u, false)) (j := (u, true))
    (by simp)
  have hBC : seedMeasure {s : Seeds | s (u, false) ∈ B ∧ s (u, true) ∈ C} =
      volume B * volume C := by
    rw [← heval (u, false) B hB, ← heval (u, true) C hC]
    exact hind.measure_inter_preimage_eq_mul _ _ hB hC
  have hr := higherRatio_mem F q l k
  have hVB : volume B = ENNReal.ofReal (H / total) := by
    let c : unitInterval := ⟨_, hr.1, hr.2⟩
    change volume (Iio c) = _
    exact unitInterval.volume_Iio c
  have hAtom : ENNReal.ofReal w = divisionKernel F q l k (orderedDivisionAtom m a.get) := by
    unfold w
    rw [← divisionCompositionWeight_eq_probability F (q := q) (j := l) (k := k) hk (by omega)
      (higherCandidates_mem_length ha).2, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hset, TransferProfile.generalSeedMeasure, Measure.prod_prod, heval _ _ hA, hBC, hVB,
    volume_seededBranch_some F hl₀ hlT, ← hAtom]
  change ENNReal.ofReal (unarySurvivalProduct F q j₀ k₀ l * total) *
      (ENNReal.ofReal (H / total) * volume C) =
    ENNReal.ofReal (unarySurvivalProduct F q j₀ k₀ l) * ENNReal.ofReal w
  have htotal : 0 ≤ total := ENNReal.toReal_nonneg
  have hH : 0 ≤ H := ENNReal.toReal_nonneg
  have hw : 0 ≤ w := nonneg_higherCandidate F hk ha
  have hle : w ≤ H := by
    unfold H
    rw [← higherCandidates_weight_sum F hk]
    unfold w
    apply List.single_le_sum
    · intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      exact nonneg_higherCandidate F (q := q) (l := l) hk hb
    · exact List.mem_map.mpr ⟨a, ha, rfl⟩
  rcases hH.eq_or_lt with hzero | hpos
  · have hw0 : w = 0 := by linarith
    simp [← hzero, hw0]
  · have htotalpos : 0 < total := by
      rcases htotal.eq_or_lt with hzero | hpostotal
      · have hle' : H ≤ total := ENNReal.toReal_mono (measure_ne_top _ _)
          (measure_mono fun x (hx : 3 ≤ childPositiveCount x) =>
            (by omega : 2 ≤ childPositiveCount x))
        linarith
      · exact hpostotal
    have hCval := volume_higherDaughters_eq F hk ha
      (by rwa [higherCandidates_weight_sum F hk])
    rw [higherCandidates_weight_sum F hk] at hCval
    rw [show volume C = ENNReal.ofReal (w / H) from hCval, ← ENNReal.ofReal_mul hr.1,
      ← ENNReal.ofReal_mul (mul_nonneg (unarySurvivalProduct_mem F q j₀ k₀ l).1 htotal),
      ← ENNReal.ofReal_mul (unarySurvivalProduct_mem F q j₀ k₀ l).1]
    congr 1
    change unarySurvivalProduct F q j₀ k₀ l * total * (H / total * (w / H)) = _
    field_simp

/-- At the endpoint of a random unary path, any test of the child vector contributes the
conditional kernel at the deterministic endpoint depth and mass. -/
theorem unaryFrom_childTest_measure {m H : ℕ} (hm : 1 ≤ m) (Y : PMF ℕ) (p : ℝ) {u : Word}
    (hu : LegalVertex m H u) (hist : Set (Leaves m H))
    (hvis : (fun a => a ∈ hist).FactorsThrough ((singletonFrontier hu).visible hm))
    (hred : ∀ a ∈ hist, Red a u) (k d : ℕ) (hd : u.length + d < H)
    (C : Set (Fin m → ℕ)) :
    leafLaw m H Y p (⋃ v : Word, (hist ∩ {a | vertexMass a u = k}) ∩
      unaryFromSlice u d v ∩ vertexChildMasses v ⁻¹' C) =
      leafLaw m H Y p (hist ∩ {a | vertexMass a u = k}) *
        (∏ i ∈ Finset.range d,
          childKernel m H Y p (u.length + i) (k + i) {y | childPositiveCount y = 1}) *
        childKernel m H Y p (u.length + d) (k + d) C := by
  let μ := leafLaw m H Y p
  let B := hist ∩ {a | vertexMass a u = k}
  let E (v : Word) := B ∩ unaryFromSlice u d v
  let κ := childKernel m H Y p (u.length + d) (k + d) C
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro v w hvw
    exact Set.disjoint_left.mpr fun a ha hb =>
      hvw (unaryPathFrom_unique v w ha.2.2 hb.2.2 (ha.2.1.trans hb.2.1.symm))
  have hstep (v : Word) : μ (E v ∩ vertexChildMasses v ⁻¹' C) = μ (E v) * κ := by
    by_cases h0 : μ (E v) = 0
    · rw [h0, zero_mul]
      exact measure_mono_null Set.inter_subset_left h0
    · obtain ⟨a, ha⟩ := nonempty_of_measure_ne_zero h0
      have hl : v.length = u.length + d := ha.2.1
      have hv : LegalVertex m H v := ⟨ha.2.2.2.1.1, ha.2.2.2.1.2.1⟩
      have hvol : (fun a => a ∈ E v).FactorsThrough ((singletonFrontier hv).visible hm) := by
        have hhist := factorsThrough_visible_of_suffix hm hu hv ha.2.2.1 hvis
        have hmass := DepthDetermined.factorsThrough hm hv
          (depthDetermined_mass hu ha.2.2.1.sublist.length_le (· = k))
        have hchain := DepthDetermined.factorsThrough hm hv
          (depthDetermined_unaryPathFrom (u := u) (v := v))
        intro a b hab
        exact propext (and_congr (and_congr (Iff.of_eq (hhist hab)) (Iff.of_eq (hmass hab)))
          (and_congr Iff.rfl (Iff.of_eq (hchain hab))))
      have he : E v ∩ {a | vertexMass a v = k + d} = E v := by
        apply Set.inter_eq_left.mpr
        intro b hb
        have hmass := unaryPathFrom_mass v hb.2.2
        have hk : vertexMass b u = k := hb.1.2
        change vertexMass b v = k + d
        omega
      have hcond := vertexChildMasses_cond_on_visible hm Y p hv (hl ▸ hd) (k + d)
        (E v) hvol (by rwa [he]) C
      rw [he, hl] at hcond
      exact measure_inter_eq_mul_cond_finite μ (Set.to_countable _).measurableSet _ hcond
  have hdisj' : Pairwise (Function.onFun Disjoint fun v => E v ∩ vertexChildMasses v ⁻¹' C) :=
    fun _ _ h => (hdisj h).mono Set.inter_subset_left Set.inter_subset_left
  have hUnion : (⋃ v, E v) = B ∩ unaryFrom u d := by rw [unaryFrom, Set.inter_iUnion]
  change μ (⋃ v, E v ∩ vertexChildMasses v ⁻¹' C) = _
  rw [measure_iUnion hdisj' (fun _ => (Set.to_countable _).measurableSet)]
  simp_rw [hstep]
  rw [ENNReal.tsum_mul_right, ← measure_iUnion hdisj (fun _ => (Set.to_countable _).measurableSet),
    hUnion, unaryFrom_measure hm Y p hu hist hvis hred k d (by omega)]

/-- On the grid of the local limit theorem, the common ordered-atom kernel is also the
probability factor for following the actual unary chain and reading its first division. -/
theorem cell_unary_ordered_atom_measure (F : LocalLimitFamily m h f) {T R : ℝ}
    (hT : T < h) (hT0 : 0 ≤ T) (hR : 0 ≤ R) :
    ∀ᶠ q in atTop, ∀ (Y : PMF ℕ) (p : ℝ), initLaw Y p = F.init q →
      ∀ (u : Word) (hu : LegalVertex m ⌊F.scale q * h⌋₊ u)
        (hist : Set (Leaves m ⌊F.scale q * h⌋₊)),
        (fun a => a ∈ hist).FactorsThrough ((singletonFrontier hu).visible F.one_le) →
        (∀ a ∈ hist, Red a u) →
        ∀ k l : ℕ, UnaryDivisionGrid (F.scale q) T R u.length k l →
          l < ⌊F.scale q * T⌋₊ →
          ∀ {r : ℕ} (a : Fin r → ℕ),
            leafLaw m ⌊F.scale q * h⌋₊ Y p (⋃ v : Word,
                (hist ∩ {b | vertexMass b u = k}) ∩ unaryFromSlice u (l - u.length) v ∩
                  vertexChildMasses v ⁻¹' orderedDivisionAtom m a) =
              leafLaw m ⌊F.scale q * h⌋₊ Y p (hist ∩ {b | vertexMass b u = k}) *
                (ENNReal.ofReal (unarySurvivalProduct F q u.length k l) *
                  divisionKernel F q l (k + l - u.length) (orderedDivisionAtom m a)) := by
  filter_upwards [cell_unary_survival_exact_product F hT hT0 hR,
    F.tendsto_scale.eventually (eventually_gt_atTop 0)] with
    q hsurv hN Y p hY u hu hist hvis hred k l hg hlT r a
  have hl : u.length + (l - u.length) = l := by have := hg.1; omega
  have hlH : u.length + (l - u.length) < ⌊F.scale q * h⌋₊ := by
    rw [hl]
    exact hlT.trans_le (Nat.floor_mono (mul_le_mul_of_nonneg_left hT.le hN.le))
  rw [unaryFrom_childTest_measure F.one_le Y p hu hist hvis hred k _ hlH,
    ← unaryFrom_measure F.one_le Y p hu hist hvis hred k _ hlH.le,
    hsurv Y p hY u hu hist hvis hred k l hg,
    hl, childKernel_eq_divisionKernel F hY, mul_assoc,
    show k + (l - u.length) = k + l - u.length by have := hg.1; omega]

/-- The four uniforms attached to a word, indexed by seed factor and coordinate. -/
def wordSeeds (u : Word) (ω : GeneralSeeds) (b : Bool × Bool) : unitInterval :=
  if b.1 then ω.2 (u, b.2) else ω.1 (u, b.2)

/-- Grouping the four uniforms by word yields a product measure on the word blocks. -/
theorem map_wordSeeds :
    generalSeedMeasure.map (fun ω u => wordSeeds u ω) =
      Measure.infinitePi (fun _ : Word =>
        Measure.infinitePi (fun _ : Bool × Bool => (volume : Measure unitInterval))) := by
  let split (ω : GeneralSeeds) (b : Bool) : Seeds := if b then ω.2 else ω.1
  have hsplitM : Measurable split := by
    apply Measurable.of_eval
    intro b
    cases b
    · exact measurable_fst
    · exact measurable_snd
  have hsplit : generalSeedMeasure.map split =
      Measure.infinitePi (fun _ : Bool => seedMeasure) := by
    rw [Measure.infinitePi_eq_pi]
    symm
    apply Measure.pi_eq
    intro S hS
    rw [Measure.map_apply hsplitM (MeasurableSet.pi (Set.to_countable _) (fun b _ => hS b))]
    have he : split ⁻¹' Set.pi Set.univ S = S false ×ˢ S true := by
      ext ω
      simp [split]
    rw [he, TransferProfile.generalSeedMeasure, Measure.prod_prod, Fintype.prod_bool, mul_comm]
  let flat := (MeasurableEquiv.curry Bool (Word × Bool) unitInterval).symm
  let regroup (ω : Bool × (Word × Bool) → unitInterval) (i : Word × (Bool × Bool)) :=
    ω (i.2.1, (i.1, i.2.2))
  let curry := MeasurableEquiv.curry Word (Bool × Bool) unitInterval
  have hre : Function.Injective
      (fun i : Word × (Bool × Bool) => (i.2.1, (i.1, i.2.2))) := by
    rintro ⟨u, b, c⟩ ⟨v, b', c'⟩ he
    simpa only [Prod.mk.injEq, and_assoc, and_left_comm, and_comm] using he
  have hm : Measurable regroup := by unfold regroup; fun_prop
  have he : (fun ω u => wordSeeds u ω) = curry ∘ regroup ∘ flat ∘ split := by
    funext ω u b
    rcases b with ⟨b, c⟩
    cases b <;> rfl
  rw [he, ← Measure.map_map curry.measurable (hm.comp (flat.measurable.comp hsplitM)),
    ← Measure.map_map hm (flat.measurable.comp hsplitM),
    ← Measure.map_map flat.measurable hsplitM, hsplit]
  change (((Measure.infinitePi fun _ : Bool => Measure.infinitePi
    (fun _ : Word × Bool => (volume : Measure unitInterval))).map flat).map regroup).map curry = _
  rw [Measure.infinitePi_map_curry_symm (fun (_ : Bool) (_ : Word × Bool) => volume)]
  rw [Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Bool × (Word × Bool) => (volume : Measure unitInterval)) hre]
  exact Measure.infinitePi_map_curry (fun (_ : Word) (_ : Bool × Bool) => volume)

/-- The seed blocks for distinct words are independent. -/
theorem iIndepFun_wordSeeds : iIndepFun wordSeeds generalSeedMeasure := by
  have hm : ∀ u, Measurable (wordSeeds u) := by
    intro u
    apply Measurable.of_eval
    rintro ⟨b, c⟩
    cases b <;> unfold wordSeeds <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map hm).2
  rw [map_wordSeeds]
  congr 1
  funext u
  have he := Measure.infinitePi_map_eval
    (fun _ : Word => Measure.infinitePi (fun _ : Bool × Bool => (volume : Measure unitInterval))) u
  rw [← map_wordSeeds, Measure.map_map (measurable_pi_apply u) (Measurable.of_eval hm)] at he
  exact he.symm

open Classical in
private theorem measurableSet_findOr_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Ω → Prop) [∀ i x, Decidable (P i x)] (hP : ∀ i, MeasurableSet {x | P i x}) (d n : ℕ) :
    MeasurableSet {x | (if h : ∃ i, P i x then Nat.find h else d) = n} := by
  classical
  have hset : {x | (if h : ∃ i, P i x then Nat.find h else d) = n} =
      ({x | P n x} ∩ ⋂ j : ℕ, ⋂ (_ : j < n), {x | P j x}ᶜ) ∪
        ((⋃ i : ℕ, {x | P i x})ᶜ ∩ {_x : Ω | d = n}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_compl_iff, Set.mem_iUnion]
    by_cases hx : ∃ i, P i x
    · simp [hx, Nat.find_eq_iff]
    · have hn : ¬P n x := fun h => hx ⟨n, h⟩
      simp [hx, hn]
  rw [hset]
  exact ((hP n).inter (.iInter fun j => .iInter fun _ => (hP j).compl)).union
    ((MeasurableSet.iUnion hP).compl.inter (measurable_const (a := d) (measurableSet_singleton n)))

private theorem measurableSet_seededFirstMass_fiber {Ω : Type*} [MeasurableSpace Ω]
    (F : LocalLimitFamily m h f) (q l k : ℕ) {U : Ω → ℝ} (hU : Measurable U) (i : ℕ) :
    MeasurableSet {ω | seededFirstMass F q l k (U ω) = i} := by
  classical
  unfold seededFirstMass
  apply measurableSet_findOr_eq
  intro j
  by_cases hj : 1 ≤ j ∧ j ≤ k
  · simpa only [hj.1, hj.2, true_and] using
      (measurableSet_le (hU.mul_const (divisionRateCDF F q l k ((k : ℝ) / F.scale q))) (measurable_const (a :=
          divisionRateCDF F q l k ((j : ℝ) / F.scale q))))
  · convert MeasurableSet.empty (α := Ω) using 1
    ext x
    exact iff_false_intro (fun hx => hj ⟨hx.1, hx.2.1⟩)

private theorem measurableSet_seededDaughters_fiber {Ω : Type*} [MeasurableSpace Ω]
    (F : LocalLimitFamily m h f) (q l k : ℕ) {U₂ U₃ U₄ : Ω → ℝ}
    (h₂ : Measurable U₂) (h₃ : Measurable U₃) (h₄ : Measurable U₄) (a : List ℕ) :
    MeasurableSet {ω | seededDaughters F q l k (U₂ ω) (U₃ ω) (U₄ ω) = a} := by
  let B := {ω | divisionHigher F q l k / divisionSigma F q l k ≤ U₂ ω}
  let A := ⋃ (i : ℕ) (_ : [i, k + 1 - i] = a), {ω | seededFirstMass F q l k (U₃ ω) = i}
  let C := {ω | higherDaughters F q l k (U₄ ω) = a}
  have he : {ω | seededDaughters F q l k (U₂ ω) (U₃ ω) (U₄ ω) = a} =
      (B ∩ A) ∪ (Bᶜ ∩ C) := by
    ext ω
    simp only [B, A, C, seededDaughters, Set.mem_inter_iff, Set.mem_union,
      Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    split_ifs <;> simp_all
  rw [he]
  have hB : MeasurableSet B := measurableSet_le measurable_const h₂
  have hA : MeasurableSet A :=
    .iUnion fun i => .iUnion fun _ => measurableSet_seededFirstMass_fiber F q l k h₃ i
  have hC : MeasurableSet C := by
    unfold C higherDaughters
    exact measurableSet_pickByWeight_eq (h₄.mul measurable_const) _ _ _ _
  exact (hB.inter hA).union (hB.compl.inter hC)

private theorem measurable_wordEvent [MeasurableSpace (Option (ℕ × List ℕ))]
    (F : LocalLimitFamily m h f) (T : ℝ) (q : ℕ) (p : ℕ × ℕ) :
    Measurable (fun v : Bool × Bool → unitInterval => seededEvent F T q p.1 p.2
      (v (false, false)) (v (true, false)) (v (false, true)) (v (true, true))) := by
  let clock (v : Bool × Bool → unitInterval) :=
    seededBranch F T q p.1 p.2 (v (false, false))
  have hclock (l : ℕ) : MeasurableSet {v | clock v = some l} := by
    have hm := measurable_pi_apply (X := fun _ : Bool × Bool => unitInterval) (false, false)
    by_cases hl : p.1 ≤ l ∧ l < ⌊F.scale q * T⌋₊
    · exact hm (measurableSet_seededBranch_some hl.1 hl.2)
    · convert MeasurableSet.empty using 1
      ext v
      exact iff_false_intro (fun hv =>
        let hs := seededBranch_spec hv
        hl ⟨hs.1, hs.2.1⟩)
  apply measurable_to_countable'
  intro e
  cases e with
  | none =>
    have he : {v | clock v = none} = (⋃ l : ℕ, {v | clock v = some l})ᶜ := by
      ext v
      cases hc : clock v <;> simp [hc]
    simpa only [Set.preimage, Set.mem_singleton_iff, seededEvent, Option.map_eq_none_iff, ←
      show ∀ v, clock v = seededBranch F T q p.1 p.2 (v (false, false)) from fun _ => rfl,
      he] using (MeasurableSet.iUnion hclock).compl
  | some e =>
    obtain ⟨l, a⟩ := e
    have he : (fun v : Bool × Bool → unitInterval => seededEvent F T q p.1 p.2
        (v (false, false)) (v (true, false)) (v (false, true)) (v (true, true))) ⁻¹' {some (l, a)} =
        {v | clock v = some l} ∩ {v | seededDaughters F q l (p.2 + l - p.1)
          (v (true, false)) (v (false, true)) (v (true, true)) = a} := by
      ext v
      change (clock v).map _ = some (l, a) ↔ _
      cases hc : clock v <;> simp +contextual [hc]
    rw [he]
    exact (hclock l).inter (measurableSet_seededDaughters_fiber F q l _ (by fun_prop)
      (by fun_prop) (by fun_prop) a)

private theorem measurable_wordSeeds (u : Word) : Measurable (wordSeeds u) := by
  apply Measurable.of_eval
  rintro ⟨b, c⟩
  cases b <;> unfold wordSeeds <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

/-- At deterministic birth data, the next event is a measurable function of the word's seeds. -/
theorem measurable_seededEventAt [MeasurableSpace (Option (ℕ × List ℕ))]
    (F : LocalLimitFamily m h f) (T : ℝ) (q : ℕ) (u : Word) (p : ℕ × ℕ) :
    Measurable (fun ω => seededEventAt F T q ω u p) :=
  (measurable_wordEvent F T q p).comp (measurable_wordSeeds u)

/-- Next-event tests at distinct words and deterministic birth data are independent. -/
theorem iIndepFun_seededEventAt [MeasurableSpace (Option (ℕ × List ℕ))]
    (F : LocalLimitFamily m h f) (T : ℝ) (q : ℕ) (p : Word → ℕ × ℕ) :
    iIndepFun (fun u ω => seededEventAt F T q ω u (p u)) generalSeedMeasure :=
  iIndepFun_wordSeeds.comp _ (fun u => measurable_wordEvent F T q (p u))

private theorem measurable_countableOption_bind {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace (Option α)] [MeasurableSingletonClass (Option α)] [Countable α]
    [MeasurableSpace (Option β)] {X : Ω → Option α} (hX : Measurable X)
    {Y : α → Ω → Option β} (hY : ∀ a, Measurable (Y a)) :
    Measurable (fun ω => (X ω).bind (fun a => Y a ω)) := by
  intro S hS
  have he : (fun ω => (X ω).bind (fun a => Y a ω)) ⁻¹' S =
      (X ⁻¹' {none} ∩ {_x : Ω | none ∈ S}) ∪
        ⋃ a : α, (X ⁻¹' {some a}) ∩ (Y a ⁻¹' S) := by
    ext ω
    cases hx : X ω <;> simp [hx]
  rw [he]
  exact ((hX (measurableSet_singleton none)).inter (by
    by_cases hn : none ∈ S <;> simp [hn])).union
      (.iUnion fun a => (hX (measurableSet_singleton (some a))).inter (hY a hS))

section DiscreteSeedData

local instance : MeasurableSpace (Option (ℕ × ℕ)) := ⊤
local instance : MeasurableSingletonClass (Option (ℕ × ℕ)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
local instance : MeasurableSpace (Option (ℕ × List ℕ)) := ⊤
local instance : MeasurableSingletonClass (Option (ℕ × List ℕ)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

private theorem measurable_seededBirth (F : LocalLimitFamily m h f) (T : ℝ)
    (k : ℕ → ℕ) (q : ℕ) (u : Word) : Measurable (fun ω => seededBirth F T k q ω u) := by
  induction u with
  | nil => exact measurable_const
  | cons i u ih =>
    apply measurable_countableOption_bind ih
    intro p
    exact (measurable_of_countable (fun e : Option (ℕ × List ℕ) =>
      e.bind fun v => v.2[i]?.map fun y => (v.1 + 1, y))).comp
        (measurable_seededEventAt F T q u p)

private theorem measurable_seeded_record {β : Type*} [MeasurableSpace β]
    (F : LocalLimitFamily m h f) (T : ℝ) (k : ℕ → ℕ) (q : ℕ) (u : Word)
    (g : Option Cell → β) :
    Measurable (fun ω => g (seededCells F T k q ω u)) := by
  let pack (ω : GeneralSeeds) := (seededBirth F T k q ω u).bind
    (fun p => some (p, seededEventAt F T q ω u p))
  let : MeasurableSpace (Option ((ℕ × ℕ) × Option (ℕ × List ℕ))) := ⊤
  have : MeasurableSingletonClass (Option ((ℕ × ℕ) × Option (ℕ × List ℕ))) :=
    ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hp : Measurable pack := by
    apply measurable_countableOption_bind (measurable_seededBirth F T k q u)
    intro p
    exact (measurable_of_countable (fun e : Option (ℕ × List ℕ) => some (p, e))).comp
      (measurable_seededEventAt F T q u p)
  let read (v : Option ((ℕ × ℕ) × Option (ℕ × List ℕ))) : Option Cell :=
    v.map fun (p, e) => ⟨(p.1 : ℝ) / F.scale q, (p.2 : ℝ) / F.scale q,
      e.map fun b => ((b.1 + 1 : ℕ) : ℝ) / F.scale q⟩
  have he : (fun ω => g (seededCells F T k q ω u)) = (g ∘ read) ∘ pack := by
    funext ω
    cases hb : seededBirth F T k q ω u <;> simp [seededCells, pack, read, hb]
  rw [he]
  exact (measurable_of_countable _).comp hp

/-- The integer seed data make the real-valued cell table measurable. -/
theorem measurable_seededCells [MeasurableSpace (Option Cell)] (F : LocalLimitFamily m h f)
    (T : ℝ) (k : ℕ → ℕ) (q : ℕ) : Measurable (seededCells F T k q) :=
  .of_eval fun u => measurable_seeded_record F T k q u id

/-- Truncation preserves measurability of the seeded table. -/
theorem measurable_truncate_seededCells [MeasurableSpace (Option Cell)]
    (F : LocalLimitFamily m h f) (T T' : ℝ) (k : ℕ → ℕ) (q : ℕ) :
    Measurable (fun ω => truncate (seededCells F T k q ω) T') :=
  .of_eval fun u => measurable_seeded_record F T k q u fun a => truncate (fun _ => a) T' u

/-- Atom probabilities for a finite, prescribed seeded trace. Its birth table is determined
recursively by the stated events. -/
theorem seeded_trace_measure (F : LocalLimitFamily m h f)
    (T : ℝ) (k : ℕ → ℕ) (q : ℕ) (S : Finset Word)
    (birth : Word → Option (ℕ × ℕ)) (event : Word → Option (ℕ × List ℕ))
    (hroot : birth [] = some (0, k q))
    (hstep : ∀ i u, birth (i :: u) = (birth u).bind fun _ =>
      (event u).bind fun e => e.2[i]?.map fun y => (e.1 + 1, y))
    (hS : ∀ u, (birth u).isSome ↔ u ∈ S) :
    generalSeedMeasure {ω | seededBirth F T k q ω = birth ∧
      ∀ u p, birth u = some p → seededEventAt F T q ω u p = event u} =
      ∏ u ∈ S, generalSeedMeasure
        {ω | seededEventAt F T q ω u ((birth u).getD (0, 0)) = event u} := by
  let p (u : Word) := (birth u).getD (0, 0)
  have he : {ω | seededBirth F T k q ω = birth ∧
      ∀ u p, birth u = some p → seededEventAt F T q ω u p = event u} =
      ⋂ u ∈ S, (fun ω => seededEventAt F T q ω u (p u)) ⁻¹' {event u} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hs⟩ u hu
      cases hb : birth u with
      | none => simpa [hb] using (hS u).mpr hu
      | some b => simpa [p, hb] using hs u b hb
    · intro hs
      have hp (u b) (hb : birth u = some b) : seededEventAt F T q ω u b = event u := by
        have hu : u ∈ S := (hS u).mp (by simp [hb])
        simpa [p, hb] using hs u hu
      refine ⟨funext fun u => ?_, hp⟩
      induction u with
      | nil => exact hroot.symm
      | cons i u ih =>
        rw [hstep, seededBirth, ih]
        cases hb : birth u with
        | none => rfl
        | some b => simp only [Option.bind_some, hp u b hb]
  rw [he]
  exact (iIndepFun_seededEventAt F T q p).measure_inter_preimage_eq_mul S
    (fun u _ => measurableSet_singleton (event u))

end DiscreteSeedData

/-- The unary chain of a cell consists exactly of the red vertices with its label. -/
theorem unaryPathFrom_iff_cellLabel {m H : ℕ} {a : Leaves m H} {u v : Word}
    (hu : StartsCell a u) :
    UnaryPathFrom a u v ↔ Red a v ∧ cellLabel a v = cellLabel a u := by
  constructor
  · intro hv
    refine ⟨hv.2.1, ?_⟩
    induction v with
    | nil =>
      have he : u = [] := List.eq_nil_of_suffix_nil hv.1
      rw [he]
    | cons i v ih =>
      by_cases hlen : u.length < (i :: v).length
      · obtain ⟨_, hp, hone⟩ := (unaryPathFrom_cons hlen).mp hv
        rw [cellLabel, ite_eq_right (by omega : ¬2 ≤ (posSlots a v).card), ih hp]
      · have he := hv.1.eq_of_length (le_antisymm hv.1.sublist.length_le (by omega))
        rw [he]
  · rintro ⟨hv, hlabel⟩
    obtain ⟨w, hwv, hw, hlw⟩ := exists_cell_start hv
    have he := cellLabel_unique_start hw hu (hlw.trans hlabel)
    subst w
    refine ⟨hwv, hv, fun z huz hzv hne => ?_⟩
    have hz := Red.of_suffix hzv hv
    obtain ⟨i, hiz⟩ := exists_child_suffix_of_strict_suffix hzv hne
    have hi := Red.of_suffix hiz hv
    have hi' : i ∈ posSlots a z := mem_posSlots_iff.mpr ⟨hi.2.1 i (by simp), hi⟩
    have hpos := Finset.card_pos.mpr ⟨i, hi'⟩
    by_contra! hcard
    have hlt := cellLabel_length_lt_of_branch hz hv hzv hne (by omega)
    have hle := cellLabel_length_mono (a := a) huz
    rw [hlabel] at hlt
    omega

/-- At a recorded division the actual child start and label are recovered from each positive slot. -/
theorem discreteCells_daughter_of_branch {m H : ℕ} (N : ℝ) (a : Leaves m H)
    {u v : Word} {i : ℕ} (hu : StartsCell a u)
    (hv : UnaryPathFrom a u v) (hb : 2 ≤ (posSlots a v).card) (hi : i ∈ posSlots a v) :
    let label := ((posSlots a v).filter (· < i)).card :: cellLabel a u
    discreteCells N a label = some ⟨((v.length + 1 : ℕ) : ℝ) / N,
      (vertexMass a (i :: v) : ℝ) / N, cellDivision N a label⟩ := by
  have hlabel : cellLabel a (i :: v) = ((posSlots a v).filter (· < i)).card :: cellLabel a u := by
    rw [cellLabel, ite_eq_left hb, ((unaryPathFrom_iff_cellLabel hu).mp hv).2]
  have hstart : StartsCell a (i :: v) := ⟨(mem_posSlots_iff.mp hi).2, Or.inr hb⟩
  simpa [Nat.cast_add] using discreteCells_of_start N a hstart hlabel

/-- The binary sampler has the same survival-times-ordered-atom formula, including when
the binary event has zero conditional probability. -/
theorem generalSeedMeasure_seededEventAt_orderedBinary (F : LocalLimitFamily m h f)
    {T : ℝ} {q j₀ k₀ l i : ℕ} (u : Word) (hl₀ : j₀ ≤ l) (hlT : l < ⌊F.scale q * T⌋₊)
    (hN : 0 < F.scale q) (hi : 1 ≤ i) (hik : i ≤ k₀ + l - j₀) :
    generalSeedMeasure
      {ω | seededEventAt F T q ω u (j₀, k₀) = some (l, [i, k₀ + l - j₀ + 1 - i])} =
      ENNReal.ofReal (unarySurvivalProduct F q j₀ k₀ l) *
        divisionKernel F q l (k₀ + l - j₀)
          (orderedDivisionAtom m (![i, k₀ + l - j₀ + 1 - i] : Fin 2 → ℕ)) := by
  let k := k₀ + l - j₀
  let N := F.scale q
  let S := unarySurvivalProduct F q j₀ k₀ l
  let b := divisionCount F q l k 2
  let a := divisionHigher F q l k
  let total := divisionSigma F q l k
  let d := divisionTheta F q l i k / N ^ 2
  let E := {ω | seededEventAt F T q ω u (j₀, k₀) = some (l, [i, k + 1 - i])}
  have htot : total = b + a := division_sigma_eq F q l k
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have ht : 0 ≤ total := ENNReal.toReal_nonneg
  have hS : 0 ≤ S := (unarySurvivalProduct_mem F q j₀ k₀ l).1
  have hatom (t : ℕ) (ht₁ : 1 ≤ t) (htk : t ≤ k) :
      (divisionKernel F q l k (orderedDivisionAtom m (![t, k + 1 - t] : Fin 2 → ℕ))).toReal =
        divisionTheta F q l t k / N ^ 2 :=
    ordered_binary_atom_probability F hN.ne' ht₁ htk
  have hθ (j : ℕ) (hj : j < k) : 0 ≤ divisionTheta F q l (j + 1) k := by
    have h := ENNReal.toReal_nonneg (a := divisionKernel F q l k
      (orderedDivisionAtom m (![j + 1, k + 1 - (j + 1)] : Fin 2 → ℕ)))
    rw [hatom (j + 1) (by omega) (by omega)] at h
    have hh := mul_nonneg h (pow_nonneg hN.le 2)
    rwa [div_mul_cancel₀ _ (pow_ne_zero _ hN.ne')] at hh
  have hC : divisionRateCDF F q l k ((k : ℝ) / N) = N * b := by
    rw [divisionRateCDF_grid hN le_rfl]
    unfold b
    rw [binary_count_eq_sum F hN.ne' (by omega : 0 < k), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change divisionTheta F q l (j + 1) k / N = N * (divisionTheta F q l (j + 1) k / N ^ 2)
    field_simp
  have hd : 0 ≤ d := by
    unfold d
    rw [← hatom i hi hik]
    exact ENNReal.toReal_nonneg
  have hdb : d ≤ b := by
    unfold b d
    rw [binary_count_eq_sum F hN.ne' (by omega : 0 < k)]
    have him : i - 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    have hh := Finset.single_le_sum (f := fun j => divisionTheta F q l (j + 1) k / N ^ 2)
      (fun j hj => div_nonneg (hθ j (Finset.mem_range.mp hj)) (by positivity)) him
    rwa [show i - 1 + 1 = i by omega] at hh
  have hdAtom : ENNReal.ofReal d =
      divisionKernel F q l k (orderedDivisionAtom m (![i, k + 1 - i] : Fin 2 → ℕ)) := by
    unfold d
    rw [← hatom i hi hik, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  change generalSeedMeasure E = ENNReal.ofReal S * _
  rw [← hdAtom]
  rcases hb.eq_or_lt with hb0 | hbpos
  · have hb0 : b = 0 := hb0.symm
    have hd0 : d = 0 := by linarith
    rw [hd0, ENNReal.ofReal_zero, mul_zero]
    rcases ht.eq_or_lt with ht0 | htpos
    · let B := {U : unitInterval | seededBranch F T q j₀ k₀ U = some l}
      have he : generalSeedMeasure ((fun ω : GeneralSeeds => ω.1 (u, false)) ⁻¹' B) = 0 := by
        rw [← Measure.map_apply (by fun_prop) (measurableSet_seededBranch_some hl₀ hlT),
          generalSeedMeasure_map_eval, volume_seededBranch_some F hl₀ hlT]
        change ENNReal.ofReal (S * total) = 0
        simp [← ht0]
      exact measure_mono_null (fun ω hω => (seededEvent_eq_binary_iff.mp hω).1) he
    · have hr : a / total = 1 := by rw [htot, hb0, zero_add, div_self (by linarith)]
      have he : generalSeedMeasure ((fun ω : GeneralSeeds => ω.2 (u, false)) ⁻¹'
          {(1 : unitInterval)}) = 0 := by
        have hm : generalSeedMeasure.map (fun ω : GeneralSeeds => ω.2 (u, false)) = volume := by
          rw [show (fun ω : GeneralSeeds => ω.2 (u, false)) =
            (fun s : Seeds => s (u, false)) ∘ Prod.snd by rfl,
            ← Measure.map_map (by fun_prop) measurable_snd, TransferProfile.generalSeedMeasure,
            Measure.map_snd_prod, measure_univ, one_smul, seedMeasure_map_eval]
        rw [← Measure.map_apply (by fun_prop) (measurableSet_singleton _), hm, measure_singleton]
      apply measure_mono_null _ he
      intro ω hω
      have hsel : a / total ≤ (ω.2 (u, false) : ℝ) := (seededEvent_eq_binary_iff.mp hω).2.1
      rw [hr] at hsel
      change ω.2 (u, false) = 1
      apply Subtype.ext
      exact le_antisymm (ω.2 (u, false)).2.2 hsel
  · have htpos : 0 < total := by linarith
    have hCpos : 0 < divisionRateCDF F q l k ((k : ℝ) / N) := by rw [hC]; exact mul_pos hN hbpos
    have he := generalSeedMeasure_seededEventAt_binary F u hl₀ hlT hN hθ (by omega) hCpos hi hik
    have hr : 0 ≤ 1 - a / total := sub_nonneg.mpr (higherRatio_mem F q l k).2
    let z := divisionTheta F q l i k / N / (N * b)
    have hz : 0 ≤ z := by
      have hh := hθ (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at hh
      exact div_nonneg (div_nonneg hh hN.le) (mul_nonneg hN.le hb)
    change generalSeedMeasure E = _ at he
    rw [hC] at he
    rw [he]
    change ENNReal.ofReal (S * total) * ENNReal.ofReal z * ENNReal.ofReal (1 - a / total) = _
    rw [← ENNReal.ofReal_mul (mul_nonneg hS ht),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hS ht) hz), ← ENNReal.ofReal_mul hS]
    congr 1
    have hout : 1 - a / total = b / total := by
      rw [sub_div' htpos.ne', one_mul, htot, add_sub_cancel_right]
    rw [hout]
    unfold z d
    field_simp

open Classical in
/-- Integer birth data read from a single actual cell, observed through depth `J`. -/
def discreteBirthAt {m H : ℕ} (a : Leaves m H) (J : ℕ) (label : Word) : Option (ℕ × ℕ) :=
  if hx : ∃ u, StartsCell a u ∧ cellLabel a u = label ∧ u.length ≤ J then
    some (hx.choose.length, vertexMass a hx.choose) else none

/-- The ordered masses at a division, read in increasing physical slot order. -/
def discreteDaughters {m H : ℕ} (a : Leaves m H) (v : Word) : List ℕ :=
  List.ofFn fun t : Fin (posSlots a v).card =>
    vertexMass a (((posSlots a v).orderIsoOfFin rfl t).val :: v)

open Classical in
/-- Integer next event of an actual cell, with its ordered positive daughter masses. -/
def discreteEventAt {m H : ℕ} (a : Leaves m H) (J : ℕ) (label : Word) :
    Option (ℕ × List ℕ) :=
  if hx : ∃ v, CellBranch a label v ∧ v.length < J then
    some (hx.choose.length, discreteDaughters a hx.choose) else none

private theorem discreteBirthAt_of_start {m H : ℕ} {a : Leaves m H} {J : ℕ} {u : Word}
    (hu : StartsCell a u) (hj : u.length ≤ J) :
    discreteBirthAt a J (cellLabel a u) = some (u.length, vertexMass a u) := by
  classical
  have he : ∃ v, StartsCell a v ∧ cellLabel a v = cellLabel a u ∧ v.length ≤ J :=
    ⟨u, hu, rfl, hj⟩
  rw [discreteBirthAt, dite_eq_left he, cellLabel_unique_start he.choose_spec.1 hu he.choose_spec.2.1]

private theorem discreteEventAt_of_branch {m H : ℕ} {a : Leaves m H} {J : ℕ} {u v : Word}
    (hv : CellBranch a u v) (hj : v.length < J) :
    discreteEventAt a J u = some (v.length, discreteDaughters a v) := by
  classical
  have he : ∃ w, CellBranch a u w ∧ w.length < J := ⟨v, hv, hj⟩
  rw [discreteEventAt, dite_eq_left he, cellBranch_unique he.choose_spec.1 hv]

private theorem slot_rank {s : Finset ℕ} (t : Fin s.card) :
    (s.filter (· < (s.orderIsoOfFin rfl t).val)).card = t.val := by
  classical
  let e := s.orderIsoOfFin rfl
  have he : s.filter (· < (e t).val) = (Finset.Iio t).image (fun j => (e j).val) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iio]
    constructor
    · rintro ⟨hi, hlt⟩
      let j := e.symm ⟨i, hi⟩
      have hj : e j = ⟨i, hi⟩ := e.apply_symm_apply _
      exact ⟨j, e.lt_iff_lt.mp (by rw [hj]; exact hlt), congrArg Subtype.val hj⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(e j).property, e.strictMono hj⟩
  have hinj : Function.Injective (fun j => (e j).val) := Subtype.val_injective.comp e.injective
  rw [he, Finset.card_image_of_injective _ hinj, Fin.card_Iio]

private theorem discreteDaughters_get {m H : ℕ} (a : Leaves m H) (v : Word)
    (t : Fin (posSlots a v).card) :
    (discreteDaughters a v)[t.val]? =
      some (vertexMass a (((posSlots a v).orderIsoOfFin rfl t).val :: v)) := by
  simp [discreteDaughters, t.isLt]

/-- The actual integer birth table advances by the ordered daughter list of the previous
cell. The location of its branching vertex is allowed to vary with the array. -/
theorem discreteBirthAt_cons {m H : ℕ} (a : Leaves m H) (J : ℕ) (i : ℕ) (u : Word) :
    discreteBirthAt a J (i :: u) = (discreteBirthAt a J u).bind fun _ =>
      (discreteEventAt a J u).bind fun e => e.2[i]?.map fun y => (e.1 + 1, y) := by
  classical
  by_cases he : ∃ z, StartsCell a z ∧ cellLabel a z = i :: u ∧ z.length ≤ J
  · obtain ⟨z, hz, hl, hJ⟩ := he
    cases z with
    | nil => simp [cellLabel] at hl
    | cons slot v =>
      have hv := Red.of_suffix (List.suffix_cons slot v) hz.1
      have hb : 2 ≤ (posSlots a v).card := hz.2.resolve_left (by simp)
      have hs : slot ∈ posSlots a v := mem_posSlots_iff.mpr ⟨hz.1.2.1 slot (by simp), hz.1⟩
      simp only [cellLabel, ite_eq_left hb, List.cons.injEq] at hl
      have hj : v.length < J := by simp only [List.length_cons] at hJ; omega
      obtain ⟨w, hwv, hw, hwl⟩ := exists_cell_start hv
      have hwJ := hwv.sublist.length_le.trans hj.le
      let t := ((posSlots a v).orderIsoOfFin rfl).symm ⟨slot, hs⟩
      have hslot : ((posSlots a v).orderIsoOfFin rfl t).val = slot :=
        congrArg Subtype.val (((posSlots a v).orderIsoOfFin rfl).apply_symm_apply ⟨slot, hs⟩)
      have ht : t.val = i := by rw [← slot_rank t, hslot, hl.1]
      have hbirth := discreteBirthAt_of_start hz hJ
      rw [show cellLabel a (slot :: v) = i :: u by
          rw [cellLabel, ite_eq_left hb, hl.1, hl.2]] at hbirth
      have hparent := discreteBirthAt_of_start hw hwJ
      rw [hwl, hl.2] at hparent
      rw [hbirth, hparent, discreteEventAt_of_branch ⟨hv, hl.2, hb⟩ hj]
      simp only [Option.bind_some]
      rw [← ht, discreteDaughters_get, hslot]
      rfl
  · rw [discreteBirthAt, dite_eq_right he]
    cases hd : discreteBirthAt a J u with
    | none => rfl
    | some p =>
      change none = (discreteEventAt a J u).bind
        (fun e => e.2[i]?.map fun y => (e.1 + 1, y))
      unfold discreteEventAt
      split_ifs with hx
      · let v := hx.choose
        have hv : CellBranch a u v := hx.choose_spec.1
        have hj : v.length < J := hx.choose_spec.2
        by_cases hi : i < (posSlots a v).card
        · let t : Fin (posSlots a v).card := ⟨i, hi⟩
          let slot := ((posSlots a v).orderIsoOfFin rfl t).val
          have hs : slot ∈ posSlots a v := ((posSlots a v).orderIsoOfFin rfl t).property
          refine (he ⟨slot :: v, ⟨(mem_posSlots_iff.mp hs).2, Or.inr hv.2.2⟩, ?_, ?_⟩).elim
          · rw [cellLabel, ite_eq_left hv.2.2, hv.2.1]
            exact congrArg (· :: u) (slot_rank t)
          · simpa using Nat.succ_le_of_lt hj
        · simpa [discreteDaughters, List.getElem?_ofFn] using (not_lt.mp hi)
      · rfl

/-- The integer exploration reads exactly the observed actual cell coordinates. -/
theorem truncate_discreteCells_eq_read {m H : ℕ} (a : Leaves m H) {N T : ℝ}
    (hN : 0 < N) (hT : 0 ≤ T) (u : Word) :
    truncate (discreteCells N a) T u =
      (discreteBirthAt a ⌊N * T⌋₊ u).map fun p =>
        ⟨(p.1 : ℝ) / N, (p.2 : ℝ) / N,
          (discreteEventAt a ⌊N * T⌋₊ u).map fun e => ((e.1 + 1 : ℕ) : ℝ) / N⟩ := by
  classical
  have htime (j : ℕ) : (j : ℝ) / N ≤ T ↔ j ≤ ⌊N * T⌋₊ := by
    rw [div_le_iff₀ hN, Nat.le_floor_iff (mul_nonneg hN.le hT), mul_comm T N]
  unfold truncate
  by_cases hs : ∃ v, StartsCell a v ∧ cellLabel a v = u
  · obtain ⟨v, hv, hl⟩ := hs
    rw [discreteCells_of_start N a hv hl]
    change (if (v.length : ℝ) / N ≤ T then some (Cell.mk
      ((v.length : ℝ) / N) ((vertexMass a v : ℝ) / N) ((cellDivision N a u).filter (· ≤ T)))
      else none) = _
    by_cases hj : v.length ≤ ⌊N * T⌋₊
    · have hbirth := discreteBirthAt_of_start hv hj
      rw [hl] at hbirth
      have hbt := (htime v.length).mpr hj
      rw [ite_eq_left hbt, hbirth]
      simp only [Option.map_some, Option.some.injEq]
      congr 1
      by_cases hb : ∃ w, CellBranch a u w
      · obtain ⟨w, hw⟩ := hb
        have hdiv : cellDivision N a u = some (((w.length : ℝ) + 1) / N) := by
          unfold cellDivision
          let E : ∃ z, CellBranch a u z := ⟨w, hw⟩
          rw [dite_eq_left E, cellBranch_unique E.choose_spec hw]
        rw [hdiv]
        by_cases hJ : w.length < ⌊N * T⌋₊
        · have hdt : ((w.length : ℝ) + 1) / N ≤ T := by
            simpa using (htime (w.length + 1)).mpr (Nat.succ_le_of_lt hJ)
          rw [discreteEventAt_of_branch hw hJ]
          simp [Option.filter, hdt]
        · have hdt : ¬ ((w.length : ℝ) + 1) / N ≤ T := by
            simpa using (htime (w.length + 1)).not.mpr (by omega : ¬ w.length + 1 ≤ ⌊N*T⌋₊)
          have hn : ¬∃ z, CellBranch a u z ∧ z.length < ⌊N * T⌋₊ := by
            rintro ⟨z, hz, hjz⟩
            exact hJ ((cellBranch_unique hz hw) ▸ hjz)
          simp [discreteEventAt, hn, Option.filter, hdt]
      · simp [cellDivision, discreteEventAt, hb, show ¬∃ z, CellBranch a u z ∧
          z.length < ⌊N * T⌋₊ from fun ⟨z, hz, _⟩ => hb ⟨z, hz⟩]
    · have hbt := (htime v.length).not.mpr hj
      have hn : ¬∃ w, StartsCell a w ∧ cellLabel a w = u ∧ w.length ≤ ⌊N * T⌋₊ := by
        rintro ⟨w, hw, hwl, hjw⟩
        exact hj ((cellLabel_unique_start hw hv (hwl.trans hl.symm)) ▸ hjw)
      simp [hbt, discreteBirthAt, hn]
  · rw [(discreteCells_eq_none_iff N a u).mpr hs]
    have hn : ¬∃ w, StartsCell a w ∧ cellLabel a w = u ∧ w.length ≤ ⌊N * T⌋₊ :=
      fun ⟨w, hw, hl, _⟩ => hs ⟨w, hw, hl⟩
    simp [discreteBirthAt, hn]

/-- A probability version of the array law conditional on a skeleton. A null fiber uses a
representative array from that fiber. -/
def discreteArrayFiberLaw (m H : ℕ) (Y : PMF ℕ) (p N T : ℝ) (k : ℕ)
    (s : DiscreteSkeleton m H N T) : Measure (Leaves m H) :=
  if rootConditioned m H Y p k (discreteSkeleton N T ⁻¹' {s}) = 0 then
    Measure.dirac s.property.choose
  else arrayConditionalOnSkeleton (leafLaw m H Y p) {a | vertexMass a [] = k}
    (discreteSkeleton N T) s

instance (m H : ℕ) (Y : PMF ℕ) (p N T : ℝ) (k : ℕ) (s : DiscreteSkeleton m H N T) :
    IsProbabilityMeasure (discreteArrayFiberLaw m H Y p N T k s) := by
  classical
  unfold discreteArrayFiberLaw
  split_ifs with he
  · infer_instance
  · exact cond_isProbabilityMeasure he

private theorem discreteArrayFiberLaw_ae (m H : ℕ) (Y : PMF ℕ) (p N T : ℝ) (k : ℕ)
    (s : DiscreteSkeleton m H N T) :
    ∀ᵐ a ∂discreteArrayFiberLaw m H Y p N T k s, discreteSkeleton N T a = s := by
  change (discreteSkeleton N T ⁻¹' {s}) ∈ ae (discreteArrayFiberLaw m H Y p N T k s)
  rw [mem_ae_iff_prob_eq_one (Set.to_countable _).measurableSet]
  unfold discreteArrayFiberLaw
  split_ifs with he
  · rw [Measure.dirac_apply' _ (Set.to_countable _).measurableSet]
    have hs : discreteSkeleton N T (s.property.choose) = s := Subtype.ext s.property.choose_spec
    simp [hs]
  · exact cond_apply_self he (measure_ne_top _ _)

theorem measurable_infinitePi_of_countable {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Type*} [∀ q, Countable (X q)] [∀ q, MeasurableSpace (X q)]
    [∀ q, MeasurableSingletonClass (X q)] (μ : ∀ q, Ω → Measure (X q))
    [∀ ω q, IsProbabilityMeasure (μ q ω)] (hm : ∀ q, Measurable (μ q)) :
    Measurable (fun ω => Measure.infinitePi (fun q => μ q ω)) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  intro s hs
  obtain ⟨ii, B, hB, rfl⟩ := (mem_measurableCylinders s).mp hs
  have hval (ω : Ω) : Measure.infinitePi (fun q => μ q ω) (cylinder ii B) =
      ∑' b : ∀ q : ii, X q,
        B.indicator (fun _ => (1 : ℝ≥0∞)) b * ∏ q : ii, μ q ω {b q} := by
    rw [cylinder, ← Measure.map_apply (Finset.measurable_restrict (X := X) ii) hB, Measure.infinitePi_map_restrict,
      ← lintegral_indicator_one hB, lintegral_countable']
    simp only [Measure.pi_singleton, Pi.one_def]
  simp_rw [hval]
  exact Measurable.tsum fun b => measurable_const.mul
    (Finset.measurable_prod _ fun q _ => (Measure.measurable_coe (measurableSet_singleton (b q))).comp (hm q))

/-- Given measurable discrete skeletons on a common space, sample all full arrays using
their skeleton-conditional laws, with independent draws conditional on that space. -/
def discreteArrayExtensionKernel {Ω : Type*} [MeasurableSpace Ω] (m : ℕ)
    (H : ℕ → ℕ) (N : ℕ → ℝ) (T : ℝ) (Y : ℕ → PMF ℕ) (p : ℕ → ℝ) (k : ℕ → ℕ)
    (S : (q : ℕ) → Ω → DiscreteSkeleton m (H q) (N q) T) (hS : ∀ q, Measurable (S q)) :
    Kernel Ω ((q : ℕ) → Leaves m (H q)) where
  toFun ω := Measure.infinitePi fun q => discreteArrayFiberLaw m (H q) (Y q) (p q) (N q) T (k q) (S q ω)
  measurable' := measurable_infinitePi_of_countable _ fun q =>
    (measurable_of_countable (discreteArrayFiberLaw m (H q) (Y q) (p q) (N q) T (k q))).comp (hS q)

instance {Ω : Type*} [MeasurableSpace Ω] (m : ℕ)
    (H : ℕ → ℕ) (N : ℕ → ℝ) (T : ℝ) (Y : ℕ → PMF ℕ) (p : ℕ → ℝ) (k : ℕ → ℕ)
    (S : (q : ℕ) → Ω → DiscreteSkeleton m (H q) (N q) T) (hS : ∀ q, Measurable (S q)) :
    IsMarkovKernel (discreteArrayExtensionKernel m H N T Y p k S hS) :=
  ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))⟩

/-- Each array coordinate of the extension kernel has the specified skeleton-fiber law. -/
theorem discreteArrayExtensionKernel_map_eval {Ω : Type*} [MeasurableSpace Ω] (m : ℕ)
    (H : ℕ → ℕ) (N : ℕ → ℝ) (T : ℝ) (Y : ℕ → PMF ℕ) (p : ℕ → ℝ) (k : ℕ → ℕ)
    (S : (q : ℕ) → Ω → DiscreteSkeleton m (H q) (N q) T) (hS : ∀ q, Measurable (S q))
    (ω : Ω) (q : ℕ) :
    (discreteArrayExtensionKernel m H N T Y p k S hS ω).map (fun a => a q) =
      discreteArrayFiberLaw m (H q) (Y q) (p q) (N q) T (k q) (S q ω) :=
  Measure.infinitePi_map_eval _ q

/-- The common-space extension retains its first marginal, realizes all the observed
skeletons almost surely, and has the correct full array marginal at every row. -/
theorem discreteArrayExtension_correct {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (m : ℕ)
    (H : ℕ → ℕ) (N : ℕ → ℝ) (T : ℝ) (Y : ℕ → PMF ℕ) (p : ℕ → ℝ) (k : ℕ → ℕ)
    (S : (q : ℕ) → Ω → DiscreteSkeleton m (H q) (N q) T) (hS : ∀ q, Measurable (S q))
    (hlaw : ∀ q, ν.map (S q) =
      (rootConditioned m (H q) (Y q) (p q) (k q)).map (discreteSkeleton (N q) T)) :
    let η := ν ⊗ₘ discreteArrayExtensionKernel m H N T Y p k S hS
    η.fst = ν ∧
      (∀ᵐ z ∂η, ∀ q, discreteSkeleton (N q) T (z.2 q) = S q z.1) ∧
      ∀ q, η.map (fun z => z.2 q) = rootConditioned m (H q) (Y q) (p q) (k q) := by
  let κ := discreteArrayExtensionKernel m H N T Y p k S hS
  change (ν ⊗ₘ κ).fst = ν ∧ _ ∧ _
  have hmap (ω : Ω) (q : ℕ) : (κ ω).map (fun a => a q) =
      discreteArrayFiberLaw m (H q) (Y q) (p q) (N q) T (k q) (S q ω) :=
    discreteArrayExtensionKernel_map_eval m H N T Y p k S hS ω q
  refine ⟨Measure.fst_compProd ν κ, ?_, ?_⟩
  · rw [ae_all_iff]
    intro q
    apply Measure.ae_compProd_of_ae_ae
    · exact measurableSet_eq_fun ((measurable_of_countable (discreteSkeleton (N q) T)).comp (by fun_prop))
        ((hS q).comp measurable_fst)
    · filter_upwards with ω
      have hm : Measurable (fun a : (q : ℕ) → Leaves m (H q) => a q) := measurable_pi_apply q
      have hh : ∀ᵐ a ∂(κ ω).map (fun (a : (q : ℕ) → Leaves m (H q)) => a q),
          discreteSkeleton (N q) T a = S q ω := by
        rw [hmap]
        exact discreteArrayFiberLaw_ae m (H q) (Y q) (p q) (N q) T (k q) (S q ω)
      exact (ae_map_iff hm.aemeasurable (Set.to_countable _).measurableSet).mp hh
  · intro q
    ext B hB
    let ev := fun a : (q : ℕ) → Leaves m (H q) => a q
    have hev : Measurable ev := measurable_pi_apply q
    change ((ν ⊗ₘ κ).map (ev ∘ Prod.snd)) B = _
    rw [Measure.map_apply (hev.comp measurable_snd) hB,
      show (ev ∘ (Prod.snd : Ω × ((q : ℕ) → Leaves m (H q)) → _)) ⁻¹' B =
        Set.univ ×ˢ (ev ⁻¹' B) by ext z; simp [ev],
      Measure.compProd_apply_prod MeasurableSet.univ (hev hB), Measure.restrict_univ]
    have hval (ω : Ω) : κ ω (ev ⁻¹' B) =
        discreteArrayFiberLaw m (H q) (Y q) (p q) (N q) T (k q) (S q ω) B := by
      rw [← Measure.map_apply hev hB]
      exact congrArg (fun μ : Measure (Leaves m (H q)) => μ B) (hmap ω q)
    simp_rw [hval]
    let weight := fun s : DiscreteSkeleton m (H q) (N q) T =>
      discreteArrayFiberLaw m (H q) (Y q) (p q) (N q) T (k q) s B
    change (∫⁻ ω, weight (S q ω) ∂ν) = _
    rw [← lintegral_map (f := weight) (measurable_of_countable _) (hS q),
      hlaw q, lintegral_countable']
    simp_rw [Measure.map_apply (measurable_of_countable (discreteSkeleton (N q) T))
      (measurableSet_singleton _)]
    rw [← discrete_array_conditional_on_skeleton m (H q) (Y q) (p q) (N q) T (· = k q) hB]
    apply tsum_congr
    intro s
    rw [mul_comm]
    unfold weight discreteArrayFiberLaw
    split_ifs with he
    · simp [he]
    · rfl

/-- An actual cell has no observed division exactly when its unary chain reaches the
observation depth. -/
theorem discreteEventAt_eq_none_iff_unaryFrom {m H : ℕ} {a : Leaves m H} {u : Word} {J : ℕ}
    (hu : StartsCell a u) (hj : u.length ≤ J) (hH : J ≤ H) :
    discreteEventAt a J (cellLabel a u) = none ↔ a ∈ unaryFrom u (J - u.length) := by
  classical
  have hnone : discreteEventAt a J (cellLabel a u) = none ↔
      ¬∃ v, CellBranch a (cellLabel a u) v ∧ v.length < J := by
    unfold discreteEventAt
    split_ifs <;> simp_all
  rw [hnone]
  constructor
  · intro hn
    have hreach (d : ℕ) (hd : u.length + d ≤ J) :
        ∃ v, v.length = u.length + d ∧ UnaryPathFrom a u v := by
      induction d with
      | zero => exact ⟨u, by simp, unaryPathFrom_self hu.1⟩
      | succ d ih =>
        obtain ⟨v, hv, hp⟩ := ih (by omega)
        have hvJ : v.length < J := by omega
        have hvH := hvJ.trans_le hH
        have hlabel := (unaryPathFrom_iff_cellLabel hu).mp hp
        obtain ⟨i, hi⟩ := hp.2.1.exists_red_child hvH
        have his : i.val ∈ posSlots a v := mem_posSlots_iff.mpr ⟨i.isLt, hi⟩
        have h₀ := Finset.card_pos.mpr ⟨i.val, his⟩
        have h₂ : ¬2 ≤ (posSlots a v).card := fun hb => hn ⟨v, ⟨hlabel.1, hlabel.2, hb⟩, hvJ⟩
        refine ⟨i.val :: v, by simp [hv, Nat.add_assoc], (unaryPathFrom_cons ?_).mpr ⟨hi, hp, by omega⟩⟩
        simp only [List.length_cons]
        omega
    obtain ⟨v, hv, hp⟩ := hreach (J - u.length) (by omega)
    exact Set.mem_iUnion.mpr ⟨v, hv, hp⟩
  · intro h
    obtain ⟨v, hvl, hv⟩ := Set.mem_iUnion.mp h
    rintro ⟨w, hw, hwJ⟩
    have hlabel := (unaryPathFrom_iff_cellLabel hu).mp hv
    have hvJ : v.length = J := by have := (show v.length = u.length + (J - u.length) from hvl); omega
    have hl := hw.2.1.trans hlabel.2.symm
    have hcomp := cellLabel_suffix_comparable (w.length + v.length) w v (le_refl _)
      hw.1 hlabel.1 hl
    rcases hcomp with hcomp | hcomp
    · have hlt := cellLabel_length_lt_of_branch hw.1 hlabel.1 hcomp
        (by intro e; rw [e, hvJ] at hwJ; omega) hw.2.2
      rw [hl] at hlt
      exact (lt_irrefl _ hlt)
    · have := hcomp.sublist.length_le
      omega

private theorem discreteDaughters_of_support {m H r : ℕ} {a : Leaves m H} {v : Word}
    (hv : Red a v) (hd : v.length < H) {s : Finset (Fin m)} (hs : s.card = r)
    (he : childSupport (vertexChildMasses v a) = s) :
    discreteDaughters a v =
      List.ofFn fun t : Fin r => vertexChildMasses v a (s.orderIsoOfFin hs t) := by
  have hmem (i : Fin m) : i ∈ s ↔ i.val ∈ posSlots a v := by
    rw [← he, mem_posSlots_iff_mass hv hd, mem_childSupport]
    simp [vertexChildMasses, i.isLt, Nat.pos_iff_ne_zero]
  have hcard : (posSlots a v).card = r := by
    rw [posSlots_card_eq_childPositiveCount hv hd]
    have hs' : (childSupport (vertexChildMasses v a)).card = r := he.symm ▸ hs
    simpa [childSupport, childPositiveCount, Nat.pos_iff_ne_zero] using hs'
  have hord := Finset.orderEmbOfFin_unique hcard
    (f := fun t => ((s.orderIsoOfFin hs t).val : ℕ))
    (fun t => (hmem _).mp (s.orderIsoOfFin hs t).property)
    (fun _ _ ht => (s.orderIsoOfFin hs).strictMono ht)
  rw [discreteDaughters, List.ofFn_congr hcard]
  congr 1
  funext t
  have eqslot := congrFun hord t
  change _ = vertexMass a (((s.orderIsoOfFin hs t).val : ℕ) :: v)
  rw [eqslot]
  congr 1

/-- For a red nonleaf, the ordered-atom event is exactly the event that its positive
children, in increasing slot order, have the prescribed masses. -/
theorem vertexChildMasses_mem_orderedDivisionAtom_iff {m H r : ℕ} {a : Leaves m H} {v : Word}
    (hv : Red a v) (hd : v.length < H) (x : Fin r → ℕ) (hx : ∀ t, 0 < x t) :
    vertexChildMasses v a ∈ orderedDivisionAtom m x ↔ discreteDaughters a v = List.ofFn x := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := Set.mem_iUnion.mp h
    have he : vertexChildMasses v a =
        padPositiveComposition s.val (Finset.mem_powersetCard.mp s.property).2 x := hs
    have hss := (Finset.mem_powersetCard.mp s.property).2
    have hsup := (congrArg childSupport he).trans (childSupport_padPositiveComposition hss hx)
    rw [discreteDaughters_of_support hv hd hss hsup]
    congr 1
    funext t
    rw [he, padPositiveComposition_orderIso]
  · intro h
    let s := childSupport (vertexChildMasses v a)
    have hs : s.card = r := by
      have hlength := congrArg List.length h
      have hcard : (posSlots a v).card = r := by simpa [discreteDaughters] using hlength
      rw [posSlots_card_eq_childPositiveCount hv hd, childPositiveCount] at hcard
      simpa [s, childSupport, Nat.pos_iff_ne_zero] using hcard
    refine Set.mem_iUnion.mpr ⟨⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs⟩⟩, ?_⟩
    have hvals := List.ofFn_injective ((discreteDaughters_of_support hv hd hs rfl).symm.trans h)
    apply funext
    intro i
    by_cases hi : i ∈ s
    · let t := (s.orderIsoOfFin hs).symm ⟨i, hi⟩
      have ht : (s.orderIsoOfFin hs t : Fin m) = i :=
        congrArg Subtype.val ((s.orderIsoOfFin hs).apply_symm_apply ⟨i, hi⟩)
      rw [← ht, padPositiveComposition_orderIso]
      exact congrFun hvals t
    · rw [padPositiveComposition_of_not_mem _ _ hi]
      have hn : ¬0 < vertexChildMasses v a i := fun h => hi (by simpa [s, childSupport, Nat.pos_iff_ne_zero] using h)
      omega

/-- An actual splitting event is the disjoint union over possible unary endpoints with
the given ordered-atom test at that endpoint. -/
theorem discreteEventAt_eq_some_iff_unaryAtom {m H r : ℕ} {a : Leaves m H}
    {u : Word} {J l : ℕ} (hu : StartsCell a u) (hJ : J ≤ H) (hl : l < J) (huL : u.length ≤ l)
    (hr : 2 ≤ r) (x : Fin r → ℕ) (hx : ∀ i, 0 < x i) :
    discreteEventAt a J (cellLabel a u) = some (l, List.ofFn x) ↔
      ∃ v, a ∈ unaryFromSlice u (l - u.length) v ∧
        vertexChildMasses v a ∈ orderedDivisionAtom m x := by
  classical
  constructor
  · intro he
    unfold discreteEventAt at he
    split_ifs at he with hb
    · have hv := hb.choose_spec
      have hrec : hb.choose.length = l ∧ discreteDaughters a hb.choose = List.ofFn x :=
        Prod.mk.inj (Option.some.inj he)
      have hp := (unaryPathFrom_iff_cellLabel hu).mpr ⟨hv.1.1, hv.1.2.1⟩
      refine ⟨hb.choose, ⟨by omega, hp⟩, ?_⟩
      exact (vertexChildMasses_mem_orderedDivisionAtom_iff hv.1.1 (hv.2.trans_le hJ) x hx).mpr hrec.2
  · rintro ⟨v, hv, ha⟩
    have hvl : v.length = l := by have := hv.1; omega
    have hvJ : v.length < J := hvl ▸ hl
    have hp := (unaryPathFrom_iff_cellLabel hu).mp hv.2
    have hm := (vertexChildMasses_mem_orderedDivisionAtom_iff hp.1 (hvJ.trans_le hJ) x hx).mp ha
    have hcard : (posSlots a v).card = r := by
      simpa [discreteDaughters] using congrArg List.length hm
    rw [discreteEventAt_of_branch ⟨hp.1, hp.2, hcard.symm ▸ hr⟩ hvJ, hvl, hm]

/-- A prefix records births through generation `g` and the events of the preceding generations. -/
def discreteTracePrefix {m H : ℕ} (J k : ℕ) (birth : Word → Option (ℕ × ℕ))
    (event : Word → Option (ℕ × List ℕ)) (g : ℕ) : Set (Leaves m H) :=
  {a | vertexMass a [] = k ∧
    (∀ u, u.length ≤ g → discreteBirthAt a J u = birth u) ∧
    ∀ u, u.length < g → (birth u).isSome → discreteEventAt a J u = event u}

/-- Adding the events of one generation to a prefix fixes all births of the next generation. -/
theorem discreteTracePrefix_succ {m H : ℕ} (J k : ℕ) (birth : Word → Option (ℕ × ℕ))
    (event : Word → Option (ℕ × List ℕ))
    (hstep : ∀ i u, birth (i :: u) = (birth u).bind fun _ =>
      (event u).bind fun e => e.2[i]?.map fun y => (e.1 + 1, y)) (g : ℕ) :
    discreteTracePrefix (m := m) (H := H) J k birth event (g + 1) =
      discreteTracePrefix J k birth event g ∩
        {a | ∀ u, u.length = g → (birth u).isSome → discreteEventAt a J u = event u} := by
  ext a
  constructor
  · intro h
    exact ⟨⟨h.1, fun u hu => h.2.1 u (by omega), fun u hu => h.2.2 u (by omega)⟩,
      fun u hu => h.2.2 u (by omega)⟩
  · rintro ⟨h, hrow⟩
    have hev (u : Word) (hg : u.length < g + 1) (hb : (birth u).isSome) :
        discreteEventAt a J u = event u := by
      by_cases hu : u.length = g
      · exact hrow u hu hb
      · exact h.2.2 u (by omega) hb
    refine ⟨h.1, fun u hu => ?_, hev⟩
    by_cases hle : u.length ≤ g
    · exact h.2.1 u hle
    · cases u with
      | nil => simp at hle
      | cons i v =>
        have hv : v.length = g := by simp only [List.length_cons] at hu hle; omega
        rw [discreteBirthAt_cons, hstep, h.2.1 v hv.le]
        cases hb : birth v with
        | none => rfl
        | some b =>
          rw [hev v (by omega) (by simp [hb])]

/-- Every legal ordered division atom has the common survival-times-child-kernel law
under the seeds. -/
theorem generalSeedMeasure_seededEventAt_orderedAtom (F : LocalLimitFamily m h f) {T : ℝ}
    {q j₀ k₀ l r : ℕ} (u : Word) (hl₀ : j₀ ≤ l) (hlT : l < ⌊F.scale q * T⌋₊)
    (hN : 0 < F.scale q) (hr : 2 ≤ r) (hrm : r ≤ m)
    (x : Fin r → ℕ) (hx : x ∈ positiveCompositions r (k₀ + l - j₀ + 1)) :
    generalSeedMeasure {ω | seededEventAt F T q ω u (j₀, k₀) = some (l, List.ofFn x)} =
      ENNReal.ofReal (unarySurvivalProduct F q j₀ k₀ l) *
        divisionKernel F q l (k₀ + l - j₀) (orderedDivisionAtom m x) := by
  obtain ⟨hpos, hsum⟩ := mem_positiveCompositions.mp hx
  by_cases h2 : r = 2
  · subst r
    rw [Fin.sum_univ_two] at hsum
    have hi := hpos 0
    have hj := hpos 1
    have hx' : x = (![x 0, k₀ + l - j₀ + 1 - x 0] : Fin 2 → ℕ) := by
      funext i
      fin_cases i
      · simp
      · simp
        omega
    conv_lhs => rw [hx']
    conv_rhs => rw [hx']
    simpa using generalSeedMeasure_seededEventAt_orderedBinary F u hl₀ hlT hN hi (by omega)
  · have hk : 0 < k₀ + l - j₀ := by
      have hcount : r ≤ ∑ t, x t := by
        simpa using (Finset.sum_le_sum (fun t (_ : t ∈ Finset.univ) =>
          hpos t) : ∑ _ : Fin r, 1 ≤ ∑ t, x t)
      omega
    have hc : List.ofFn x ∈ higherCandidates m (k₀ + l - j₀) := by
      unfold higherCandidates
      apply List.mem_flatMap.mpr
      refine ⟨r, List.mem_range.mpr (by omega), ?_⟩
      rw [ite_eq_left (by omega : 3 ≤ r), Finset.mem_toList]
      exact Finset.mem_image_of_mem _ hx
    have he := generalSeedMeasure_seededEventAt_higher F u hl₀ hlT hk hc
    let atom (v : Σ r, Fin r → ℕ) := orderedDivisionAtom m v.2
    have hatom : orderedDivisionAtom m (List.ofFn x).get = orderedDivisionAtom m x :=
      congrArg atom ((List.equivSigmaTuple (α := ℕ)).apply_symm_apply ⟨r, x⟩)
    rwa [hatom] at he

/-- The actual next-event law of an observed cell, including the ordered daughter masses,
after a visible history at its start. -/
theorem discreteEventAt_orderedAtom_measure (F : LocalLimitFamily m h f) {T R : ℝ}
    (hT : T < h) (hT0 : 0 ≤ T) (hR : 0 ≤ R) :
    ∀ᶠ q in atTop, ∀ (Y : PMF ℕ) (p : ℝ), initLaw Y p = F.init q →
      ∀ (u label : Word) (hu : LegalVertex m ⌊F.scale q * h⌋₊ u)
        (hist : Set (Leaves m ⌊F.scale q * h⌋₊)),
        (fun a => a ∈ hist).FactorsThrough ((singletonFrontier hu).visible F.one_le) →
        (∀ a ∈ hist, StartsCell a u ∧ cellLabel a u = label) →
        ∀ k l : ℕ, UnaryDivisionGrid (F.scale q) T R u.length k l →
          l < ⌊F.scale q * T⌋₊ →
          ∀ {r : ℕ} (_hr : 2 ≤ r) (x : Fin r → ℕ), (∀ i, 0 < x i) →
            leafLaw m ⌊F.scale q * h⌋₊ Y p
                (hist ∩ {a | vertexMass a u = k} ∩
                  {a | discreteEventAt a ⌊F.scale q * T⌋₊ label = some (l, List.ofFn x)}) =
              leafLaw m ⌊F.scale q * h⌋₊ Y p (hist ∩ {a | vertexMass a u = k}) *
                (ENNReal.ofReal (unarySurvivalProduct F q u.length k l) *
                  divisionKernel F q l (k + l - u.length) (orderedDivisionAtom m x)) := by
  filter_upwards [cell_unary_ordered_atom_measure F hT hT0 hR,
    F.tendsto_scale.eventually (eventually_gt_atTop 0)] with
    q hrow hN Y p hY u label hu hist hvis hstart k l hg hl r hr x hx
  rw [← hrow Y p hY u hu hist hvis (fun a ha => (hstart a ha).1.1) k l hg hl x]
  congr 1
  ext a
  let J := ⌊F.scale q * T⌋₊
  have hJ : J ≤ ⌊F.scale q * h⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left hT.le hN.le)
  constructor
  · rintro ⟨he, hatom⟩
    have hs := hstart a he.1
    rw [← hs.2] at hatom
    obtain ⟨v, hv, ht⟩ :=
      (discreteEventAt_eq_some_iff_unaryAtom hs.1 hJ hl hg.1 hr x hx).mp hatom
    exact Set.mem_iUnion.mpr ⟨v, ⟨he, hv⟩, ht⟩
  · intro ha
    obtain ⟨v, ⟨he, hv⟩, ht⟩ := Set.mem_iUnion.mp ha
    have hs := hstart a he.1
    refine ⟨he, ?_⟩
    rw [← hs.2]
    exact (discreteEventAt_eq_some_iff_unaryAtom hs.1 hJ hl hg.1 hr x hx).mpr ⟨v, hv, ht⟩

/-- The no-division atom of the actual event is the unary survival through the observation depth. -/
theorem discreteEventAt_none_measure (F : LocalLimitFamily m h f) {T R : ℝ}
    (hT : T < h) (hT0 : 0 ≤ T) (hR : 0 ≤ R) :
    ∀ᶠ q in atTop, ∀ (Y : PMF ℕ) (p : ℝ), initLaw Y p = F.init q →
      ∀ (u label : Word) (hu : LegalVertex m ⌊F.scale q * h⌋₊ u)
        (hist : Set (Leaves m ⌊F.scale q * h⌋₊)),
        (fun a => a ∈ hist).FactorsThrough ((singletonFrontier hu).visible F.one_le) →
        (∀ a ∈ hist, StartsCell a u ∧ cellLabel a u = label) →
        ∀ k : ℕ, UnaryDivisionGrid (F.scale q) T R u.length k ⌊F.scale q * T⌋₊ →
          leafLaw m ⌊F.scale q * h⌋₊ Y p
              (hist ∩ {a | vertexMass a u = k} ∩
                {a | discreteEventAt a ⌊F.scale q * T⌋₊ label = none}) =
            leafLaw m ⌊F.scale q * h⌋₊ Y p (hist ∩ {a | vertexMass a u = k}) *
              ENNReal.ofReal (unarySurvivalProduct F q u.length k ⌊F.scale q * T⌋₊) := by
  filter_upwards [cell_unary_survival_exact_product F hT hT0 hR,
    F.tendsto_scale.eventually (eventually_gt_atTop 0)] with
    q hrow hN Y p hY u label hu hist hvis hstart k hg
  rw [← hrow Y p hY u hu hist hvis (fun a ha => (hstart a ha).1.1) k _ hg]
  congr 1
  ext a
  refine and_congr_right fun ha => ?_
  have hs := hstart a ha.1
  rw [← hs.2]
  exact discreteEventAt_eq_none_iff_unaryFrom hs.1 hg.1
    (Nat.floor_mono (mul_le_mul_of_nonneg_left hT.le hN.le))

private theorem mass_eq_of_start_block_eq {m H : ℕ} (hm : 1 ≤ m)
    {a b : Leaves m H} {u v : Word} (hu : LegalVertex m H u) (hv : LegalVertex m H v)
    (hus : u <:+ v) (he : vertexBlock hm a hu = vertexBlock hm b hu) :
    vertexMass a v = vertexMass b v := by
  rw [vertexMass_eq_blockRoot hm a hv, vertexMass_eq_blockRoot hm b hv]
  congr 1
  funext z
  obtain ⟨w, hw⟩ := vertexLeafSlot_of_suffix hm hu hv hus z
  change a (vertexLeafSlot hm hv z) = b (vertexLeafSlot hm hv z)
  rw [← hw]
  exact congrFun he w

/-- The observable next-event test is determined by the leaves below the actual cell start
when its label and starting vertex have been fixed. -/
theorem discreteEventAt_eq_of_start_block_eq {m H : ℕ} (hm : 1 ≤ m)
    {a b : Leaves m H} (J : ℕ) {u label : Word}
    (ha : StartsCell a u) (hb : StartsCell b u)
    (hla : cellLabel a u = label) (hlb : cellLabel b u = label)
    (he : vertexBlock hm a ⟨ha.1.1, ha.1.2.1⟩ = vertexBlock hm b ⟨ha.1.1, ha.1.2.1⟩) :
    discreteEventAt a J label = discreteEventAt b J label := by
  classical
  let hu : LegalVertex m H u := ⟨ha.1.1, ha.1.2.1⟩
  have hmasses (v : Word) (hv : LegalVertex m H v) (hs : u <:+ v) :
      vertexMass a v = vertexMass b v :=
    mass_eq_of_start_block_eq hm hu hv hs he
  have hred (v : Word) (hs : u <:+ v) : Red a v ↔ Red b v := by
    have go (c d : Leaves m H) (hud : Red d u)
        (hmass : ∀ v, LegalVertex m H v → u <:+ v → vertexMass c v = vertexMass d v)
        (hvc : Red c v) : Red d v := by
      refine ⟨hvc.1, hvc.2.1, fun w hw => ?_⟩
      rcases List.suffix_or_suffix_of_suffix hs hw with h1 | h2
      · have hw' : LegalVertex m H w := ⟨hw.sublist.length_le.trans hvc.1,
          fun i hi => hvc.2.1 i (hw.sublist.subset hi)⟩
        rw [← hmass w hw' h1]
        exact hvc.2.2 w hw
      · exact hud.2.2 w h2
    exact ⟨go a b hb.1 hmasses, go b a ha.1 fun w hw hs => (hmasses w hw hs).symm⟩
  have hslots (v : Word) (hs : u <:+ v) : posSlots a v = posSlots b v := by
    ext i
    simp only [mem_posSlots_iff]
    rw [hred _ (hs.trans (List.suffix_cons i v))]
  have hpath (v : Word) : UnaryPathFrom a u v ↔ UnaryPathFrom b u v := by
    unfold UnaryPathFrom
    refine and_congr_right fun hs => and_congr (hred v hs) ?_
    apply forall_congr'
    intro w
    apply imp_congr_right
    intro hw
    rw [hslots w hw]
  have hbranch (v : Word) : CellBranch a label v ↔ CellBranch b label v := by
    have go (c d : Leaves m H) (hsc : StartsCell c u) (hsd : StartsCell d u)
        (hc : cellLabel c u = label) (hd : cellLabel d u = label)
        (hp : UnaryPathFrom c u v → UnaryPathFrom d u v)
        (hs : u <:+ v → posSlots c v = posSlots d v) (h : CellBranch c label v) :
        CellBranch d label v := by
      have hpc := (unaryPathFrom_iff_cellLabel hsc).mpr ⟨h.1, h.2.1.trans hc.symm⟩
      have hpd := (unaryPathFrom_iff_cellLabel hsd).mp (hp hpc)
      exact ⟨hpd.1, hpd.2.trans hd, hs hpc.1 ▸ h.2.2⟩
    exact ⟨go a b ha hb hla hlb (hpath v).mp (hslots v),
      go b a hb ha hlb hla (hpath v).mpr fun hs => (hslots v hs).symm⟩
  by_cases h : ∃ v, CellBranch a label v ∧ v.length < J
  · obtain ⟨v, hv, hj⟩ := h
    rw [discreteEventAt_of_branch hv hj, discreteEventAt_of_branch ((hbranch v).mp hv) hj]
    congr 2
    have hsu := ((unaryPathFrom_iff_cellLabel ha).mpr ⟨hv.1, hv.2.1.trans hla.symm⟩).1
    let L (s : Finset ℕ) (c : Leaves m H) := List.ofFn fun t : Fin s.card =>
      vertexMass c ((s.orderIsoOfFin rfl t).val :: v)
    change L (posSlots a v) a = L (posSlots b v) b
    rw [← hslots v hsu]
    apply congrArg List.ofFn
    funext t
    let i := ((posSlots a v).orderIsoOfFin rfl t).val
    have hi : Red a (i :: v) := (mem_posSlots_iff.mp
      ((posSlots a v).orderIsoOfFin rfl t).property).2
    exact hmasses _ ⟨hi.1, hi.2.1⟩ (hsu.trans (List.suffix_cons i v))
  · have h' : ¬∃ v, CellBranch b label v ∧ v.length < J :=
      fun ⟨v, hv, hj⟩ => h ⟨v, (hbranch v).mpr hv, hj⟩
    rw [discreteEventAt, dite_eq_right h, discreteEventAt, dite_eq_right h']

private theorem cond_congr_discrete_event {m H : ℕ} (μ : Measure (Leaves m H))
    {E A B : Set (Leaves m H)} (h : ∀ a ∈ E, a ∈ A ↔ a ∈ B) :
    cond μ E A = cond μ E B := by
  have he : E ∩ A = E ∩ B := by
    ext a
    exact and_congr_right fun ha => h a ha
  rw [cond_apply' (Set.to_countable A).measurableSet, cond_apply' (Set.to_countable B).measurableSet, he]

/-- The next events in one actual frontier slice factor into their conditional marginals. -/
theorem cond_discreteEventAt_row {m H : ℕ} {ι : Type*} [Fintype ι]
    (F : LeafFrontier m H ι) (hm : 1 ≤ m) (Y : PMF ℕ) (p : ℝ)
    (J : ℕ) (history : Set (Leaves m H)) (mass : ι → ℕ) (label : ι → Word)
    (D : ι → Set (Option (ℕ × List ℕ)))
    (hvis : (fun a => a ∈ history).FactorsThrough (F.visible hm))
    (hstart : ∀ a ∈ history, ∀ i, StartsCell a (F.word i) ∧ cellLabel a (F.word i) = label i) :
    let E := history ∩ {a | ∀ i, vertexMass a (F.word i) = mass i}
    let μ := leafLaw m H Y p
    μ E ≠ 0 →
    cond μ E {a | ∀ i, discreteEventAt a J (label i) ∈ D i} =
      ∏ i, cond μ E {a | discreteEventAt a J (label i) ∈ D i} := by
  classical
  dsimp only
  intro hne
  let E := history ∩ {a | ∀ i, vertexMass a (F.word i) = mass i}
  let μ := leafLaw m H Y p
  let block (i : ι) (x : E) := vertexBlock hm x.val (F.legal i)
  let obs (i : ι) (x : E) := discreteEventAt x.val J (label i)
  have hobs (i : ι) : (obs i).FactorsThrough (block i) := by
    intro a b hab
    obtain ⟨ha, hla⟩ := hstart a.val a.property.1 i
    obtain ⟨hb, hlb⟩ := hstart b.val b.property.1 i
    exact discreteEventAt_eq_of_start_block_eq hm J ha hb hla hlb hab
  let read (i : ι) := Function.extend (block i) (obs i) (fun _ => none)
  have hread (a : Leaves m H) (ha : a ∈ E) (i : ι) :
      read i (vertexBlock hm a (F.legal i)) = discreteEventAt a J (label i) :=
    (hobs i).extend_apply _ ⟨a, ha⟩
  let C (i : ι) := read i ⁻¹' D i
  let K (i : ι) := cond (F.blockLaw Y p i) {b | treeRoot m (F.height i) b = mass i}
  have hF (B : (i : ι) → Set (LeafArray m (F.height i))) :
      cond μ E {a | ∀ i, vertexBlock hm a (F.legal i) ∈ B i} = ∏ i, K i (B i) :=
    F.cond_blocks hm Y p mass history hvis hne B (fun _ => (Set.to_countable _).measurableSet)
  have huniv : ∏ i, K i Set.univ = 1 := by
    rw [← hF (fun _ => Set.univ)]
    have := cond_isProbabilityMeasure hne
    simp
  have hK (i : ι) : K i Set.univ = 1 := by
    by_contra h
    have h0 : K i Set.univ = 0 := by
      let : IsZeroOrProbabilityMeasure (K i) := inferInstanceAs (IsZeroOrProbabilityMeasure (cond _ _))
      rcases eq_zero_or_isProbabilityMeasure (K i) with hz | hp
      · simp [hz]
      · exact (h (measure_univ (μ := K i))).elim
    have hi := Finset.prod_eq_zero (f := fun j => K j Set.univ) (Finset.mem_univ i) h0
    rw [huniv] at hi
    exact one_ne_zero hi
  have htest : cond μ E {a | ∀ i, discreteEventAt a J (label i) ∈ D i} =
      cond μ E {a | ∀ i, vertexBlock hm a (F.legal i) ∈ C i} := by
    apply cond_congr_discrete_event
    intro a ha
    change (∀ i, _) ↔ ∀ i, read i (vertexBlock hm a (F.legal i)) ∈ D i
    simp_rw [hread a ha]
  rw [htest, hF C]
  apply Finset.prod_congr rfl
  intro i _
  let B (j : ι) : Set (LeafArray m (F.height j)) :=
    if e : j = i then e.symm ▸ C i else Set.univ
  have hsingle : cond μ E {a | discreteEventAt a J (label i) ∈ D i} =
      cond μ E {a | ∀ j, vertexBlock hm a (F.legal j) ∈ B j} := by
    apply cond_congr_discrete_event
    intro a ha
    constructor
    · intro hd j
      by_cases e : j = i
      · subst j
        simpa [B, C, hread a ha i] using hd
      · simp [B, e]
    · intro hd
      simpa [B, C, hread a ha i] using hd i
  rw [hsingle, hF B, Finset.prod_eq_single i]
  · simp [B]
  · intro j _ hj
    simpa [B, hj] using hK j
  · simp

private def outsideFrontier {m H : ℕ} {ι : Type*} (F : LeafFrontier m H ι) (v : Word) : Prop :=
  ∀ i, F.word i <:+ v → F.word i = v

private theorem outsideFrontier_of_no_prefix {m H : ℕ} {ι : Type*} {F : LeafFrontier m H ι}
    {v : Word} (hv : ∀ i, ¬F.word i <:+ v) (j : ℕ) : outsideFrontier F (j :: v) :=
  fun i hi => (List.suffix_cons_iff.mp hi).resolve_right (hv i)

private theorem no_prefix_of_outside_cons {m H : ℕ} {ι : Type*} {F : LeafFrontier m H ι}
    {v : Word} {j : ℕ} (hv : outsideFrontier F (j :: v)) : ∀ i, ¬F.word i <:+ v := by
  intro i hi
  have he := hv i (hi.trans (List.suffix_cons j v))
  have hlen := hi.sublist.length_le
  rw [he, List.length_cons] at hlen
  omega

private theorem red_iff_of_outside_visible {m H : ℕ} {ι : Type*} {F : LeafFrontier m H ι}
    (hm : 1 ≤ m) {a b : Leaves m H} (hab : F.visible hm a = F.visible hm b)
    {v : Word} (hv : outsideFrontier F v) : Red a v ↔ Red b v := by
  have transfer (c d : Leaves m H) (hcd : F.visible hm c = F.visible hm d)
      (hc : Red c v) : Red d v := by
    refine ⟨hc.1, hc.2.1, fun w hw => ?_⟩
    have hw' : LegalVertex m H w := ⟨hw.sublist.length_le.trans hc.1,
      fun i hi => hc.2.1 i (hw.sublist.subset hi)⟩
    have hout : outsideFrontier F w := fun i hi => hi.eq_of_length (by
      have he := hv i (hi.trans hw)
      rw [he]
      exact le_antisymm (he ▸ hi.sublist.length_le) hw.sublist.length_le)
    have he : vertexMass c w = vertexMass d w := F.mass_factors_through_visible hm hw' hout hcd
    exact he ▸ hc.2.2 w hw
  exact ⟨transfer a b hab, transfer b a hab.symm⟩

private theorem slots_eq_of_no_prefix_visible {m H : ℕ} {ι : Type*}
    {F : LeafFrontier m H ι} (hm : 1 ≤ m) {a b : Leaves m H}
    (hab : F.visible hm a = F.visible hm b) {v : Word}
    (hv : ∀ i, ¬F.word i <:+ v) : posSlots a v = posSlots b v := by
  ext i
  simp only [mem_posSlots_iff, red_iff_of_outside_visible hm hab (outsideFrontier_of_no_prefix hv i)]

private theorem label_eq_of_outside_visible {m H : ℕ} {ι : Type*}
    {F : LeafFrontier m H ι} (hm : 1 ≤ m) {a b : Leaves m H}
    (hab : F.visible hm a = F.visible hm b) :
    ∀ v : Word, outsideFrontier F v → cellLabel a v = cellLabel b v := by
  intro v
  induction v with
  | nil => intro _; rfl
  | cons j v ih =>
    intro hv
    have hout := no_prefix_of_outside_cons hv
    rw [cellLabel, cellLabel, slots_eq_of_no_prefix_visible hm hab hout,
      ih (fun i h => (hout i h).elim)]

private theorem starts_iff_of_outside_visible {m H : ℕ} {ι : Type*}
    {F : LeafFrontier m H ι} (hm : 1 ≤ m) {a b : Leaves m H}
    (hab : F.visible hm a = F.visible hm b) {v : Word} (hv : outsideFrontier F v) :
    StartsCell a v ↔ StartsCell b v := by
  unfold StartsCell
  rw [red_iff_of_outside_visible hm hab hv]
  cases v with
  | nil => simp
  | cons j v =>
    rw [List.tail_cons, slots_eq_of_no_prefix_visible hm hab (no_prefix_of_outside_cons hv)]

private theorem start_label_length_lt_of_strict_suffix {m H : ℕ} {a : Leaves m H}
    {u v : Word} (hv : StartsCell a v) (hs : u <:+ v) (hne : u ≠ v) :
    (cellLabel a u).length < (cellLabel a v).length := by
  cases v with
  | nil => exact (hne (List.suffix_nil.mp hs)).elim
  | cons i v =>
    have ht := (List.suffix_cons_iff.mp hs).resolve_left hne
    have hle := cellLabel_length_mono (a := a) ht
    have hb : 2 ≤ (posSlots a v).card := hv.2.resolve_left (List.cons_ne_nil _ _)
    simpa [cellLabel, hb] using Nat.lt_succ_of_le hle

private theorem birth_eq_of_generation_visible {m H : ℕ} {ι : Type*}
    {F : LeafFrontier m H ι} (hm : 1 ≤ m) {a b : Leaves m H}
    (hab : F.visible hm a = F.visible hm b) {g J : ℕ}
    (ha : ∀ i, (cellLabel a (F.word i)).length = g)
    (hb : ∀ i, (cellLabel b (F.word i)).length = g)
    {label : Word} (hl : label.length ≤ g) : discreteBirthAt a J label = discreteBirthAt b J label := by
  classical
  have hout (c : Leaves m H) (hc : ∀ i, (cellLabel c (F.word i)).length = g)
      (v : Word) (hv : StartsCell c v) (hlv : cellLabel c v = label) :
      outsideFrontier F v := by
    intro i hi
    by_contra hn
    have hh := start_label_length_lt_of_strict_suffix hv hi hn
    rw [hc i, hlv] at hh
    omega
  have hwit (v : Word) : (StartsCell a v ∧ cellLabel a v = label ∧ v.length ≤ J) ↔
      StartsCell b v ∧ cellLabel b v = label ∧ v.length ≤ J := by
    constructor
    · rintro ⟨hv, hlv, hj⟩
      have ho := hout a ha v hv hlv
      exact ⟨(starts_iff_of_outside_visible hm hab ho).mp hv,
        (label_eq_of_outside_visible hm hab v ho).symm.trans hlv, hj⟩
    · rintro ⟨hv, hlv, hj⟩
      have ho := hout b hb v hv hlv
      exact ⟨(starts_iff_of_outside_visible hm hab ho).mpr hv,
        (label_eq_of_outside_visible hm hab v ho).trans hlv, hj⟩
  by_cases h : ∃ v, StartsCell a v ∧ cellLabel a v = label ∧ v.length ≤ J
  · obtain ⟨v, hv, hlv, hj⟩ := h
    obtain ⟨hv', hlv', hj'⟩ := (hwit v).mp ⟨hv, hlv, hj⟩
    have h1 := discreteBirthAt_of_start hv hj
    have h2 := discreteBirthAt_of_start hv' hj'
    rw [hlv] at h1
    rw [hlv'] at h2
    have hmass : vertexMass a v = vertexMass b v :=
      F.mass_factors_through_visible hm ⟨hv.1.1, hv.1.2.1⟩ (hout a ha v hv hlv) hab
    rw [h1, h2, hmass]
  · have h' : ¬∃ v, StartsCell b v ∧ cellLabel b v = label ∧ v.length ≤ J :=
      fun ⟨v, hv⟩ => h ⟨v, (hwit v).mpr hv⟩
    rw [discreteBirthAt, dite_eq_right h, discreteBirthAt, dite_eq_right h']

private theorem event_eq_of_generation_visible {m H : ℕ} {ι : Type*}
    {F : LeafFrontier m H ι} (hm : 1 ≤ m) {a b : Leaves m H}
    (hab : F.visible hm a = F.visible hm b) {g J : ℕ}
    (ha : ∀ i, (cellLabel a (F.word i)).length = g)
    (hb : ∀ i, (cellLabel b (F.word i)).length = g)
    {label : Word} (hl : label.length < g) : discreteEventAt a J label = discreteEventAt b J label := by
  classical
  have hout (c : Leaves m H) (hc : ∀ i, (cellLabel c (F.word i)).length = g)
      (v : Word) (hv : CellBranch c label v) : ∀ i, ¬F.word i <:+ v := by
    intro i hi
    have hh := cellLabel_length_mono (a := c) hi
    rw [hc i, hv.2.1] at hh
    omega
  have hwit (v : Word) : CellBranch a label v ↔ CellBranch b label v := by
    by_cases he : ∀ i, ¬F.word i <:+ v
    · have hvo : outsideFrontier F v := fun i hi => (he i hi).elim
      unfold CellBranch
      rw [red_iff_of_outside_visible hm hab hvo, label_eq_of_outside_visible hm hab v hvo,
        slots_eq_of_no_prefix_visible hm hab he]
    · exact ⟨fun h => (he (hout a ha v h)).elim, fun h => (he (hout b hb v h)).elim⟩
  by_cases h : ∃ v, CellBranch a label v ∧ v.length < J
  · obtain ⟨v, hv, hj⟩ := h
    rw [discreteEventAt_of_branch hv hj, discreteEventAt_of_branch ((hwit v).mp hv) hj]
    congr 2
    have ho := hout a ha v hv
    let L (s : Finset ℕ) (c : Leaves m H) := List.ofFn fun t : Fin s.card =>
      vertexMass c ((s.orderIsoOfFin rfl t).val :: v)
    change L (posSlots a v) a = L (posSlots b v) b
    rw [← slots_eq_of_no_prefix_visible hm hab ho]
    apply congrArg List.ofFn
    funext t
    let i := ((posSlots a v).orderIsoOfFin rfl t).val
    have hi : Red a (i :: v) := (mem_posSlots_iff.mp
      ((posSlots a v).orderIsoOfFin rfl t).property).2
    exact F.mass_factors_through_visible hm ⟨hi.1, hi.2.1⟩ (outsideFrontier_of_no_prefix ho i) hab
  · have h' : ¬∃ v, CellBranch b label v ∧ v.length < J :=
      fun ⟨v, hv, hj⟩ => h ⟨v, (hwit v).mpr hv, hj⟩
    rw [discreteEventAt, dite_eq_right h, discreteEventAt, dite_eq_right h']

/-- On a slice fixing the already determined labels at the current starts, the preceding
truncated trace is measurable from the information visible at the frontier. -/
theorem discreteTracePrefix_with_starts_factorsThrough {m H : ℕ} {ι : Type*}
    (F : LeafFrontier m H ι) (hm : 1 ≤ m) (J k g : ℕ)
    (birth : Word → Option (ℕ × ℕ)) (event : Word → Option (ℕ × List ℕ))
    (label : ι → Word) (hlabel : ∀ i, (label i).length = g) :
    (fun a => a ∈ discreteTracePrefix J k birth event g ∩
      {a | ∀ i, StartsCell a (F.word i) ∧ cellLabel a (F.word i) = label i}).FactorsThrough
      (F.visible hm) := by
  intro a b hab
  apply propext
  have transfer (c d : Leaves m H) (hcd : F.visible hm c = F.visible hm d)
      (hc : c ∈ discreteTracePrefix J k birth event g ∩
        {a | ∀ i, StartsCell a (F.word i) ∧ cellLabel a (F.word i) = label i}) :
      d ∈ discreteTracePrefix J k birth event g ∩
        {a | ∀ i, StartsCell a (F.word i) ∧ cellLabel a (F.word i) = label i} := by
    have hF (i : ι) : outsideFrontier F (F.word i) :=
      fun j h => by by_contra hn; exact F.incomparable (fun e => hn (congrArg F.word e)) h
    have hd (i : ι) : StartsCell d (F.word i) ∧ cellLabel d (F.word i) = label i :=
      ⟨(starts_iff_of_outside_visible hm hcd (hF i)).mp (hc.2 i).1,
        (label_eq_of_outside_visible hm hcd _ (hF i)).symm.trans (hc.2 i).2⟩
    have hlenC (i : ι) : (cellLabel c (F.word i)).length = g := by rw [(hc.2 i).2, hlabel]
    have hlenD (i : ι) : (cellLabel d (F.word i)).length = g := by rw [(hd i).2, hlabel]
    exact ⟨⟨(F.root_factors_through_visible hm hcd).symm.trans hc.1.1,
      fun u hu => (birth_eq_of_generation_visible hm hcd hlenC hlenD hu).symm.trans (hc.1.2.1 u hu),
      fun u hu hb => (event_eq_of_generation_visible hm hcd hlenC hlenD hu).symm.trans
        (hc.1.2.2 u hu hb)⟩, hd⟩
  exact ⟨transfer a b hab, transfer b a hab.symm⟩

private theorem LeafFrontier.visible_eq_of_singleton {m H : ℕ} {ι : Type*}
    (F : LeafFrontier m H ι) (hm : 1 ≤ m) (i : ι) {a b : Leaves m H}
    (hi : (singletonFrontier (F.legal i)).visible hm a =
      (singletonFrontier (F.legal i)).visible hm b) :
    F.visible hm a = F.visible hm b := by
  apply Prod.ext
  · funext j
    exact (singletonFrontier (F.legal i)).mass_factors_through_visible hm (F.legal j)
      (fun _ h => by
        by_cases e : i = j
        · exact congrArg F.word e
        · exact (F.incomparable e h).elim) hi
  · funext s
    have hs : s.val ∉ Set.range ((singletonFrontier (F.legal i)).blockSlots hm) := by
      rintro ⟨⟨_, w⟩, hw⟩
      exact s.property ⟨⟨i, w⟩, hw⟩
    let t : (singletonFrontier (F.legal i)).Exterior hm := ⟨s.val, hs⟩
    have ht := congrArg (fun x => x.2 t) hi
    simpa [LeafFrontier.visible, LeafFrontier.split_exterior, t] using ht

/-- The scalar grid weight for an observed discrete event. -/
def discreteEventWeight (F : LocalLimitFamily m h f) (q : ℕ) (T : ℝ)
    (birth : ℕ × ℕ) : Option (ℕ × List ℕ) → ℝ≥0∞
  | none => ENNReal.ofReal (unarySurvivalProduct F q birth.1 birth.2 ⌊F.scale q * T⌋₊)
  | some (l, a) =>
      ENNReal.ofReal (unarySurvivalProduct F q birth.1 birth.2 l) *
        divisionKernel F q l (birth.2 + l - birth.1) (orderedDivisionAtom m a.get)

/-- The domain of the one-event formulas over the bounded mass grid. -/
def DiscreteEventOnGrid (N T R : ℝ) (p : ℕ × ℕ) : Option (ℕ × List ℕ) → Prop
  | none => UnaryDivisionGrid N T R p.1 p.2 ⌊N * T⌋₊
  | some (l, a) => UnaryDivisionGrid N T R p.1 p.2 l ∧ l < ⌊N * T⌋₊ ∧
      2 ≤ a.length ∧ ∀ i, 0 < a.get i

private theorem discreteBirthAt_find_start {m H : ℕ} {a : Leaves m H} {J : ℕ}
    {u : Word} {p : ℕ × ℕ} (h : discreteBirthAt a J u = some p) :
    ∃ w, StartsCell a w ∧ cellLabel a w = u ∧ w.length ≤ J ∧
      (w.length, vertexMass a w) = p := by
  unfold discreteBirthAt at h
  split_ifs at h with h'
  exact ⟨h'.choose, h'.choose_spec.1, h'.choose_spec.2.1, h'.choose_spec.2.2, Option.some.inj h⟩

/-- The actual prefix law advances by multiplying the per-cell next-event kernels. The
physical locations of the current starts are summed out. -/
theorem discreteTracePrefix_succ_measure (F : LocalLimitFamily m h f) {T R : ℝ}
    (hT : T < h) (hT0 : 0 ≤ T) (hR : 0 ≤ R) :
    ∀ᶠ q in atTop, ∀ (Y : PMF ℕ) (p : ℝ), initLaw Y p = F.init q →
      ∀ (k g : ℕ) (birth : Word → Option (ℕ × ℕ)) (event : Word → Option (ℕ × List ℕ))
        (S : Finset Word),
        (∀ i u, birth (i :: u) = (birth u).bind fun _ =>
          (event u).bind fun e => e.2[i]?.map fun y => (e.1 + 1, y)) →
        (∀ u, u ∈ S ↔ u.length = g ∧ (birth u).isSome) →
        (∀ u ∈ S, DiscreteEventOnGrid (F.scale q) T R ((birth u).getD (0, 0)) (event u)) →
        let μ := leafLaw m ⌊F.scale q * h⌋₊ Y p
        let J := ⌊F.scale q * T⌋₊
        μ (discreteTracePrefix J k birth event (g + 1)) =
          μ (discreteTracePrefix J k birth event g) *
            ∏ u ∈ S, discreteEventWeight F q T ((birth u).getD (0, 0)) (event u) := by
  classical
  filter_upwards [discreteEventAt_none_measure F hT hT0 hR,
    discreteEventAt_orderedAtom_measure F hT hT0 hR] with
    q hnone hsome Y p hY k g birth event S hstep hS hgrid
  let H := ⌊F.scale q * h⌋₊
  let μ := leafLaw m H Y p
  let J := ⌊F.scale q * T⌋₊
  let A := discreteTracePrefix (m := m) (H := H) J k birth event g
  let C := {a : Leaves m H | ∀ i : S, discreteEventAt a J i.val = event i.val}
  let E (w : S → Word) :=
    A ∩ {a | ∀ i : S, StartsCell a (w i) ∧ cellLabel a (w i) = i.val}
  let b (i : S) := (birth i.val).getD (0, 0)
  let P := ∏ i : S, discreteEventWeight F q T (b i) (event i.val)
  have hlen (i : S) : i.val.length = g := ((hS i.val).mp i.property).1
  have hex (a : Leaves m H) (ha : a ∈ A) (i : S) :
      ∃ w, StartsCell a w ∧ cellLabel a w = i.val ∧ w.length ≤ J ∧
        (w.length, vertexMass a w) = b i := by
    have his := ((hS i.val).mp i.property).2
    have he := ha.2.1 i.val (hlen i).le
    cases hb : birth i.val with
    | none => simp [hb] at his
    | some x =>
      rw [hb] at he
      simpa [b, hb] using discreteBirthAt_find_start he
  have hcover : (⋃ w : S → Word, E w) = A := by
    ext a
    constructor
    · intro ha
      obtain ⟨w, hw⟩ := Set.mem_iUnion.mp ha
      exact hw.1
    · intro ha
      choose w hw using hex a ha
      exact Set.mem_iUnion.mpr ⟨w, ha, fun i => ⟨(hw i).1, (hw i).2.1⟩⟩
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro v w hne
    apply Set.disjoint_left.mpr
    intro a ha hb
    exact hne (funext fun i =>
      cellLabel_unique_start (ha.2 i).1 (hb.2 i).1 ((ha.2 i).2.trans (hb.2 i).2.symm))
  have hnext : discreteTracePrefix (m := m) (H := H) J k birth event (g + 1) = A ∩ C := by
    rw [discreteTracePrefix_succ _ _ _ _ hstep]
    ext a
    refine and_congr_right fun _ => ?_
    exact ⟨fun h i => h i.val (hlen i) ((hS i.val).mp i.property).2,
      fun h u hu hb => h ⟨u, (hS u).mpr ⟨hu, hb⟩⟩⟩
  have hrow (w : S → Word) : μ (E w ∩ C) = μ (E w) * P := by
    by_cases hzero : μ (E w) = 0
    · rw [hzero, zero_mul]
      exact measure_mono_null Set.inter_subset_left hzero
    · obtain ⟨a, ha⟩ := nonempty_of_measure_ne_zero hzero
      let FF : LeafFrontier m H S :=
        { word := w
          legal := fun i => ⟨(ha.2 i).1.1.1, (ha.2 i).1.1.2.1⟩
          incomparable := by
            intro i j hij hs
            by_cases he : w i = w j
            · exact hij (Subtype.ext ((ha.2 i).2.symm.trans (he ▸ (ha.2 j).2)))
            · have hh := start_label_length_lt_of_strict_suffix (ha.2 j).1 hs he
              rw [(ha.2 i).2, (ha.2 j).2, hlen i, hlen j] at hh
              exact (lt_irrefl _ hh) }
      have hdim (a : Leaves m H) (ha : a ∈ E w) (i : S) :
          ((w i).length, vertexMass a (w i)) = b i := by
        obtain ⟨v, hv, hvlabel, _, he⟩ := hex a ha.1 i
        have hwi := cellLabel_unique_start (ha.2 i).1 hv ((ha.2 i).2.trans hvlabel.symm)
        rwa [← hwi] at he
      have hvis : (fun a => a ∈ E w).FactorsThrough (FF.visible F.one_le) :=
        discreteTracePrefix_with_starts_factorsThrough FF F.one_le J k g birth event Subtype.val hlen
      have hmass : E w ∩ {a | ∀ i : S, vertexMass a (FF.word i) = (b i).2} = E w :=
        Set.inter_eq_left.mpr fun a ha i => congrArg Prod.snd (hdim a ha i)
      have hcond := cond_discreteEventAt_row FF F.one_le Y p J (E w) (fun i => (b i).2)
        Subtype.val (fun i => {event i.val}) hvis (fun a ha => ha.2) (by rwa [hmass])
      simp only [hmass, Set.mem_singleton_iff] at hcond
      have hread (i : S) :
          μ (E w ∩ {a | discreteEventAt a J i.val = event i.val}) =
            μ (E w) * discreteEventWeight F q T (b i) (event i.val) := by
        have hv : (fun a => a ∈ E w).FactorsThrough ((singletonFrontier (FF.legal i)).visible F.one_le) :=
          fun a' b' he => hvis (FF.visible_eq_of_singleton F.one_le i he)
        have hi : (FF.word i).length = (b i).1 := congrArg Prod.fst (hdim a ha i)
        have hs : ∀ a ∈ E w, StartsCell a (FF.word i) ∧ cellLabel a (FF.word i) = i.val :=
          fun a ha => ha.2 i
        have hh : E w ∩ {a | vertexMass a (FF.word i) = (b i).2} = E w :=
          Set.inter_eq_left.mpr fun a ha => congrArg Prod.snd (hdim a ha i)
        have hg := hgrid i.val i.property
        cases he : event i.val with
        | none =>
          rw [he] at hg
          have hgg : UnaryDivisionGrid (F.scale q) T R (FF.word i).length (b i).2 J := by
            rw [hi]
            exact hg
          have hh' := hnone Y p hY (FF.word i) i.val (FF.legal i) (E w) hv hs (b i).2 hgg
          rw [hh] at hh'
          rw [discreteEventWeight]
          simpa only [hi] using hh'
        | some v =>
          obtain ⟨l, d⟩ := v
          rw [he] at hg
          obtain ⟨hg, hlt, hr, hd⟩ := hg
          have hgg : UnaryDivisionGrid (F.scale q) T R (FF.word i).length (b i).2 l := by
            rw [hi]
            exact hg
          have hh' := hsome Y p hY (FF.word i) i.val (FF.legal i) (E w) hv hs (b i).2 l
            hgg hlt hr d.get hd
          rw [hh, List.ofFn_get] at hh'
          rw [discreteEventWeight]
          simpa only [hi] using hh'
      have heach (i : S) : cond μ (E w) {a | discreteEventAt a J i.val = event i.val} =
          discreteEventWeight F q T (b i) (event i.val) := by
        rw [cond_apply' (Set.to_countable _).measurableSet, hread i, ← mul_assoc,
          ENNReal.inv_mul_cancel hzero (measure_ne_top _ _), one_mul]
      change cond μ (E w) C =
        ∏ i : S, cond μ (E w) {a | discreteEventAt a J i.val = event i.val} at hcond
      simp_rw [heach] at hcond
      exact measure_inter_eq_mul_cond_finite μ (Set.to_countable C).measurableSet P hcond
  have hdisj' : Pairwise (Function.onFun Disjoint fun w => E w ∩ C) :=
    fun _ _ hw => (hdisj hw).mono Set.inter_subset_left Set.inter_subset_left
  change μ (discreteTracePrefix J k birth event (g + 1)) = μ A * _
  rw [hnext, ← hcover, Set.iUnion_inter,
    measure_iUnion hdisj' (fun _ => (Set.to_countable _).measurableSet),
    measure_iUnion hdisj (fun _ => (Set.to_countable _).measurableSet)]
  simp_rw [hrow, ENNReal.tsum_mul_right]
  congr 1
  unfold P
  rw [Finset.univ_eq_attach]
  exact Finset.prod_attach S (fun u : Word =>
    discreteEventWeight F q T ((birth u).getD (0, 0)) (event u))

private theorem cellLabel_length_le_word {m H : ℕ} (a : Leaves m H) (u : Word) :
    (cellLabel a u).length ≤ u.length := by
  induction u with
  | nil => simp [cellLabel]
  | cons i u ih =>
    rw [cellLabel]
    split_ifs <;> simp only [List.length_cons] <;> omega

private theorem discreteBirthAt_eq_none_of_length {m H : ℕ} (a : Leaves m H) {J : ℕ}
    {u : Word} (hu : J < u.length) : discreteBirthAt a J u = none := by
  classical
  unfold discreteBirthAt
  split_ifs with he
  · obtain ⟨v, _, hl, hj⟩ := he
    have h := cellLabel_length_le_word a v
    rw [hl] at h
    omega
  · rfl

private theorem discreteBirthAt_root {m H : ℕ} (a : Leaves m H) (J : ℕ)
    (h : 0 < vertexMass a []) : discreteBirthAt a J [] = some (0, vertexMass a []) := by
  have hred : Red a [] := by
    refine ⟨by simp, by simp, fun v hv => ?_⟩
    simpa [List.suffix_nil.mp hv] using h
  exact discreteBirthAt_of_start ⟨hred, Or.inl rfl⟩ (by simp)

/-- The full discrete trace, conditioned on a positive root mass, has the product of
its per-cell weights. All realized integers are observed through the fixed depth cutoff. -/
theorem discrete_trace_measure (F : LocalLimitFamily m h f) {T R : ℝ}
    (hT : T < h) (hT0 : 0 ≤ T) (hR : 0 ≤ R) :
    ∀ᶠ q in atTop, ∀ (Y : PMF ℕ) (p : ℝ), initLaw Y p = F.init q →
      ∀ (k : ℕ), 0 < k →
      ∀ (birth : Word → Option (ℕ × ℕ)) (event : Word → Option (ℕ × List ℕ))
        (S : Finset Word),
        birth [] = some (0, k) →
        (∀ i u, birth (i :: u) = (birth u).bind fun _ =>
          (event u).bind fun e => e.2[i]?.map fun y => (e.1 + 1, y)) →
        (∀ u, u ∈ S ↔ (birth u).isSome) →
        (∀ u ∈ S, u.length ≤ ⌊F.scale q * T⌋₊) →
        (∀ u ∈ S, DiscreteEventOnGrid (F.scale q) T R ((birth u).getD (0, 0)) (event u)) →
        let H := ⌊F.scale q * h⌋₊
        let J := ⌊F.scale q * T⌋₊
        leafLaw m H Y p {a | vertexMass a [] = k} ≠ 0 →
        rootConditioned m H Y p k {a | discreteBirthAt a J = birth ∧
          ∀ u, (birth u).isSome → discreteEventAt a J u = event u} =
            ∏ u ∈ S, discreteEventWeight F q T ((birth u).getD (0, 0)) (event u) := by
  classical
  filter_upwards [discreteTracePrefix_succ_measure F hT hT0 hR] with
    q hrow Y p hY k hk birth event S hroot hstep hS hSbound hgrid H J hne
  let μ := leafLaw m H Y p
  let A : Set (Leaves m H) := {a | vertexMass a [] = k}
  let E (g : ℕ) := discreteTracePrefix (m := m) (H := H) J k birth event g
  let P (u : Word) := discreteEventWeight F q T ((birth u).getD (0, 0)) (event u)
  have hbase : E 0 = A := by
    ext a
    constructor
    · exact fun ha => ha.1
    · intro ha
      have he : vertexMass a [] = k := ha
      have hp : 0 < vertexMass a [] := he.symm ▸ hk
      refine ⟨ha, fun u hu => ?_, fun _ hh => (Nat.not_lt_zero _ hh).elim⟩
      have hu' : u = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hu)
      subst u
      rw [discreteBirthAt_root a J hp, he, hroot]
  have hmul (n : ℕ) : μ (E n) =
      μ A * ∏ g ∈ Finset.range n, ∏ u ∈ S.filter (fun u => u.length = g), P u := by
    induction n with
    | zero => simp [hbase]
    | succ n ih =>
      have hh := hrow Y p hY k n birth event (S.filter fun u => u.length = n) hstep
        (fun u => by rw [Finset.mem_filter, hS, and_comm])
        (fun u hu => hgrid u (Finset.mem_filter.mp hu).1)
      change μ (E (n + 1)) = μ (E n) * (∏ u ∈ S.filter (fun u => u.length = n), P u) at hh
      rw [hh, ih, Finset.prod_range_succ, mul_assoc]
  have hend : E (J + 1) = A ∩ {a | discreteBirthAt a J = birth ∧
      ∀ u, (birth u).isSome → discreteEventAt a J u = event u} := by
    ext a
    constructor
    · intro ha
      refine ⟨ha.1, funext fun u => ?_, fun u hu => ha.2.2 u (by
        have := hSbound u ((hS u).mpr hu); omega) hu⟩
      by_cases hu : u.length ≤ J + 1
      · exact ha.2.1 u hu
      · rw [discreteBirthAt_eq_none_of_length a (by omega : J < u.length)]
        cases hb : birth u with
        | none => rfl
        | some b =>
          have hmem : u ∈ S := (hS u).mpr (by simp [hb])
          exact (hu ((hSbound u hmem).trans (Nat.le_succ _))).elim
    · rintro ⟨ha, hb, he⟩
      exact ⟨ha, fun u _ => congrFun hb u, fun u _ => he u⟩
  have hprod : ∏ g ∈ Finset.range (J + 1), ∏ u ∈ S.filter (fun u => u.length = g), P u =
      ∏ u ∈ S, P u :=
    Finset.prod_fiberwise_of_maps_to (fun u hu => Finset.mem_range.mpr (by
      have := hSbound u hu; omega : u.length < J + 1)) P
  change cond μ A _ = _
  rw [cond_apply' (Set.to_countable _).measurableSet, ← hend,
    hmul (J + 1), hprod, ← mul_assoc, ENNReal.inv_mul_cancel hne (measure_ne_top _ _), one_mul]

private abbrev readTrace (N : ℝ) (birth : Word → Option (ℕ × ℕ))
    (event : Word → Option (ℕ × List ℕ)) : Cells :=
  fun u => (birth u).map fun p =>
    ⟨(p.1 : ℝ) / N, (p.2 : ℝ) / N,
      (event u).map fun e => ((e.1 + 1 : ℕ) : ℝ) / N⟩

private abbrev traceStep (birth : Word → Option (ℕ × ℕ))
    (event : Word → Option (ℕ × List ℕ)) : Prop :=
  ∀ i u, birth (i :: u) = (birth u).bind fun _ =>
    (event u).bind fun e => e.2[i]?.map fun y => (e.1 + 1, y)

private theorem readTrace_eq_iff {N : ℝ} (hN : N ≠ 0)
    {birth₁ birth₂ : Word → Option (ℕ × ℕ)} {event₁ event₂ : Word → Option (ℕ × List ℕ)}
    (h₁ : traceStep birth₁ event₁) (h₂ : traceStep birth₂ event₂) :
    readTrace N birth₁ event₁ = readTrace N birth₂ event₂ ↔
      birth₁ = birth₂ ∧ ∀ u, (birth₂ u).isSome → event₁ u = event₂ u := by
  constructor
  · intro h
    have hb : birth₁ = birth₂ := by
      funext u
      have he := congrFun h u
      unfold readTrace at he
      cases h1 : birth₁ u <;> cases h2 : birth₂ u <;> simp [h1, h2] at he ⊢
      obtain ⟨hb, hm, _⟩ := he
      exact Prod.ext (by exact_mod_cast ((div_left_inj' hN).mp hb))
        (by exact_mod_cast ((div_left_inj' hN).mp hm))
    refine ⟨hb, ?_⟩
    subst birth₁
    intro u hu
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hu
    have he := congrArg (fun c : Cells => (c u).bind Cell.division) h
    change ((readTrace N birth₂ event₁ u).bind Cell.division) =
      ((readTrace N birth₂ event₂ u).bind Cell.division) at he
    simp only [readTrace, hp, Option.map_some, Option.bind_some] at he
    cases e1 : event₁ u <;> cases e2 : event₂ u <;> simp [e1, e2] at he ⊢
    rename_i v₁ v₂
    have htime : v₁.1 = v₂.1 := by
      have hh : (v₁.1 + 1 : ℕ) = v₂.1 + 1 := by
        exact_mod_cast ((div_left_inj' hN).mp he)
      omega
    apply Prod.ext htime
    apply List.ext_getElem?
    intro i
    have hc := (h₁ i u).symm.trans (h₂ i u)
    simp only [hp, e1, e2, Option.bind_some] at hc
    cases h1 : v₁.2[i]? <;> cases h2 : v₂.2[i]? <;> simp_all
  · rintro ⟨hb, he⟩
    subst birth₁
    funext u
    cases hu : birth₂ u with
    | none => simp [readTrace, hu]
    | some p => simp [readTrace, hu, he u (by simp [hu])]

private abbrev seedEvents (F : LocalLimitFamily m h f) (T : ℝ) (k : ℕ → ℕ)
    (q : ℕ) (ω : GeneralSeeds) (u : Word) : Option (ℕ × List ℕ) :=
  (seededBirth F T k q ω u).bind fun p => seededEventAt F T q ω u p

private theorem seededCells_eq_readTrace (F : LocalLimitFamily m h f) (T : ℝ)
    (k : ℕ → ℕ) (q : ℕ) (ω : GeneralSeeds) :
    seededCells F T k q ω = readTrace (F.scale q) (seededBirth F T k q ω) (seedEvents F T k q ω) := by
  funext u
  cases he : seededBirth F T k q ω u <;> simp [seededCells, readTrace, seedEvents, he]

private theorem seedEvents_traceStep (F : LocalLimitFamily m h f) (T : ℝ)
    (k : ℕ → ℕ) (q : ℕ) (ω : GeneralSeeds) :
    traceStep (seededBirth F T k q ω) (seedEvents F T k q ω) := by
  intro i u
  rw [seededBirth]
  cases he : seededBirth F T k q ω u <;> simp [seedEvents, he]

private theorem seededEventAt_le_grid (F : LocalLimitFamily m h f) {T : ℝ} {q : ℕ}
    {ω : GeneralSeeds} {u : Word} {p : ℕ × ℕ} {e : ℕ × List ℕ}
    (he : seededEventAt F T q ω u p = some e) : e.1 + 1 ≤ ⌊F.scale q * T⌋₊ := by
  unfold seededEventAt seededEvent at he
  generalize hb : seededBranch F T q p.1 p.2 (ω.1 (u, false)) = o at he
  cases o with
  | none => simp at he
  | some l =>
    have h1 := congrArg Prod.fst (Option.some.inj he)
    rw [← h1]
    exact Nat.succ_le_of_lt (seededBranch_spec hb).2.1

private theorem seededBirth_le_grid (F : LocalLimitFamily m h f) (T : ℝ)
    (k : ℕ → ℕ) (q : ℕ) (ω : GeneralSeeds) (u : Word) (p : ℕ × ℕ)
    (hp : seededBirth F T k q ω u = some p) : p.1 ≤ ⌊F.scale q * T⌋₊ := by
  cases u with
  | nil =>
    change some (0, k q) = some p at hp
    have he := congrArg Prod.fst (Option.some.inj hp)
    simp [← he]
  | cons i u =>
    rw [seededBirth] at hp
    obtain ⟨p₀, _, hn⟩ := Option.bind_eq_some_iff.mp hp
    obtain ⟨e, he, hy⟩ := Option.bind_eq_some_iff.mp hn
    obtain ⟨y, _, hy⟩ := Option.map_eq_some_iff.mp hy
    have h1 := congrArg Prod.fst hy
    rw [← h1]
    exact seededEventAt_le_grid F he

/-- At positive scale every recorded seeded birth and division is already within the truncation. -/
theorem truncate_seededCells_eq (F : LocalLimitFamily m h f) {T : ℝ} (hT : 0 ≤ T)
    (k : ℕ → ℕ) {q : ℕ} (hN : 0 < F.scale q) (ω : GeneralSeeds) :
    truncate (seededCells F T k q ω) T = seededCells F T k q ω := by
  have htime (j : ℕ) (hj : j ≤ ⌊F.scale q * T⌋₊) : (j : ℝ) / F.scale q ≤ T := by
    rw [div_le_iff₀ hN, mul_comm T]
    exact (Nat.le_floor_iff (mul_nonneg hN.le hT)).mp hj
  funext u
  unfold truncate seededCells
  cases hp : seededBirth F T k q ω u with
  | none => rfl
  | some p =>
    have hpT := htime _ (seededBirth_le_grid F T k q ω u p hp)
    cases he : seededEventAt F T q ω u p with
    | none => simp [hpT, he, Option.filter]
    | some e =>
      have heT : ((e.1 : ℝ) + 1) / F.scale q ≤ T := by
        simpa only [Nat.cast_add, Nat.cast_one] using htime _ (seededEventAt_le_grid F he)
      simp [hpT, he, heT, Option.filter]

open Classical in
private def actualTraceSupport {m H : ℕ} (a : Leaves m H) (J : ℕ) : Finset Word :=
  (((Finset.range (J + 1)).biUnion (wordsOfLength m)).filter (StartsCell a)).image (cellLabel a)

private theorem mem_actualTraceSupport {m H J : ℕ} (a : Leaves m H) (u : Word) :
    u ∈ actualTraceSupport a J ↔ (discreteBirthAt a J u).isSome := by
  classical
  simp only [actualTraceSupport, Finset.mem_image, Finset.mem_filter, Finset.mem_biUnion,
    Finset.mem_range, mem_wordsOfLength]
  constructor
  · rintro ⟨v, ⟨⟨j, hj, hv, -⟩, hs⟩, rfl⟩
    have hp := discreteBirthAt_of_start hs (show v.length ≤ J by omega)
    simp [hp]
  · intro hu
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hu
    obtain ⟨v, hv, hl, hj, -⟩ := discreteBirthAt_find_start hp
    exact ⟨v, ⟨⟨v.length, by omega, rfl, hv.1.2.1⟩, hv⟩, hl⟩

private theorem discreteDaughters_get_pos {m H : ℕ} (a : Leaves m H) (v : Word)
    (i : Fin (discreteDaughters a v).length) : 0 < (discreteDaughters a v).get i := by
  unfold discreteDaughters at i ⊢
  rw [List.get_ofFn]
  exact ((mem_posSlots_iff.mp ((posSlots a v).orderIsoOfFin rfl (Fin.cast (by simp) i)).property).2).vertexMass_pos

private theorem discreteDaughters_composition {m H : ℕ} {a : Leaves m H} {v : Word}
    (hv : Red a v) (hd : v.length < H) :
    (discreteDaughters a v).get ∈ positiveCompositions (discreteDaughters a v).length
      (vertexMass a v + 1) := by
  have hpos := discreteDaughters_get_pos a v
  rw [mem_positiveCompositions]
  refine ⟨hpos, ?_⟩
  have hh := (vertexChildMasses_mem_orderedDivisionAtom_iff hv hd _ hpos).mpr
    (List.ofFn_get _).symm
  obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hh
  have hvec : vertexChildMasses v a =
      padPositiveComposition s.val (Finset.mem_powersetCard.mp s.property).2
        (discreteDaughters a v).get := hs
  have hsum := congrArg childArraySum hvec
  rw [childArraySum_padPositiveComposition] at hsum
  have hr := vertexMass_parent_eq m H a v hd
  change vertexMass a v = childArraySum (vertexChildMasses v a) - 1 at hr
  have hp := hv.vertexMass_pos
  omega

private theorem actualTrace_grid {m H : ℕ} (a : Leaves m H) {N T R : ℝ}
    (hJ : ⌊N * T⌋₊ ≤ H)
    (hbound : ((vertexMass a [] + ⌊N * T⌋₊ : ℕ) : ℝ) ≤ R * N)
    {u : Word} (hu : u ∈ actualTraceSupport a ⌊N * T⌋₊) :
    let J := ⌊N * T⌋₊
    let p := (discreteBirthAt a J u).getD (0, 0)
    DiscreteEventOnGrid N T R p (discreteEventAt a J u) ∧
      ∀ l d, discreteEventAt a J u = some (l, d) →
        d.length ≤ m ∧ d.get ∈ positiveCompositions d.length (p.2 + l - p.1 + 1) := by
  classical
  let J := ⌊N * T⌋₊
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ((mem_actualTraceSupport a u).mp hu)
  obtain ⟨w, hw, hwlabel, hwJ, hp'⟩ := discreteBirthAt_find_start hp
  have hpos := hw.1.vertexMass_pos
  have hbp : (discreteBirthAt a J u).getD (0, 0) = (w.length, vertexMass a w) := by
    rw [hp, Option.getD_some, ← hp']
  change DiscreteEventOnGrid N T R ((discreteBirthAt a J u).getD (0, 0)) (discreteEventAt a J u) ∧
    ∀ l d, discreteEventAt a J u = some (l, d) → d.length ≤ m ∧
      d.get ∈ positiveCompositions d.length (((discreteBirthAt a J u).getD (0, 0)).2 + l -
        ((discreteBirthAt a J u).getD (0, 0)).1 + 1)
  rw [hbp]
  have hmassBound (v : Word) (hpath : UnaryPathFrom a w v) (hvJ : v.length ≤ J) :
      ((vertexMass a w + v.length - w.length : ℕ) : ℝ) ≤ R * N := by
    have he := unaryPathFrom_mass v hpath
    have hs := hpath.1.sublist.length_le
    have hle := vertexMass_le_root_add_length_of_red v hpath.2.1
    refine le_trans ?_ hbound
    exact_mod_cast (by omega : vertexMass a w + v.length - w.length ≤ vertexMass a [] + J)
  by_cases he : ∃ v, CellBranch a u v ∧ v.length < J
  · obtain ⟨v, hv, hvJ⟩ := he
    have hpath := (unaryPathFrom_iff_cellLabel hw).mpr ⟨hv.1, hv.2.1.trans hwlabel.symm⟩
    have hposD := discreteDaughters_get_pos a v
    have hcard : (discreteDaughters a v).length = (posSlots a v).card := by simp [discreteDaughters]
    have hm := unaryPathFrom_mass v hpath
    have hlen := hpath.1.sublist.length_le
    rw [discreteEventAt_of_branch hv hvJ]
    refine ⟨⟨⟨hlen, hvJ.le, hpos, hmassBound v hpath hvJ.le⟩, hvJ, hcard.symm ▸ hv.2.2, hposD⟩,
      fun l d h => ?_⟩
    have hEq := Option.some.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    refine ⟨hcard.trans_le (posSlots_card_le a v), ?_⟩
    have hm' : vertexMass a w + v.length - w.length = vertexMass a v := by omega
    rw [hm']
    exact discreteDaughters_composition hv.1 (hvJ.trans_le hJ)
  · have hnone : discreteEventAt a J u = none := by
      rw [discreteEventAt, dite_eq_right he]
    have hpath := (discreteEventAt_eq_none_iff_unaryFrom hw hwJ hJ).mp (hwlabel.symm ▸ hnone)
    obtain ⟨v, hvl, hv⟩ := Set.mem_iUnion.mp hpath
    have hvl' : v.length = J := by
      have := (show v.length = w.length + (J - w.length) from hvl)
      omega
    rw [hnone]
    refine ⟨⟨hwJ, le_rfl, hpos, ?_⟩, fun _ _ h => by simp at h⟩
    simpa only [hvl'] using hmassBound v hv hvl'.le

private theorem probability_eq_of_countable_atoms {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set α} (hS : S.Countable) (hν : ν S = 1) (ha : ∀ a ∈ S, μ {a} = ν {a}) : μ = ν := by
  have heq (B : Set α) : μ (B ∩ S) = ν (B ∩ S) := by
    have hC : (B ∩ S).Countable := hS.mono Set.inter_subset_right
    have hμ := tsum_measure_preimage_singleton (μ := μ) (f := id) hC
      (fun a _ => measurableSet_singleton a)
    have hν := tsum_measure_preimage_singleton (μ := ν) (f := id) hC
      (fun a _ => measurableSet_singleton a)
    simp only [Set.preimage_id] at hμ hν
    rw [← hμ, ← hν]
    exact tsum_congr fun a => ha a.val a.property.2
  have hμ : μ S = 1 := by simpa [hν] using heq Set.univ
  have hμc : μ Sᶜ = 0 := by simp [measure_compl hS.measurableSet (measure_ne_top _ _), hμ]
  have hνc : ν Sᶜ = 0 := by simp [measure_compl hS.measurableSet (measure_ne_top _ _), hν]
  ext B _
  rw [← measure_inter_conull (s := B) hμc, heq, measure_inter_conull hνc]

private theorem seededEventAt_weight (F : LocalLimitFamily m h f) {T R : ℝ}
    {q : ℕ} (hN : 0 < F.scale q) (u : Word) (p : ℕ × ℕ)
    (event : Option (ℕ × List ℕ))
    (hg : DiscreteEventOnGrid (F.scale q) T R p event)
    (hcomp : ∀ l d, event = some (l, d) →
      d.length ≤ m ∧ d.get ∈ positiveCompositions d.length (p.2 + l - p.1 + 1)) :
    generalSeedMeasure {ω | seededEventAt F T q ω u p = event} =
      discreteEventWeight F q T p event := by
  obtain ⟨j, k⟩ := p
  cases event with
  | none => exact generalSeedMeasure_seededEventAt_none F u hg.1
  | some e =>
    obtain ⟨l, d⟩ := e
    obtain ⟨hg, hlt, hr, _⟩ := hg
    obtain ⟨hrm, hc⟩ := hcomp l d rfl
    rw [discreteEventWeight]
    simpa only [List.ofFn_get] using
      generalSeedMeasure_seededEventAt_orderedAtom F u hg.1 hlt hN hr hrm d.get hc

/-- On each bounded grid, for all sufficiently large rows the seeded truncated table
has exactly the actual root-conditioned truncated table law. -/
theorem map_seededCells_eq_rootConditioned [MeasurableSpace (Option Cell)]
    [MeasurableSingletonClass (Option Cell)] (F : LocalLimitFamily m h f)
    {T R : ℝ} (hT : T < h) (hT0 : 0 ≤ T) (hR : 0 ≤ R) :
    ∀ᶠ q in atTop, ∀ (Y : PMF ℕ) (p : ℝ), initLaw Y p = F.init q →
      ∀ (k : ℕ → ℕ), 0 < k q →
        ((k q + ⌊F.scale q * T⌋₊ : ℕ) : ℝ) ≤ R * F.scale q →
        generalSeedMeasure.map (fun ω => truncate (seededCells F T k q ω) T) =
          (rootConditioned m ⌊F.scale q * h⌋₊ Y p (k q)).map
            (fun a => truncate (discreteCells (F.scale q) a) T) := by
  classical
  filter_upwards [discrete_trace_measure F hT hT0 hR,
    unary_survival_exact_product F hT hT0 hR,
    F.tendsto_scale.eventually (eventually_gt_atTop 0)] with
    q htrace hsurv hN Y p hY k hk hbound
  let N := F.scale q
  let J := ⌊N * T⌋₊
  let H := ⌊N * h⌋₊
  let A : Set (Leaves m H) := {a | vertexMass a [] = k q}
  let μ := leafLaw m H Y p
  let ν := rootConditioned m H Y p (k q)
  let obs (a : Leaves m H) := truncate (discreteCells N a) T
  let seedObs (ω : GeneralSeeds) := truncate (seededCells F T k q ω) T
  have hrootGrid : UnaryDivisionGrid N T R 0 (k q) 0 := by
    refine ⟨le_rfl, Nat.zero_le _, hk, ?_⟩
    have hle : (k q : ℝ) ≤ ((k q + J : ℕ) : ℝ) := by exact_mod_cast (Nat.le_add_right (k q) J)
    simpa using hle.trans hbound
  have hpos : μ A ≠ 0 := by
    intro hzero
    have hh := (hsurv Y p hY (k q) 0 hrootGrid).2
    change (cond μ A (unaryReach (k q) 0)).toReal = _ at hh
    rw [cond_apply' (Set.to_countable _).measurableSet, hzero,
      measure_mono_null Set.inter_subset_left hzero, mul_zero,
      ENNReal.toReal_zero, unarySurvivalProduct_self] at hh
    norm_num at hh
  have hJ : J ≤ H := Nat.floor_mono (mul_le_mul_of_nonneg_left hT.le hN.le)
  have hobs : Measurable obs := measurable_of_countable _
  have hseedObs : Measurable seedObs := measurable_truncate_seededCells F T T k q
  have : IsProbabilityMeasure ν := cond_isProbabilityMeasure hpos
  have : IsProbabilityMeasure (ν.map obs) := by infer_instance
  have : IsProbabilityMeasure (generalSeedMeasure.map seedObs) :=
    by infer_instance
  let S := Set.range (fun a : A => obs a.val)
  have hS : S.Countable := Set.countable_range _
  have hνS : ν.map obs S = 1 := by
    rw [Measure.map_apply hobs hS.measurableSet]
    have hsub : A ⊆ obs ⁻¹' S := fun a ha => ⟨⟨a, ha⟩, rfl⟩
    rw [show ν = cond μ A from rfl, cond_apply' (hobs hS.measurableSet),
      Set.inter_eq_left.mpr hsub, ENNReal.inv_mul_cancel hpos (measure_ne_top _ _)]
  change generalSeedMeasure.map seedObs = ν.map obs
  apply probability_eq_of_countable_atoms hS hνS
  rintro s ⟨a, rfl⟩
  let b := discreteBirthAt a.val J
  let e := discreteEventAt a.val J
  let W := actualTraceSupport a.val J
  have hW (u : Word) : u ∈ W ↔ (b u).isSome := mem_actualTraceSupport _ _
  have hWbound (u : Word) (hu : u ∈ W) : u.length ≤ J := by
    by_contra! hh
    have hu' := (hW u).mp hu
    simp [b, discreteBirthAt_eq_none_of_length a.val hh] at hu'
  have hroot : b [] = some (0, k q) := by
    have he : vertexMass a.val [] = k q := a.property
    rw [show b = discreteBirthAt a.val J from rfl, discreteBirthAt_root _ _ (he.symm ▸ hk), he]
  have haBound : ((vertexMass a.val [] + J : ℕ) : ℝ) ≤ R * N := by
    have he : vertexMass a.val [] = k q := a.property
    rwa [he]
  have hgrid (u : Word) (hu : u ∈ W) :
      DiscreteEventOnGrid N T R ((b u).getD (0, 0)) (e u) ∧
        ∀ l d, e u = some (l, d) → d.length ≤ m ∧
          d.get ∈ positiveCompositions d.length (((b u).getD (0, 0)).2 + l -
            ((b u).getD (0, 0)).1 + 1) :=
    actualTrace_grid a.val hJ haBound hu
  have hread (a' : Leaves m H) : obs a' = readTrace N (discreteBirthAt a' J) (discreteEventAt a' J) :=
    funext (truncate_discreteCells_eq_read a' hN hT0)
  have hdis : obs ⁻¹' {obs a.val} = {a' | discreteBirthAt a' J = b ∧
      ∀ u, (b u).isSome → discreteEventAt a' J u = e u} := by
    ext a'
    change obs a' = obs a.val ↔ _
    rw [hread a', hread a.val]
    exact readTrace_eq_iff hN.ne' (discreteBirthAt_cons a' J) (discreteBirthAt_cons a.val J)
  have hseed : seedObs ⁻¹' {obs a.val} =
      {ω | seededBirth F T k q ω = b ∧
        ∀ u p', b u = some p' → seededEventAt F T q ω u p' = e u} := by
    ext ω
    change truncate (seededCells F T k q ω) T = obs a.val ↔ _
    rw [truncate_seededCells_eq F hT0 k hN, seededCells_eq_readTrace, hread a.val,
      readTrace_eq_iff hN.ne' (seedEvents_traceStep F T k q ω) (discreteBirthAt_cons a.val J)]
    constructor
    · rintro ⟨hb, he⟩
      refine ⟨hb, fun u p' hp' => ?_⟩
      have hu : (b u).isSome := Option.isSome_iff_exists.mpr ⟨_, hp'⟩
      have he' : seedEvents F T k q ω u = e u := he u hu
      change (seededBirth F T k q ω u).bind (fun p => seededEventAt F T q ω u p) = _ at he'
      have hbu : seededBirth F T k q ω u = b u := congrFun hb u
      rwa [hbu, hp', Option.bind_some] at he'
    · rintro ⟨hb, he⟩
      refine ⟨hb, fun u hu => ?_⟩
      obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.mp hu
      change (seededBirth F T k q ω u).bind (fun p => seededEventAt F T q ω u p) = e u
      have hbu : seededBirth F T k q ω u = b u := congrFun hb u
      have hbp : b u = some p' := hp'
      rw [hbu.trans hbp, Option.bind_some]
      exact he u p' hbp
  rw [Measure.map_apply hobs (measurableSet_singleton _),
    Measure.map_apply hseedObs (measurableSet_singleton _), hdis, hseed]
  rw [htrace Y p hY (k q) hk b e W hroot (discreteBirthAt_cons a.val J) hW hWbound
    (fun u hu => (hgrid u hu).1) hpos,
    seeded_trace_measure F T k q W b e hroot (discreteBirthAt_cons a.val J) (fun u => (hW u).symm)]
  exact Finset.prod_congr rfl (fun u hu =>
    seededEventAt_weight F hN u ((b u).getD (0, 0)) (e u) (hgrid u hu).1 (hgrid u hu).2)

/-- The sum of the two finite maxima in Proposition 7.7. -/
def skeletonCouplingError (T : ℝ) (S : Finset Word) (a b : Cells) : ℝ :=
  S.fold max 0 (fun u => |(cell a u).birth - (cell b u).birth| +
    |(cell a u).mass - (cell b u).mass|) +
  (S.filter fun u => ((b u).bind Cell.division).isSome).fold max 0
    (fun u => |(cell a u).division.getD T - (cell b u).division.getD T|)

private theorem skeletonCouplingError_bounds (T : ℝ) (S : Finset Word) (a b : Cells) :
    0 ≤ skeletonCouplingError T S a b ∧
      skeletonCouplingError T S a b ≤ 2 * ∑ u ∈ S, cellError T (a u) (b u) := by
  classical
  let A (u : Word) := |(cell a u).birth - (cell b u).birth| +
    |(cell a u).mass - (cell b u).mass|
  let B (u : Word) := |(cell a u).division.getD T - (cell b u).division.getD T|
  let V := S.filter fun u => ((b u).bind Cell.division).isSome
  let D := ∑ u ∈ S, cellError T (a u) (b u)
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => cellError_nonneg _ _ _
  have hA : S.fold max 0 A ≤ D := (Finset.fold_max_le D).mpr ⟨hD, fun u hu => by
    have he : A u + B u = cellError T (a u) (b u) := rfl
    have hb : 0 ≤ B u := abs_nonneg _
    exact (show A u ≤ cellError T (a u) (b u) by linarith).trans
      (Finset.single_le_sum (fun _ _ => cellError_nonneg _ _ _) hu)⟩
  have hB : V.fold max 0 B ≤ D := (Finset.fold_max_le D).mpr ⟨hD, fun u hu => by
    have he : A u + B u = cellError T (a u) (b u) := rfl
    have ha : 0 ≤ A u := add_nonneg (abs_nonneg _) (abs_nonneg _)
    exact (show B u ≤ cellError T (a u) (b u) by linarith).trans
      (Finset.single_le_sum (fun _ _ => cellError_nonneg _ _ _) (Finset.mem_filter.mp hu).1)⟩
  change 0 ≤ S.fold max 0 A + V.fold max 0 B ∧ S.fold max 0 A + V.fold max 0 B ≤ 2 * D
  exact ⟨add_nonneg ((Finset.le_fold_max 0).mpr (Or.inl le_rfl))
    ((Finset.le_fold_max 0).mpr (Or.inl le_rfl)), by linarith⟩

private theorem eventually_root_and_cutoff_le (F : LocalLimitFamily m h f) {T x : ℝ} (hT : 0 ≤ T)
    {k : ℕ → ℕ} (hk : Tendsto (fun q => (k q : ℝ) / F.scale q) atTop (𝓝 x)) :
    ∀ᶠ q in atTop, ((k q + ⌊F.scale q * T⌋₊ : ℕ) : ℝ) ≤
      (max x 0 + T + 1) * F.scale q := by
  filter_upwards [F.tendsto_scale.eventually (eventually_gt_atTop 0),
    hk.eventually (gt_mem_nhds (lt_add_one x))] with q hN hq
  have hroot : (k q : ℝ) ≤ (max x 0 + 1) * F.scale q := by
    apply (div_le_iff₀ hN).mp
    exact hq.le.trans (add_le_add_left (le_max_left _ _) 1)
  have hfloor := Nat.floor_le (mul_nonneg hN.le hT)
  push_cast
  nlinarith

/-- Proposition 7.7 on the enlarged product seed space. Every sufficiently large row has
the actual conditioned law. The limiting table is the general binary construction on
this same space, with eventual shape equality and the two-maxima error tending to zero. -/
theorem seeded_coupling_has_marginals [MeasurableSpace (Option Cell)]
    [MeasurableSingletonClass (Option Cell)] (F : LocalLimitFamily m h f)
    {T x : ℝ} (hT0 : 0 ≤ T) (hT : T < h) {k : ℕ → ℕ}
    (hk1 : ∀ q, 1 ≤ k q) (hk : Tendsto (fun q => (k q : ℝ) / F.scale q) atTop (𝓝 x))
    (Y : ℕ → PMF ℕ) (p : ℕ → ℝ) (hY : ∀ q, initLaw (Y q) (p q) = F.init q) :
    let D (q : ℕ) (ω : GeneralSeeds) := truncate (seededCells F T k q ω) T
    let L (ω : GeneralSeeds) := truncate (TransferProfile.generalCells h f x ω) T
    (∀ᶠ q in atTop,
      generalSeedMeasure.map (D q) =
        (rootConditioned m ⌊F.scale q * h⌋₊ (Y q) (p q) (k q)).map
          (fun a => truncate (discreteCells (F.scale q) a) T)) ∧
    ∀ᵐ ω ∂generalSeedMeasure, ∃ S : Finset Word,
      (∀ u, (L ω u).isSome ↔ u ∈ S) ∧
      (∀ᶠ q in atTop, ∀ u,
        ((D q ω u).isSome ↔ u ∈ S) ∧
        (((D q ω u).bind Cell.division).isSome ↔ ((L ω u).bind Cell.division).isSome)) ∧
      Tendsto (fun q => skeletonCouplingError T S (D q ω) (L ω)) atTop (𝓝 0) := by
  dsimp only
  constructor
  · have hR : 0 ≤ max x 0 + T + 1 := by linarith [le_max_right x 0]
    filter_upwards [map_seededCells_eq_rootConditioned F hT hT0 hR,
      eventually_root_and_cutoff_le F hT0 hk] with q hq hg
    exact hq (Y q) (p q) (hY q) k (hk1 q) hg
  · filter_upwards [seeded_coupling_error_ae F hT0 hT hk1 hk,
      seeded_coupling_ae F hT0 hT hk1 hk] with ω herror hshape
    obtain ⟨S, hS, _, hconv⟩ := herror
    have hN := F.tendsto_scale.eventually (eventually_gt_atTop 0)
    refine ⟨S, hS, ?_, ?_⟩
    · filter_upwards [hN, hshape.1] with q hN hq u
      rw [truncate_seededCells_eq F hT0 k hN]
      exact ⟨(hq u).1.trans (hS u), (hq u).2⟩
    · have hlim : Tendsto (fun q => 2 * ∑ u ∈ S, cellError T (seededCells F T k q ω u)
          (truncate (TransferProfile.generalCells h f x ω) T u)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hconv
      apply squeeze_zero' (Eventually.of_forall fun q => (skeletonCouplingError_bounds _ _ _ _).1) _ hlim
      filter_upwards [hN] with q hq
      rw [truncate_seededCells_eq F hT0 k hq]
      exact (skeletonCouplingError_bounds _ _ _ _).2

/-- A faithful real-coordinate observation of a cell, with indicators for its presence and
division. The last coordinate uses the cutoff as its default value. -/
def observedCellCoordinates (T : ℝ) (a : Option Cell) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (if a.isSome then 1 else 0, if (a.bind Cell.division).isSome then 1 else 0,
    (a.getD default).birth, (a.getD default).mass, (a.getD default).division.getD T)

/-- Real-coordinate Borel observation of the limiting table on the common seed space. -/
theorem aemeasurable_truncate_generalCells_coordinates (F : LocalLimitFamily m h f)
    {T x : ℝ} (hT0 : 0 ≤ T) (hT : T < h) {k : ℕ → ℕ}
    (hk1 : ∀ q, 1 ≤ k q) (hk : Tendsto (fun q => (k q : ℝ) / F.scale q) atTop (𝓝 x)) :
    AEMeasurable (fun ω u =>
      observedCellCoordinates T (truncate (TransferProfile.generalCells h f x ω) T u))
      generalSeedMeasure := by
  apply AEMeasurable.of_eval
  intro u
  apply aemeasurable_of_tendsto_metrizable_ae' (f := fun q ω =>
    observedCellCoordinates T (seededCells F T k q ω u))
  · intro q
    exact (measurable_seeded_record F T k q u (observedCellCoordinates T)).aemeasurable
  · filter_upwards [seeded_coupling_ae F hT0 hT hk1 hk] with ω hω
    let a (q : ℕ) := seededCells F T k q ω u
    let b := truncate (TransferProfile.generalCells h f x ω) T u
    let present (c : Option Cell) : ℝ := if c.isSome then 1 else 0
    let internal (c : Option Cell) : ℝ := if (c.bind Cell.division).isSome then 1 else 0
    have hfront : Tendsto (fun q => present (a q)) atTop (𝓝 (present b)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [hω.1] with q hq
      by_cases hb : b.isSome
      · have ha : (a q).isSome := (hq u).1.mpr hb
        simp [present, ha, hb]
      · have ha : ¬(a q).isSome := fun hp => hb ((hq u).1.mp hp)
        simp [present, ha, hb]
    have hinner : Tendsto (fun q => internal (a q)) atTop (𝓝 (internal b)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [hω.1] with q hq
      by_cases hb : (b.bind Cell.division).isSome
      · have ha : ((a q).bind Cell.division).isSome := (hq u).2.mpr hb
        simp [internal, ha, hb]
      · have ha : ¬((a q).bind Cell.division).isSome := fun hp => hb ((hq u).2.mp hp)
        simp [internal, ha, hb]
    have hsmall (read : Option Cell → ℝ)
        (hle : ∀ q, |read (a q) - read b| ≤ cellError T (a q) b) :
        Tendsto (fun q => read (a q)) atTop (𝓝 (read b)) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      exact squeeze_zero (fun _ => dist_nonneg) (fun q => by rw [Real.dist_eq]; exact hle q)
        (hω.2 u)
    have hb := hsmall (fun c => (c.getD default).birth) (fun q => by
      unfold cellError
      have h₁ := abs_nonneg (((a q).getD default).mass - (b.getD default).mass)
      have h₂ := abs_nonneg (((a q).getD default).division.getD T - (b.getD default).division.getD T)
      linarith)
    have hm := hsmall (fun c => (c.getD default).mass) (fun q => by
      unfold cellError
      have h₁ := abs_nonneg (((a q).getD default).birth - (b.getD default).birth)
      have h₂ := abs_nonneg (((a q).getD default).division.getD T - (b.getD default).division.getD T)
      linarith)
    have hd := hsmall (fun c => (c.getD default).division.getD T) (fun q => by
      unfold cellError
      have h₁ := abs_nonneg (((a q).getD default).birth - (b.getD default).birth)
      have h₂ := abs_nonneg (((a q).getD default).mass - (b.getD default).mass)
      linarith)
    exact hfront.prodMk_nhds (hinner.prodMk_nhds (hb.prodMk_nhds (hm.prodMk_nhds hd)))

/-- The limiting Borel observation keeps its canonical marginal under any probability-space
extension that preserves the seed marginal. -/
theorem map_generalCells_coordinates_of_fst (F : LocalLimitFamily m h f)
    {Ω : Type*} [MeasurableSpace Ω] (η : Measure (GeneralSeeds × Ω))
    (hη : η.fst = generalSeedMeasure) {T x : ℝ} (hT0 : 0 ≤ T) (hT : T < h) {k : ℕ → ℕ}
    (hk1 : ∀ q, 1 ≤ k q) (hk : Tendsto (fun q => (k q : ℝ) / F.scale q) atTop (𝓝 x)) :
    η.map (fun z u => observedCellCoordinates T
      (truncate (TransferProfile.generalCells h f x z.1) T u)) =
      generalSeedMeasure.map (fun ω u => observedCellCoordinates T
        (truncate (TransferProfile.generalCells h f x ω) T u)) := by
  have hm := aemeasurable_truncate_generalCells_coordinates F hT0 hT hk1 hk
  rw [← hη] at hm
  rw [← hη]
  exact (hm.map_map_of_aemeasurable measurable_fst.aemeasurable).symm

private theorem observedCellCoordinates_injective (T : ℝ) :
    Function.Injective (observedCellCoordinates T) := by
  intro a b he
  cases a with
  | none => cases b <;> simp [observedCellCoordinates] at he ⊢
  | some a =>
    cases b with
    | none => simp [observedCellCoordinates] at he
    | some b =>
      rcases a with ⟨ab, am, ad⟩
      rcases b with ⟨bb, bm, bd⟩
      cases ad <;> cases bd <;> simp [observedCellCoordinates] at he ⊢ <;> exact he

open Classical in
private def toDiscreteSkeleton (m H : ℕ) (N T : ℝ) (a : Cells) : DiscreteSkeleton m H N T :=
  if ha : a ∈ Set.range (fun b : Leaves m H => truncate (discreteCells N b) T) then
    ⟨a, ha⟩
  else discreteSkeleton N T (fun _ => 0)

private theorem toDiscreteSkeleton_on_range (m H : ℕ) (N T : ℝ) (a : Leaves m H) :
    toDiscreteSkeleton m H N T (truncate (discreteCells N a) T) = discreteSkeleton N T a := by
  unfold toDiscreteSkeleton
  rw [dite_eq_left ⟨a, rfl⟩]
  rfl

private theorem measurable_toDiscreteSkeleton [MeasurableSpace (Option Cell)]
    [MeasurableSingletonClass (Option Cell)] (m H : ℕ) (N T : ℝ) :
    Measurable (toDiscreteSkeleton m H N T) := by
  classical
  let R := Set.range (fun b : Leaves m H => truncate (discreteCells N b) T)
  have hR : MeasurableSet R := (Set.countable_range _).measurableSet
  let d : DiscreteSkeleton m H N T := discreteSkeleton N T (fun _ => 0)
  apply measurable_to_countable'
  intro s
  have he : toDiscreteSkeleton m H N T ⁻¹' {s} =
      ({s.val} ∩ R) ∪ (Rᶜ ∩ {a : Cells | d = s}) := by
    ext a
    by_cases ha : a ∈ R
    · have h : a ∈ Set.range (fun b : Leaves m H => truncate (discreteCells N b) T) := ha
      simp [toDiscreteSkeleton, h, ha, Subtype.ext_iff]
    · have h : a ∉ Set.range (fun b : Leaves m H => truncate (discreteCells N b) T) := ha
      simp [toDiscreteSkeleton, h, ha, d]
  rw [he]
  exact ((measurableSet_singleton _).inter hR).union
    (hR.compl.inter (measurable_const (a := d) (measurableSet_singleton s)))

/-- The coupling extends to full arrays on every row of a tail, with the exact root-conditioned
array marginals and the same almost-sure limiting shapes and error. -/
theorem seeded_coupling_complete_arrays (F : LocalLimitFamily m h f)
    {T x : ℝ} (hT0 : 0 ≤ T) (hT : T < h) {k : ℕ → ℕ}
    (hk1 : ∀ q, 1 ≤ k q) (hk : Tendsto (fun q => (k q : ℝ) / F.scale q) atTop (𝓝 x))
    (Y : ℕ → PMF ℕ) (p : ℕ → ℝ) (hY : ∀ q, initLaw (Y q) (p q) = F.init q) :
    ∃ q₀ : ℕ,
      ∃ η : Measure (GeneralSeeds × ((n : ℕ) → Leaves m ⌊F.scale (n + q₀) * h⌋₊)),
        IsProbabilityMeasure η ∧ η.fst = generalSeedMeasure ∧
        (η.map (fun z u => observedCellCoordinates T
          (truncate (TransferProfile.generalCells h f x z.1) T u)) =
          generalSeedMeasure.map (fun ω u => observedCellCoordinates T
            (truncate (TransferProfile.generalCells h f x ω) T u))) ∧
        (∀ n, η.map (fun z => z.2 n) =
          rootConditioned m ⌊F.scale (n + q₀) * h⌋₊ (Y (n + q₀)) (p (n + q₀)) (k (n + q₀))) ∧
        ∀ᵐ z ∂η, ∃ S : Finset Word,
          let L := truncate (TransferProfile.generalCells h f x z.1) T
          let D (n : ℕ) := truncate (discreteCells (F.scale (n + q₀)) (z.2 n)) T
          (∀ u, (L u).isSome ↔ u ∈ S) ∧
          (∀ᶠ n in atTop, ∀ u, ((D n u).isSome ↔ u ∈ S) ∧
            (((D n u).bind Cell.division).isSome ↔ ((L u).bind Cell.division).isSome)) ∧
          Tendsto (fun n => skeletonCouplingError T S (D n) L) atTop (𝓝 0) := by
  classical
  let : MeasurableSpace (Option Cell) := MeasurableSpace.comap (observedCellCoordinates T) inferInstance
  have : MeasurableSingletonClass (Option Cell) :=
    ⟨fun a => ⟨{observedCellCoordinates T a}, measurableSet_singleton _, by
      ext b
      simp [(observedCellCoordinates_injective T).eq_iff]⟩⟩
  obtain ⟨hLaw, hConv⟩ := seeded_coupling_has_marginals F hT0 hT hk1 hk Y p hY
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.mp hLaw
  let N (n : ℕ) := F.scale (n + q₀)
  let H (n : ℕ) := ⌊N n * h⌋₊
  let D (n : ℕ) (ω : GeneralSeeds) := truncate (seededCells F T k (n + q₀) ω) T
  let R (n : ℕ) := rootConditioned m (H n) (Y (n + q₀)) (p (n + q₀)) (k (n + q₀))
  let obs (n : ℕ) (a : Leaves m (H n)) := truncate (discreteCells (N n) a) T
  let S (n : ℕ) (ω : GeneralSeeds) := toDiscreteSkeleton m (H n) (N n) T (D n ω)
  have hD (n : ℕ) : Measurable (D n) := measurable_truncate_seededCells F T T k (n + q₀)
  have hS (n : ℕ) : Measurable (S n) := (measurable_toDiscreteSkeleton _ _ _ _).comp (hD n)
  have hmap (n : ℕ) : generalSeedMeasure.map (D n) = (R n).map (obs n) :=
    hq₀ _ (Nat.le_add_left _ _)
  have hSmap (n : ℕ) : generalSeedMeasure.map (S n) = (R n).map (discreteSkeleton (N n) T) := by
    have hm : Measurable (toDiscreteSkeleton m (H n) (N n) T) := measurable_toDiscreteSkeleton _ _ _ _
    change generalSeedMeasure.map (toDiscreteSkeleton m (H n) (N n) T ∘ D n) = _
    rw [← Measure.map_map hm (hD n), hmap n, Measure.map_map hm (measurable_of_countable (obs n))]
    congr 1
    exact funext (toDiscreteSkeleton_on_range m (H n) (N n) T)
  let κ := discreteArrayExtensionKernel m H N T (fun n => Y (n + q₀))
    (fun n => p (n + q₀)) (fun n => k (n + q₀)) S hS
  let η := generalSeedMeasure ⊗ₘ κ
  obtain ⟨hfst, hmatch, hArray⟩ := discreteArrayExtension_correct generalSeedMeasure m H N T
    (fun n => Y (n + q₀)) (fun n => p (n + q₀)) (fun n => k (n + q₀)) S hS hSmap
  have hseed (n : ℕ) : ∀ᵐ ω ∂generalSeedMeasure, (S n ω).val = D n ω := by
    have hm : MeasurableSet (Set.range (obs n)) := (Set.countable_range _).measurableSet
    have hh : ∀ᵐ t ∂(R n).map (obs n), t ∈ Set.range (obs n) :=
      ae_map_mem_range hm (measurable_of_countable (obs n)).aemeasurable
    rw [← hmap n] at hh
    have hm' := ae_of_ae_map (hD n).aemeasurable hh
    filter_upwards [hm'] with ω hω
    change (toDiscreteSkeleton m (H n) (N n) T (D n ω)).val = D n ω
    rw [toDiscreteSkeleton, dite_eq_left hω]
  have hseedAll : ∀ᵐ ω ∂generalSeedMeasure, ∀ n, (S n ω).val = D n ω :=
    ae_all_iff.mpr hseed
  change η.fst = generalSeedMeasure at hfst
  rw [← hfst] at hseedAll hConv
  refine ⟨q₀, η, inferInstance, hfst, map_generalCells_coordinates_of_fst F η hfst hT0 hT hk1 hk,
    hArray, ?_⟩
  filter_upwards [hmatch, ae_of_ae_map measurable_fst.aemeasurable hseedAll,
    ae_of_ae_map measurable_fst.aemeasurable hConv] with z hz hseedz hconv
  have he (n : ℕ) : truncate (discreteCells (N n) (z.2 n)) T = D n z.1 := by
    have he' := congrArg Subtype.val (hz n)
    exact he'.trans (hseedz n)
  obtain ⟨W, hW, hshape, hlim⟩ := hconv
  refine ⟨W, hW, ?_, ?_⟩
  · have hh := (tendsto_add_atTop_nat q₀).eventually hshape
    filter_upwards [hh] with n hn u
    rw [he n]
    exact hn u
  · have hh := hlim.comp (tendsto_add_atTop_nat q₀)
    convert hh using 1
    funext n
    exact congrArg (fun r => skeletonCouplingError T W r
      (truncate (TransferProfile.generalCells h f x z.1) T)) (he n)

/-- Each atom of the actual truncated table under exact root conditioning has the
product of its observed cells' next-event weights. -/
theorem discrete_truncated_table_atom_measure (F : LocalLimitFamily m h f) {T R : ℝ}
    (hT : T < h) (hT0 : 0 ≤ T) (hR : 0 ≤ R) :
    ∀ᶠ q in atTop, ∀ (Y : PMF ℕ) (p : ℝ), initLaw Y p = F.init q →
      ∀ (k : ℕ), 0 < k →
        let N := F.scale q
        let J := ⌊N * T⌋₊
        let H := ⌊N * h⌋₊
        ((k + J : ℕ) : ℝ) ≤ R * N →
        leafLaw m H Y p {a | vertexMass a [] = k} ≠ 0 →
        ∀ a : Leaves m H, vertexMass a [] = k →
          ∃ S : Finset Word,
            (∀ u, u ∈ S ↔ (truncate (discreteCells N a) T u).isSome) ∧
            rootConditioned m H Y p k
                {b | truncate (discreteCells N b) T = truncate (discreteCells N a) T} =
              ∏ u ∈ S, discreteEventWeight F q T ((discreteBirthAt a J u).getD (0, 0))
                (discreteEventAt a J u) := by
  filter_upwards [discrete_trace_measure F hT hT0 hR,
    F.tendsto_scale.eventually (eventually_gt_atTop 0)] with
    q htrace hN Y p hY k hk N J H hbound hne a ha
  classical
  let S := actualTraceSupport a J
  let b := discreteBirthAt a J
  let e := discreteEventAt a J
  have hS (u : Word) : u ∈ S ↔ (b u).isSome := mem_actualTraceSupport _ _
  have hb : b [] = some (0, k) := by
    unfold b
    rw [discreteBirthAt_root _ _ (ha.symm ▸ hk), ha]
  have hread (a' : Leaves m H) : truncate (discreteCells N a') T =
      readTrace N (discreteBirthAt a' J) (discreteEventAt a' J) :=
    funext (truncate_discreteCells_eq_read a' hN hT0)
  refine ⟨S, fun u => ?_, ?_⟩
  · rw [hread a, hS]
    simp [readTrace, b]
  · have he : {b' : Leaves m H | truncate (discreteCells N b') T = truncate (discreteCells N a) T} =
        {b' | discreteBirthAt b' J = b ∧
          ∀ u, (b u).isSome → discreteEventAt b' J u = e u} := by
      ext b'
      change truncate (discreteCells N b') T = truncate (discreteCells N a) T ↔ _
      rw [hread b', hread a]
      exact readTrace_eq_iff hN.ne' (discreteBirthAt_cons b' J) (discreteBirthAt_cons a J)
    have hJ : J ≤ H := Nat.floor_mono (mul_le_mul_of_nonneg_left hT.le hN.le)
    rw [he]
    refine htrace Y p hY k hk b e S hb (discreteBirthAt_cons a J) hS ?_ ?_ hne
    · intro u hu
      by_contra! hn
      have hu' := (hS u).mp hu
      change J < u.length at hn
      have hnone : discreteBirthAt a J u = none := discreteBirthAt_eq_none_of_length a hn
      change (discreteBirthAt a J u).isSome at hu'
      simp [hnone] at hu'
    · intro u hu
      have hba : ((vertexMass a [] + J : ℕ) : ℝ) ≤ R * N := by rwa [ha]
      exact (actualTrace_grid a hJ hba hu).1

end DerridaRetaux.Genealogy
