module

public import DerridaRetaux.Genealogy.ConditionalBranching

/-!
# The closed positive-child count formula and concrete frontier factorizations

This module turns the atomwise conditional branching kernel into the positive-composition
formula from `eq:tree-kernel`, and packages the fixed and adaptive frontier statements with
an explicit exterior coordinate.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace DerridaRetaux.Genealogy

open DerridaRetaux

/-- Ordered positive compositions of `k` into `r` parts.  The bounding Finset is only an
implementation device; the membership theorem below exposes exactly the source conditions. -/
def positiveCompositions (r k : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ : Fin r => Finset.range (k + 1)).filter fun i =>
    (∀ t, 0 < i t) ∧ ∑ t, i t = k

@[simp] theorem mem_positiveCompositions {r k : ℕ} {i : Fin r → ℕ} :
    i ∈ positiveCompositions r k ↔ (∀ t, 0 < i t) ∧ ∑ t, i t = k := by
  classical
  simp only [positiveCompositions, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · exact fun h => h.2
  · rintro ⟨hpos, hsum⟩
    refine ⟨?_, hpos, hsum⟩
    intro t
    have ht : i t ≤ ∑ u, i u := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    omega

/-- Positive-composition convolution, in the ordered `Fin r` indexing used by the slots. -/
theorem convPow_eq_sum_positiveCompositions (f : ℕ → ℝ) (hf : f 0 = 0) (r k : ℕ) :
    convPow f r k = ∑ i ∈ positiveCompositions r k, ∏ t, f (i t) := by
  classical
  induction r generalizing k with
  | zero =>
      by_cases hk : k = 0
      · subst k
        simp [convPow, positiveCompositions]
      · have hempty : positiveCompositions 0 k = ∅ := by
          ext i
          simp [Ne.symm hk]
        simp [convPow, hempty, hk]
  | succ r ih =>
      rw [convPow_succ]
      simp_rw [ih, Finset.sum_mul]
      have hrestrict :
          (∑ x ∈ Finset.antidiagonal k, ∑ i ∈ positiveCompositions r x.1,
            (∏ t, f (i t)) * f x.2) =
          ∑ x ∈ (Finset.antidiagonal k).filter (fun ab => 0 < ab.2),
            ∑ i ∈ positiveCompositions r x.1, (∏ t, f (i t)) * f x.2 := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro x hxanti hxfilter
        rw [Finset.mem_filter, not_and] at hxfilter
        have hxzero : x.2 = 0 := by
          by_contra hx
          exact hxfilter hxanti (Nat.pos_of_ne_zero hx)
        simp [hxzero, hf]
      rw [hrestrict]
      rw [show (∑ x ∈ (Finset.antidiagonal k).filter (fun ab => 0 < ab.2),
          ∑ i ∈ positiveCompositions r x.1, (∏ t, f (i t)) * f x.2) =
        ∑ x ∈ ((Finset.antidiagonal k).filter (fun ab => 0 < ab.2)).sigma
            (fun ab => positiveCompositions r ab.1),
          (∏ t, f (x.2 t)) * f x.1.2 by rw [Finset.sum_sigma]]
      apply Finset.sum_bij (fun x _ => Fin.cons x.1.2 x.2)
      · intro x hx
        rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal,
          mem_positiveCompositions] at hx
        rw [mem_positiveCompositions]
        constructor
        · intro t
          refine Fin.cases ?_ ?_ t
          · exact hx.1.2
          · intro j
            exact hx.2.1 j
        · simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hx.2.2,
            Nat.add_comm] using hx.1.1
      · intro x hx y hy hxy
        have hhead : x.1.2 = y.1.2 := congrArg (fun i => i 0) hxy
        have htail : x.2 = y.2 := by
          funext j
          exact congrArg (fun i => i j.succ) hxy
        cases x with
        | mk xa xt =>
          cases y with
          | mk ya yt =>
            cases xa with
            | mk xs xh =>
              cases ya with
              | mk ys yh =>
                simp only at hhead htail
                subst yh
                subst yt
                rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal] at hx hy
                have hs : xs = ys := Nat.add_right_cancel (hx.1.1.trans hy.1.1.symm)
                subst ys
                rfl
      · intro i hi
        rw [mem_positiveCompositions] at hi
        let tail : Fin r → ℕ := fun j => i j.succ
        have htail : tail ∈ positiveCompositions r (∑ j, tail j) := by
          rw [mem_positiveCompositions]
          exact ⟨fun j => hi.1 j.succ, rfl⟩
        refine ⟨⟨(∑ j, tail j, i 0), tail⟩, ?_, ?_⟩
        · rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal]
          refine ⟨⟨?_, hi.1 0⟩, htail⟩
          simpa [Fin.sum_univ_succ, Nat.add_comm] using hi.2
        · funext t
          refine Fin.cases ?_ ?_ t
          · rfl
          · intro j
            rfl
      · intro x hx
        simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
        ring


/-- A finite box containing every child vector with root `k`. -/
def boundedChildVectors (m k : ℕ) : Finset (Fin m → ℕ) :=
  Fintype.piFinset fun _ : Fin m => Finset.range (k + 2)

@[simp] theorem mem_boundedChildVectors {m k : ℕ} {x : Fin m → ℕ} :
    x ∈ boundedChildVectors m k ↔ ∀ j, x j ≤ k + 1 := by
  simp [boundedChildVectors, Nat.lt_succ_iff]

/-- The finite set of child vectors with root `k` and exactly `r` positive coordinates. -/
def countChildVectors (m k r : ℕ) : Finset (Fin m → ℕ) :=
  (boundedChildVectors m k).filter fun x => childArrayRoot x = k ∧ childPositiveCount x = r

@[simp] theorem mem_countChildVectors {m k r : ℕ} (hk : 0 < k) {x : Fin m → ℕ} :
    x ∈ countChildVectors m k r ↔
      childArrayRoot x = k ∧ childPositiveCount x = r := by
  classical
  simp only [countChildVectors, Finset.mem_filter, mem_boundedChildVectors]
  constructor
  · exact fun h => h.2
  · rintro ⟨hroot, hcount⟩
    have hsum : childArraySum x = k + 1 := by
      unfold childArrayRoot at hroot
      have hpos : 0 < childArraySum x := by
        by_contra h
        simp only [Nat.not_lt, Nat.le_zero] at h
        have hk0 : k = 0 := by
          calc
            k = childArraySum x - 1 := hroot.symm
            _ = 0 := by simp [h]
        exact (Nat.ne_of_gt hk) hk0
      omega
    refine ⟨?_, hroot, hcount⟩
    intro j
    have hj : x j ≤ childArraySum x := by
      unfold childArraySum
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega

/-- Zero-pad an ordered mass vector on a prescribed support, using the increasing order of
that support. -/
def padPositiveComposition {m r : ℕ} (s : Finset (Fin m)) (hs : s.card = r)
    (i : Fin r → ℕ) : Fin m → ℕ :=
  fun j => if hj : j ∈ s then i ((s.orderIsoOfFin hs).symm ⟨j, hj⟩) else 0

@[simp] theorem padPositiveComposition_of_mem {m r : ℕ} {s : Finset (Fin m)}
    (hs : s.card = r) (i : Fin r → ℕ) {j : Fin m} (hj : j ∈ s) :
    padPositiveComposition s hs i j = i ((s.orderIsoOfFin hs).symm ⟨j, hj⟩) := by
  simp [padPositiveComposition, hj]

@[simp] theorem padPositiveComposition_of_not_mem {m r : ℕ} {s : Finset (Fin m)}
    (hs : s.card = r) (i : Fin r → ℕ) {j : Fin m} (hj : j ∉ s) :
    padPositiveComposition s hs i j = 0 := by
  simp [padPositiveComposition, hj]

@[simp] theorem padPositiveComposition_orderIso {m r : ℕ} {s : Finset (Fin m)}
    (hs : s.card = r) (i : Fin r → ℕ) (t : Fin r) :
    padPositiveComposition s hs i (s.orderIsoOfFin hs t) = i t := by
  rw [padPositiveComposition_of_mem hs i (s.orderIsoOfFin hs t).2]
  have ht : (s.orderIsoOfFin hs).symm
      ⟨((s.orderIsoOfFin hs t) : Fin m), (s.orderIsoOfFin hs t).2⟩ = t := by
    apply (s.orderIsoOfFin hs).injective
    apply Subtype.ext
    simp
  rw [ht]

theorem childSupport_padPositiveComposition {m r : ℕ} {s : Finset (Fin m)}
    (hs : s.card = r) {i : Fin r → ℕ} (hi : ∀ t, 0 < i t) :
    childSupport (padPositiveComposition s hs i) = s := by
  classical
  ext j
  by_cases hj : j ∈ s
  · simp [hj, (hi ((s.orderIsoOfFin hs).symm ⟨j, hj⟩)).ne']
  · simp [hj]

theorem childArraySum_padPositiveComposition {m r : ℕ} {s : Finset (Fin m)}
    (hs : s.card = r) (i : Fin r → ℕ) :
    childArraySum (padPositiveComposition s hs i) = ∑ t, i t := by
  classical
  calc
    childArraySum (padPositiveComposition s hs i) =
        ∑ j ∈ s, padPositiveComposition s hs i j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ s)
      intro j _ hj
      simp [padPositiveComposition_of_not_mem hs i hj]
    _ = ∑ j : s, padPositiveComposition s hs i j := by
      simpa using (Finset.sum_attach s (fun j => padPositiveComposition s hs i j)).symm
    _ = ∑ t, padPositiveComposition s hs i (s.orderIsoOfFin hs t) :=
      (Equiv.sum_comp (s.orderIsoOfFin hs).toEquiv
        (fun j : s => padPositiveComposition s hs i j)).symm
    _ = ∑ t, i t := by
      apply Finset.sum_congr rfl
      intro t _
      exact padPositiveComposition_orderIso hs i t

theorem prod_padPositiveComposition_support {M : Type*} [CommMonoid M] {m r : ℕ}
    {s : Finset (Fin m)} (hs : s.card = r) (i : Fin r → ℕ) (f : ℕ → M) :
    (∏ j ∈ s, f (padPositiveComposition s hs i j)) = ∏ t, f (i t) := by
  classical
  calc
    (∏ j ∈ s, f (padPositiveComposition s hs i j)) =
        ∏ j : s, f (padPositiveComposition s hs i j) := by
      simpa using (Finset.prod_attach s (fun j => f (padPositiveComposition s hs i j))).symm
    _ = ∏ t, f (padPositiveComposition s hs i (s.orderIsoOfFin hs t)) :=
      (Equiv.prod_comp (s.orderIsoOfFin hs).toEquiv
        (fun j : s => f (padPositiveComposition s hs i j))).symm
    _ = ∏ t, f (i t) := by
      apply Finset.prod_congr rfl
      intro t _
      exact congrArg f (padPositiveComposition_orderIso hs i t)

theorem prod_padPositiveComposition {m r : ℕ} (μ : PMF ℕ) {s : Finset (Fin m)}
    (hs : s.card = r) {i : Fin r → ℕ} (hi : ∀ t, 0 < i t) :
    (∏ j, (μ (padPositiveComposition s hs i j)).toReal) =
      (μ 0).toReal ^ (m - r) * ∏ t, (μ (i t)).toReal := by
  classical
  have h := prescribed_slots_masses_probability μ (padPositiveComposition s hs i)
  rw [child_array_atom_probability, childSupport_padPositiveComposition hs hi, hs] at h
  calc
    (∏ j, (μ (padPositiveComposition s hs i j)).toReal) =
        (μ 0).toReal ^ (m - r) *
          ∏ j ∈ s, (μ (padPositiveComposition s hs i j)).toReal := h
    _ = (μ 0).toReal ^ (m - r) * ∏ t, (μ (i t)).toReal := by
      rw [prod_padPositiveComposition_support hs i (fun j => (μ j).toReal)]

/-- The finite indexing set of a support together with an ordered positive composition. -/
def supportCompositions (m k r : ℕ) :
    Finset (Σ _ : Finset (Fin m), (Fin r → ℕ)) :=
  (Finset.powersetCard r Finset.univ).sigma (fun _ => positiveCompositions r k)

/-- Evaluation of the child-vector sum by zero-padding ordered positive compositions. -/
theorem sum_countChildVectors (m : ℕ) (μ : PMF ℕ) {k : ℕ} (hk : 0 < k) (r : ℕ) :
    (∑ x ∈ countChildVectors m k r, ∏ j, (μ (x j)).toReal) =
      (m.choose r : ℝ) * (μ 0).toReal ^ (m - r) * convPow (posMass μ) r (k + 1) := by
  classical
  have hpad : (∑ x ∈ supportCompositions m (k + 1) r,
        (μ 0).toReal ^ (m - r) * ∏ t, (μ (x.2 t)).toReal) =
      ∑ x ∈ countChildVectors m k r, ∏ j, (μ (x j)).toReal := by
    apply Finset.sum_bij (fun x hx =>
      padPositiveComposition x.1 (Finset.mem_powersetCard.mp
        (Finset.mem_sigma.mp hx).1).2 x.2)
    · intro x hx
      rw [Finset.mem_sigma] at hx
      have hs : x.1.card = r := (Finset.mem_powersetCard.mp hx.1).2
      have hi := mem_positiveCompositions.mp hx.2
      apply (mem_countChildVectors hk).mpr
      constructor
      · unfold childArrayRoot
        rw [childArraySum_padPositiveComposition, hi.2]
        exact Nat.add_sub_cancel_right k 1
      · rw [← childSupport_card, childSupport_padPositiveComposition hs hi.1, hs]
    · intro x hx y hy hxy
      rw [Finset.mem_sigma] at hx hy
      have hxs : x.1.card = r := (Finset.mem_powersetCard.mp hx.1).2
      have hys : y.1.card = r := (Finset.mem_powersetCard.mp hy.1).2
      have hxi := mem_positiveCompositions.mp hx.2
      have hyi := mem_positiveCompositions.mp hy.2
      have hs : x.1 = y.1 := by
        rw [← childSupport_padPositiveComposition hxs hxi.1,
          ← childSupport_padPositiveComposition hys hyi.1, hxy]
      cases x with
      | mk s i =>
        cases y with
        | mk t j =>
          dsimp at hs hxy hxs hys
          subst t
          have hij : i = j := by
            funext u
            have hu := congrFun hxy (s.orderIsoOfFin hxs u)
            simpa only [padPositiveComposition_orderIso] using hu
          subst j
          rfl
    · intro x hx
      have hxe := (mem_countChildVectors hk).mp hx
      let s := childSupport x
      have hs : s.card = r := by
        rw [childSupport_card]
        exact hxe.2
      let i : Fin r → ℕ := fun t => x (s.orderIsoOfFin hs t)
      have hi : ∀ t, 0 < i t := by
        intro t
        change 0 < x (s.orderIsoOfFin hs t)
        have hm : ((s.orderIsoOfFin hs t : s) : Fin m) ∈ childSupport x :=
          (s.orderIsoOfFin hs t).2
        exact Nat.pos_of_ne_zero (mem_childSupport.mp hm)
      have hpad_eq : padPositiveComposition s hs i = x := by
        funext j
        by_cases hj : j ∈ s
        · rw [padPositiveComposition_of_mem hs i hj]
          change x ((s.orderIsoOfFin hs) ((s.orderIsoOfFin hs).symm ⟨j, hj⟩)) = x j
          simp
        · rw [padPositiveComposition_of_not_mem hs i hj]
          by_contra hne
          exact hj (mem_childSupport.mpr (Ne.symm hne))
      have hsum : childArraySum x = k + 1 := by
        have hroot := hxe.1
        unfold childArrayRoot at hroot
        have hpos : 0 < childArraySum x := by
          by_contra h
          simp only [Nat.not_lt, Nat.le_zero] at h
          have hk0 : k = 0 := by
            calc
              k = childArraySum x - 1 := hroot.symm
              _ = 0 := by simp [h]
          exact (Nat.ne_of_gt hk) hk0
        omega
      have hi_mem : i ∈ positiveCompositions r (k + 1) := by
        rw [mem_positiveCompositions]
        refine ⟨hi, ?_⟩
        rw [← childArraySum_padPositiveComposition hs i, hpad_eq, hsum]
      refine ⟨⟨s, i⟩, ?_, hpad_eq⟩
      rw [Finset.mem_sigma]
      exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs⟩, hi_mem⟩
    · intro x hx
      have hs : x.1.card = r := (Finset.mem_powersetCard.mp
        (Finset.mem_sigma.mp hx).1).2
      have hi := mem_positiveCompositions.mp (Finset.mem_sigma.mp hx).2
      exact (prod_padPositiveComposition μ hs hi.1).symm
  calc
    (∑ x ∈ countChildVectors m k r, ∏ j, (μ (x j)).toReal) =
        ∑ x ∈ supportCompositions m (k + 1) r,
          (μ 0).toReal ^ (m - r) * ∏ t, (μ (x.2 t)).toReal := hpad.symm
    _ = ∑ s ∈ Finset.powersetCard r (Finset.univ : Finset (Fin m)),
        ∑ i ∈ positiveCompositions r (k + 1),
          (μ 0).toReal ^ (m - r) * ∏ t, (μ (i t)).toReal := by
      unfold supportCompositions
      rw [Finset.sum_sigma]
    _ = ∑ s ∈ Finset.powersetCard r (Finset.univ : Finset (Fin m)),
        (μ 0).toReal ^ (m - r) *
          (∑ i ∈ positiveCompositions r (k + 1), ∏ t, (μ (i t)).toReal) := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.mul_sum]
    _ = (m.choose r : ℝ) * (μ 0).toReal ^ (m - r) *
        (∑ i ∈ positiveCompositions r (k + 1), ∏ t, (μ (i t)).toReal) := by
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    _ = (m.choose r : ℝ) * (μ 0).toReal ^ (m - r) * convPow (posMass μ) r (k + 1) := by
      rw [convPow_eq_sum_positiveCompositions (posMass μ) (posMass_zero μ)]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have hpos := (mem_positiveCompositions.mp hi).1
      apply Finset.prod_congr rfl
      intro t _
      rw [posMass_of_ne_zero μ (Nat.ne_of_gt (hpos t))]

/-- Real conditional probability of the positive-child count as a finite sum of child-vector
atoms.  This is the exact point at which the infinite discrete product becomes finite. -/
theorem conditional_positive_child_count_toReal (m : ℕ) (μ : PMF ℕ) {k : ℕ}
    (hk : 0 < k) (r : ℕ) :
    (ProbabilityTheory.cond (Measure.pi fun _ : Fin m => μ.toMeasure)
        {x | childArrayRoot x = k} {x | childPositiveCount x = r}).toReal =
      ((sumLaw μ m (k + 1)).toReal)⁻¹ *
        ∑ x ∈ countChildVectors m k r, ∏ j, (μ (x j)).toReal := by
  classical
  rw [conditional_positive_child_count m μ hk r]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.tsum_toReal_eq]
  · have hstep : (step m μ k).toReal = (sumLaw μ m (k + 1)).toReal := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [step_apply_succ]
    rw [hstep]
    congr 1
    have hterm (x : Fin m → ℕ) :
        (({x | childArrayRoot x = k} ∩ {x | childPositiveCount x = r}).indicator
            (fun x => ∏ j, μ (x j)) x).toReal =
          if childArrayRoot x = k ∧ childPositiveCount x = r then
            ∏ j, (μ (x j)).toReal else 0 := by
      by_cases hx : childArrayRoot x = k ∧ childPositiveCount x = r
      · simp [hx, Set.indicator_of_mem, ENNReal.toReal_prod]
      · simp [hx, Set.indicator_of_notMem]
    simp_rw [hterm]
    rw [tsum_eq_sum (s := countChildVectors m k r) (fun x hx => by
      have hxevent : ¬(childArrayRoot x = k ∧ childPositiveCount x = r) :=
        fun h => hx ((mem_countChildVectors hk).mpr h)
      simp [hxevent])]
    apply Finset.sum_congr rfl
    intro x hx
    simp [(mem_countChildVectors hk).mp hx]
  · intro x
    by_cases hx : x ∈ {x | childArrayRoot x = k} ∩ {x | childPositiveCount x = r}
    · simp only [Set.indicator_of_mem hx]
      exact ENNReal.prod_ne_top fun _ _ => PMF.apply_ne_top _ _
    · simp [Set.indicator_of_notMem hx]


/-- Closed form of the conditional positive-child count, with the positive-mass convolution
still packaged. -/
theorem positiveChildren_count_formula_conv {m : ℕ} (hm : 2 ≤ m) (Y : PMF ℕ) (p : ℝ)
    (n k r : ℕ) (hk : 0 < k) (hr : 1 ≤ r) (_hrm : r ≤ m) :
    (ProbabilityTheory.cond
      (Measure.pi fun _ : Fin m => (law m Y p n).toMeasure)
      {x | childArrayRoot x = k} {x | childPositiveCount x = r}).toReal =
      ((m.choose r : ℝ) * (prob m Y p n 0) ^ (m - r)) /
        ((m : ℝ) * ((m : ℝ) - 1) ^ (r - 1) * wPos m Y p (n + 1) k) *
          convPow (wPos m Y p n) r (k + 1) := by
  have hnext : (sumLaw (law m Y p n) m (k + 1)).toReal = prob m Y p (n + 1) k := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    simp only [prob, law_succ]
    rw [step_apply_succ]
  rw [conditional_positive_child_count_toReal m (law m Y p n) hk r,
    sum_countChildVectors m (law m Y p n) hk r, hnext]
  have hprob := next_prob_eq_wPos_div hm Y p n k (Nat.ne_of_gt hk)
  have hconv := convPow_tiltedCoeff m (law m Y p n) r (k + 1)
  change convPow (wPos m Y p n) r (k + 1) =
    ((m : ℝ) - 1) ^ r * (m : ℝ) ^ (k + 1) *
      convPow (posMass (law m Y p n)) r (k + 1) at hconv
  by_cases hw : wPos m Y p (n + 1) k = 0
  · have hp : prob m Y p (n + 1) k = 0 := by rw [hprob, hw]; simp
    simp [hp, hw]
  · have hmR : (m : ℝ) ≠ 0 := by positivity
    have hβ : (m : ℝ) - 1 ≠ 0 := by
      have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
      linarith
    have hrpow : ((m : ℝ) - 1) ^ r =
        ((m : ℝ) - 1) ^ (r - 1) * ((m : ℝ) - 1) := by
      calc
        ((m : ℝ) - 1) ^ r = ((m : ℝ) - 1) ^ ((r - 1) + 1) := by congr 1; omega
        _ = ((m : ℝ) - 1) ^ (r - 1) * ((m : ℝ) - 1) := pow_succ _ _
    rw [hprob, hconv, hrpow, pow_succ]
    simp only [prob]
    field_simp

/-- **Item 10 (`eq:tree-kernel`)**: the conditional probability of `r` positive children is the
binomial/zero-mass prefactor times the ordered positive-composition sum. -/
theorem positiveChildren_count_formula {m : ℕ} (hm : 2 ≤ m) (Y : PMF ℕ) (p : ℝ)
    (n k r : ℕ) (hk : 0 < k) (hr : 1 ≤ r) (hrm : r ≤ m) :
    (ProbabilityTheory.cond
      (Measure.pi fun _ : Fin m => (law m Y p n).toMeasure)
      {x | childArrayRoot x = k} {x | childPositiveCount x = r}).toReal =
      ((m.choose r : ℝ) * (prob m Y p n 0) ^ (m - r)) /
        ((m : ℝ) * ((m : ℝ) - 1) ^ (r - 1) * wPos m Y p (n + 1) k) *
          ∑ i ∈ positiveCompositions r (k + 1), ∏ t, wPos m Y p n (i t) := by
  rw [positiveChildren_count_formula_conv hm Y p n k r hk hr hrm,
    convPow_eq_sum_positiveCompositions _ (wPos_zero m Y p n)]


/-- Conditioning a product on `A × E` and testing `B × univ` cancels the exterior event.
The split is the explicit no-strict-descendant condition: `B` reads only the first coordinate,
while the exploration/exterior event reads only the second coordinate apart from `A`. -/
theorem cond_prod_exterior {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A B : Set α} {E : Set β} (hB : MeasurableSet B) (hE : ν E ≠ 0) :
    ProbabilityTheory.cond (μ.prod ν) (A ×ˢ E) (B ×ˢ Set.univ) =
      ProbabilityTheory.cond μ A B := by
  have hinter : (A ×ˢ E) ∩ (B ×ˢ Set.univ) = (A ∩ B) ×ˢ E := by
    ext x
    simp [and_assoc, and_left_comm, and_comm]
  rw [ProbabilityTheory.cond_apply' (hB.prod MeasurableSet.univ), hinter,
    Measure.prod_prod, Measure.prod_prod, ProbabilityTheory.cond_apply' hB]
  rw [ENNReal.mul_inv (Or.inr (measure_ne_top ν E)) (Or.inl (measure_ne_top μ A))]
  calc
    ((μ A)⁻¹ * (ν E)⁻¹) * (μ (A ∩ B) * ν E) =
        (ν E)⁻¹ * (ν E * ((μ A)⁻¹ * μ (A ∩ B))) := by ac_rfl
    _ = (μ A)⁻¹ * μ (A ∩ B) :=
      ENNReal.inv_mul_cancel_left hE (measure_ne_top ν E)

/-- **Item 11, fixed frontier with exterior information.**  The frontier roots are conditioned
to `k`; the exterior event `E k` may depend on those masses and on the exterior coordinate but
not on the strict-descendant arrays.  Every descendant rectangle has the product of the
separately root-conditioned laws. -/
theorem fixed_frontier_factorization {ι ε : Type*} [Fintype ι] [MeasurableSpace ε]
    (m : ℕ) (Y : PMF ℕ) (p : ℝ) (H k : ι → ℕ)
    (ν : Measure ε) [IsProbabilityMeasure ν] (E : (ι → ℕ) → Set ε)
    (B : (i : ι) → Set (DerridaRetaux.LeafArray m (H i)))
    (hB : ∀ i, MeasurableSet (B i)) (hE : ν (E k) ≠ 0) :
    ProbabilityTheory.cond
      ((Measure.pi fun i =>
        Measure.pi fun _ : Fin (H i) → Fin m => (initLaw Y p).toMeasure).prod ν)
      ((Set.pi Set.univ fun i => {a | treeRoot m (H i) a = k i}) ×ˢ E k)
      ((Set.pi Set.univ B) ×ˢ Set.univ) =
      ∏ i, ProbabilityTheory.cond
        (Measure.pi fun _ : Fin (H i) → Fin m => (initLaw Y p).toMeasure)
        {a | treeRoot m (H i) a = k i} (B i) := by
  have hBpi : MeasurableSet (Set.pi Set.univ B) := by
    simpa [Set.pi] using (MeasurableSet.univ_pi' hB)
  calc
    ProbabilityTheory.cond
      ((Measure.pi fun i =>
        Measure.pi fun _ : Fin (H i) → Fin m => (initLaw Y p).toMeasure).prod ν)
      ((Set.pi Set.univ fun i => {a | treeRoot m (H i) a = k i}) ×ˢ E k)
      ((Set.pi Set.univ B) ×ˢ Set.univ) =
      ProbabilityTheory.cond
        (Measure.pi fun i => Measure.pi fun _ : Fin (H i) → Fin m => (initLaw Y p).toMeasure)
        (Set.pi Set.univ fun i => {a | treeRoot m (H i) a = k i}) (Set.pi Set.univ B) :=
      cond_prod_exterior _ _ hBpi hE
    _ = ∏ i, ProbabilityTheory.cond
        (Measure.pi fun _ : Fin (H i) → Fin m => (initLaw Y p).toMeasure)
        {a | treeRoot m (H i) a = k i} (B i) :=
      fixed_frontier_subtrees_factorization m Y p H k B hB

/-- **Item 12, no-strict-descendant exploration slices.**  On each fixed exploration slice the
conditioning event is `A k × X k g`; hence strict descendants occur only in the test coordinate.
Averaging over the countable possible locations `g` preserves the conditional law. -/
theorem stopping_frontier_factorization_exterior {Ω κ ε : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ε]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure ε) [IsProbabilityMeasure ν]
    (γ : κ → Type*) [∀ k, Countable (γ k)]
    (A B : κ → Set Ω) (X : (k : κ) → γ k → Set ε)
    (hA : ∀ k, MeasurableSet (A k)) (hB : ∀ k, MeasurableSet (B k))
    (hX : ∀ k g, MeasurableSet (X k g))
    (hdisjoint : ∀ k, Pairwise (Function.onFun Disjoint
      (fun g => A k ×ˢ X k g)))
    (hXne : ∀ k g, ν (X k g) ≠ 0)
    (hne : ∀ k, (μ.prod ν) (⋃ g, A k ×ˢ X k g) ≠ 0) (k : κ) :
    ProbabilityTheory.cond (μ.prod ν) (⋃ g, A k ×ˢ X k g)
      (B k ×ˢ Set.univ) = ProbabilityTheory.cond μ (A k) (B k) := by
  apply stopping_frontier_factorization (μ.prod ν) γ
    (fun k g => A k ×ˢ X k g) (fun k => B k ×ˢ Set.univ)
    (fun k => ProbabilityTheory.cond μ (A k) (B k))
  · intro k g
    exact (hA k).prod (hX k g)
  · intro k
    exact (hB k).prod MeasurableSet.univ
  · exact hdisjoint
  · intro k g
    exact cond_prod_exterior μ ν (hB k) (hXne k g)
  · exact hne

/-- Tree-specialized stopping-frontier factorization: after the locations are forgotten, the
strict-descendant arrays have the product of their individual root-conditioned subtree laws. -/
theorem stopping_frontier_tree_factorization {ι κ ε : Type*} [Fintype ι] [MeasurableSpace ε]
    (m : ℕ) (Y : PMF ℕ) (p : ℝ) (H : ι → ℕ) (mass : κ → ι → ℕ)
    (ν : Measure ε) [IsProbabilityMeasure ν] (γ : κ → Type*) [∀ k, Countable (γ k)]
    (X : (k : κ) → γ k → Set ε)
    (B : (i : ι) → Set (DerridaRetaux.LeafArray m (H i)))
    (hB : ∀ i, MeasurableSet (B i)) (hX : ∀ k g, MeasurableSet (X k g))
    (hdisjoint : ∀ k, Pairwise (Function.onFun Disjoint (fun g =>
      (Set.pi Set.univ fun i => {a | treeRoot m (H i) a = mass k i}) ×ˢ X k g)))
    (hXne : ∀ k g, ν (X k g) ≠ 0)
    (hne : ∀ k, ((Measure.pi fun i =>
      Measure.pi fun _ : Fin (H i) → Fin m => (initLaw Y p).toMeasure).prod ν)
        (⋃ g, (Set.pi Set.univ fun i => {a | treeRoot m (H i) a = mass k i}) ×ˢ X k g) ≠ 0)
    (k : κ) :
    ProbabilityTheory.cond
      ((Measure.pi fun i =>
        Measure.pi fun _ : Fin (H i) → Fin m => (initLaw Y p).toMeasure).prod ν)
      (⋃ g, (Set.pi Set.univ fun i => {a | treeRoot m (H i) a = mass k i}) ×ˢ X k g)
      ((Set.pi Set.univ B) ×ˢ Set.univ) =
      ∏ i, ProbabilityTheory.cond
        (Measure.pi fun _ : Fin (H i) → Fin m => (initLaw Y p).toMeasure)
        {a | treeRoot m (H i) a = mass k i} (B i) := by
  have hroot : ∀ k, MeasurableSet
      (Set.pi Set.univ fun i => {a | treeRoot m (H i) a = mass k i}) := by
    intro k
    simpa [Set.pi] using (MeasurableSet.univ_pi' (fun i =>
      (measurable_treeRoot m (H i)) (measurableSet_singleton (mass k i))))
  have hBpi : MeasurableSet (Set.pi Set.univ B) := by
    simpa [Set.pi] using (MeasurableSet.univ_pi' hB)
  calc
    ProbabilityTheory.cond
      ((Measure.pi fun i =>
        Measure.pi fun _ : Fin (H i) → Fin m => (initLaw Y p).toMeasure).prod ν)
      (⋃ g, (Set.pi Set.univ fun i => {a | treeRoot m (H i) a = mass k i}) ×ˢ X k g)
      ((Set.pi Set.univ B) ×ˢ Set.univ) =
      ProbabilityTheory.cond
        (Measure.pi fun i => Measure.pi fun _ : Fin (H i) → Fin m => (initLaw Y p).toMeasure)
        (Set.pi Set.univ fun i => {a | treeRoot m (H i) a = mass k i}) (Set.pi Set.univ B) :=
      stopping_frontier_factorization_exterior _ _ γ _ _ X hroot (fun _ => hBpi) hX
        hdisjoint hXne hne k
    _ = ∏ i, ProbabilityTheory.cond
        (Measure.pi fun _ : Fin (H i) → Fin m => (initLaw Y p).toMeasure)
        {a | treeRoot m (H i) a = mass k i} (B i) :=
      fixed_frontier_subtrees_factorization m Y p H (mass k) B hB

/-- Ordered multiplicative law for successive exploration steps.  If the next exploration slice
is exactly the preceding slice intersected with its newly exposed event, the conditional atom
laws multiply in order. -/
theorem ordered_exploration_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S C : ℕ → Set Ω) (c : ℕ → ℝ≥0∞)
    (hC : ∀ j, MeasurableSet (C j))
    (hnext : ∀ j, S (j + 1) = S j ∩ C j)
    (hcond : ∀ j, ProbabilityTheory.cond μ (S j) (C j) = c j) (n : ℕ) :
    μ (S n) = μ (S 0) * ∏ j ∈ Finset.range n, c j := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [hnext n, measure_inter_eq_mul_cond μ (hC n) (c n) (hcond n), ih,
        Finset.prod_range_succ]
      ac_rfl

/-- **Item 13a (`lem:tree-chain`)**: multiplicative law along successive unary exploration
frontiers.  Each factor is supplied by the no-strict-descendant unary frontier factorization,
and the next frontier is exactly the previous exploration intersected with its newly exposed event. -/
theorem unary_chain_ordered_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (γ : ℕ → Type*)
    [∀ k, Countable (γ k)] (E : (k : ℕ) → γ k → Set Ω)
    (B : ℕ → Set Ω) (P : ℕ → ℝ≥0∞) (hE : ∀ k g, MeasurableSet (E k g))
    (hB : ∀ k, MeasurableSet (B k))
    (hdisjoint : ∀ k, Pairwise (Function.onFun Disjoint (E k)))
    (hfixed : ∀ k g, ProbabilityTheory.cond μ (E k g) (B k) = P k)
    (hne : ∀ k, μ (⋃ g, E k g) ≠ 0)
    (hnext : ∀ j, (⋃ g, E (j + 1) g) = (⋃ g, E j g) ∩ B j) (n : ℕ) :
    μ (⋃ g, E n g) = μ (⋃ g, E 0 g) * ∏ j ∈ Finset.range n, P j := by
  apply ordered_exploration_probability μ (fun k => ⋃ g, E k g) B P hB hnext
  intro j
  exact unary_chain_factorization μ γ E B P hE hB hdisjoint hfixed hne j

/-- **Item 13b (`lem:tree-generations`)**: the corresponding ordered induction over cell
 generations, with each next-event factor conditional on all preceding generations. -/
theorem cell_generations_ordered_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (γ : ℕ → Type*)
    [∀ k, Countable (γ k)] (E : (k : ℕ) → γ k → Set Ω)
    (B : ℕ → Set Ω) (P : ℕ → ℝ≥0∞) (hE : ∀ k g, MeasurableSet (E k g))
    (hB : ∀ k, MeasurableSet (B k))
    (hdisjoint : ∀ k, Pairwise (Function.onFun Disjoint (E k)))
    (hfixed : ∀ k g, ProbabilityTheory.cond μ (E k g) (B k) = P k)
    (hne : ∀ k, μ (⋃ g, E k g) ≠ 0)
    (hnext : ∀ j, (⋃ g, E (j + 1) g) = (⋃ g, E j g) ∩ B j) (n : ℕ) :
    μ (⋃ g, E n g) = μ (⋃ g, E 0 g) * ∏ j ∈ Finset.range n, P j := by
  apply ordered_exploration_probability μ (fun k => ⋃ g, E k g) B P hB hnext
  intro j
  exact cell_generations_factorization μ γ E B P hE hB hdisjoint hfixed hne j

/-- Finite-measure form of `measure_inter_eq_mul_cond`; zero-probability slices make both sides
vanish and need no separate disintegration exception. -/
theorem measure_inter_eq_mul_cond_finite {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {E B : Set Ω} (hB : MeasurableSet B) (c : ℝ≥0∞)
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

/-- Total probability over the countable values of a skeleton. -/
theorem skeleton_conditional_total {Ω σ : Type*} [MeasurableSpace Ω] [MeasurableSpace σ]
    [MeasurableSingletonClass σ] [Countable σ]
    (μ : Measure Ω) [IsFiniteMeasure μ] (S : Ω → σ) (hS : Measurable S)
    {B : Set Ω} (hB : MeasurableSet B) :
    (∑' s, μ (S ⁻¹' {s}) * ProbabilityTheory.cond μ (S ⁻¹' {s}) B) = μ B := by
  have hE (s : σ) : MeasurableSet (S ⁻¹' {s}) := hS (measurableSet_singleton s)
  have hdisjoint : Pairwise (Function.onFun Disjoint (fun s => S ⁻¹' {s} ∩ B)) := by
    intro s t hst
    apply Set.disjoint_left.mpr
    intro x hxs hxt
    apply hst
    have hs : S x = s := hxs.1
    have ht : S x = t := hxt.1
    exact hs.symm.trans ht
  simp_rw [← measure_inter_eq_mul_cond_finite μ hB _ rfl]
  rw [← measure_iUnion hdisjoint (fun s => (hE s).inter hB)]
  congr 1
  rw [← Set.iUnion_inter]
  ext x
  simp

/-- A full-array law conditional on a skeleton value, constructed from the already
root-conditioned array measure. -/
noncomputable def arrayConditionalOnSkeleton {Ω σ : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : Set Ω) (S : Ω → σ) (s : σ) : Measure Ω :=
  ProbabilityTheory.cond (ProbabilityTheory.cond μ A) (S ⁻¹' {s})

/-- **Item 14 (`array_conditional_on_skeleton`)**: weighting the full-array conditional versions
by the skeleton probabilities reconstructs the root-conditioned law on every measurable event. -/
theorem array_conditional_on_skeleton {Ω σ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace σ] [MeasurableSingletonClass σ] [Countable σ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Set Ω) (S : Ω → σ) (hS : Measurable S)
    {B : Set Ω} (hB : MeasurableSet B) :
    (∑' s, ProbabilityTheory.cond μ A (S ⁻¹' {s}) *
      arrayConditionalOnSkeleton μ A S s B) = ProbabilityTheory.cond μ A B := by
  exact skeleton_conditional_total (ProbabilityTheory.cond μ A) S hS hB



end DerridaRetaux.Genealogy

end
