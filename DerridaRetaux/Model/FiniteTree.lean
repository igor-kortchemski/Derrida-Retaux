module

public import DerridaRetaux.Model.Law
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Realizing the recursion on finite complete trees

A leaf array of height `H` is a function on words `Fin H → Fin m`.  The root map is
kept explicit: at height `H + 1` it applies the recursion to the `m` subtrees obtained
by fixing the first letter of every word.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal BigOperators
open MeasureTheory

namespace DerridaRetaux

/-- Leaf arrays on the complete `m`-ary tree of height `H`, indexed by words of length `H`. -/
abbrev LeafArray (m H : ℕ) := (Fin H → Fin m) → ℕ

/-- The value at the root of the complete tree, computed from the leaves. -/
def treeRoot (m : ℕ) : ∀ H : ℕ, LeafArray m H → ℕ
  | 0, x => x (fun i => Fin.elim0 i)
  | H + 1, x => (∑ j : Fin m, treeRoot m H (fun w => x (Fin.cons j w))) - 1

@[simp] theorem treeRoot_zero (m : ℕ) (x : LeafArray m 0) :
    treeRoot m 0 x = x (fun i => Fin.elim0 i) := rfl

@[simp] theorem treeRoot_succ (m H : ℕ) (x : LeafArray m (H + 1)) :
    treeRoot m (H + 1) x = (∑ j : Fin m, treeRoot m H (fun w => x (Fin.cons j w))) - 1 := rfl

/-- The root map is measurable (automatic on these discrete spaces). -/
theorem measurable_treeRoot (m H : ℕ) : Measurable (treeRoot m H) := by
  exact measurable_of_countable _

/-- The equivalence between a first letter together with its suffix and a nonempty word. -/
def leafSplitEquiv (m H : ℕ) :
    (Fin m × (Fin H → Fin m)) ≃ (Fin (H + 1) → Fin m) where
  toFun jw := Fin.cons jw.1 jw.2
  invFun w := (w 0, Fin.tail w)
  left_inv jw := by ext <;> simp
  right_inv w := Fin.cons_self_tail w

/-- The root value is bounded by the sum of all leaves. -/
theorem treeRoot_le_sum (m : ℕ) (_hm : 1 ≤ m) (H : ℕ) (x : LeafArray m H) :
    treeRoot m H x ≤ ∑ w, x w := by
  induction H with
  | zero =>
      have harg : (fun i : Fin 0 => Fin.elim0 i) = (default : Fin 0 → Fin m) :=
        Subsingleton.elim _ _
      simp [treeRoot_zero, harg]
  | succ H ih =>
      calc
        treeRoot m (H + 1) x ≤ ∑ j : Fin m, treeRoot m H (fun w => x (Fin.cons j w)) :=
          Nat.sub_le _ _
        _ ≤ ∑ j : Fin m, ∑ w, x (Fin.cons j w) := Finset.sum_le_sum fun j _ => ih _
        _ = ∑ jw : Fin m × (Fin H → Fin m), x (Fin.cons jw.1 jw.2) :=
          by rw [Fintype.sum_prod_type]
        _ = ∑ w, x w := Fintype.sum_equiv (leafSplitEquiv m H) _ _ (fun _ => rfl)

/-- The root map is monotone in all leaf coordinates simultaneously. -/
theorem treeRoot_mono (m H : ℕ) {x y : LeafArray m H} (hxy : x ≤ y) :
    treeRoot m H x ≤ treeRoot m H y := by
  induction H with
  | zero => exact hxy _
  | succ H ih =>
      exact Nat.sub_le_sub_right
        (Finset.sum_le_sum fun j _ => ih (fun w => hxy (Fin.cons j w))) 1

/-- The root map is monotone when one leaf coordinate is increased. -/
theorem treeRoot_mono_update (m H : ℕ) (x : LeafArray m H) (w : Fin H → Fin m)
    {a b : ℕ} (hab : a ≤ b) :
    treeRoot m H (Function.update x w a) ≤ treeRoot m H (Function.update x w b) := by
  apply treeRoot_mono
  intro v
  by_cases h : v = w <;> simp [Function.update, h, hab]

private theorem cast_sub_one_sub_le {a b : ℕ} (hab : a ≤ b) :
    ((b - 1 : ℕ) : ℝ) - ((a - 1 : ℕ) : ℝ) ≤ (b : ℝ) - a := by
  have h : ((b - 1 : ℕ) : ℝ) + a ≤ b + ((a - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show (b - 1) + a ≤ b + (a - 1) by omega)
  linarith

/-- Moving from `x` to a coordinatewise larger `x'` increases the root by at most the sum
of all coordinate increments, measured in the real numbers. -/
theorem treeRoot_sub_le_sum_sub (m : ℕ) (_hm : 1 ≤ m) (H : ℕ) {x y : LeafArray m H}
    (hxy : x ≤ y) :
    (treeRoot m H y : ℝ) - treeRoot m H x ≤ ∑ w, ((y w : ℝ) - x w) := by
  induction H with
  | zero =>
      have harg : (fun i : Fin 0 => Fin.elim0 i) = (default : Fin 0 → Fin m) :=
        Subsingleton.elim _ _
      simp [treeRoot_zero, harg]
  | succ H ih =>
      calc
        (treeRoot m (H + 1) y : ℝ) - treeRoot m (H + 1) x ≤
            ((∑ j : Fin m, treeRoot m H (fun w => y (Fin.cons j w)) : ℕ) : ℝ) -
              ((∑ j : Fin m, treeRoot m H (fun w => x (Fin.cons j w)) : ℕ) : ℝ) :=
          cast_sub_one_sub_le
            (Finset.sum_le_sum fun j _ => treeRoot_mono m H (fun w => hxy (Fin.cons j w)))
        _ = ∑ j : Fin m, ((treeRoot m H (fun w => y (Fin.cons j w)) : ℝ) -
              treeRoot m H (fun w => x (Fin.cons j w))) := by
            rw [Nat.cast_sum, Nat.cast_sum, Finset.sum_sub_distrib]
        _ ≤ ∑ j : Fin m, ∑ w, ((y (Fin.cons j w) : ℝ) - x (Fin.cons j w)) :=
          Finset.sum_le_sum fun j _ => ih (fun w => hxy _)
        _ = ∑ jw : Fin m × (Fin H → Fin m), ((y (Fin.cons jw.1 jw.2) : ℝ) -
              x (Fin.cons jw.1 jw.2)) := by rw [Fintype.sum_prod_type]
        _ = ∑ w, ((y w : ℝ) - x w) := Fintype.sum_equiv (leafSplitEquiv m H) _ _ (fun _ => rfl)

/-- Currying finite product spaces preserves product measures. -/
theorem measurePreserving_piCurry {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] {X : (i : ι) → κ i → Type*}
    [∀ i j, MeasurableSpace (X i j)] {μ : (i : ι) → (j : κ i) → Measure (X i j)}
    [∀ i j, SigmaFinite (μ i j)] :
    MeasurePreserving (MeasurableEquiv.piCurry X)
      (Measure.pi fun z : Σ i, κ i => μ z.1 z.2)
      (Measure.pi fun i => Measure.pi (μ i)) := by
  let e := MeasurableEquiv.piCurry X
  refine ⟨e.measurable, (MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq e).mpr ?_⟩
  apply Measure.pi_eq
  intro s hs
  rw [MeasurableEquiv.map_apply]
  have hpre : e.symm ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ (fun i => Set.pi Set.univ (fun j => s ⟨i, j⟩)) := by
    ext a
    constructor
    · intro ha i _ j _
      exact ha ⟨i, j⟩ (Set.mem_univ _)
    · intro ha z _
      exact ha z.1 (Set.mem_univ _) z.2 (Set.mem_univ _)
  rw [hpre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_sigma (fun z => μ z.1 z.2 (s z))).symm

/-- The equivalence between a word of positive length and its first-letter/suffix pair,
with the dependent indexing used by product measures. -/
def leafSigmaEquiv (m H : ℕ) :
    (Σ _ : Fin m, (Fin H → Fin m)) ≃ (Fin (H + 1) → Fin m) where
  toFun jw := Fin.cons jw.1 jw.2
  invFun w := ⟨w 0, Fin.tail w⟩
  left_inv jw := by ext <;> simp
  right_inv w := Fin.cons_self_tail w

/-- The product law on `m` independent full leaf arrays is the pushforward of the
product law on all words, under fixing the first letter. -/
theorem map_leafSplit_pi (m H : ℕ) (μ : PMF ℕ) :
    (Measure.pi fun _ : Fin (H + 1) → Fin m => μ.toMeasure).map
        (fun x j w => x (Fin.cons j w)) =
      Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin H → Fin m => μ.toMeasure := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin (H + 1) → Fin m => ℕ)
    (leafSigmaEquiv m H)
  have he0 : MeasurePreserving e
      (Measure.pi fun _ : Σ _ : Fin m, (Fin H → Fin m) => μ.toMeasure)
      (Measure.pi fun _ : Fin (H + 1) → Fin m => μ.toMeasure) :=
    by
      simpa [e] using (measurePreserving_piCongrLeft
        (α := fun _ : Fin (H + 1) → Fin m => ℕ)
        (μ := fun _ : Fin (H + 1) → Fin m => μ.toMeasure) (leafSigmaEquiv m H))
  have he : MeasurePreserving e.symm
      (Measure.pi fun _ : Fin (H + 1) → Fin m => μ.toMeasure)
      (Measure.pi fun _ : Σ _ : Fin m, (Fin H → Fin m) => μ.toMeasure) :=
    MeasurePreserving.symm e he0
  have hc := measurePreserving_piCurry
    (μ := fun _ : Fin m => fun _ : Fin H → Fin m => μ.toMeasure)
  exact ((hc.comp he).map_eq)

/-- Finite-tree realization: the root of a tree with i.i.d. leaves of law `μ` has law
`(step m)^[H] μ`. -/
theorem treeRoot_law (m : ℕ) (_hm : 1 ≤ m) (μ : PMF ℕ) (H : ℕ) :
    (Measure.pi fun _ : Fin H → Fin m => μ.toMeasure).map (treeRoot m H) =
      ((step m)^[H] μ).toMeasure := by
  induction H with
  | zero =>
      let e := MeasurableEquiv.piUnique (fun _ : Fin 0 → Fin m => ℕ)
      have hp := measurePreserving_piUnique (fun _ : Fin 0 → Fin m => μ.toMeasure)
      have hfun : treeRoot m 0 = e := by
        funext x
        exact congrArg x (Subsingleton.elim _ _)
      rw [hfun]
      exact hp.map_eq
  | succ H ih =>
      let split : LeafArray m (H + 1) → Fin m → LeafArray m H :=
        fun x j w => x (Fin.cons j w)
      let roots : (Fin m → LeafArray m H) → (Fin m → ℕ) := fun r j => treeRoot m H (r j)
      let S : (Fin m → ℕ) → ℕ := fun r => ∑ j, r j
      let T : ℕ → ℕ := fun a => a - 1
      have hsplit : Measurable split := measurable_of_countable _
      have hroots : Measurable roots := measurable_of_countable _
      have hS : Measurable S := measurable_of_countable _
      have hT : Measurable T := measurable_of_countable _
      have hcomp : treeRoot m (H + 1) = T ∘ S ∘ roots ∘ split := rfl
      rw [hcomp, Function.iterate_succ_apply']
      calc
        (Measure.pi fun _ : Fin (H + 1) → Fin m => μ.toMeasure).map (T ∘ S ∘ roots ∘ split) =
            ((Measure.pi fun _ : Fin (H + 1) → Fin m => μ.toMeasure).map split).map
              (T ∘ S ∘ roots) :=
          (Measure.map_map (hT.comp (hS.comp hroots)) hsplit).symm
        _ = ((Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin H → Fin m => μ.toMeasure).map
              roots).map (T ∘ S) := by
            rw [map_leafSplit_pi]
            exact (Measure.map_map (hT.comp hS) hroots).symm.trans (by rfl)
        _ = ((Measure.pi fun _ : Fin m => ((step m)^[H] μ).toMeasure).map S).map T := by
            rw [Measure.pi_map_pi (fun _ => (measurable_treeRoot m H).aemeasurable)]
            simp_rw [ih]
            exact (Measure.map_map hT hS).symm
        _ = (sumLaw ((step m)^[H] μ) m).toMeasure.map T := by
            rw [sumLaw_toMeasure]
        _ = (step m ((step m)^[H] μ)).toMeasure := by
            change (sumLaw ((step m)^[H] μ) m).toMeasure.map (fun a : ℕ => a - 1) = _
            exact PMF.toMeasure_map (fun a : ℕ => a - 1) (sumLaw ((step m)^[H] μ) m) (by fun_prop)



/-- The real first moment of a PMF on the natural numbers. -/
noncomputable def pmfMean (μ : PMF ℕ) : ℝ := ∑' k : ℕ, (k : ℝ) * (μ k).toReal

/-- The weighted first-moment sequence for a PMF. -/
abbrev pmfMeanTerm (μ : PMF ℕ) (k : ℕ) : ℝ := (k : ℝ) * (μ k).toReal

theorem pmfMean_nonneg (μ : PMF ℕ) : 0 ≤ pmfMean μ := by
  exact tsum_nonneg fun k => mul_nonneg (Nat.cast_nonneg k) ENNReal.toReal_nonneg

/-- Finite real first-moment sums are exactly the integrability condition for the natural
casting map on a PMF. -/
theorem integrable_natCast_pmf_iff (μ : PMF ℕ) :
    Integrable (fun k : ℕ => (k : ℝ)) μ.toMeasure ↔ Summable (pmfMeanTerm μ) := by
  constructor
  · intro hi
    rw [← Measure.sum_smul_dirac μ.toMeasure] at hi
    have hs := hi.summable_integral
    simpa only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      integral_smul_measure, integral_dirac, Real.norm_natCast, smul_eq_mul,
      Nat.cast_nonneg, abs_of_nonneg, mul_comm] using hs
  · intro hs
    rw [← Measure.sum_smul_dirac μ.toMeasure]
    apply integrable_sum_dirac
    · intro i
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      exact PMF.apply_ne_top μ i
    · simpa only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        Real.norm_natCast, Nat.cast_nonneg, abs_of_nonneg, mul_comm] using hs

/-- The integral/series formula for the first moment. -/
theorem integral_natCast_pmf (μ : PMF ℕ) (h : Summable (pmfMeanTerm μ)) :
    ∫ k : ℕ, (k : ℝ) ∂μ.toMeasure = pmfMean μ := by
  rw [PMF.integral_eq_tsum μ _ ((integrable_natCast_pmf_iff μ).mpr h)]
  simp only [pmfMean, smul_eq_mul, mul_comm]

/-- The first moment of each coordinate under a finite independent product. -/
theorem integral_pi_eval_nat {ι : Type*} [Fintype ι] (μ : PMF ℕ)
    (h : Summable (pmfMeanTerm μ)) (i : ι) :
    ∫ x : ι → ℕ, (x i : ℝ) ∂(Measure.pi fun _ => μ.toMeasure) = pmfMean μ := by
  have hi : Integrable (fun k : ℕ => (k : ℝ)) μ.toMeasure :=
    (integrable_natCast_pmf_iff μ).mpr h
  calc
    ∫ x : ι → ℕ, (x i : ℝ) ∂(Measure.pi fun _ => μ.toMeasure) =
        ∫ k : ℕ, (k : ℝ) ∂((Measure.pi fun _ : ι => μ.toMeasure).map (Function.eval i)) := by
      symm
      exact integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)
    _ = ∫ k : ℕ, (k : ℝ) ∂μ.toMeasure := by
      rw [(measurePreserving_eval (fun _ : ι => μ.toMeasure) i).map_eq]
    _ = pmfMean μ := integral_natCast_pmf μ h

/-- The mean of an `m`-fold independent sum is `m` times the original mean. -/
theorem sumLaw_pmfMean (m : ℕ) (μ : PMF ℕ) (h : Summable (pmfMeanTerm μ)) :
    Summable (pmfMeanTerm (sumLaw μ m)) ∧ pmfMean (sumLaw μ m) = m * pmfMean μ := by
  let π := Measure.pi fun _ : Fin m => μ.toMeasure
  let S : (Fin m → ℕ) → ℕ := fun x => ∑ i, x i
  have heval (i : Fin m) : Integrable (fun x : Fin m → ℕ => (x i : ℝ)) π := by
    exact (measurePreserving_eval (fun _ : Fin m => μ.toMeasure) i).integrable_comp_of_integrable
      ((integrable_natCast_pmf_iff μ).mpr h)
  have hsum : Integrable (fun x : Fin m → ℕ => (S x : ℝ)) π := by
    simp only [S, Nat.cast_sum]
    exact integrable_finsetSum _ (fun i _ => heval i)
  have hsmap : Integrable (fun k : ℕ => (k : ℝ)) ((sumLaw μ m).toMeasure) := by
    rw [sumLaw_toMeasure]
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr hsum
  have hs : Summable (pmfMeanTerm (sumLaw μ m)) := (integrable_natCast_pmf_iff _).mp hsmap
  refine ⟨hs, ?_⟩
  calc
    pmfMean (sumLaw μ m) = ∫ k : ℕ, (k : ℝ) ∂(sumLaw μ m).toMeasure :=
      (integral_natCast_pmf _ hs).symm
    _ = ∫ x : Fin m → ℕ, (S x : ℝ) ∂π := by
      rw [sumLaw_toMeasure]
      exact integral_map (by fun_prop) (by fun_prop)
    _ = ∑ i : Fin m, ∫ x : Fin m → ℕ, (x i : ℝ) ∂π := by
      simp only [S, Nat.cast_sum]
      exact integral_finsetSum _ (fun i _ => heval i)
    _ = ∑ _i : Fin m, pmfMean μ := by
      apply Finset.sum_congr rfl
      intro i _
      exact integral_pi_eval_nat μ h i
    _ = m * pmfMean μ := by simp

private theorem cast_nat_sub_one_le (a : ℕ) : (a : ℝ) - 1 ≤ ((a - 1 : ℕ) : ℝ) := by
  cases a <;> simp

/-- One-step first-moment propagation, including preservation of summability. -/
theorem step_pmfMean_bounds {m : ℕ} (_hm : 1 ≤ m) (μ : PMF ℕ)
    (h : Summable (pmfMeanTerm μ)) :
    Summable (pmfMeanTerm (step m μ)) ∧
      (m : ℝ) * pmfMean μ - 1 ≤ pmfMean (step m μ) ∧
      pmfMean (step m μ) ≤ (m : ℝ) * pmfMean μ := by
  obtain ⟨hsum_s, hsum⟩ := sumLaw_pmfMean m μ h
  let π := Measure.pi fun _ : Fin m => μ.toMeasure
  let S : (Fin m → ℕ) → ℕ := fun x => ∑ i, x i
  have hsumint : Integrable (fun x : Fin m → ℕ => (S x : ℝ)) π := by
    have hi : Integrable (fun k : ℕ => (k : ℝ)) μ.toMeasure :=
      (integrable_natCast_pmf_iff μ).mpr h
    simp only [S, Nat.cast_sum]
    exact integrable_finsetSum _ (fun i _ =>
      (measurePreserving_eval (fun _ : Fin m => μ.toMeasure) i).integrable_comp_of_integrable hi)
  have hsubint : Integrable (fun k : ℕ => ((k - 1 : ℕ) : ℝ)) (sumLaw μ m).toMeasure := by
    rw [sumLaw_toMeasure]
    apply (integrable_map_measure (by fun_prop) (by fun_prop)).mpr
    apply hsumint.mono (by fun_prop)
    filter_upwards with x
    change ‖((S x - 1 : ℕ) : ℝ)‖ ≤ ‖(S x : ℝ)‖
    simp only [Real.norm_natCast]
    exact_mod_cast Nat.sub_le (S x) 1
  have hstepint : Integrable (fun k : ℕ => (k : ℝ)) (step m μ).toMeasure := by
    rw [step, ← PMF.toMeasure_map (fun a : ℕ => a - 1) (sumLaw μ m) (by fun_prop)]
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr hsubint
  have hs : Summable (pmfMeanTerm (step m μ)) := (integrable_natCast_pmf_iff _).mp hstepint
  have hmean_sum : ∫ k : ℕ, (k : ℝ) ∂(sumLaw μ m).toMeasure = m * pmfMean μ :=
    (integral_natCast_pmf _ hsum_s).trans hsum
  have hmean_step : pmfMean (step m μ) = ∫ k : ℕ, ((k - 1 : ℕ) : ℝ) ∂(sumLaw μ m).toMeasure := by
    calc
      pmfMean (step m μ) = ∫ k : ℕ, (k : ℝ) ∂(step m μ).toMeasure :=
        (integral_natCast_pmf _ hs).symm
      _ = ∫ k : ℕ, (k : ℝ) ∂((sumLaw μ m).toMeasure.map (fun a => a - 1)) := by
        rw [PMF.toMeasure_map (fun a : ℕ => a - 1) (sumLaw μ m) (by fun_prop)]
        rfl
      _ = ∫ k : ℕ, ((k - 1 : ℕ) : ℝ) ∂(sumLaw μ m).toMeasure :=
        integral_map (by fun_prop) (by fun_prop)
  have hsumNatInt : Integrable (fun k : ℕ => (k : ℝ)) (sumLaw μ m).toMeasure :=
    (integrable_natCast_pmf_iff _).mpr hsum_s
  refine ⟨hs, ?_, ?_⟩
  · rw [← hmean_sum, hmean_step]
    have hi := integral_mono (hsumNatInt.sub (integrable_const 1)) hsubint
      (fun x => cast_nat_sub_one_le x)
    change (∫ x : ℕ, (x : ℝ) - 1 ∂(sumLaw μ m).toMeasure) ≤ _ at hi
    rw [integral_sub hsumNatInt (integrable_const 1)] at hi
    simpa using hi
  · rw [← hmean_sum, hmean_step]
    apply integral_mono hsubint hsumNatInt
    intro x
    change ((x - 1 : ℕ) : ℝ) ≤ (x : ℝ)
    exact_mod_cast Nat.sub_le x 1

/-- Discrepancy bound for an arbitrary coordinatewise coupling of two finite independent
leaf arrays. -/
theorem treeRoot_integral_sub_le (m H : ℕ) (hm : 1 ≤ m)
    (τ : (Fin H → Fin m) → Measure (ℕ × ℕ)) [∀ w, IsProbabilityMeasure (τ w)]
    (hord : ∀ w, ∀ᵐ z ∂τ w, z.1 ≤ z.2)
    (hint₁ : ∀ w, Integrable (fun z : ℕ × ℕ => (z.1 : ℝ)) (τ w))
    (hint₂ : ∀ w, Integrable (fun z : ℕ × ℕ => (z.2 : ℝ)) (τ w)) :
    (∫ z : (Fin H → Fin m) → (ℕ × ℕ), (treeRoot m H (fun w => (z w).2) : ℝ) ∂
        Measure.pi τ) -
      (∫ z : (Fin H → Fin m) → (ℕ × ℕ), (treeRoot m H (fun w => (z w).1) : ℝ) ∂
        Measure.pi τ) ≤
    ∑ w, ((∫ z : ℕ × ℕ, (z.2 : ℝ) ∂τ w) - ∫ z : ℕ × ℕ, (z.1 : ℝ) ∂τ w) := by
  let π := Measure.pi τ
  have hev1 (w : Fin H → Fin m) : Integrable (fun z : (Fin H → Fin m) → (ℕ × ℕ) =>
      ((z w).1 : ℝ)) π :=
    (measurePreserving_eval τ w).integrable_comp_of_integrable (hint₁ w)
  have hev2 (w : Fin H → Fin m) : Integrable (fun z : (Fin H → Fin m) → (ℕ × ℕ) =>
      ((z w).2 : ℝ)) π :=
    (measurePreserving_eval τ w).integrable_comp_of_integrable (hint₂ w)
  have hs1 : Integrable (fun z : (Fin H → Fin m) → (ℕ × ℕ) =>
      ((∑ w, (z w).1 : ℕ) : ℝ)) π := by
    simp only [Nat.cast_sum]
    exact integrable_finsetSum _ (fun w _ => hev1 w)
  have hs2 : Integrable (fun z : (Fin H → Fin m) → (ℕ × ℕ) =>
      ((∑ w, (z w).2 : ℕ) : ℝ)) π := by
    simp only [Nat.cast_sum]
    exact integrable_finsetSum _ (fun w _ => hev2 w)
  have hr1 : Integrable (fun z : (Fin H → Fin m) → (ℕ × ℕ) =>
      (treeRoot m H (fun w => (z w).1) : ℝ)) π := by
    apply hs1.mono (measurable_of_countable _).aestronglyMeasurable
    filter_upwards with z
    simp only [Real.norm_natCast]
    exact_mod_cast treeRoot_le_sum m hm H (fun w => (z w).1)
  have hr2 : Integrable (fun z : (Fin H → Fin m) → (ℕ × ℕ) =>
      (treeRoot m H (fun w => (z w).2) : ℝ)) π := by
    apply hs2.mono (measurable_of_countable _).aestronglyMeasurable
    filter_upwards with z
    simp only [Real.norm_natCast]
    exact_mod_cast treeRoot_le_sum m hm H (fun w => (z w).2)
  have hord' : ∀ᵐ z : (Fin H → Fin m) → (ℕ × ℕ) ∂π, (fun w => (z w).1) ≤ (fun w => (z w).2) := by
    exact (Measure.ae_pi_le_pi (μ := τ)) (Filter.eventually_pi hord)
  have hproj (w : Fin H → Fin m) (f : ℕ × ℕ → ℝ) (hf : AEStronglyMeasurable f (τ w)) :
      ∫ z : (Fin H → Fin m) → (ℕ × ℕ), f (z w) ∂π = ∫ z, f z ∂τ w := by
    calc
      ∫ z : (Fin H → Fin m) → (ℕ × ℕ), f (z w) ∂π =
          ∫ z, f z ∂(π.map (Function.eval w)) :=
        (integral_map (measurable_pi_apply w).aemeasurable
          ((measurePreserving_eval τ w).map_eq ▸ hf)).symm
      _ = ∫ z, f z ∂τ w := by rw [(measurePreserving_eval τ w).map_eq]
  rw [← integral_sub hr2 hr1]
  calc
    ∫ z, ((treeRoot m H (fun w => (z w).2) : ℝ) -
        (treeRoot m H (fun w => (z w).1) : ℝ)) ∂π ≤
      ∫ z, ∑ w, (((z w).2 : ℝ) - ((z w).1 : ℝ)) ∂π := by
        apply integral_mono_ae (hr2.sub hr1)
          (integrable_finsetSum _ (fun w _ => (hev2 w).sub (hev1 w)))
        filter_upwards [hord'] with z hz
        exact treeRoot_sub_le_sum_sub m hm H hz
    _ = ∑ w, ∫ z, (((z w).2 : ℝ) - ((z w).1 : ℝ)) ∂π :=
      integral_finsetSum _ (fun w _ => (hev2 w).sub (hev1 w))
    _ = ∑ w, ((∫ z : ℕ × ℕ, (z.2 : ℝ) ∂τ w) - ∫ z : ℕ × ℕ, (z.1 : ℝ) ∂τ w) := by
      apply Finset.sum_congr rfl
      intro w _
      rw [integral_sub (hev2 w) (hev1 w),
        hproj w (fun z => (z.2 : ℝ)) (hint₂ w).aestronglyMeasurable,
        hproj w (fun z => (z.1 : ℝ)) (hint₁ w).aestronglyMeasurable]



/-- For i.i.d. copies of one ordered coupling, the root discrepancy is at most `m^H`
times the discrepancy at one leaf. -/
theorem treeRoot_integral_sub_le_iid (m H : ℕ) (hm : 1 ≤ m) (τ : Measure (ℕ × ℕ))
    [IsProbabilityMeasure τ] (hord : ∀ᵐ z ∂τ, z.1 ≤ z.2)
    (hint₁ : Integrable (fun z : ℕ × ℕ => (z.1 : ℝ)) τ)
    (hint₂ : Integrable (fun z : ℕ × ℕ => (z.2 : ℝ)) τ) :
    (∫ z : (Fin H → Fin m) → (ℕ × ℕ), (treeRoot m H (fun w => (z w).2) : ℝ) ∂
        Measure.pi fun _ => τ) -
      (∫ z : (Fin H → Fin m) → (ℕ × ℕ), (treeRoot m H (fun w => (z w).1) : ℝ) ∂
        Measure.pi fun _ => τ) ≤
    (m : ℝ) ^ H * ((∫ z : ℕ × ℕ, (z.2 : ℝ) ∂τ) - ∫ z : ℕ × ℕ, (z.1 : ℝ) ∂τ) := by
  have h := treeRoot_integral_sub_le m H hm (fun _ => τ) (fun _ => hord)
    (fun _ => hint₁) (fun _ => hint₂)
  simpa [Finset.sum_const, nsmul_eq_mul, mul_sub] using h

end DerridaRetaux
