module

public import DerridaRetaux.Model.FiniteTree
public import DerridaRetaux.FreeEnergy.Basic
public import DerridaRetaux.Model.Moments
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

/-!
# Comparison of initial laws, restart and truncation

This module proves Lemma 5.1 (`lem:F`) for arbitrary integrable laws on the
natural numbers.  The truncation map sends the whole tail to zero; it does not
cap the tail at the cutoff.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal BigOperators Topology unitInterval
open Filter MeasureTheory Set

namespace DerridaRetaux

/-- The free energy of an arbitrary law.  It is zero outside the domain on
which the normalized first-moment limit is proved to exist. -/
noncomputable def freeEnergy (m : ℕ) (μ : PMF ℕ) : ℝ := by
  classical
  exact if h : 2 ≤ m ∧ Summable (pmfMeanTerm μ) then
    Classical.choose (freeEnergy_exists h.1 μ h.2)
  else 0

/-- The defining limit and the one-sided normalized-mean bounds. -/
theorem freeEnergy_spec {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (hμ : Summable (pmfMeanTerm μ)) :
    Tendsto (fun n => pmfMean ((step m)^[n] μ) / (m : ℝ) ^ n) atTop
        (𝓝 (freeEnergy m μ)) ∧
      Tendsto (fun n => (pmfMean ((step m)^[n] μ) - ((m : ℝ) - 1)⁻¹) /
        (m : ℝ) ^ n) atTop (𝓝 (freeEnergy m μ)) ∧
      Antitone (fun n => pmfMean ((step m)^[n] μ) / (m : ℝ) ^ n) ∧
      Monotone (fun n => (pmfMean ((step m)^[n] μ) - ((m : ℝ) - 1)⁻¹) /
        (m : ℝ) ^ n) ∧
      0 ≤ freeEnergy m μ ∧ freeEnergy m μ ≤ pmfMean μ := by
  rw [freeEnergy, dif_pos ⟨hm, hμ⟩]
  exact Classical.choose_spec (freeEnergy_exists hm μ hμ)

@[inherit_doc freeEnergy_spec]
theorem freeEnergy_tendsto {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (hμ : Summable (pmfMeanTerm μ)) :
    Tendsto (fun n => pmfMean ((step m)^[n] μ) / (m : ℝ) ^ n) atTop
      (𝓝 (freeEnergy m μ)) :=
  (freeEnergy_spec hm μ hμ).1

/-- The free energy is nonnegative. -/
theorem freeEnergy_nonneg {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (hμ : Summable (pmfMeanTerm μ)) : 0 ≤ freeEnergy m μ :=
  (freeEnergy_spec hm μ hμ).2.2.2.2.1

/-- The upper normalized-mean bound, valid at every generation. -/
theorem freeEnergy_le_mean_div {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (hμ : Summable (pmfMeanTerm μ)) (n : ℕ) :
    freeEnergy m μ ≤ pmfMean ((step m)^[n] μ) / (m : ℝ) ^ n :=
  (freeEnergy_spec hm μ hμ).2.2.1.le_of_tendsto
    (freeEnergy_tendsto hm μ hμ) n

/-- The lower normalized-mean bound, valid at every generation. -/
theorem mean_sub_inv_div_le_freeEnergy {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (hμ : Summable (pmfMeanTerm μ)) (n : ℕ) :
    (pmfMean ((step m)^[n] μ) - ((m : ℝ) - 1)⁻¹) / (m : ℝ) ^ n ≤
      freeEnergy m μ :=
  (freeEnergy_spec hm μ hμ).2.2.2.1.ge_of_tendsto
    (freeEnergy_spec hm μ hμ).2.1 n

/-- Restarting at a later generation rescales the free energy by `m ^ n`. -/
theorem freeEnergy_restart {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (hμ : Summable (pmfMeanTerm μ)) (n : ℕ) :
    freeEnergy m μ = freeEnergy m ((step m)^[n] μ) / (m : ℝ) ^ n := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hμn : Summable (pmfMeanTerm ((step m)^[n] μ)) :=
    summable_iterated_pmfMean (by omega) μ hμ n
  have hshift : Tendsto
      (fun k => pmfMean ((step m)^[k] ((step m)^[n] μ)) / (m : ℝ) ^ (n + k)) atTop
      (𝓝 (freeEnergy m μ)) := by
    have ht := (freeEnergy_tendsto hm μ hμ).comp (tendsto_add_atTop_nat n)
    apply ht.congr'
    filter_upwards with k
    simp only [Function.comp_apply]
    rw [Nat.add_comm n k, Function.iterate_add_apply]
  have hscaled : Tendsto
      (fun k => pmfMean ((step m)^[k] ((step m)^[n] μ)) / (m : ℝ) ^ (n + k)) atTop
      (𝓝 (freeEnergy m ((step m)^[n] μ) / (m : ℝ) ^ n)) := by
    have ht := (freeEnergy_tendsto hm ((step m)^[n] μ) hμn).div_const ((m : ℝ) ^ n)
    apply ht.congr'
    filter_upwards with k
    rw [pow_add]
    field_simp [ne_of_gt (pow_pos hm0 n)]
  exact tendsto_nhds_unique hshift hscaled


/-- Cumulative mass through `n`. -/
noncomputable def pmfCdf (μ : PMF ℕ) (n : ℕ) : ℝ := μ.toMeasure.real (Set.Iic n)

@[simp] theorem pmfCdf_nonneg (μ : PMF ℕ) (n : ℕ) : 0 ≤ pmfCdf μ n :=
  measureReal_nonneg

@[simp] theorem pmfCdf_le_one (μ : PMF ℕ) (n : ℕ) : pmfCdf μ n ≤ 1 :=
  measureReal_le_one

/-- The cumulative mass is monotone. -/
theorem pmfCdf_mono (μ : PMF ℕ) : Monotone (pmfCdf μ) := by
  intro a b hab
  exact measureReal_mono (Set.Iic_subset_Iic.mpr hab)

/-- The cumulative mass tends to one. -/
theorem tendsto_pmfCdf (μ : PMF ℕ) : Tendsto (pmfCdf μ) atTop (𝓝 1) := by
  have hm := tendsto_measure_Iic_atTop μ.toMeasure
  rw [measure_univ] at hm
  have h := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hm
  change Tendsto (fun n => (μ.toMeasure (Set.Iic n)).toReal) atTop (𝓝 1)
  exact h

/-- The lower quantile of a natural-valued PMF.  The arbitrary value at `u = 1`
when no cumulative mass reaches one lies in a null set of the unit interval. -/
noncomputable def pmfQuantile (μ : PMF ℕ) (u : I) : ℕ :=
  sInf {n : ℕ | (u : ℝ) ≤ pmfCdf μ n}

/-- Ordered cumulative masses force the lower quantiles to be ordered,
away from the right endpoint of the unit interval. -/
theorem pmfQuantile_le_of_pmfCdf_le {μ ν : PMF ℕ}
    (hcdf : ∀ n, pmfCdf ν n ≤ pmfCdf μ n) {u : I} (hu : u ≠ 1) :
    pmfQuantile μ u ≤ pmfQuantile ν u := by
  have hu1 : (u : ℝ) < 1 := by
    apply lt_of_le_of_ne u.2.2
    intro h
    apply hu
    apply Subtype.ext
    simpa using h
  have hev : ∀ᶠ k in atTop, (u : ℝ) < pmfCdf ν k :=
    (tendsto_order.1 (tendsto_pmfCdf ν)).1 _ hu1
  obtain ⟨k, hk⟩ := hev.exists
  have hne : {n : ℕ | (u : ℝ) ≤ pmfCdf ν n}.Nonempty := ⟨k, hk.le⟩
  apply Nat.sInf_le
  have hmem := Nat.sInf_mem hne
  change (u : ℝ) ≤ pmfCdf ν (sInf {n : ℕ | (u : ℝ) ≤ pmfCdf ν n}) at hmem
  exact hmem.trans (hcdf _)


@[fun_prop] theorem measurable_pmfQuantile (μ : PMF ℕ) : Measurable (pmfQuantile μ) := by
  apply measurable_of_measurable_on_compl_singleton (1 : I)
  have hmono : Monotone ({x : I | x ≠ 1}.domRestrict (pmfQuantile μ)) := by
    rintro ⟨u, _hu⟩ ⟨v, hv⟩ huv
    have huv' : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast huv
    have hv1 : (v : ℝ) < 1 := by
      apply lt_of_le_of_ne v.2.2
      intro h
      apply hv
      apply Subtype.ext
      simpa using h
    have hev : ∀ᶠ k in atTop, (v : ℝ) < pmfCdf μ k :=
      (tendsto_order.1 (tendsto_pmfCdf μ)).1 _ hv1
    obtain ⟨k, hk⟩ := hev.exists
    have hne : {n : ℕ | (v : ℝ) ≤ pmfCdf μ n}.Nonempty := ⟨k, hk.le⟩
    apply Nat.sInf_le
    have hmem := Nat.sInf_mem hne
    change (v : ℝ) ≤ pmfCdf μ (sInf {n : ℕ | (v : ℝ) ≤ pmfCdf μ n}) at hmem
    exact huv'.trans hmem
  exact hmono.measurable

/-- Away from the right endpoint, the quantile is characterized by its defining
cumulative-mass inequality. -/
theorem pmfQuantile_le_iff {μ : PMF ℕ} {u : I} (hu : u ≠ 1) (n : ℕ) :
    pmfQuantile μ u ≤ n ↔ (u : ℝ) ≤ pmfCdf μ n := by
  have hu1 : (u : ℝ) < 1 := by
    apply lt_of_le_of_ne u.2.2
    intro h
    apply hu
    apply Subtype.ext
    simpa using h
  have hev : ∀ᶠ k in atTop, (u : ℝ) < pmfCdf μ k :=
    (tendsto_order.1 (tendsto_pmfCdf μ)).1 _ hu1
  obtain ⟨k, hk⟩ := hev.exists
  have hne : {n : ℕ | (u : ℝ) ≤ pmfCdf μ n}.Nonempty := ⟨k, hk.le⟩
  change sInf {n : ℕ | (u : ℝ) ≤ pmfCdf μ n} ≤ n ↔ _
  constructor
  · intro hqn
    have hmem := Nat.sInf_mem hne
    exact hmem.trans (pmfCdf_mono μ hqn)
  · intro hn
    exact Nat.sInf_le hn

/-- The quantile map carries the uniform law to `μ`. -/
theorem map_pmfQuantile (μ : PMF ℕ) :
    volume.map (pmfQuantile μ) = μ.toMeasure := by
  apply Measure.ext_of_Iic _ μ.toMeasure
  intro n
  have hmeas : MeasurableSet (Set.Iic n) := measurableSet_Iic
  rw [Measure.map_apply (measurable_pmfQuantile μ) hmeas]
  let a : I := ⟨pmfCdf μ n, pmfCdf_nonneg μ n, pmfCdf_le_one μ n⟩
  calc
    volume (pmfQuantile μ ⁻¹' Set.Iic n) = volume (Set.Iic a) := by
      apply measure_congr
      filter_upwards [Measure.ae_ne volume (1 : I)] with u hu
      simp only [Set.mem_preimage, Set.mem_Iic]
      exact propext (pmfQuantile_le_iff hu n)
    _ = ENNReal.ofReal (pmfCdf μ n) := unitInterval.volume_Iic a
    _ = μ.toMeasure (Set.Iic n) := ofReal_measureReal

/-- Ordered cumulative masses give an everywhere ordered coupling with the
correct two marginals. -/
theorem exists_ordered_pmf_coupling {μ ν : PMF ℕ}
    (hcdf : ∀ n, pmfCdf ν n ≤ pmfCdf μ n) :
    ∃ τ : Measure (ℕ × ℕ), IsProbabilityMeasure τ ∧
      τ.map Prod.fst = μ.toMeasure ∧ τ.map Prod.snd = ν.toMeasure ∧
      ∀ᵐ z ∂τ, z.1 ≤ z.2 := by
  have hq : ∀ u, u ≠ 1 → pmfQuantile μ u ≤ pmfQuantile ν u :=
    fun _ hu => pmfQuantile_le_of_pmfCdf_le hcdf hu
  let pair : I → ℕ × ℕ := fun u => (pmfQuantile μ u, pmfQuantile ν u)
  have hp : Measurable pair := by
    exact (measurable_pmfQuantile μ).prodMk (measurable_pmfQuantile ν)
  refine ⟨volume.map pair, inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hp]
    simpa [pair, Function.comp_def] using map_pmfQuantile μ
  · rw [Measure.map_map measurable_snd hp]
    simpa [pair, Function.comp_def] using map_pmfQuantile ν
  · refine (ae_map_iff hp.aemeasurable (by measurability)).2 ?_
    filter_upwards [Measure.ae_ne volume (1 : I)] with u hu
    exact hq u hu


private theorem map_treeRoot_fst {m H : ℕ} (hm : 1 ≤ m) (τ : Measure (ℕ × ℕ))
    [IsProbabilityMeasure τ] {μ : PMF ℕ}
    (hfst : τ.map Prod.fst = μ.toMeasure) :
    (Measure.pi fun _ : Fin H → Fin m => τ).map
        (fun z => treeRoot m H (fun w => (z w).1)) =
      ((step m)^[H] μ).toMeasure := by
  let low : ((Fin H → Fin m) → (ℕ × ℕ)) → LeafArray m H := fun z w => (z w).1
  have hlm : Measurable low := measurable_of_countable _
  have hlow : (Measure.pi fun _ : Fin H → Fin m => τ).map low =
      Measure.pi fun _ : Fin H → Fin m => μ.toMeasure := by
    rw [Measure.pi_map_pi (fun _ => measurable_fst.aemeasurable)]
    simp only [hfst]
  calc
    _ = (((Measure.pi fun _ : Fin H → Fin m => τ).map low).map (treeRoot m H)) :=
      (Measure.map_map (measurable_treeRoot m H) hlm).symm
    _ = ((Measure.pi fun _ : Fin H → Fin m => μ.toMeasure).map (treeRoot m H)) := by
      rw [hlow]
    _ = ((step m)^[H] μ).toMeasure := treeRoot_law m hm μ H

private theorem map_treeRoot_snd {m H : ℕ} (hm : 1 ≤ m) (τ : Measure (ℕ × ℕ))
    [IsProbabilityMeasure τ] {ν : PMF ℕ}
    (hsnd : τ.map Prod.snd = ν.toMeasure) :
    (Measure.pi fun _ : Fin H → Fin m => τ).map
        (fun z => treeRoot m H (fun w => (z w).2)) =
      ((step m)^[H] ν).toMeasure := by
  let high : ((Fin H → Fin m) → (ℕ × ℕ)) → LeafArray m H := fun z w => (z w).2
  have hhm : Measurable high := measurable_of_countable _
  have hhigh : (Measure.pi fun _ : Fin H → Fin m => τ).map high =
      Measure.pi fun _ : Fin H → Fin m => ν.toMeasure := by
    rw [Measure.pi_map_pi (fun _ => measurable_snd.aemeasurable)]
    simp only [hsnd]
  calc
    _ = (((Measure.pi fun _ : Fin H → Fin m => τ).map high).map (treeRoot m H)) :=
      (Measure.map_map (measurable_treeRoot m H) hhm).symm
    _ = ((Measure.pi fun _ : Fin H → Fin m => ν.toMeasure).map (treeRoot m H)) := by
      rw [hhigh]
    _ = ((step m)^[H] ν).toMeasure := treeRoot_law m hm ν H

/-- An ordered leaf coupling gives an ordered coupling of every generated law. -/
theorem exists_iterated_ordered_coupling {m : ℕ} (hm : 2 ≤ m) (μ ν : PMF ℕ)
    {τ : Measure (ℕ × ℕ)} [IsProbabilityMeasure τ] (hord : ∀ᵐ z ∂τ, z.1 ≤ z.2)
    (hfst : τ.map Prod.fst = μ.toMeasure) (hsnd : τ.map Prod.snd = ν.toMeasure)
    (H : ℕ) :
    ∃ ρ : Measure (ℕ × ℕ), IsProbabilityMeasure ρ ∧
      ρ.map Prod.fst = ((step m)^[H] μ).toMeasure ∧
      ρ.map Prod.snd = ((step m)^[H] ν).toMeasure ∧ ∀ᵐ z ∂ρ, z.1 ≤ z.2 := by
  let π := Measure.pi fun _ : Fin H → Fin m => τ
  let rootPair : ((Fin H → Fin m) → (ℕ × ℕ)) → (ℕ × ℕ) := fun z =>
    (treeRoot m H (fun w => (z w).1), treeRoot m H (fun w => (z w).2))
  have hpair : Measurable rootPair := measurable_of_countable _
  have hrootfst : π.map (fun z => treeRoot m H (fun w => (z w).1)) =
      ((step m)^[H] μ).toMeasure := by
    exact map_treeRoot_fst (by omega) τ hfst
  have hrootsnd : π.map (fun z => treeRoot m H (fun w => (z w).2)) =
      ((step m)^[H] ν).toMeasure := by
    exact map_treeRoot_snd (by omega) τ hsnd
  refine ⟨π.map rootPair, inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hpair]
    exact hrootfst
  · rw [Measure.map_map measurable_snd hpair]
    exact hrootsnd
  · refine (ae_map_iff hpair.aemeasurable (by measurability)).2 ?_
    have hord' : ∀ᵐ z ∂π, (fun w => (z w).1) ≤ (fun w => (z w).2) :=
      Measure.ae_pi_le_pi (Filter.eventually_pi (fun _ => hord))
    filter_upwards [hord'] with z hz
    exact treeRoot_mono m H hz

/-- The ordered leaves give `0 ≤ E[Y_H] - E[X_H] ≤ m^H E[Y-X]`.
The two displayed means are identified with the generated laws. -/
theorem pmfMean_iterated_sub_bounds {m : ℕ} (hm : 2 ≤ m) (μ ν : PMF ℕ)
    (hμ : Summable (pmfMeanTerm μ)) (hν : Summable (pmfMeanTerm ν))
    {τ : Measure (ℕ × ℕ)} [IsProbabilityMeasure τ] (hord : ∀ᵐ z ∂τ, z.1 ≤ z.2)
    (hfst : τ.map Prod.fst = μ.toMeasure) (hsnd : τ.map Prod.snd = ν.toMeasure)
    (H : ℕ) :
    0 ≤ pmfMean ((step m)^[H] ν) - pmfMean ((step m)^[H] μ) ∧
      pmfMean ((step m)^[H] ν) - pmfMean ((step m)^[H] μ) ≤
        (m : ℝ) ^ H * (pmfMean ν - pmfMean μ) := by
  let π := Measure.pi fun _ : Fin H → Fin m => τ
  have hintμ : Integrable (fun z : ℕ × ℕ => (z.1 : ℝ)) τ := by
    have hp : MeasurePreserving Prod.fst τ μ.toMeasure := ⟨measurable_fst, hfst⟩
    exact hp.integrable_comp_of_integrable ((integrable_natCast_pmf_iff μ).mpr hμ)
  have hintν : Integrable (fun z : ℕ × ℕ => (z.2 : ℝ)) τ := by
    have hp : MeasurePreserving Prod.snd τ ν.toMeasure := ⟨measurable_snd, hsnd⟩
    exact hp.integrable_comp_of_integrable ((integrable_natCast_pmf_iff ν).mpr hν)
  have hev1 (w : Fin H → Fin m) : Integrable (fun z => ((z w).1 : ℝ)) π :=
    (measurePreserving_eval (fun _ => τ) w).integrable_comp_of_integrable hintμ
  have hev2 (w : Fin H → Fin m) : Integrable (fun z => ((z w).2 : ℝ)) π :=
    (measurePreserving_eval (fun _ => τ) w).integrable_comp_of_integrable hintν
  have hsum1 : Integrable (fun z => ((∑ w, (z w).1 : ℕ) : ℝ)) π := by
    simp only [Nat.cast_sum]
    exact integrable_finsetSum _ (fun w _ => hev1 w)
  have hsum2 : Integrable (fun z => ((∑ w, (z w).2 : ℕ) : ℝ)) π := by
    simp only [Nat.cast_sum]
    exact integrable_finsetSum _ (fun w _ => hev2 w)
  have hr1 : Integrable (fun z => (treeRoot m H (fun w => (z w).1) : ℝ)) π := by
    apply hsum1.mono (measurable_of_countable _).aestronglyMeasurable
    filter_upwards with z
    simp only [Real.norm_natCast]
    exact_mod_cast treeRoot_le_sum m (by omega) H (fun w => (z w).1)
  have hr2 : Integrable (fun z => (treeRoot m H (fun w => (z w).2) : ℝ)) π := by
    apply hsum2.mono (measurable_of_countable _).aestronglyMeasurable
    filter_upwards with z
    simp only [Real.norm_natCast]
    exact_mod_cast treeRoot_le_sum m (by omega) H (fun w => (z w).2)
  have hord' : ∀ᵐ z ∂π, (fun w => (z w).1) ≤ (fun w => (z w).2) :=
    Measure.ae_pi_le_pi (Filter.eventually_pi (fun _ => hord))
  have hleaf1 : (∫ z : ℕ × ℕ, (z.1 : ℝ) ∂τ) = pmfMean μ := by
    calc
      _ = ∫ k : ℕ, (k : ℝ) ∂(τ.map Prod.fst) :=
        (integral_map measurable_fst.aemeasurable (by fun_prop)).symm
      _ = pmfMean μ := by rw [hfst, integral_natCast_pmf μ hμ]
  have hleaf2 : (∫ z : ℕ × ℕ, (z.2 : ℝ) ∂τ) = pmfMean ν := by
    calc
      _ = ∫ k : ℕ, (k : ℝ) ∂(τ.map Prod.snd) :=
        (integral_map measurable_snd.aemeasurable (by fun_prop)).symm
      _ = pmfMean ν := by rw [hsnd, integral_natCast_pmf ν hν]
  have hroot1 : (∫ z, (treeRoot m H (fun w => (z w).1) : ℝ) ∂π) =
      pmfMean ((step m)^[H] μ) := by
    calc
      _ = ∫ k : ℕ, (k : ℝ) ∂(π.map (fun z => treeRoot m H (fun w => (z w).1))) :=
        (integral_map (measurable_of_countable _).aemeasurable (by fun_prop)).symm
      _ = ∫ k : ℕ, (k : ℝ) ∂((step m)^[H] μ).toMeasure := by
        rw [map_treeRoot_fst (by omega) τ hfst]
      _ = pmfMean ((step m)^[H] μ) :=
        integral_natCast_pmf _ (summable_iterated_pmfMean (by omega) μ hμ H)
  have hroot2 : (∫ z, (treeRoot m H (fun w => (z w).2) : ℝ) ∂π) =
      pmfMean ((step m)^[H] ν) := by
    calc
      _ = ∫ k : ℕ, (k : ℝ) ∂(π.map (fun z => treeRoot m H (fun w => (z w).2))) :=
        (integral_map (measurable_of_countable _).aemeasurable (by fun_prop)).symm
      _ = ∫ k : ℕ, (k : ℝ) ∂((step m)^[H] ν).toMeasure := by
        rw [map_treeRoot_snd (by omega) τ hsnd]
      _ = pmfMean ((step m)^[H] ν) :=
        integral_natCast_pmf _ (summable_iterated_pmfMean (by omega) ν hν H)
  constructor
  · rw [← hroot1, ← hroot2, sub_nonneg]
    apply integral_mono_ae hr1 hr2
    filter_upwards [hord'] with z hz
    exact_mod_cast treeRoot_mono m H hz
  · have h := treeRoot_integral_sub_le_iid m H (by omega) τ hord hintμ hintν
    rw [hroot1, hroot2, hleaf1, hleaf2] at h
    exact h


/-- Stochastic order propagates to every generation. -/
theorem pmfCdf_iterated_le {m : ℕ} (hm : 2 ≤ m) {μ ν : PMF ℕ}
    (hcdf : ∀ n, pmfCdf ν n ≤ pmfCdf μ n) (H : ℕ) :
    ∀ n, pmfCdf ((step m)^[H] ν) n ≤ pmfCdf ((step m)^[H] μ) n := by
  obtain ⟨τ, hτ, hfst, hsnd, hord⟩ := exists_ordered_pmf_coupling hcdf
  letI : IsProbabilityMeasure τ := hτ
  obtain ⟨ρ, hρ, hρfst, hρsnd, hρord⟩ :=
    exists_iterated_ordered_coupling hm μ ν hord hfst hsnd H
  letI : IsProbabilityMeasure ρ := hρ
  intro n
  rw [pmfCdf, pmfCdf, ← hρfst, ← hρsnd,
    map_measureReal_apply measurable_fst measurableSet_Iic,
    map_measureReal_apply measurable_snd measurableSet_Iic]
  apply ENNReal.toReal_mono (by finiteness)
  apply measure_mono_ae
  filter_upwards [hρord] with z hz
  exact fun hzn => hz.trans hzn

/-- The one-sided expectation discrepancy estimate passes to the free energy. -/
theorem freeEnergy_sub_bounds_of_coupling {m : ℕ} (hm : 2 ≤ m) (μ ν : PMF ℕ)
    (hμ : Summable (pmfMeanTerm μ)) (hν : Summable (pmfMeanTerm ν))
    {τ : Measure (ℕ × ℕ)} [IsProbabilityMeasure τ] (hord : ∀ᵐ z ∂τ, z.1 ≤ z.2)
    (hfst : τ.map Prod.fst = μ.toMeasure) (hsnd : τ.map Prod.snd = ν.toMeasure) :
    0 ≤ freeEnergy m ν - freeEnergy m μ ∧
      freeEnergy m ν - freeEnergy m μ ≤ pmfMean ν - pmfMean μ := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlimμ := freeEnergy_tendsto hm μ hμ
  have hlimν := freeEnergy_tendsto hm ν hν
  constructor
  · rw [sub_nonneg]
    apply le_of_tendsto_of_tendsto' hlimμ hlimν
    intro H
    have h := (pmfMean_iterated_sub_bounds hm μ ν hμ hν hord hfst hsnd H).1
    exact div_le_div_of_nonneg_right (sub_nonneg.mp h) (pow_nonneg hm0.le H)
  · have ht := hlimν.sub hlimμ
    apply le_of_tendsto_of_tendsto' ht tendsto_const_nhds
    intro H
    have h := (pmfMean_iterated_sub_bounds hm μ ν hμ hν hord hfst hsnd H).2
    calc
      pmfMean ((step m)^[H] ν) / (m : ℝ) ^ H -
          pmfMean ((step m)^[H] μ) / (m : ℝ) ^ H =
        (pmfMean ((step m)^[H] ν) - pmfMean ((step m)^[H] μ)) / (m : ℝ) ^ H := by
          ring
      _ ≤ ((m : ℝ) ^ H * (pmfMean ν - pmfMean μ)) / (m : ℝ) ^ H :=
        div_le_div_of_nonneg_right h (pow_nonneg hm0.le H)
      _ = pmfMean ν - pmfMean μ := by
        field_simp [ne_of_gt (pow_pos hm0 H)]

/-- Stochastic domination propagates to the free energy. -/
theorem freeEnergy_mono_of_pmfCdf {m : ℕ} (hm : 2 ≤ m) {μ ν : PMF ℕ}
    (hcdf : ∀ n, pmfCdf ν n ≤ pmfCdf μ n)
    (hμ : Summable (pmfMeanTerm μ)) (hν : Summable (pmfMeanTerm ν)) :
    freeEnergy m μ ≤ freeEnergy m ν := by
  obtain ⟨τ, hτ, hfst, hsnd, hord⟩ := exists_ordered_pmf_coupling hcdf
  letI : IsProbabilityMeasure τ := hτ
  exact sub_nonneg.mp (freeEnergy_sub_bounds_of_coupling hm μ ν hμ hν hord hfst hsnd).1

/-- Domination of every positive atom implies stochastic domination. -/
theorem pmfCdf_le_of_positive_atom_le {μ ν : PMF ℕ}
    (hatom : ∀ k : ℕ, k ≠ 0 → μ k ≤ ν k) (n : ℕ) : pmfCdf ν n ≤ pmfCdf μ n := by
  have htail : μ.toMeasure (Set.Iic n)ᶜ ≤ ν.toMeasure (Set.Iic n)ᶜ := by
    rw [PMF.toMeasure_apply_eq_tsum, PMF.toMeasure_apply_eq_tsum]
    apply ENNReal.tsum_le_tsum
    intro k
    by_cases hk : k ∈ (Set.Iic n)ᶜ
    · simp only [Set.indicator_apply, hk, if_true]
      apply hatom k
      intro hk0
      subst k
      simp at hk
    · have hnk : ¬ n < k := by simpa using hk
      simp [Set.indicator_apply, hk, hnk]
  have hν := probReal_compl_eq_one_sub (μ := ν.toMeasure) (measurableSet_Iic (a := n))
  have hμ := probReal_compl_eq_one_sub (μ := μ.toMeasure) (measurableSet_Iic (a := n))
  have hreal := ENNReal.toReal_mono (by finiteness) htail
  change μ.toMeasure.real (Set.Iic n)ᶜ ≤ ν.toMeasure.real (Set.Iic n)ᶜ at hreal
  rw [hν, hμ] at hreal
  change ν.toMeasure.real (Set.Iic n) ≤ μ.toMeasure.real (Set.Iic n)
  linarith


/-- Zero the tail strictly above the real cutoff `u` (the mass is not capped). -/
def truncateToZero (u : ℝ) (k : ℕ) : ℕ := if (k : ℝ) ≤ u then k else 0

/-- The law obtained by moving all mass above `u` to zero. -/
noncomputable def truncatedLaw (μ : PMF ℕ) (u : ℝ) : PMF ℕ := μ.map (truncateToZero u)

/-- The first-moment mass removed by truncation. -/
noncomputable def truncationRemainder (μ : PMF ℕ) (u : ℝ) : ℝ :=
  ∑' k : ℕ, if (k : ℝ) ≤ u then 0 else (k : ℝ) * (μ k).toReal

@[simp] theorem truncateToZero_le (u : ℝ) (k : ℕ) : truncateToZero u k ≤ k := by
  simp only [truncateToZero]
  split_ifs <;> omega

@[simp] theorem truncateToZero_nonneg_cast (u : ℝ) (k : ℕ) :
    0 ≤ ((truncateToZero u k : ℕ) : ℝ) := Nat.cast_nonneg _

/-- Truncating below a nonnegative variable preserves integrability. -/
theorem summable_pmfMean_truncatedLaw {μ : PMF ℕ} (hμ : Summable (pmfMeanTerm μ))
    (u : ℝ) : Summable (pmfMeanTerm (truncatedLaw μ u)) := by
  have hi : Integrable (fun k : ℕ => ((truncateToZero u k : ℕ) : ℝ)) μ.toMeasure := by
    apply ((integrable_natCast_pmf_iff μ).mpr hμ).mono
      (measurable_of_countable _).aestronglyMeasurable
    filter_upwards with k
    simp only [Real.norm_natCast]
    exact_mod_cast truncateToZero_le u k
  rw [← integrable_natCast_pmf_iff, truncatedLaw, ← PMF.toMeasure_map _ _ (measurable_of_countable _)]
  exact (integrable_map_measure (by fun_prop) (measurable_of_countable _).aemeasurable).mpr hi

/-- Truncation has a summable nonnegative remainder. -/
theorem summable_truncationRemainder {μ : PMF ℕ} (hμ : Summable (pmfMeanTerm μ))
    (u : ℝ) : Summable (fun k : ℕ => if (k : ℝ) ≤ u then 0 else pmfMeanTerm μ k) := by
  apply Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hμ
  · split_ifs with hk
    · exact le_rfl
    · exact mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  · by_cases hk : (k : ℝ) ≤ u
    · simp only [hk, if_true, pmfMeanTerm]
      exact mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    · simp only [hk, if_false]
      exact le_rfl

/-- The truncated mean, expressed on the original probability space. -/
theorem pmfMean_truncatedLaw {μ : PMF ℕ} (hμ : Summable (pmfMeanTerm μ)) (u : ℝ) :
    pmfMean (truncatedLaw μ u) =
      ∑' k : ℕ, ((truncateToZero u k : ℕ) : ℝ) * (μ k).toReal := by
  have hi : Integrable (fun k : ℕ => ((truncateToZero u k : ℕ) : ℝ)) μ.toMeasure := by
    apply ((integrable_natCast_pmf_iff μ).mpr hμ).mono
      (measurable_of_countable _).aestronglyMeasurable
    filter_upwards with k
    simp only [Real.norm_natCast]
    exact_mod_cast truncateToZero_le u k
  calc
    _ = ∫ k : ℕ, (k : ℝ) ∂(truncatedLaw μ u).toMeasure :=
      (integral_natCast_pmf _ (summable_pmfMean_truncatedLaw hμ u)).symm
    _ = ∫ k : ℕ, ((truncateToZero u k : ℕ) : ℝ) ∂μ.toMeasure := by
      rw [truncatedLaw, ← PMF.toMeasure_map _ _ (measurable_of_countable _)]
      exact integral_map (measurable_of_countable _).aemeasurable (by fun_prop)
    _ = _ := by
      rw [PMF.integral_eq_tsum μ _ hi]
      simp only [smul_eq_mul, mul_comm]

/-- Exact initial mean discrepancy for zero-truncation. -/
theorem truncationRemainder_eq_mean_sub {μ : PMF ℕ} (hμ : Summable (pmfMeanTerm μ))
    (u : ℝ) : pmfMean μ - pmfMean (truncatedLaw μ u) = truncationRemainder μ u := by
  have htr : Summable (fun k : ℕ => ((truncateToZero u k : ℕ) : ℝ) * (μ k).toReal) := by
    apply Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hμ
    · exact mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    · have hk : truncateToZero u k ≤ k := truncateToZero_le u k
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) ENNReal.toReal_nonneg
  rw [pmfMean, pmfMean_truncatedLaw hμ u, truncationRemainder, ← hμ.tsum_sub htr]
  apply tsum_congr
  intro k
  simp only [pmfMeanTerm, truncateToZero]
  split_ifs <;> simp


/-- The deterministic `(X 1_{X≤u},X)` coupling after every generation. -/
theorem truncationRemainder_iterated_bound {m : ℕ} (hm : 2 ≤ m) {μ : PMF ℕ}
    (hμ : Summable (pmfMeanTerm μ)) (u : ℝ) (H : ℕ) :
    0 ≤ pmfMean ((step m)^[H] μ) - pmfMean ((step m)^[H] (truncatedLaw μ u)) ∧
      pmfMean ((step m)^[H] μ) - pmfMean ((step m)^[H] (truncatedLaw μ u)) ≤
        (m : ℝ) ^ H * truncationRemainder μ u := by
  let pair : ℕ → ℕ × ℕ := fun k => (truncateToZero u k, k)
  let τ := μ.toMeasure.map pair
  have hp : Measurable pair := measurable_of_countable _
  have hfst : τ.map Prod.fst = (truncatedLaw μ u).toMeasure := by
    rw [Measure.map_map measurable_fst hp]
    simpa [pair, truncatedLaw, Function.comp_def] using
      (PMF.toMeasure_map (truncateToZero u) μ (measurable_of_countable _))
  have hsnd : τ.map Prod.snd = μ.toMeasure := by
    rw [Measure.map_map measurable_snd hp]
    simpa [pair, Function.comp_def] using Measure.map_id (μ := μ.toMeasure)
  have hord : ∀ᵐ z ∂τ, z.1 ≤ z.2 := by
    refine (ae_map_iff hp.aemeasurable (by measurability)).2 ?_
    filter_upwards with k
    exact truncateToZero_le u k
  have htr := summable_pmfMean_truncatedLaw hμ u
  have h := pmfMean_iterated_sub_bounds hm (truncatedLaw μ u) μ htr hμ hord hfst hsnd H
  rwa [truncationRemainder_eq_mean_sub hμ u] at h

/-- Truncation contributes at most the initial expectation remainder to the
free-energy difference. -/
theorem freeEnergy_truncatedLaw_bounds {m : ℕ} (hm : 2 ≤ m) {μ : PMF ℕ}
    (hμ : Summable (pmfMeanTerm μ)) (u : ℝ) :
    0 ≤ freeEnergy m μ - freeEnergy m (truncatedLaw μ u) ∧
      freeEnergy m μ - freeEnergy m (truncatedLaw μ u) ≤ truncationRemainder μ u := by
  let pair : ℕ → ℕ × ℕ := fun k => (truncateToZero u k, k)
  let τ := μ.toMeasure.map pair
  have hp : Measurable pair := measurable_of_countable _
  have hfst : τ.map Prod.fst = (truncatedLaw μ u).toMeasure := by
    rw [Measure.map_map measurable_fst hp]
    simpa [pair, truncatedLaw, Function.comp_def] using
      (PMF.toMeasure_map (truncateToZero u) μ (measurable_of_countable _))
  have hsnd : τ.map Prod.snd = μ.toMeasure := by
    rw [Measure.map_map measurable_snd hp]
    simpa [pair, Function.comp_def] using Measure.map_id (μ := μ.toMeasure)
  have hord : ∀ᵐ z ∂τ, z.1 ≤ z.2 := by
    refine (ae_map_iff hp.aemeasurable (by measurability)).2 ?_
    filter_upwards with k
    exact truncateToZero_le u k
  have h := freeEnergy_sub_bounds_of_coupling hm (truncatedLaw μ u) μ
    (summable_pmfMean_truncatedLaw hμ u) hμ hord hfst hsnd
  rwa [truncationRemainder_eq_mean_sub hμ u] at h


/-- For `u ≥ 2`, `x m ^ (-u) m ^ x` dominates `x` when `x > u`. -/
theorem le_mul_rpow_neg_mul_rpow {m : ℕ} (hm : 2 ≤ m)
    {u x : ℝ} (hu : 2 ≤ u) (hx : u < x) :
    x ≤ u * (m : ℝ) ^ (-u) * (m : ℝ) ^ x := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hu0 : (0 : ℝ) < u := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num at h ⊢
    linarith
  have hlogm : (1 : ℝ) / 2 ≤ Real.log m :=
    hlog2.trans (Real.log_le_log (by norm_num) hm2)
  have hxu : 0 < x - u := sub_pos.mpr hx
  have hlog : Real.log (x / u) ≤ Real.log m * (x - u) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hx0 hu0)
    have hfrac : (x - u) / u ≤ (x - u) / 2 := by
      rw [div_le_div_iff₀ hu0 (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    calc
      Real.log (x / u) ≤ x / u - 1 := h1
      _ = (x - u) / u := by field_simp
      _ ≤ (x - u) / 2 := hfrac
      _ ≤ Real.log m * (x - u) := by nlinarith [mul_nonneg hxu.le (sub_nonneg.mpr hlogm)]
  have hratio : x / u ≤ (m : ℝ) ^ (x - u) := by
    rw [← Real.exp_log (div_pos hx0 hu0), Real.rpow_def_of_pos hm0]
    exact Real.exp_le_exp.mpr (by simpa [mul_comm] using hlog)
  have hmul := mul_le_mul_of_nonneg_left hratio hu0.le
  have hux : u * (x / u) = x := by field_simp
  rw [hux] at hmul
  calc
    x ≤ u * (m : ℝ) ^ (x - u) := hmul
    _ = u * (m : ℝ) ^ (-u) * (m : ℝ) ^ x := by
      rw [mul_assoc, ← Real.rpow_add hm0]
      congr 2
      ring

/-- The extended first-moment mass removed by truncation. -/
noncomputable def extTruncationRemainder (μ : PMF ℕ) (u : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, if (k : ℝ) ≤ u then 0 else (k : ℝ≥0∞) * μ k

/-- The tilted truncation bound, valid even when the PGF is infinite. -/
theorem extTruncationRemainder_le {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    {u : ℝ} (hu : 2 ≤ u) :
    extTruncationRemainder μ u ≤
      ENNReal.ofReal (u * (m : ℝ) ^ (-u)) * extPGF μ (ENNReal.ofReal m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let C : ℝ := u * (m : ℝ) ^ (-u)
  calc
    extTruncationRemainder μ u ≤ ∑' k : ℕ,
        ENNReal.ofReal C * (μ k * (ENNReal.ofReal m) ^ k) := by
      apply ENNReal.tsum_le_tsum
      intro k
      by_cases hk : (k : ℝ) ≤ u
      · simp [hk]
      · simp only [hk, if_false]
        have hreal : (k : ℝ) ≤ C * (m : ℝ) ^ (k : ℝ) := by
          have h := le_mul_rpow_neg_mul_rpow hm hu (lt_of_not_ge hk)
          simpa [C, mul_assoc] using h
        calc
          (k : ℝ≥0∞) * μ k = ENNReal.ofReal (k : ℝ) * μ k := by simp
          _ ≤ ENNReal.ofReal (C * (m : ℝ) ^ (k : ℝ)) * μ k := by
            gcongr
          _ = ENNReal.ofReal C * (μ k * (ENNReal.ofReal m) ^ k) := by
            rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos hm0, ← ENNReal.rpow_natCast]
            simp only [ENNReal.ofReal_natCast]
            ring
    _ = ENNReal.ofReal C * extPGF μ (ENNReal.ofReal m) := by
      rw [extPGF, ENNReal.tsum_mul_left]
    _ = _ := rfl

/-- Reconcile the real and extended truncation remainders. -/
theorem extTruncationRemainder_toReal {μ : PMF ℕ} (hμ : Summable (pmfMeanTerm μ))
    (u : ℝ) : (extTruncationRemainder μ u).toReal = truncationRemainder μ u := by
  rw [extTruncationRemainder, truncationRemainder, ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro k
    by_cases hk : (k : ℝ) ≤ u <;> simp [hk, pmfMeanTerm]
  · intro k
    by_cases hk : (k : ℝ) ≤ u
    · simp [hk]
    · simp only [hk, if_false]
      exact ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top μ k)

/-- The extended truncation remainder is finite whenever the mean is finite. -/
theorem extTruncationRemainder_ne_top {μ : PMF ℕ} (hμ : Summable (pmfMeanTerm μ))
    (u : ℝ) : extTruncationRemainder μ u ≠ ∞ := by
  have hs := summable_truncationRemainder hμ u
  have htop := hs.tsum_ofReal_ne_top
  rw [extTruncationRemainder]
  convert htop using 1
  apply tsum_congr
  intro k
  by_cases hk : (k : ℝ) ≤ u
  · simp [hk]
  · simp only [hk, if_false, pmfMeanTerm]
    change (k : ℝ≥0∞) * μ k = ENNReal.ofReal ((k : ℝ) * (μ k).toReal)
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal (PMF.apply_ne_top μ k)]


/-- Truncation remainders are nonnegative. -/
theorem truncationRemainder_nonneg (μ : PMF ℕ) (u : ℝ) : 0 ≤ truncationRemainder μ u := by
  apply tsum_nonneg
  intro k
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg

/-- Every generation has the stated geometric-and-tilted truncation error.
The right side is extended-valued, so the infinite-PGF case is included. -/
theorem ofReal_truncationRemainder_iterated_le {m : ℕ} (hm : 2 ≤ m) {μ : PMF ℕ}
    (hμ : Summable (pmfMeanTerm μ)) {u : ℝ} (hu : 2 ≤ u) (H : ℕ) :
    ENNReal.ofReal (pmfMean ((step m)^[H] μ) -
        pmfMean ((step m)^[H] (truncatedLaw μ u))) ≤
      (m : ℝ≥0∞) ^ H * ENNReal.ofReal (u * (m : ℝ) ^ (-u)) *
        extPGF μ (ENNReal.ofReal m) := by
  have hrem0 := truncationRemainder_nonneg μ u
  have hreal := (truncationRemainder_iterated_bound hm hμ u H).2
  have htop := extTruncationRemainder_ne_top hμ u
  calc
    _ ≤ ENNReal.ofReal ((m : ℝ) ^ H * truncationRemainder μ u) :=
      ENNReal.ofReal_le_ofReal hreal
    _ = (m : ℝ≥0∞) ^ H * extTruncationRemainder μ u := by
      rw [ENNReal.ofReal_mul (pow_nonneg (by positivity) H),
        ← extTruncationRemainder_toReal hμ u, ENNReal.ofReal_toReal htop,
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
    _ ≤ (m : ℝ≥0∞) ^ H *
        (ENNReal.ofReal (u * (m : ℝ) ^ (-u)) * extPGF μ (ENNReal.ofReal m)) := by
      gcongr
      exact extTruncationRemainder_le hm μ hu
    _ = _ := by ring

/-- Total variation as the supremum of event discrepancies. -/
noncomputable def pmfTV (μ ν : PMF ℕ) : ℝ :=
  sSup (Set.range fun s : Set ℕ => |μ.toMeasure.real s - ν.toMeasure.real s|)

/-- An ordered coupling bounds total variation by its expectation discrepancy. -/
theorem pmfTV_le_of_ordered_coupling {μ ν : PMF ℕ}
    (hμ : Summable (pmfMeanTerm μ)) (hν : Summable (pmfMeanTerm ν))
    {τ : Measure (ℕ × ℕ)} [IsProbabilityMeasure τ] (hord : ∀ᵐ z ∂τ, z.1 ≤ z.2)
    (hfst : τ.map Prod.fst = μ.toMeasure) (hsnd : τ.map Prod.snd = ν.toMeasure) :
    pmfTV μ ν ≤ pmfMean ν - pmfMean μ := by
  have hintμ : Integrable (fun z : ℕ × ℕ => (z.1 : ℝ)) τ := by
    exact (⟨measurable_fst, hfst⟩ : MeasurePreserving Prod.fst τ μ.toMeasure).integrable_comp_of_integrable
      ((integrable_natCast_pmf_iff μ).mpr hμ)
  have hintν : Integrable (fun z : ℕ × ℕ => (z.2 : ℝ)) τ := by
    exact (⟨measurable_snd, hsnd⟩ : MeasurePreserving Prod.snd τ ν.toMeasure).integrable_comp_of_integrable
      ((integrable_natCast_pmf_iff ν).mpr hν)
  have hleaf1 : (∫ z : ℕ × ℕ, (z.1 : ℝ) ∂τ) = pmfMean μ := by
    calc
      _ = ∫ k : ℕ, (k : ℝ) ∂(τ.map Prod.fst) :=
        (integral_map measurable_fst.aemeasurable (by fun_prop)).symm
      _ = pmfMean μ := by rw [hfst, integral_natCast_pmf μ hμ]
  have hleaf2 : (∫ z : ℕ × ℕ, (z.2 : ℝ) ∂τ) = pmfMean ν := by
    calc
      _ = ∫ k : ℕ, (k : ℝ) ∂(τ.map Prod.snd) :=
        (integral_map measurable_snd.aemeasurable (by fun_prop)).symm
      _ = pmfMean ν := by rw [hsnd, integral_natCast_pmf ν hν]
  have hD0 : 0 ≤ pmfMean ν - pmfMean μ := by
    rw [← hleaf1, ← hleaf2, sub_nonneg]
    apply integral_mono_ae hintμ hintν
    filter_upwards [hord] with z hz
    exact_mod_cast hz
  have hevent (s : Set ℕ) : |ν.toMeasure.real s - μ.toMeasure.real s| ≤ pmfMean ν - pmfMean μ := by
    let f : ℕ × ℕ → ℝ := fun z => s.indicator (fun _ => (1 : ℝ)) z.2 -
      s.indicator (fun _ => (1 : ℝ)) z.1
    have hfint : Integrable f τ :=
      ((integrable_const (1 : ℝ)).indicator (by measurability)).sub
        ((integrable_const (1 : ℝ)).indicator (by measurability))
    have hf : ∀ᵐ z ∂τ, -((z.2 : ℝ) - z.1) ≤ f z ∧ f z ≤ (z.2 : ℝ) - z.1 := by
      filter_upwards [hord] with z hz
      by_cases heq : z.1 = z.2
      · have heqR : (z.2 : ℝ) - z.1 = 0 := by rw [heq]; simp
        rw [heqR]
        have hf0 : f z = 0 := by
          dsimp [f]
          rw [← heq]
          simp
        rw [hf0]
        simp
      · have hlt : z.1 < z.2 := lt_of_le_of_ne hz heq
        have hle : (z.1 : ℝ) ≤ z.2 := by exact_mod_cast hz
        have h0 : 0 ≤ (z.2 : ℝ) - z.1 := by linarith
        have h1 : 1 ≤ (z.2 : ℝ) - z.1 := by
          have hnat : 1 ≤ z.2 - z.1 := by omega
          exact_mod_cast hnat
        by_cases hs2 : z.2 ∈ s <;> by_cases hs1 : z.1 ∈ s <;>
          simp only [f, Set.indicator, hs1, hs2, ite_true, ite_false, sub_self, sub_zero] <;>
          constructor <;> linarith
    have hfval : (∫ z, f z ∂τ) = ν.toMeasure.real s - μ.toMeasure.real s := by
      calc
        _ = (∫ z : ℕ × ℕ, s.indicator (fun _ => (1 : ℝ)) z.2 ∂τ) -
            ∫ z : ℕ × ℕ, s.indicator (fun _ => (1 : ℝ)) z.1 ∂τ := by
          exact integral_sub ((integrable_const (1 : ℝ)).indicator (by measurability))
            ((integrable_const (1 : ℝ)).indicator (by measurability))
        _ = (∫ k : ℕ, s.indicator (fun _ => (1 : ℝ)) k ∂ν.toMeasure) -
            ∫ k : ℕ, s.indicator (fun _ => (1 : ℝ)) k ∂μ.toMeasure := by
          congr 1
          · calc
              _ = ∫ k : ℕ, s.indicator (fun _ => (1 : ℝ)) k ∂(τ.map Prod.snd) :=
                (integral_map measurable_snd.aemeasurable (by fun_prop)).symm
              _ = _ := by rw [hsnd]
          · calc
              _ = ∫ k : ℕ, s.indicator (fun _ => (1 : ℝ)) k ∂(τ.map Prod.fst) :=
                (integral_map measurable_fst.aemeasurable (by fun_prop)).symm
              _ = _ := by rw [hfst]
        _ = _ := by
          have hiν : (∫ k : ℕ, s.indicator (fun _ => (1 : ℝ)) k ∂ν.toMeasure) =
              ν.toMeasure.real s := by
            exact integral_indicator_one (μ := ν.toMeasure) (s := s) (by measurability)
          have hiμ : (∫ k : ℕ, s.indicator (fun _ => (1 : ℝ)) k ∂μ.toMeasure) =
              μ.toMeasure.real s := by
            exact integral_indicator_one (μ := μ.toMeasure) (s := s) (by measurability)
          rw [hiν, hiμ]
    apply abs_le.mpr
    constructor
    · rw [← hfval, ← hleaf1, ← hleaf2]
      have hcomp := integral_mono_ae (hintν.sub hintμ).neg hfint
        (hf.mono fun z hz => hz.1)
      change (∫ z : ℕ × ℕ, -((z.2 : ℝ) - z.1) ∂τ) ≤ ∫ z, f z ∂τ at hcomp
      rw [integral_neg, integral_sub hintν hintμ] at hcomp
      exact hcomp
    · rw [← hfval, ← hleaf1, ← hleaf2, ← integral_sub hintν hintμ]
      apply integral_mono_ae hfint (hintν.sub hintμ)
      filter_upwards [hf] with z hz
      exact hz.2
  apply csSup_le (Set.range_nonempty _)
  rintro x ⟨s, rfl⟩
  simpa [abs_sub_comm] using hevent s

/-- The common-tree construction gives the truncation total-variation bound at
every generation. -/
theorem pmfTV_truncatedLaw_iterated_le {m : ℕ} (hm : 2 ≤ m) {μ : PMF ℕ}
    (hμ : Summable (pmfMeanTerm μ)) (u : ℝ) (H : ℕ) :
    pmfTV ((step m)^[H] μ) ((step m)^[H] (truncatedLaw μ u)) ≤
      (m : ℝ) ^ H * truncationRemainder μ u := by
  let pair : ℕ → ℕ × ℕ := fun k => (truncateToZero u k, k)
  let τ := μ.toMeasure.map pair
  have hp : Measurable pair := measurable_of_countable _
  have hfst : τ.map Prod.fst = (truncatedLaw μ u).toMeasure := by
    rw [Measure.map_map measurable_fst hp]
    simpa [pair, truncatedLaw, Function.comp_def] using
      (PMF.toMeasure_map (truncateToZero u) μ (measurable_of_countable _))
  have hsnd : τ.map Prod.snd = μ.toMeasure := by
    rw [Measure.map_map measurable_snd hp]
    simpa [pair, Function.comp_def] using Measure.map_id (μ := μ.toMeasure)
  have hord : ∀ᵐ z ∂τ, z.1 ≤ z.2 := by
    refine (ae_map_iff hp.aemeasurable (by measurability)).2 ?_
    filter_upwards with k
    exact truncateToZero_le u k
  obtain ⟨ρ, hρ, hρfst, hρsnd, hρord⟩ := exists_iterated_ordered_coupling hm
    (truncatedLaw μ u) μ hord hfst hsnd H
  letI : IsProbabilityMeasure ρ := hρ
  have htr := summable_pmfMean_truncatedLaw hμ u
  have hν := summable_iterated_pmfMean (m := m) (by omega) μ hμ H
  have hμH := summable_iterated_pmfMean (m := m) (by omega) (truncatedLaw μ u) htr H
  have habs := pmfTV_le_of_ordered_coupling hμH hν hρord hρfst hρsnd
  have hmean := (truncationRemainder_iterated_bound hm hμ u H).2
  simpa [pmfTV, abs_sub_comm] using habs.trans hmean

end DerridaRetaux






