module

public import DerridaRetaux.Genealogy.Skeleton

/-!
# Topology for the finite skeleton and population path spaces

This module develops the topology and deterministic comparison lemmas that sit on top of the
approved definitions in `Skeleton.lean`.
-/

@[expose] public section
noncomputable section
open Filter Set Topology
open scoped NNReal

namespace DerridaRetaux.Genealogy

/-- On the one-point interval `[0,0]`, the `J₁` comparison is exactly the distance between
the two initial populations. -/
theorem j1_zero_eq_atomDist (a b : MassPath 0) :
    j1 a b = atomDist (a.value ⟨0, by simp⟩) (b.value ⟨0, by simp⟩) := by
  have htime : ∀ t : Time 0, t = ⟨0, by simp⟩ := by
    intro t
    apply Subtype.ext
    exact le_antisymm t.property.2 t.property.1
  have horder : ∀ σ : Time 0 ≃o Time 0, σ = OrderIso.refl _ := by
    intro σ
    ext t
    have hσ := congrArg (fun u : Time 0 => (u : ℝ)) (htime (σ t))
    have ht := congrArg (fun u : Time 0 => (u : ℝ)) (htime t)
    simp only [OrderIso.refl_apply]
    exact hσ.trans ht.symm
  unfold j1
  simp_rw [horder, htime]
  have hab : 0 ≤ atomDist (a.value ⟨0, by simp⟩) (b.value ⟨0, by simp⟩) :=
    atomDist_nonneg _ _
  simp [hab]

/-- A chosen increasing time change bounds the `J₁` comparison by separate uniform bounds on
time displacement and population distance. This is the reusable estimate used after finite event
times have been aligned. -/
theorem j1_le_timeChange_bounds {T : ℝ} (hT : 0 ≤ T) (a b : MassPath T)
    (σ : Time T ≃o Time T) {δ η : ℝ}
    (hδ : ∀ t, |((σ t : ℝ) - t)| ≤ δ)
    (hη : ∀ t, atomDist (a.value t) (b.value (σ t)) ≤ η) :
    j1 a b ≤ max δ η := by
  apply (j1_le_timeChange_cost a b σ).trans
  apply max_le_max
  · have hδ0 := hδ ⟨0, ⟨le_rfl, hT⟩⟩
    exact Real.iSup_le (fun t => hδ t) (le_trans (abs_nonneg _) hδ0)
  · have hη0 : 0 ≤ η := le_trans (atomDist_nonneg _ _) (hη ⟨0, ⟨le_rfl, hT⟩⟩)
    exact Real.iSup_le (fun t => hη t) hη0

/-- Convergence of the two uniform errors along chosen time changes implies convergence in the
`J₁` comparison. Finite-event arguments provide these time changes by matching the ordered event
times. -/
theorem j1_tendsto_zero_of_timeChanges {T : ℝ} {ι : Type*} {l : Filter ι}
    (a : ι → MassPath T) (b : MassPath T)
    (σ : ι → Time T ≃o Time T)
    (hcost : Tendsto (fun i =>
      max (⨆ t : Time T, |((σ i t : ℝ) - t)|)
        (⨆ t : Time T, atomDist ((a i).value t) (b.value (σ i t)))) l (𝓝 0)) :
    Tendsto (fun i => j1 (a i) b) l (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcost
  · exact fun i => j1_nonneg (a i) b
  · intro i
    exact j1_le_timeChange_cost (a i) b (σ i)

/-- The zero-horizon case of `J₁` convergence reduces to convergence of the initial atom
configurations. -/
theorem j1_tendsto_zero_iff_initial_tendsto {ι : Type*} {l : Filter ι}
    (a : ι → MassPath 0) (b : MassPath 0) :
    Tendsto (fun i => j1 (a i) b) l (𝓝 0) ↔
      Tendsto (fun i => atomDist
        ((a i).value ⟨0, by simp⟩) (b.value ⟨0, by simp⟩)) l (𝓝 0) := by
  simp_rw [j1_zero_eq_atomDist]

end DerridaRetaux.Genealogy
