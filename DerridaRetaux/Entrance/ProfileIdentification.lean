module

public import DerridaRetaux.Entrance.Identification
public import DerridaRetaux.Analysis.LaplaceUniqueness

/-!
# Identification of the entrance profile (`prop:entrance`)

Equality of the Laplace transforms (`entrance_laplace_eq_profile`) and Laplace uniqueness
(`density_eq_of_laplace_eq`) identify every entrance contract with the signed-sine profile on
the common horizon, including at mass zero.
-/

@[expose] public section

open Set MeasureTheory

namespace DerridaRetaux.Entrance

/-- `prop:entrance`: on the common horizon `(0, T₁]`, every entrance contract is the profile
`f_c(t, x) = 4 u_c(t)⁻² exp(−2 u_c'(t) x / u_c(t))`, for every `x ≥ 0`. -/
theorem entrance_profile_eq {T₀ cₑ Cₑ c : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f) :
    ∀ t ∈ Ioc (0 : ℝ) (correctedTime T₀ cₑ Cₑ), ∀ x ≥ 0, f t x = profile c t x := by
  intro t ht
  obtain ⟨⟨hfc, hf0, hfi⟩, ⟨hgc, hg0, hgi⟩⟩ := entrance_laplace_density_facts D ht
  refine density_eq_of_laplace_eq hfc hgc hf0 hg0 (hfi.mono_set Ioi_subset_Ici_self)
    (hgi.mono_set Ioi_subset_Ici_self) ?_
  intro s hs
  simpa only [neg_mul] using entrance_laplace_eq_profile D t ht s hs

end DerridaRetaux.Entrance
