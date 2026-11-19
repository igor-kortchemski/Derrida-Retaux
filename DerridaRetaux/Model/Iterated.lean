module

public import DerridaRetaux.Defs

/-!
# The recursion started at an arbitrary law

Shared by the subcritical radius (`Subcritical/Radius.lean`) and the geometric laws
(`FreeEnergy/Geometric.lean`), which had each defined it.
-/

@[expose] public section

namespace DerridaRetaux

/-- The law at generation `n`, starting from an arbitrary law. -/
noncomputable def iteratedLaw (m : ℕ) (μ : PMF ℕ) (n : ℕ) : PMF ℕ :=
  (step m)^[n] μ

@[simp] theorem iteratedLaw_zero (m : ℕ) (μ : PMF ℕ) : iteratedLaw m μ 0 = μ := rfl

@[simp] theorem iteratedLaw_succ (m : ℕ) (μ : PMF ℕ) (n : ℕ) :
    iteratedLaw m μ (n + 1) = step m (iteratedLaw m μ n) :=
  Function.iterate_succ_apply' (step m) n μ

end DerridaRetaux
