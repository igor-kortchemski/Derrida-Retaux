module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import DerridaRetaux.Analysis.VolterraAux

/-!
# The Volterra system of the entrance identification (`lem:analytic-bounds`(i))

Source: `lem:analytic-bounds`(i) of the manuscript (§4.2). Tasks A03 and A03G of the roadmap.

For a measurable coefficient `a` with `a` and `a⁻¹` positive and bounded on `(0, T)`, the
fundamental matrix `U(t, z)` of `V' = -z [[0, a⁻¹], [a, 0]] V`, `U(0, z) = I`, satisfies
`‖U(T, z)‖ ≤ C_{ε,T} e^{T |Re z| + ε |z|}` for every `ε > 0`. The system is stated in
integral (Carathéodory) form, column by column: a solution with initial vector `v ∈ ℂ²` is a
continuous `V : ℝ → ℂ²` on `[0, T]` with `V(t) = v - z ∫₀ᵗ (a(s)⁻¹ V₂(s), a(s) V₁(s)) ds`;
the columns of `U(·, z)` are the solutions with `v = e₁, e₂`, so a bound
`‖V(T)‖ ≤ C e^{T |Re z| + ε |z|} ‖v‖` for all solutions is the matrix bound up to a constant.
The constant may depend on the coefficient `a`, not merely on its bounds. The bound at
every `t ≤ T` follows by applying `volterra_growth` with `T` replaced by `t`.
-/

@[expose] public section

namespace DerridaRetaux

/-- `V` solves the Volterra system of `lem:analytic-bounds`(i) on `[0, T]` with parameter `z`
and initial vector `v`: `V` is continuous on `[0, T]` and
`V(t) = v - z ∫₀ᵗ (a(s)⁻¹ V₂(s), a(s) V₁(s)) ds` for `t ∈ [0, T]`. -/
def IsVolterraSolution (a : ℝ → ℝ) (T : ℝ) (z : ℂ) (v : Fin 2 → ℂ) (V : ℝ → Fin 2 → ℂ) :
    Prop :=
  ContinuousOn V (Set.Icc 0 T) ∧
    ∀ t ∈ Set.Icc 0 T,
      V t = v - z • ∫ s in (0 : ℝ)..t, ![((a s)⁻¹ : ℝ) * V s 1, (a s : ℂ) * V s 0]

/-- Existence and uniqueness on `[0, T]` of the solution of the Volterra system. -/
theorem volterra_existsUnique {a : ℝ → ℝ} {T c₁ c₂ : ℝ} (hT : 0 < T) (ha : Measurable a)
    (hc₁ : 0 < c₁) (hbd : ∀ t ∈ Set.Ioo 0 T, c₁ ≤ a t ∧ a t ≤ c₂) (z : ℂ) (v : Fin 2 → ℂ) :
    ∃ V, IsVolterraSolution a T z v V ∧
      ∀ W, IsVolterraSolution a T z v W → Set.EqOn W V (Set.Icc 0 T) := by
  obtain ⟨U, hU, _⟩ := VolterraAux.solution_family hT ha hc₁ hbd v
  exact ⟨fun t => U t z, ⟨(hU z).1, (hU z).2.1⟩,
    fun W hW => (hU z).2.2 W hW.1 hW.2⟩

/-- The solutions depend entirely on the complex parameter `z`. -/
theorem volterra_entire {a : ℝ → ℝ} {T c₁ c₂ : ℝ} (hT : 0 < T) (ha : Measurable a)
    (hc₁ : 0 < c₁) (hbd : ∀ t ∈ Set.Ioo 0 T, c₁ ≤ a t ∧ a t ≤ c₂) (v : Fin 2 → ℂ) :
    ∃ U : ℝ → ℂ → Fin 2 → ℂ, (∀ z, IsVolterraSolution a T z v fun t => U t z) ∧
      ∀ t ∈ Set.Icc 0 T, Differentiable ℂ (U t) := by
  obtain ⟨U, hU, hd⟩ := VolterraAux.solution_family hT ha hc₁ hbd v
  exact ⟨U, fun z => ⟨(hU z).1, (hU z).2.1⟩, hd⟩

/-- `lem:analytic-bounds`(i): for every `ε > 0` there is `C` (depending on `ε`, `T` and the
coefficient `a`) with `‖V(T)‖ ≤ C e^{T |Re z| + ε |z|} ‖v‖` for every parameter `z`, every
initial vector `v` and every solution `V`. -/
theorem volterra_growth {a : ℝ → ℝ} {T c₁ c₂ : ℝ} (hT : 0 < T) (ha : Measurable a)
    (hc₁ : 0 < c₁) (hbd : ∀ t ∈ Set.Ioo 0 T, c₁ ≤ a t ∧ a t ≤ c₂) :
    ∀ ε > 0, ∃ C : ℝ, ∀ (z : ℂ) (v : Fin 2 → ℂ) (V : ℝ → Fin 2 → ℂ),
      IsVolterraSolution a T z v V →
        ‖V T‖ ≤ C * Real.exp (T * |z.re| + ε * ‖z‖) * ‖v‖ := by
  intro ε hε
  obtain ⟨C, hC⟩ := VolterraAux.sharp_growth hT ha hc₁ hbd ε hε
  refine ⟨C, fun z v V hV => hC z v V hV.1 ?_⟩
  simpa only [VolterraAux.coefficient, VolterraAux.offDiagonal_apply] using hV.2

end DerridaRetaux
