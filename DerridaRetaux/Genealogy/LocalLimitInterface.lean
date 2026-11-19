module

public import DerridaRetaux.Defs
public import DerridaRetaux.Model.Law
public import DerridaRetaux.Analysis.SignedSine

/-!
# The local-limit family: interface `LocalLimitFamily` (roadmap F05, draft)

Source: the hypothesis of `thm:tree-transfer` (manuscript §7.2, lines 1957–1964), with the
conventions of §7 (line 1858: `H_N = ⌊N h⌋`, limits along any sequence of real `N → ∞`).

A *triangular family* for `eq:model` with fixed `m` is a sequence of real scales `N_i → ∞` and,
for each `i`, an initial law on `ℕ`; generation `n` of row `i` is the actual recursion
`(step m)^[n]` applied to that law (`recursionLaw`). The coefficients `w_n^{(N)}(k)` and the
zero masses `ζ_n^{(N)}` are *defined* from these laws (`recursionCoeff`, `recursionZero`).
For the Derrida–Retaux window, the initial law is `initLaw Y p_i` and these objects are
definitionally `law`, `coeff` and `prob · · · · 0` (`recursionLaw_initLaw`, …).

The interface must not assume (roadmap §4.4): conditional independence at adaptive frontiers,
nonexplosion of the cell system, or convergence of trees. Those are conclusions of G-tasks.
-/

@[expose] public section

open Set Filter

namespace DerridaRetaux

/-- The law of `X_n` for the recursion `eq:model` started from an arbitrary initial law `μ`. -/
noncomputable def recursionLaw (m : ℕ) (μ : PMF ℕ) (n : ℕ) : PMF ℕ :=
  (step m)^[n] μ

/-- The tilted coefficient `w_n(k) = β m^k P(X_n = k)` (`β = m - 1`) for an arbitrary initial
law (line 1958). -/
noncomputable def recursionCoeff (m : ℕ) (μ : PMF ℕ) (n k : ℕ) : ℝ :=
  ((m : ℝ) - 1) * (m : ℝ) ^ k * (recursionLaw m μ n k).toReal

/-- The zero mass `ζ_n = P(X_n = 0)` for an arbitrary initial law (line 1958). -/
noncomputable def recursionZero (m : ℕ) (μ : PMF ℕ) (n : ℕ) : ℝ :=
  (recursionLaw m μ n 0).toReal

/-- Bridge to the model: started from `(1 - p) δ₀ + p Y`, the recursion law is `law`. -/
theorem recursionLaw_initLaw (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) :
    recursionLaw m (initLaw Y p) n = law m Y p n :=
  rfl

/-- Bridge to the model: the coefficients are `coeff`. -/
theorem recursionCoeff_initLaw (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n k : ℕ) :
    recursionCoeff m (initLaw Y p) n k = coeff m Y p n k :=
  rfl

/-- Bridge to the model: the zero masses are `P(X_n(p) = 0)`. -/
theorem recursionZero_initLaw (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) :
    recursionZero m (initLaw Y p) n = prob m Y p n 0 :=
  rfl

/-- **`LocalLimitFamily m h f`: the hypothesis of `thm:tree-transfer`** (lines 1957–1964).
A triangular family for `eq:model` with fixed `m ≥ 2` (real scales `N_i → ∞` and actual
recursion laws from initial laws `init i`), a horizon `h > 0`, and a positive continuous
profile `f : (0, h] × [0, ∞) → (0, ∞)` such that, for every `η > 0` and `R < ∞`,
`sup_{ηN ≤ n ≤ H_N, 1 ≤ k ≤ RN} |N² w_n^{(N)}(k) - f(n/N, k/N)| → 0` and
`sup_{ηN ≤ n ≤ H_N} |ζ_n^{(N)} - 1| → 0` (`eq:tree-LLT`), with `H_N = ⌊N h⌋` (line 1858).
Each supremum `→ 0` is written as: for every `ε > 0`, eventually every term is at most `ε`.

The root masses `k_N` and the small-root condition for survival conditioning are hypotheses
of the theorem's conclusions, not of the family, and are not included.

Must not assume (roadmap §4.4): conditional independence at adaptive frontiers,
nonexplosion, or convergence of trees. -/
structure LocalLimitFamily (m : ℕ) (h : ℝ) (f : ℝ → ℝ → ℝ) where
  /-- The real scales `N_i` of the rows (line 1858: any sequence of real `N → ∞`). -/
  scale : ℕ → ℝ
  /-- The initial law `L(X_0^{(N_i)})` of row `i` (line 1958). -/
  init : ℕ → PMF ℕ
  /-- The branching number satisfies `m ≥ 2` (`eq:model`, line 75). -/
  two_le : 2 ≤ m
  /-- The horizon is positive: `h > 0` (line 1958). -/
  h_pos : 0 < h
  /-- The scales tend to infinity (line 1858). -/
  tendsto_scale : Tendsto scale atTop atTop
  /-- The profile is positive on `(0, h] × [0, ∞)` (line 1958). -/
  profile_pos : ∀ t ∈ Ioc 0 h, ∀ x, 0 ≤ x → 0 < f t x
  /-- The profile is jointly continuous on `(0, h] × [0, ∞)` (line 1958). -/
  profile_continuousOn : ContinuousOn (Function.uncurry f) (Ioc 0 h ×ˢ Ici 0)
  /-- First half of `eq:tree-LLT` (lines 1959–1961): uniform coefficient convergence on
  `ηN ≤ n ≤ H_N`, `1 ≤ k ≤ RN`. -/
  coeff_tendsto : ∀ η, 0 < η → ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ n k : ℕ,
    η * scale i ≤ n → n ≤ ⌊scale i * h⌋₊ → 1 ≤ k → (k : ℝ) ≤ R * scale i →
      |scale i ^ 2 * recursionCoeff m (init i) n k - f (n / scale i) (k / scale i)| ≤ ε
  /-- Second half of `eq:tree-LLT` (lines 1962–1963): `ζ_n → 1` uniformly on
  `ηN ≤ n ≤ H_N`. -/
  zero_tendsto : ∀ η, 0 < η → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ n : ℕ,
    η * scale i ≤ n → n ≤ ⌊scale i * h⌋₊ → |recursionZero m (init i) n - 1| ≤ ε

end DerridaRetaux
