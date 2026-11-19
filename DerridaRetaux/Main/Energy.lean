module

public import DerridaRetaux.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import DerridaRetaux.Proofs.Energy

/-!
# Theorem 1.3 (`thm:energy`): free energy and subcritical decay

Statement contract approved by the author on 18 November 2026 (task I01; roadmap §2.4).
Frozen: the statements are read-only; proofs fill the registered holes. Not imported by
the library root until proved.
`F_∞(p) = lim_n m^{-n} E X_n(p)` (well defined by `lem:representation`).
-/

@[expose] public section

open Filter Topology

namespace DerridaRetaux

/-- `thm:energy`, `eq:energy` (the existence of `F_∞` is `lem:representation`(i), bundled
here): there is a function `F` on `ℝ`, which on `[0, 1]` is the free energy
`F_∞(p) = lim m^{-n} E X_n(p)` (the limit exists for every `p ∈ [0, 1]`), such that
`√(p - p_c) log F(p) → -π log m / κ` as `p ↓ p_c`. Only the values of `F` on `[0, 1]`
matter. -/
theorem free_energy_constant {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    ∃ F : ℝ → ℝ,
      (∀ p : ℝ, 0 ≤ p → p ≤ 1 →
        Tendsto (fun n : ℕ => mean m Y p n / (m : ℝ) ^ n) atTop (𝓝 (F p))) ∧
      Tendsto (fun p => Real.sqrt (p - criticalParameter m Y) * Real.log (F p))
        (𝓝[>] criticalParameter m Y) (𝓝 (-(Real.pi * Real.log m / kappa m Y))) := by
  exact free_energy_constant_proof h

/-- `thm:energy`, `eq:rate-definition` and `eq:dual`: if also `E[s₀^Y] < ∞` for some `s₀ > m`,
there is a real function `r` such that for every `0 < p < p_c`, `r(p) > 0` and
`r(p) = -lim (1/n) log P(X_n(p) > 0) = -lim (1/n) log E X_n(p)`, and
`r(p) / √(p_c - p) → 2κ` as `p ↑ p_c`. Only `r` on `(0, p_c)` matters. -/
theorem subcritical_rate {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (s₀ : ℝ) (hs₀ : (m : ℝ) < s₀) (hY : Summable fun k : ℕ => s₀ ^ k * (Y k).toReal) :
    ∃ r : ℝ → ℝ,
      (∀ p : ℝ, 0 < p → p < criticalParameter m Y →
        0 < r p ∧
        Tendsto (fun n : ℕ => -Real.log (survival m Y p n) / n) atTop (𝓝 (r p)) ∧
        Tendsto (fun n : ℕ => -Real.log (mean m Y p n) / n) atTop (𝓝 (r p))) ∧
      Tendsto (fun p => r p / Real.sqrt (criticalParameter m Y - p))
        (𝓝[<] criticalParameter m Y) (𝓝 (2 * kappa m Y)) := by
  exact subcritical_rate_proof h s₀ hs₀ hY

end DerridaRetaux
