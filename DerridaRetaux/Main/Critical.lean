module

public import DerridaRetaux.Defs
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic
public import DerridaRetaux.Proofs.Critical

/-!
# Corollary 1.2 (`cor:critical`, `cor:higher-moments`): critical asymptotics

Statement contract approved by the author on 18 November 2026 (task I01; roadmap §2.3).
Frozen: the statements are read-only; proofs fill the registered holes. Not imported by
the library root until proved.
Here `X_n = X_n(p_c)` and `β = m - 1`.
-/

@[expose] public section

open Filter Topology Asymptotics

namespace DerridaRetaux

/-- `cor:critical`, `eq:critical-local`: for `X_n = X_n(p_c)`,
`sup_{k ≥ 1} |β n² m^k P(X_n = k) - 4 e^{-2k/n}| → 0` as `n → ∞`. -/
theorem critical_local_limit {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k →
      |((m : ℝ) - 1) * (n : ℝ) ^ 2 * (m : ℝ) ^ k * prob m Y (criticalParameter m Y) n k
        - 4 * Real.exp (-2 * k / n)| ≤ ε := by
  exact critical_local_limit_proof h

/-- `cor:critical`, with `X_n = X_n(p_c)`, as `n → ∞`: `P(X_n > 0) ∼ 4 / (β² n²)`. -/
theorem critical_survival {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    (fun n : ℕ => survival m Y (criticalParameter m Y) n) ~[atTop]
      fun n : ℕ => 4 / (((m : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2) := by
  exact critical_survival_proof h

/-- `cor:critical`, with `X_n = X_n(p_c)`, as `n → ∞`: `E X_n ∼ 4 m / (β³ n²)`. -/
theorem critical_mean {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    (fun n : ℕ => mean m Y (criticalParameter m Y) n) ~[atTop]
      fun n : ℕ => 4 * m / (((m : ℝ) - 1) ^ 3 * (n : ℝ) ^ 2) := by
  exact critical_mean_proof h

/-- `cor:critical`, with `X_n = X_n(p_c)`, as `n → ∞`: `E[m^{X_n}] - 1 ∼ 2 / (β n)`. -/
theorem critical_tilted_mass {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    (fun n : ℕ => pgf m Y (criticalParameter m Y) n m - 1) ~[atTop]
      fun n : ℕ => 2 / (((m : ℝ) - 1) * n) := by
  exact critical_tilted_mass_proof h

/-- `cor:critical`, `eq:critical-pgf`: for `X_n = X_n(p_c)`,
`n² (E[s^{X_n}] - 1) → 4 m (s - 1) / (β² (m - s))` locally uniformly for `0 < s < m`. -/
theorem critical_pgf {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (s : ℝ) => (n : ℝ) ^ 2 * (pgf m Y (criticalParameter m Y) n s - 1))
      (fun s => 4 * m * (s - 1) / (((m : ℝ) - 1) ^ 2 * (m - s))) atTop
      (Set.Ioo 0 (m : ℝ)) := by
  exact critical_pgf_proof h

/-- `cor:critical`: for `X_n = X_n(p_c)`, conditionally on `X_n > 0`, `X_n` converges in total
variation to the geometric law `P(Z = k) = β m^{-k}`, `k ≥ 1`. Stated as `ℓ¹` convergence
(twice the total variation distance): `∑_{k ≥ 1} |P(X_n = k) / P(X_n > 0) - β m^{-k}| → 0`. -/
theorem critical_conditional_tv {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    Tendsto
      (fun n : ℕ => ∑' k : ℕ,
        |prob m Y (criticalParameter m Y) n (k + 1) / survival m Y (criticalParameter m Y) n
          - ((m : ℝ) - 1) * ((m : ℝ) ^ (k + 1))⁻¹|)
      atTop (𝓝 0) := by
  exact critical_conditional_tv_proof h

/-- `cor:critical`: for `X_n = X_n(p_c)`, `E[X_n^q | X_n > 0] → E[Z^q]` for every real `q > 0`,
where `P(Z = k) = β m^{-k}`, `k ≥ 1`. Written as
`∑_{k ≥ 1} k^q P(X_n = k) / P(X_n > 0) → ∑_{k ≥ 1} k^q β m^{-k}`. -/
theorem critical_conditional_moments {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (q : ℝ) (hq : 0 < q) :
    Tendsto
      (fun n : ℕ => ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ q *
        (prob m Y (criticalParameter m Y) n (k + 1) / survival m Y (criticalParameter m Y) n))
      atTop
      (𝓝 (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ q * (((m : ℝ) - 1) * ((m : ℝ) ^ (k + 1))⁻¹))) := by
  exact critical_conditional_moments_proof h q hq

/-- `cor:higher-moments`, `eq:higher-moments`: for `X_n = X_n(p_c)` and every integer `r ≥ 1`
with `E[Y^{max(3,r)} m^Y] < ∞`,
`n^{1-r} E[X_n^r m^{X_n}] → r! / (β 2^{r-1})`. -/
theorem critical_higher_tilted_moments {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (r : ℕ) (hr : 1 ≤ r)
    (hY : Summable fun k : ℕ => (k : ℝ) ^ max 3 r * (m : ℝ) ^ k * (Y k).toReal) :
    Tendsto
      (fun n : ℕ => (n : ℝ) ^ ((1 : ℤ) - r) *
        ∑' k : ℕ, (k : ℝ) ^ r * (m : ℝ) ^ k * prob m Y (criticalParameter m Y) n k)
      atTop (𝓝 ((r.factorial : ℝ) / (((m : ℝ) - 1) * 2 ^ (r - 1)))) := by
  exact critical_higher_tilted_moments_proof h r hr hY

end DerridaRetaux
