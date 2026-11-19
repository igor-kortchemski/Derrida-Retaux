module

public import DerridaRetaux.Defs
public import DerridaRetaux.Proofs.GenealogyFinite

/-!
# Theorem 1.4, finite stage: parts (i)–(ii)

Statement contracts approved by the author on 18 November 2026. Frozen: the statements are
read-only; proofs fill the registered holes.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal lp
namespace DerridaRetaux.Genealogy

/-- `thm:tree`, lines 274–299. Condition on X_H = k_N. The finite export asserts eventual
positivity, (i) the J₁ path law and (ii) the skeleton and edge laws. The full Conclusions adds
(iii), the completed tree laws. The assumption hx mirrors x ≥ 0 in line 277 and follows from hk
and hkx. -/
theorem genealogies_root_finite {m : ℕ} {Y : PMF ℕ} (hm : StandingHyp m Y)
    (lam : ℝ → ℝ) (l h x : ℝ) (hl : Tendsto lam atTop (𝓝 l))
    (hh : Admissible (kappa m Y ^ 2 * l) h) (hx : 0 ≤ x)
    (k : ℝ → ℕ) (hk : ∀ N, 1 ≤ k N) (hkx : Tendsto (fun N => (k N : ℝ)/N) atTop (𝓝 x)) :
    (∀ᶠ N in atTop, 0 < prob m Y (criticalParameter m Y + lam N / N ^ 2) ⌊N*h⌋₊ (k N)) ∧
    FiniteConclusions (fun N => discrete m Y (criticalParameter m Y + lam N / N ^ 2) N h (· = k N))
      (continuum (kappa m Y ^ 2 * l) h x) h := by
  exact genealogies_root_finite_proof hm lam l h x hl hh hx k hk hkx

/-- `thm:tree`, lines 274–299. Condition on X_H > 0 and start the limit at x = 0. The finite export
asserts eventual positivity, (i) the J₁ path law and (ii) the skeleton and edge laws. The full
Conclusions adds (iii), the completed tree laws. -/
theorem genealogies_survival_finite {m : ℕ} {Y : PMF ℕ} (hm : StandingHyp m Y)
    (lam : ℝ → ℝ) (l h : ℝ) (hl : Tendsto lam atTop (𝓝 l))
    (hh : Admissible (kappa m Y ^ 2 * l) h) :
    (∀ᶠ N in atTop, 0 < survival m Y (criticalParameter m Y + lam N / N ^ 2) ⌊N*h⌋₊) ∧
    FiniteConclusions (fun N => discrete m Y (criticalParameter m Y + lam N / N ^ 2) N h (0 < ·))
      (continuum (kappa m Y ^ 2 * l) h 0) h := by
  exact genealogies_survival_finite_proof hm lam l h hl hh

end DerridaRetaux.Genealogy
