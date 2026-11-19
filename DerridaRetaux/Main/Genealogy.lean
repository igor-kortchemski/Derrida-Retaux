module

public import DerridaRetaux.Genealogy.Completion
public import DerridaRetaux.Main.GenealogyFinite
public import DerridaRetaux.Proofs.Genealogy

/-!
# Theorem 1.4, unmarked and full stages: part (iii)

Statement contracts approved by the author on 18 November 2026; frozen later (after G06). The
full statements are the conjunction of the staged ones.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal lp
namespace DerridaRetaux.Genealogy

/-- `thm:tree`, lines 274–299. Condition on X_H = k_N. This stage gives rooted GH convergence in
(iii). The full Conclusions joins it with (i) the J₁ path law, (ii) the ordered skeleton and
edge laws, and the marked law in (iii). The assumption hx mirrors x ≥ 0 in line 277 and follows
from hk and hkx. -/
theorem genealogies_root_unmarked {m : ℕ} {Y : PMF ℕ} (hm : StandingHyp m Y)
    (lam : ℝ → ℝ) (l h x : ℝ) (hl : Tendsto lam atTop (𝓝 l))
    (hh : Admissible (kappa m Y ^ 2 * l) h) (hx : 0 ≤ x)
    (k : ℝ → ℕ) (hk : ∀ N, 1 ≤ k N) (hkx : Tendsto (fun N => (k N : ℝ)/N) atTop (𝓝 x)) :
    Weak (fun N => discrete m Y (criticalParameter m Y + lam N / N ^ 2) N h (· = k N))
      (continuum (kappa m Y ^ 2 * l) h x) (IsCompletion false h) := by
  exact genealogies_root_unmarked_proof hm lam l h x hl hh hx k hk hkx

/-- `thm:tree`, lines 274–299. Condition on X_H > 0 and start the limit at x = 0. This stage gives
rooted GH convergence in (iii). The full Conclusions joins it with (i) the J₁ path law, (ii)
the ordered skeleton and edge laws, and the marked law in (iii). -/
theorem genealogies_survival_unmarked {m : ℕ} {Y : PMF ℕ} (hm : StandingHyp m Y)
    (lam : ℝ → ℝ) (l h : ℝ) (hl : Tendsto lam atTop (𝓝 l))
    (hh : Admissible (kappa m Y ^ 2 * l) h) :
    Weak (fun N => discrete m Y (criticalParameter m Y + lam N / N ^ 2) N h (0 < ·))
      (continuum (kappa m Y ^ 2 * l) h 0) (IsCompletion false h) := by
  exact genealogies_survival_unmarked_proof hm lam l h hl hh

/-- `thm:tree`, lines 274–299. Condition on X_H = k_N. The event is eventually positive.
Conclusions is the conjunction of (i) the J₁ path law, (ii) the ordered skeleton and edge laws,
and (iii) the rooted GH and decorated completion laws. The assumption hx mirrors x ≥ 0 in line
277 and follows from hk and hkx. -/
theorem genealogies_root {m : ℕ} {Y : PMF ℕ} (hm : StandingHyp m Y)
    (lam : ℝ → ℝ) (l h x : ℝ) (hl : Tendsto lam atTop (𝓝 l))
    (hh : Admissible (kappa m Y ^ 2 * l) h) (hx : 0 ≤ x)
    (k : ℝ → ℕ) (hk : ∀ N, 1 ≤ k N) (hkx : Tendsto (fun N => (k N : ℝ)/N) atTop (𝓝 x)) :
    (∀ᶠ N in atTop, 0 < prob m Y (criticalParameter m Y + lam N / N ^ 2) ⌊N*h⌋₊ (k N)) ∧
    Conclusions (fun N => discrete m Y (criticalParameter m Y + lam N / N ^ 2) N h (· = k N))
      (continuum (kappa m Y ^ 2 * l) h x) h := by
  obtain ⟨hpos, hfinite⟩ := genealogies_root_finite hm lam l h x hl hh hx k hk hkx
  refine ⟨hpos, ⟨hfinite, genealogies_root_unmarked hm lam l h x hl hh hx k hk hkx, ?_⟩⟩
  exact marked_root_weak hm lam l h x hl hh hx k hk hkx

/-- `thm:tree`, lines 274–299. Condition on X_H > 0 and start the limit at x = 0. The event is
eventually positive. Conclusions is the conjunction of (i) the J₁ path law, (ii) the ordered
skeleton and edge laws, and (iii) the rooted GH and decorated completion laws. -/
theorem genealogies_survival {m : ℕ} {Y : PMF ℕ} (hm : StandingHyp m Y)
    (lam : ℝ → ℝ) (l h : ℝ) (hl : Tendsto lam atTop (𝓝 l))
    (hh : Admissible (kappa m Y ^ 2 * l) h) :
    (∀ᶠ N in atTop, 0 < survival m Y (criticalParameter m Y + lam N / N ^ 2) ⌊N*h⌋₊) ∧
    Conclusions (fun N => discrete m Y (criticalParameter m Y + lam N / N ^ 2) N h (0 < ·))
      (continuum (kappa m Y ^ 2 * l) h 0) h := by
  obtain ⟨hpos, hfinite⟩ := genealogies_survival_finite hm lam l h hl hh
  refine ⟨hpos, ⟨hfinite, genealogies_survival_unmarked hm lam l h hl hh, ?_⟩⟩
  exact marked_survival_weak hm lam l h hl hh

end DerridaRetaux.Genealogy
