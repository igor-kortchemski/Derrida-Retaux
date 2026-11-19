module

public import DerridaRetaux.Defs
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import DerridaRetaux.Proofs.Window

/-!
# Theorem 1.1 (`thm:window`): signed local limit

Statement contract approved by the author on 18 November 2026 (task I01; roadmap §2.2).
Frozen: the statements are read-only; proofs fill the registered holes. Not imported by
the library root until proved.
Throughout `p_N = p_c + λ_N / N²` with `λ_N → λ` as the real `N → ∞`, `c = κ² λ`,
`β = m - 1`.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace DerridaRetaux

/-- `thm:window`(i), `eq:window-local`: for `N → ∞` through real values,
`N² w_{⌊Nt⌋}(k_N(x); p_c + ℓ/N²) → f_{κ²ℓ}(t, x)` uniformly on every compact set `K` of triples
`(ℓ, t, x)` with `x ≥ 0` and `0 < t < T_{κ²ℓ}`, where `k_N(x) = 1 + ⌊N x⌋` and
`w_n(k; p) = β m^k P(X_n(p) = k)`. -/
theorem signed_local_limit_uniform {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (K : Set (ℝ × ℝ × ℝ)) (hK : IsCompact K)
    (hKadm : ∀ q ∈ K, Admissible (kappa m Y ^ 2 * q.1) q.2.1 ∧ 0 ≤ q.2.2) :
    TendstoUniformlyOn
      (fun (N : ℝ) (q : ℝ × ℝ × ℝ) =>
        N ^ 2 * coeff m Y (criticalParameter m Y + q.1 / N ^ 2) ⌊N * q.2.1⌋₊ (1 + ⌊N * q.2.2⌋₊))
      (fun q => profile (kappa m Y ^ 2 * q.1) q.2.1 q.2.2) atTop K := by
  exact signed_local_limit_uniform_proof h K hK hKadm

/-- `thm:window`(i), the "in particular" after `eq:window-local`: if `p_N = p_c + λ_N / N²`
with `λ_N → λ` and `c = κ² λ`, then `N² w_{⌊Nt⌋}(k_N(x); p_N) → f_c(t, x)` locally uniformly
for `0 < t < T_c`, `x ≥ 0`. -/
theorem signed_local_limit_sequence {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (lam : ℝ → ℝ) (l : ℝ) (hlam : Tendsto lam atTop (𝓝 l)) :
    TendstoLocallyUniformlyOn
      (fun (N : ℝ) (q : ℝ × ℝ) =>
        N ^ 2 * coeff m Y (criticalParameter m Y + lam N / N ^ 2) ⌊N * q.1⌋₊ (1 + ⌊N * q.2⌋₊))
      (fun q => profile (kappa m Y ^ 2 * l) q.1 q.2) atTop
      {q | Admissible (kappa m Y ^ 2 * l) q.1 ∧ 0 ≤ q.2} := by
  exact signed_local_limit_sequence_proof h lam l hlam

/-- `thm:window`(i), `eq:window-survival` (first limit): with `p_N = p_c + λ_N / N²`, `λ_N → λ`,
`c = κ² λ`, `N² P(X_{⌊Nt⌋}(p_N) > 0) → 4 / (β² u_c(t)²)` locally uniformly for `0 < t < T_c`. -/
theorem signed_survival_limit {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (lam : ℝ → ℝ) (l : ℝ) (hlam : Tendsto lam atTop (𝓝 l)) :
    TendstoLocallyUniformlyOn
      (fun (N : ℝ) (t : ℝ) =>
        N ^ 2 * survival m Y (criticalParameter m Y + lam N / N ^ 2) ⌊N * t⌋₊)
      (fun t => 4 / (((m : ℝ) - 1) ^ 2 * signedSine (kappa m Y ^ 2 * l) t ^ 2)) atTop
      {t | Admissible (kappa m Y ^ 2 * l) t} := by
  exact signed_survival_limit_proof h lam l hlam

/-- `thm:window`(i), `eq:window-survival` (second limit): with `p_N = p_c + λ_N / N²`,
`λ_N → λ`, `c = κ² λ`, `N² E X_{⌊Nt⌋}(p_N) → 4 m / (β³ u_c(t)²)` locally uniformly for
`0 < t < T_c`. -/
theorem signed_mean_limit {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (lam : ℝ → ℝ) (l : ℝ) (hlam : Tendsto lam atTop (𝓝 l)) :
    TendstoLocallyUniformlyOn
      (fun (N : ℝ) (t : ℝ) =>
        N ^ 2 * mean m Y (criticalParameter m Y + lam N / N ^ 2) ⌊N * t⌋₊)
      (fun t => 4 * m / (((m : ℝ) - 1) ^ 3 * signedSine (kappa m Y ^ 2 * l) t ^ 2)) atTop
      {t | Admissible (kappa m Y ^ 2 * l) t} := by
  exact signed_mean_limit_proof h lam l hlam

/-- `thm:window`(ii): with `p_N = p_c + λ_N / N²`, `λ_N → λ`, `c = κ² λ`, for `j = 0, 1, 2, 3`,
`N^{1-j} ∑_{k ≥ 1} k^j w_{⌊Nt⌋}(k; p_N)` tends to `∫_0^∞ x^j f_c(t, x) dx` locally uniformly
while `u_c' > 0` (`0 < t < T_c / 2`). -/
theorem signed_tilted_moments {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (lam : ℝ → ℝ) (l : ℝ) (hlam : Tendsto lam atTop (𝓝 l)) (j : ℕ) (hj : j ≤ 3) :
    TendstoLocallyUniformlyOn
      (fun (N : ℝ) (t : ℝ) =>
        N ^ ((1 : ℤ) - j) * tiltedMoment m Y (criticalParameter m Y + lam N / N ^ 2) ⌊N * t⌋₊ j)
      (fun t => ∫ x in Set.Ioi (0 : ℝ), x ^ j * profile (kappa m Y ^ 2 * l) t x) atTop
      {t | MomentAdmissible (kappa m Y ^ 2 * l) t} := by
  exact signed_tilted_moments_proof h lam l hlam j hj

/-- `thm:window`(ii): with `p_N = p_c + λ_N / N²`, `λ_N → λ` and `c = κ² λ > 0`, for each
`t ∈ [T_c / 2, T_c)` the moments `N^{1-j} ∑_{k ≥ 1} k^j w_{⌊Nt⌋}(k; p_N)`, `j = 0, 1, 2, 3`,
tend to `+∞`. -/
theorem signed_tilted_moments_diverge {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (lam : ℝ → ℝ) (l : ℝ) (hlam : Tendsto lam atTop (𝓝 l)) (hc : 0 < kappa m Y ^ 2 * l)
    (j : ℕ) (hj : j ≤ 3) (t : ℝ)
    (ht₁ : Real.pi ≤ 2 * (Real.sqrt (kappa m Y ^ 2 * l) * t))
    (ht₂ : Real.sqrt (kappa m Y ^ 2 * l) * t < Real.pi) :
    Tendsto
      (fun (N : ℝ) =>
        N ^ ((1 : ℤ) - j) * tiltedMoment m Y (criticalParameter m Y + lam N / N ^ 2) ⌊N * t⌋₊ j)
      atTop atTop := by
  exact signed_tilted_moments_diverge_proof h lam l hlam hc j hj t ht₁ ht₂

end DerridaRetaux
