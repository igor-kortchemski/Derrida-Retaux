module

public import DerridaRetaux.Model.FiniteTree
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Existence of the free energy

The first-moment recursion has two normalized sequences. Their upper/lower inequalities
give opposite monotonicity, and their geometrically small difference gives a common limit.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal BigOperators
open Filter Topology

namespace DerridaRetaux

/-- Two normalized sequences controlled by the one-step recursion have a common finite
limit. This elementary analytic lemma records exactly `lem:representation`(i). -/
theorem exists_common_limit_of_mean_bounds {m : ℕ} (hm : 2 ≤ m) (a : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n)
    (hlower : ∀ n, (m : ℝ) * a n - 1 ≤ a (n + 1))
    (hupper : ∀ n, a (n + 1) ≤ (m : ℝ) * a n) :
    ∃ F : ℝ, Tendsto (fun n => a n / (m : ℝ) ^ n) atTop (𝓝 F) ∧
      Tendsto (fun n => (a n - ((m : ℝ) - 1)⁻¹) / (m : ℝ) ^ n) atTop (𝓝 F) ∧
      Antitone (fun n => a n / (m : ℝ) ^ n) ∧
      Monotone (fun n => (a n - ((m : ℝ) - 1)⁻¹) / (m : ℝ) ^ n) ∧
      0 ≤ F ∧ F ≤ a 0 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm1 : (1 : ℝ) < m := by exact_mod_cast hm
  have hpow (n : ℕ) : (0 : ℝ) < (m : ℝ) ^ n := pow_pos hm0 n
  have hanti : Antitone (fun n => a n / (m : ℝ) ^ n) := by
    apply antitone_nat_of_succ_le
    intro n
    rw [pow_succ]
    have h := div_le_div_of_nonneg_right (hupper n) (mul_pos (hpow n) hm0).le
    convert h using 1
    all_goals field_simp
  have hmono : Monotone (fun n => (a n - ((m : ℝ) - 1)⁻¹) / (m : ℝ) ^ n) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [div_le_div_iff₀ (hpow n) (hpow (n + 1)), pow_succ]
    calc
      (a n - ((m : ℝ) - 1)⁻¹) * ((m : ℝ) ^ n * m) =
          ((m : ℝ) * (a n - ((m : ℝ) - 1)⁻¹)) * (m : ℝ) ^ n := by ring
      _ ≤ (a (n + 1) - ((m : ℝ) - 1)⁻¹) * (m : ℝ) ^ n := by
        apply mul_le_mul_of_nonneg_right _ (hpow n).le
        have hc : ((m : ℝ) - 1) * ((m : ℝ) - 1)⁻¹ = 1 :=
          mul_inv_cancel₀ (ne_of_gt (sub_pos.mpr hm1))
        nlinarith [hlower n]
  have hnonneg (n : ℕ) : 0 ≤ a n / (m : ℝ) ^ n := div_nonneg (ha n) (hpow n).le
  let F : ℝ := ⨅ n, a n / (m : ℝ) ^ n
  have hbdd : BddBelow (Set.range (fun n => a n / (m : ℝ) ^ n)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact hnonneg n⟩
  have hF : Tendsto (fun n => a n / (m : ℝ) ^ n) atTop (𝓝 F) :=
    tendsto_atTop_ciInf hanti hbdd
  have hF0 : 0 ≤ F := le_ciInf hnonneg
  have hFa : F ≤ a 0 := by simpa using ciInf_le hbdd (0 : ℕ)
  have hgeom : Tendsto (fun n => ((m : ℝ) - 1)⁻¹ / (m : ℝ) ^ n) atTop (𝓝 0) := by
    have hp : Tendsto (fun n => (m : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hm0.le) (inv_lt_one_of_one_lt₀ hm1)
    simpa [div_eq_inv_mul, inv_pow, mul_comm] using hp.const_mul ((m : ℝ) - 1)⁻¹
  have hshift : ∀ n, (a n - ((m : ℝ) - 1)⁻¹) / (m : ℝ) ^ n =
      a n / (m : ℝ) ^ n - ((m : ℝ) - 1)⁻¹ / (m : ℝ) ^ n := by
    intro n; ring
  refine ⟨F, hF, ?_, hanti, hmono, hF0, hFa⟩
  simp_rw [hshift]
  convert hF.sub hgeom using 1
  all_goals simp



/-- Finite means are preserved by every iteration of the recursion. -/
theorem summable_iterated_pmfMean {m : ℕ} (hm : 1 ≤ m) (μ : PMF ℕ)
    (h : Summable (pmfMeanTerm μ)) (n : ℕ) : Summable (pmfMeanTerm ((step m)^[n] μ)) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (step_pmfMean_bounds hm _ ih).1

/-- Existence of the free energy for an arbitrary initial law with finite mean. -/
theorem freeEnergy_exists {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (h : Summable (pmfMeanTerm μ)) :
    ∃ F : ℝ,
      Tendsto (fun n => pmfMean ((step m)^[n] μ) / (m : ℝ) ^ n) atTop (𝓝 F) ∧
      Tendsto (fun n => (pmfMean ((step m)^[n] μ) - ((m : ℝ) - 1)⁻¹) /
        (m : ℝ) ^ n) atTop (𝓝 F) ∧
      Antitone (fun n => pmfMean ((step m)^[n] μ) / (m : ℝ) ^ n) ∧
      Monotone (fun n => (pmfMean ((step m)^[n] μ) - ((m : ℝ) - 1)⁻¹) /
        (m : ℝ) ^ n) ∧
      0 ≤ F ∧ F ≤ pmfMean μ := by
  have hs : ∀ n, Summable (pmfMeanTerm ((step m)^[n] μ)) :=
    summable_iterated_pmfMean (by omega) μ h
  apply exists_common_limit_of_mean_bounds hm (fun n => pmfMean ((step m)^[n] μ))
    (fun n => pmfMean_nonneg _)
  · intro n
    have hb := (step_pmfMean_bounds (m := m) (by omega) ((step m)^[n] μ) (hs n)).2.1
    simpa only [Function.iterate_succ_apply'] using hb
  · intro n
    have hb := (step_pmfMean_bounds (m := m) (by omega) ((step m)^[n] μ) (hs n)).2.2
    simpa only [Function.iterate_succ_apply'] using hb

/-- The initial mixture has finite first moment, equal to `p` times the first moment of `Y`. -/
theorem initLaw_pmfMean (Y : PMF ℕ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hY : Summable (pmfMeanTerm Y)) :
    Summable (pmfMeanTerm (initLaw Y p)) ∧ pmfMean (initLaw Y p) = p * pmfMean Y := by
  have hterm (k : ℕ) : pmfMeanTerm (initLaw Y p) (k + 1) = p * pmfMeanTerm Y (k + 1) := by
    simp only [pmfMeanTerm, initLaw_toReal_apply_succ Y hp₀ hp₁]
    ring
  have hshiftY : Summable (fun k => pmfMeanTerm Y (k + 1)) :=
    (summable_nat_add_iff 1).mpr hY
  have hshift : Summable (fun k => pmfMeanTerm (initLaw Y p) (k + 1)) := by
    exact (hshiftY.mul_left p).congr (fun k => (hterm k).symm)
  have hs : Summable (pmfMeanTerm (initLaw Y p)) := (summable_nat_add_iff 1).mp hshift
  refine ⟨hs, ?_⟩
  calc
    pmfMean (initLaw Y p) = ∑' k : ℕ, pmfMeanTerm (initLaw Y p) (k + 1) := by
      simpa only [pmfMean, pmfMeanTerm, Nat.cast_zero, zero_mul, zero_add] using hs.tsum_eq_zero_add
    _ = ∑' k : ℕ, p * pmfMeanTerm Y (k + 1) := tsum_congr hterm
    _ = p * ∑' k : ℕ, pmfMeanTerm Y (k + 1) := tsum_mul_left
    _ = p * pmfMean Y := by
      congr 1
      simpa only [pmfMean, pmfMeanTerm, Nat.cast_zero, zero_mul, zero_add] using hY.tsum_eq_zero_add.symm

/-- The existence part of `free_energy_constant` on `[0,1]`: the normalized `mean`
sequence has a finite limit. The upper bound is the initial mean `p E[Y]`. -/
theorem law_freeEnergy_exists {m : ℕ} (hm : 2 ≤ m) (Y : PMF ℕ) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hY : Summable (pmfMeanTerm Y)) :
    ∃ F : ℝ, Tendsto (fun n => mean m Y p n / (m : ℝ) ^ n) atTop (𝓝 F) ∧
      0 ≤ F ∧ F ≤ p * pmfMean Y := by
  obtain ⟨hinit, hmean⟩ := initLaw_pmfMean Y hp₀ hp₁ hY
  obtain ⟨F, hlim, _hlim', _hanti, _hmono, hF0, hFle⟩ :=
    freeEnergy_exists hm (initLaw Y p) hinit
  refine ⟨F, ?_, hF0, hFle.trans_eq hmean⟩
  simpa only [mean, prob, law, pmfMean, pmfMeanTerm] using hlim

end DerridaRetaux
