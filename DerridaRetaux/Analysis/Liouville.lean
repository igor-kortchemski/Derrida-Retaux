module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs

/-!
# Entire functions of polynomial growth are polynomials

Used by `lem:polynomial` (§4.2; task A05 of the roadmap). Mathlib at the pinned revision
(v4.35.0) does not contain this generalized Liouville theorem (it was added later as
`Differentiable.exists_eq_polynomial_eval_of_isBigO_pow`); it is proved here from the Cauchy
estimates `Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`.
-/

@[expose] public section

namespace DerridaRetaux

/-- An entire function with `|f(z)| ≤ C (1 + |z|)^d` for all `z` is a polynomial of degree at
most `d`. -/
theorem exists_polynomial_of_norm_le_pow {f : ℂ → ℂ} (hf : Differentiable ℂ f) {d : ℕ} {C : ℝ}
    (h : ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖) ^ d) :
    ∃ p : Polynomial ℂ, p.natDegree ≤ d ∧ ∀ z, f z = p.eval z := by
  classical
  have hderiv : ∀ n : ℕ, d < n → iteratedDeriv n f 0 = 0 := by
    intro n hn
    have hnd : n - d ≠ 0 := by omega
    have hinv : Filter.Tendsto (fun R : ℝ ↦ R⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero
    have hlim₀ : Filter.Tendsto
        (fun R : ℝ ↦ ((n.factorial : ℝ) * C) *
          ((1 + R⁻¹) ^ d * (R⁻¹) ^ (n - d))) Filter.atTop (nhds 0) := by
      simpa [hnd] using
        (tendsto_const_nhds.mul
          (((tendsto_const_nhds.add hinv).pow d).mul (hinv.pow (n - d))))
    have heq :
        (fun R : ℝ ↦ (n.factorial : ℝ) * (C * (1 + R) ^ d) / R ^ n) =ᶠ[Filter.atTop]
          (fun R : ℝ ↦ ((n.factorial : ℝ) * C) *
            ((1 + R⁻¹) ^ d * (R⁻¹) ^ (n - d))) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      have hpow : R ^ n = R ^ d * R ^ (n - d) := by
        rw [← pow_add, Nat.add_sub_of_le hn.le]
      rw [show 1 + R⁻¹ = (1 + R) / R by field_simp; ring, div_pow, inv_pow, hpow]
      field_simp [hR.ne']
    have hlim : Filter.Tendsto
        (fun R : ℝ ↦ (n.factorial : ℝ) * (C * (1 + R) ^ d) / R ^ n)
        Filter.atTop (nhds 0) := hlim₀.congr' heq.symm
    have hbound : ∀ᶠ (R : ℝ) in Filter.atTop,
        ‖iteratedDeriv n f 0‖ ≤ (n.factorial : ℝ) * (C * (1 + R) ^ d) / R ^ n := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
      apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hf.diffContOnCl
      intro z hz
      have hz' : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
      simpa [hz'] using h z
    have hnonpos : ‖iteratedDeriv n f 0‖ ≤ 0 := ge_of_tendsto hlim hbound
    exact norm_eq_zero.mp (le_antisymm hnonpos (norm_nonneg _))
  have htaylor (z : ℂ) :
      HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) * z ^ n) (f z) := by
    have hz : z ∈ Metric.eball (0 : ℂ) ⊤ := by simp
    have H := (hf.hasFPowerSeriesOnBall 0 (R := 1) (by norm_num)).hasSum_iteratedFDeriv hz
    simp only [zero_add] at H
    have H' : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • z ^ n • iteratedDeriv n f 0)
        (f z) := by
      convert H with n
      simpa only [iteratedDeriv_eq_iteratedFDeriv, smul_eq_mul, mul_one, Finset.prod_const,
        Finset.card_fin] using
        ((iteratedFDeriv ℂ n f 0).map_smul_univ (fun _ ↦ z) (fun _ ↦ 1)).symm
    convert H' with n
    rw [mul_right_comm, smul_eq_mul, smul_eq_mul, mul_assoc]
  let p : Polynomial ℂ := ∑ n ∈ Finset.range (d + 1),
    Polynomial.C ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) * Polynomial.X ^ n
  refine ⟨p, ?_, fun z ↦ ?_⟩
  · have hdeg : ∀ s : Finset ℕ, (∀ n ∈ s, n ≤ d) →
        (∑ n ∈ s, Polynomial.C ((n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0) *
          Polynomial.X ^ n).natDegree ≤
          d := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        intro hs
        rw [Finset.sum_insert ha]
        apply Polynomial.natDegree_add_le_of_degree_le
        · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
            (hs a (Finset.mem_insert_self a s))
        · exact ih fun n hn ↦ hs n (Finset.mem_insert_of_mem hn)
    exact hdeg (Finset.range (d + 1)) fun n hn ↦ by
      simpa only [Finset.mem_range, Nat.lt_succ_iff] using hn
  · calc
      f z = ∑ n ∈ Finset.range (d + 1), (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 * z ^ n :=
        (htaylor z).unique (hasSum_sum_of_ne_finset_zero fun n hn ↦ by
          have hdn : d < n := by simpa only [Finset.mem_range, Nat.lt_succ_iff, not_le] using hn
          simp [hderiv n hdn])
      _ = p.eval z := by simp [p, Polynomial.eval_finsetSum]

end DerridaRetaux
