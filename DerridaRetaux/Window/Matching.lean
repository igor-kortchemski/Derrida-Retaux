module

public import DerridaRetaux.Imported.CoarseBounds
public import DerridaRetaux.Discrete.Coefficients
public import DerridaRetaux.FreeEnergy.Comparison
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.PSeries

/-!
# Parameter transport and bounds in the critical window

This module proves Lemma 2.3 (`lem:matching`).  Derivatives with respect to the
mixing parameter are derivatives of the polynomial restriction to `[0,1]`; in
particular, the endpoint derivatives are taken from inside the interval.
-/

@[expose] public section

open scoped ENNReal NNReal BigOperators Interval
open Filter Set MeasureTheory

namespace DerridaRetaux

/-- The polynomial coefficients of an independent sum, given polynomial atom coefficients. -/
noncomputable def sumAtomPolynomial (a : ℕ → Polynomial ℝ) : ℕ → ℕ → Polynomial ℝ
  | 0, k => if k = 0 then 1 else 0
  | r + 1, k => ∑ i ∈ Finset.range (k + 1), sumAtomPolynomial a r i * a (k - i)

private lemma sumAtomPolynomial_eval {μ : PMF ℕ} {a : ℕ → Polynomial ℝ} (p : ℝ)
    (ha : ∀ k, (a k).eval p = (μ k).toReal) (r k : ℕ) :
    (sumAtomPolynomial a r k).eval p = (sumLaw μ r k).toReal := by
  induction r generalizing k with
  | zero => cases k <;> simp [sumAtomPolynomial, sumLaw]
  | succ r ih =>
      rw [sumLaw_succ_apply, ENNReal.toReal_sum]
      · simp only [sumAtomPolynomial, Polynomial.eval_finset_sum, Polynomial.eval_mul, ih, ha,
          ENNReal.toReal_mul]
      · intro i hi
        exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

/-- Polynomial restrictions of all finite-generation atom masses, including at the endpoints. -/
theorem atom_tail_parameter_poly {m : ℕ} (hm : 2 ≤ m) (Y : PMF ℕ) (n k : ℕ) :
    ∃ f : Polynomial ℝ, ∀ p ∈ Set.Icc (0 : ℝ) 1, f.eval p = prob m Y p n k := by
  induction n generalizing k with
  | zero =>
      cases k with
      | zero =>
          refine ⟨1 + Polynomial.C ((Y 0).toReal - 1) * Polynomial.X, ?_⟩
          intro p hp
          simp only [law_zero, prob]
          rw [initLaw_toReal_apply_zero Y hp.1 hp.2]
          simp
          ring
      | succ k =>
          refine ⟨Polynomial.C (Y (k + 1)).toReal * Polynomial.X, ?_⟩
          intro p hp
          simp only [law_zero, prob]
          rw [initLaw_toReal_apply_succ Y hp.1 hp.2]
          simp
          ring
  | succ n ih =>
      let a : ℕ → Polynomial ℝ := fun j => Classical.choose (ih j)
      have ha (j : ℕ) : ∀ p ∈ Set.Icc (0 : ℝ) 1,
          (a j).eval p = prob m Y p n j := Classical.choose_spec (ih j)
      have hpoly (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (j : ℕ) :
          (a j).eval p = (law m Y p n j).toReal := ha j p hp
      cases k with
      | zero =>
          refine ⟨sumAtomPolynomial a m 0 + sumAtomPolynomial a m 1, ?_⟩
          intro p hp
          simp only [prob, law_succ]
          rw [step_apply_zero, ENNReal.toReal_add]
          · simp only [prob, Polynomial.eval_add,
              sumAtomPolynomial_eval (p := p) (hpoly p hp)]
          · exact PMF.apply_ne_top _ _
          · exact PMF.apply_ne_top _ _
      | succ k =>
          refine ⟨sumAtomPolynomial a m (k + 2), ?_⟩
          intro p hp
          simp only [prob, law_succ, step_apply_succ,
            sumAtomPolynomial_eval (p := p) (hpoly p hp)]

/-- The selected atom polynomials from `atom_tail_parameter_poly`. -/
noncomputable def atomPolynomial {m : ℕ} (hm : 2 ≤ m) (Y : PMF ℕ) (n k : ℕ) : Polynomial ℝ :=
  Classical.choose (atom_tail_parameter_poly hm Y n k)

lemma atomPolynomial_eval {m : ℕ} (hm : 2 ≤ m) (Y : PMF ℕ) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (n k : ℕ) :
    (atomPolynomial hm Y n k).eval p = prob m Y p n k :=
  Classical.choose_spec (atom_tail_parameter_poly hm Y n k) p hp

/-- The probability of being at least `k`, written using finitely many atoms. -/
noncomputable def tailProb (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n k : ℕ) : ℝ :=
  1 - ∑ j ∈ Finset.range k, prob m Y p n j

/-- A polynomial whose restriction is `tailProb`. -/
noncomputable def tailPolynomial {m : ℕ} (hm : 2 ≤ m) (Y : PMF ℕ) (n k : ℕ) : Polynomial ℝ :=
  1 - ∑ j ∈ Finset.range k, atomPolynomial hm Y n j

lemma tailPolynomial_eval {m : ℕ} (hm : 2 ≤ m) (Y : PMF ℕ) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (n k : ℕ) :
    (tailPolynomial hm Y n k).eval p = tailProb m Y p n k := by
  simp only [tailPolynomial, tailProb, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_finset_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact atomPolynomial_eval hm Y hp n j

/-- The parameter derivative of a tail, using its polynomial restriction to `[0,1]`. -/
noncomputable def tailDeriv {m : ℕ} (hm : 2 ≤ m) (Y : PMF ℕ) (p : ℝ) (n k : ℕ) : ℝ :=
  (tailPolynomial hm Y n k).derivative.eval p

lemma hasDerivWithinAt_tailProb {m : ℕ} (hm : 2 ≤ m) (Y : PMF ℕ) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (n k : ℕ) :
    HasDerivWithinAt (fun q => tailProb m Y q n k) (tailDeriv hm Y p n k) (Set.Icc 0 1) p := by
  have h := ((tailPolynomial hm Y n k).hasDerivAt p).hasDerivWithinAt (s := Set.Icc 0 1)
  apply h.congr
  · intro q hq
    exact (tailPolynomial_eval hm Y hq n k).symm
  · exact (tailPolynomial_eval hm Y hp n k).symm

lemma hasDerivAt_tailDeriv_polynomial {m : ℕ} (hm : 2 ≤ m) (Y : PMF ℕ) (p : ℝ) (n k : ℕ) :
    HasDerivAt (fun q => (tailPolynomial hm Y n k).eval q) (tailDeriv hm Y p n k) p :=
  (tailPolynomial hm Y n k).hasDerivAt p

/-- Cumulative mass as a finite real sum. -/
lemma pmfCdf_eq_sum (μ : PMF ℕ) (k : ℕ) :
    pmfCdf μ k = ∑ j ∈ Finset.range (k + 1), (μ j).toReal := by
  rw [pmfCdf, MeasureTheory.Measure.real, PMF.toMeasure_apply_eq_tsum]
  rw [tsum_eq_sum (s := Finset.range (k + 1))]
  · rw [ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro j hj
      simp only [Finset.mem_range, Nat.lt_succ_iff] at hj
      simp [Set.mem_Iic, hj]
    · intro j hj
      by_cases hjk : j ∈ Set.Iic k
      · rw [Set.indicator_of_mem hjk]
        exact PMF.apply_ne_top μ j
      · simp [Set.indicator_apply, hjk]
  · intro j hj
    simp only [Finset.mem_range, Nat.lt_succ_iff, not_le] at hj
    simp [Set.mem_Iic, hj]

lemma tailProb_eq_one_sub_cdf {m : ℕ} (Y : PMF ℕ) (p : ℝ) (n k : ℕ) :
    tailProb m Y p n (k + 1) = 1 - pmfCdf (law m Y p n) k := by
  simp only [tailProb, prob]
  rw [pmfCdf_eq_sum]

/-- The initial laws are stochastically increasing in the mixing parameter. -/
lemma initLaw_cdf_antitone_param (Y : PMF ℕ) {p q : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hpq : p ≤ q) (k : ℕ) :
    pmfCdf (initLaw Y q) k ≤ pmfCdf (initLaw Y p) k := by
  apply pmfCdf_le_of_positive_atom_le
  intro j hj
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  rw [initLaw_apply_succ Y hp.1 hp.2, initLaw_apply_succ Y hq.1 hq.2]
  gcongr

/-- `parameter_stochastic_order`: generated tail probabilities increase with `p`. -/
theorem parameter_stochastic_order {m : ℕ} (hm : 2 ≤ m) (Y : PMF ℕ) {p q : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) (hpq : p ≤ q) (n k : ℕ) :
    tailProb m Y p n k ≤ tailProb m Y q n k := by
  cases k with
  | zero => simp [tailProb]
  | succ k =>
      rw [tailProb_eq_one_sub_cdf, tailProb_eq_one_sub_cdf]
      have h := pmfCdf_iterated_le hm (initLaw_cdf_antitone_param Y hp hq hpq) n k
      exact sub_le_sub_left h 1

/-- A polynomial which is nondecreasing on `[0,1]` has nonnegative derivative there,
with the derivative at the endpoints understood from inside the interval. -/
lemma polynomial_deriv_nonneg_of_monotoneOn {f : Polynomial ℝ}
    (hf : MonotoneOn (fun p => f.eval p) (Set.Icc (0 : ℝ) 1)) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ f.derivative.eval p := by
  rw [← Polynomial.derivWithin f (uniqueDiffOn_Icc_zero_one p hp)]
  exact hf.derivWithin_nonneg


/-- Cumulative polynomial coefficients of an independent sum. -/
noncomputable def cdfAtomPolynomial (a : ℕ → Polynomial ℝ) (r k : ℕ) : Polynomial ℝ :=
  ∑ t ∈ Finset.range (k + 1), sumAtomPolynomial a r t

private lemma sum_triangular {R : Type*} [CommRing R] {f : ℕ → ℕ → R} (k : ℕ) :
    (∑ t ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (t + 1), f (t - j) j) =
      ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1), f i j := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_bij (fun x _ => ⟨x.1 - x.2, x.2⟩)
  · intro x hx
    rw [Finset.mem_sigma] at hx ⊢
    simp only [Finset.mem_range, Nat.lt_succ_iff] at hx ⊢
    exact ⟨by omega, by omega⟩
  · intro x hx y hy hxy
    rw [Finset.mem_sigma] at hx hy
    simp only [Finset.mem_range, Nat.lt_succ_iff] at hx hy
    have hj : x.2 = y.2 := congrArg (fun z => z.2) hxy
    have hsub : x.1 - x.2 = y.1 - y.2 := congrArg Sigma.fst hxy
    have ht : x.1 = y.1 := by omega
    cases x
    cases y
    simp_all
  · intro y hy
    rw [Finset.mem_sigma] at hy
    simp only [Finset.mem_range, Nat.lt_succ_iff] at hy
    refine ⟨⟨y.1 + y.2, y.2⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma]
      simp only [Finset.mem_range, Nat.lt_succ_iff]
      exact ⟨by omega, by omega⟩
    · simp [Nat.add_sub_cancel_left]
  · intro x hx
    simp

private lemma sum_triangular_rev {R : Type*} [CommRing R] {f : ℕ → ℕ → R} (k : ℕ) :
    (∑ t ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (t + 1), f j (t - j)) =
      ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1), f j i := by
  simpa only [mul_comm] using (sum_triangular (f := fun i j => f j i) k)

private lemma cdfAtomPolynomial_succ (a : ℕ → Polynomial ℝ) (r k : ℕ) :
    cdfAtomPolynomial a (r + 1) k =
      ∑ i ∈ Finset.range (k + 1), cdfAtomPolynomial a r (k - i) * a i := by
  simp only [cdfAtomPolynomial, sumAtomPolynomial, Finset.sum_mul]
  exact sum_triangular (f := fun i j => sumAtomPolynomial a r j * a i) k

private lemma cdfAtomPolynomial_zero (a : ℕ → Polynomial ℝ) (k : ℕ) :
    cdfAtomPolynomial a 0 k = 1 := by
  simp [cdfAtomPolynomial, sumAtomPolynomial]

private lemma cdfAtomPolynomial_one (a : ℕ → Polynomial ℝ) (k : ℕ) :
    cdfAtomPolynomial a 1 k = ∑ i ∈ Finset.range (k + 1), a i := by
  simp only [cdfAtomPolynomial, sumAtomPolynomial]
  apply Finset.sum_congr rfl
  intro t ht
  simp only [Finset.mem_range, Nat.lt_succ_iff] at ht
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i hi hit
    simp only [Finset.mem_range, Nat.lt_succ_iff] at hi
    simp [hit]
  · simp


private lemma cdfAtomPolynomial_derivative_last (a : ℕ → Polynomial ℝ) (r k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), cdfAtomPolynomial a r (k - i) * (a i).derivative) =
      ∑ j ∈ Finset.range (k + 1),
        (cdfAtomPolynomial a 1 j).derivative * sumAtomPolynomial a r (k - j) := by
  conv_rhs => simp only [cdfAtomPolynomial_one]
  simp only [cdfAtomPolynomial, map_sum]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_bij (fun x _ => ⟨k - x.2, x.1⟩)
  · intro x hx
    rw [Finset.mem_sigma] at hx ⊢
    simp only [Finset.mem_range, Nat.lt_succ_iff] at hx ⊢
    omega
  · intro x hx y hy hxy
    rw [Finset.mem_sigma] at hx hy
    simp only [Finset.mem_range, Nat.lt_succ_iff] at hx hy
    have hd : x.1 = y.1 := congrArg Sigma.snd hxy
    have hcut : k - x.2 = k - y.2 := congrArg Sigma.fst hxy
    have hxk : x.2 ≤ k := by omega
    have hyk : y.2 ≤ k := by omega
    have hs : x.2 = y.2 := by omega
    cases x
    cases y
    simp_all
  · intro y hy
    rw [Finset.mem_sigma] at hy
    simp only [Finset.mem_range, Nat.lt_succ_iff] at hy
    refine ⟨⟨y.2, k - y.1⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma]
      simp only [Finset.mem_range, Nat.lt_succ_iff]
      omega
    · simp [Nat.sub_sub_self hy.1]
  · intro x hx
    rw [Finset.mem_sigma] at hx
    simp only [Finset.mem_range, Nat.lt_succ_iff] at hx
    change sumAtomPolynomial a r x.2 * (a x.1).derivative =
      (a x.1).derivative * sumAtomPolynomial a r (k - (k - x.2))
    have hxk : x.2 ≤ k := by omega
    rw [Nat.sub_sub_self hxk]
    ring

private lemma sum_convolve_cumulative (a : ℕ → Polynomial ℝ) (r : ℕ)
    (F : ℕ → Polynomial ℝ) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1),
      (∑ j ∈ Finset.range (k - i + 1), F j * sumAtomPolynomial a r (k - i - j)) * a i) =
      ∑ t ∈ Finset.range (k + 1),
        ∑ j ∈ Finset.range (t + 1), F j * sumAtomPolynomial a r (k - t) * a (t - j) := by
  have h := sum_triangular_rev
    (f := fun j i => F j * sumAtomPolynomial a r (k - j - i) * a i) k
  simp only [Finset.sum_mul]
  simp only [Nat.sub_sub, Nat.add_comm] at h ⊢
  rw [← h]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_range, Nat.lt_succ_iff] at hi hj
  rw [show k - (j + (i - j)) = k - i by omega]

private lemma sum_cumulative_recursive (a : ℕ → Polynomial ℝ) (r : ℕ)
    (F : ℕ → Polynomial ℝ) (k : ℕ) :
    (∑ t ∈ Finset.range (k + 1),
      ∑ j ∈ Finset.range (t + 1), F j * sumAtomPolynomial a r (k - t) * a (t - j)) =
      ∑ t ∈ Finset.range (k + 1), F t *
        ∑ i ∈ Finset.range (k - t + 1), sumAtomPolynomial a r i * a (k - t - i) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_bij (fun x _ => ⟨x.2, k - x.1⟩)
  · intro x hx
    rw [Finset.mem_sigma] at hx ⊢
    simp only [Finset.mem_range, Nat.lt_succ_iff] at hx ⊢
    omega
  · intro x hx y hy hxy
    rw [Finset.mem_sigma] at hx hy
    simp only [Finset.mem_range, Nat.lt_succ_iff] at hx hy
    have hj : x.2 = y.2 := congrArg Sigma.fst hxy
    have hi : k - x.1 = k - y.1 := congrArg Sigma.snd hxy
    have hxk : x.1 ≤ k := hx.1
    have hyk : y.1 ≤ k := hy.1
    have ht : x.1 = y.1 := by omega
    cases x
    cases y
    simp_all
  · intro y hy
    rw [Finset.mem_sigma] at hy
    simp only [Finset.mem_range, Nat.lt_succ_iff] at hy
    refine ⟨⟨k - y.2, y.1⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma]
      simp only [Finset.mem_range, Nat.lt_succ_iff]
      omega
    · simp [Nat.sub_sub_self (by omega : y.2 ≤ k)]
  · intro x hx
    rw [Finset.mem_sigma] at hx
    simp only [Finset.mem_range, Nat.lt_succ_iff] at hx
    have heq : k - x.2 - (k - x.1) = x.1 - x.2 := by omega
    rw [heq]
    ring

private lemma cdfAtomPolynomial_derivative_formula_one (a : ℕ → Polynomial ℝ) (k : ℕ) :
    (cdfAtomPolynomial a 1 k).derivative = (1 : Polynomial ℝ) *
      ∑ j ∈ Finset.range (k + 1),
        (cdfAtomPolynomial a 1 j).derivative * sumAtomPolynomial a 0 (k - j) := by
  rw [one_mul]
  rw [Finset.sum_eq_single k]
  · simp [sumAtomPolynomial]
  · intro b hb hne
    simp only [Finset.mem_range, Nat.lt_succ_iff] at hb
    simp [show k - b ≠ 0 by omega, sumAtomPolynomial]
  · simp

private lemma cdfAtomPolynomial_derivative_formula (a : ℕ → Polynomial ℝ) (r k : ℕ) :
    (cdfAtomPolynomial a r k).derivative = (r : Polynomial ℝ) *
      ∑ j ∈ Finset.range (k + 1),
        (cdfAtomPolynomial a 1 j).derivative * sumAtomPolynomial a (r - 1) (k - j) := by
  cases r with
  | zero => simp [cdfAtomPolynomial_zero]
  | succ r =>
    induction r generalizing k with
    | zero => simpa using cdfAtomPolynomial_derivative_formula_one a k
    | succ r ih =>
      rw [cdfAtomPolynomial_succ]
      rw [map_sum]
      simp_rw [Polynomial.derivative_mul]
      simp_rw [ih]
      rw [Finset.sum_add_distrib]
      rw [cdfAtomPolynomial_derivative_last]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [add_mul]
      congr 1
      calc
        (∑ i ∈ Finset.range (k + 1),
            (((r : Polynomial ℝ) + 1) *
              ∑ j ∈ Finset.range (k - i + 1),
                (cdfAtomPolynomial a 1 j).derivative *
                  sumAtomPolynomial a r (k - i - j)) * a i) =
            ((r : Polynomial ℝ) + 1) * ∑ i ∈ Finset.range (k + 1),
              (∑ j ∈ Finset.range (k - i + 1),
                (cdfAtomPolynomial a 1 j).derivative *
                  sumAtomPolynomial a r (k - i - j)) * a i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = ((r : Polynomial ℝ) + 1) * ∑ j ∈ Finset.range (k + 1),
              (cdfAtomPolynomial a 1 j).derivative * sumAtomPolynomial a (r + 1) (k - j) := by
          rw [sum_convolve_cumulative]
          congr 1
          let F : ℕ → Polynomial ℝ := fun j => (cdfAtomPolynomial a 1 j).derivative
          calc
            _ = ∑ t ∈ Finset.range (k + 1), F t *
                ∑ i ∈ Finset.range (k - t + 1),
                    sumAtomPolynomial a r i * a (k - t - i) :=
              sum_cumulative_recursive a r F k
            _ = _ := by
              apply Finset.sum_congr rfl
              intro j hj
              dsimp only [F]
              rw [show sumAtomPolynomial a (r + 1) (k - j) =
                ∑ i ∈ Finset.range (k - j + 1),
                    sumAtomPolynomial a r i * a (k - j - i) from rfl]
      simp


lemma one_le_g {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) : 1 ≤ g m Y p n := by
  have hsum := summable_pgf hh hp₀ hp₁ (Nat.cast_nonneg m) (le_rfl) n
  have hmass := hasSum_prob m Y p n
  change 1 ≤ ∑' k : ℕ, (m : ℝ) ^ k * prob m Y p n k
  rw [← hmass.tsum_eq]
  apply hmass.summable.tsum_le_tsum _ hsum
  intro k
  have hmnat : 1 ≤ m := by
    have htwo := hh.two_le
    omega
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hmnat
  calc
    prob m Y p n k = 1 * prob m Y p n k := by simp
    _ ≤ (m : ℝ) ^ k * prob m Y p n k :=
      mul_le_mul_of_nonneg_right (one_le_pow₀ hm') (prob_nonneg m Y p n k)

lemma g_pos {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) : 0 < g m Y p n :=
  zero_lt_one.trans_le (one_le_g hh hp₀ hp₁ n)

lemma tiltedPi_pos_of_standing {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y) {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) : 0 < tiltedPi m Y p n := by
  apply Finset.prod_pos
  intro j hj
  exact pow_pos (g_pos hh hp₀ hp₁ j) _

lemma tailDeriv_nonneg {m : ℕ} (hm : 2 ≤ m) (Y : PMF ℕ) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (n k : ℕ) : 0 ≤ tailDeriv hm Y p n k := by
  apply polynomial_deriv_nonneg_of_monotoneOn _ hp
  intro x hx y hy hxy
  change (tailPolynomial hm Y n k).eval x ≤ (tailPolynomial hm Y n k).eval y
  rw [tailPolynomial_eval hm Y hx, tailPolynomial_eval hm Y hy]
  exact parameter_stochastic_order hm Y hx hy hxy n k

lemma tailPolynomial_succ_eq {m : ℕ} (hm : 2 ≤ m) (Y : PMF ℕ) (n k : ℕ) :
    tailPolynomial hm Y (n + 1) (k + 1) =
      1 - cdfAtomPolynomial (atomPolynomial hm Y n) m (k + 1) := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono ?_ (Set.Icc_infinite (show (0 : ℝ) < 1 by norm_num))
  intro p hp
  simp only [Set.mem_setOf_eq]
  rw [tailPolynomial_eval hm Y hp]
  simp only [Polynomial.eval_sub, Polynomial.eval_one, cdfAtomPolynomial,
    Polynomial.eval_finset_sum]
  have hs (j : ℕ) : (sumAtomPolynomial (atomPolynomial hm Y n) m j).eval p =
      (sumLaw (law m Y p n) m j).toReal := by
    apply sumAtomPolynomial_eval
    intro i
    exact atomPolynomial_eval hm Y hp n i
  simp_rw [hs]
  simp only [tailProb, prob, law_succ]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp_rw [step_apply_succ]
  simp only [step_apply_zero, Nat.cast_add, Nat.cast_one]
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  rw [Finset.sum_range_succ']
  ring


lemma tailPolynomial_one_succ_eq {m : ℕ} (hm : 2 ≤ m) (Y : PMF ℕ) (n j : ℕ) :
    tailPolynomial hm Y n (j + 1) =
      1 - cdfAtomPolynomial (atomPolynomial hm Y n) 1 j := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono ?_ (Set.Icc_infinite (show (0 : ℝ) < 1 by norm_num))
  intro p hp
  simp only [Set.mem_setOf_eq]
  rw [tailPolynomial_eval hm Y hp]
  simp only [Polynomial.eval_sub, Polynomial.eval_one, cdfAtomPolynomial_one,
    Polynomial.eval_finset_sum]
  simp only [tailProb]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact (atomPolynomial_eval hm Y hp n i).symm

/-- The finite convolution formula for the parameter derivative of the tails. -/
theorem tail_deriv_convolution {m : ℕ} (hm : 2 ≤ m) (Y : PMF ℕ) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (n k : ℕ) :
    tailDeriv hm Y p (n + 1) (k + 1) = (m : ℝ) *
      ∑ j ∈ Finset.range (k + 2), tailDeriv hm Y p n (j + 1) *
        (sumLaw (law m Y p n) (m - 1) (k + 1 - j)).toReal := by
  have hcdf := cdfAtomPolynomial_derivative_formula (atomPolynomial hm Y n) m (k + 1)
  have hc : tailDeriv hm Y p (n + 1) (k + 1) =
      -(cdfAtomPolynomial (atomPolynomial hm Y n) m (k + 1)).derivative.eval p := by
    unfold tailDeriv
    rw [tailPolynomial_succ_eq]
    simp [tailDeriv]
  rw [hc, hcdf]
  have ht (j : ℕ) : tailDeriv hm Y p n (j + 1) =
      -(cdfAtomPolynomial (atomPolynomial hm Y n) 1 j).derivative.eval p := by
    unfold tailDeriv
    rw [tailPolynomial_one_succ_eq]
    simp
  simp_rw [ht]
  simp only [Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_finset_sum,
    neg_mul, mul_neg, Finset.sum_neg_distrib]
  have hs (j : ℕ) : (sumAtomPolynomial (atomPolynomial hm Y n) (m - 1) (k + 1 - j)).eval p =
      (sumLaw (law m Y p n) (m - 1) (k + 1 - j)).toReal :=
    sumAtomPolynomial_eval (μ := law m Y p n) (a := atomPolynomial hm Y n) (p := p)
      (fun i => atomPolynomial_eval hm Y hp n i) (m - 1) (k + 1 - j)
  simp_rw [hs]


/-- The normalized mass of the independent-sum jump at `i`. -/
noncomputable def jumpMass {m : ℕ} (hm : 2 ≤ m) (Y : PMF ℕ) (p : ℝ) (n i : ℕ) : ℝ :=
  (m : ℝ) ^ i * (sumLaw (law m Y p n) (m - 1) i).toReal /
    g m Y p n ^ (m - 1)

lemma one_sub_prob_mul_le_g_sub_one {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) :
    ((m : ℝ) - 1) * (1 - prob m Y p n 0) ≤ g m Y p n - 1 := by
  have htwo := hh.two_le
  have hmnat : 1 ≤ m := by omega
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hmnat
  have hgs : Summable fun k => (m : ℝ) ^ k * prob m Y p n k := by
    simpa using summable_tilted_law_of_le_three hh hp₀ hp₁ (j := 0) (by omega) n
  have hmass_sum := hasSum_prob m Y p n
  have hmass := hmass_sum.summable
  have hgdec := hgs.tsum_eq_zero_add
  have hmdec := hmass.tsum_eq_zero_add
  change g m Y p n = (m : ℝ) ^ 0 * prob m Y p n 0 +
    ∑' k : ℕ, (m : ℝ) ^ (k + 1) * prob m Y p n (k + 1) at hgdec
  change (∑' k : ℕ, prob m Y p n k) = prob m Y p n 0 +
    ∑' k : ℕ, prob m Y p n (k + 1) at hmdec
  rw [hmass_sum.tsum_eq] at hmdec
  simp only [pow_zero, one_mul] at hgdec
  have hmass_tail : 1 - prob m Y p n 0 = ∑' k : ℕ, prob m Y p n (k + 1) := by
    linarith
  have hg_tail : g m Y p n - prob m Y p n 0 =
      ∑' k : ℕ, (m : ℝ) ^ (k + 1) * prob m Y p n (k + 1) := by
    linarith
  have hshiftg := (summable_nat_add_iff 1).mpr hgs
  have hshiftmass := (summable_nat_add_iff 1).mpr hmass
  have hle (k : ℕ) : (m : ℝ) * prob m Y p n (k + 1) ≤
      (m : ℝ) ^ (k + 1) * prob m Y p n (k + 1) := by
    have hpow : (m : ℝ) ^ 1 ≤ (m : ℝ) ^ (k + 1) :=
      pow_le_pow_right₀ hmr (Nat.succ_le_succ (Nat.zero_le k))
    simpa only [pow_one] using
      mul_le_mul_of_nonneg_right hpow (prob_nonneg m Y p n (k + 1))
  have hsum := hshiftmass.mul_left (m : ℝ) |>.tsum_le_tsum hle hshiftg
  have hkey : (m : ℝ) * (1 - prob m Y p n 0) ≤ g m Y p n - prob m Y p n 0 := by
    calc
      _ = (m : ℝ) * ∑' k : ℕ, prob m Y p n (k + 1) := by rw [hmass_tail]
      _ = ∑' k : ℕ, (m : ℝ) * prob m Y p n (k + 1) := tsum_mul_left.symm
      _ ≤ ∑' k : ℕ, (m : ℝ) ^ (k + 1) * prob m Y p n (k + 1) := hsum
      _ = g m Y p n - prob m Y p n 0 := hg_tail.symm
  have hm₀ : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hprob := sub_nonneg.mpr (prob_le_one m Y p n 0)
  nlinarith [mul_nonneg hm₀ hprob]

/-- The elementary power estimate on `[0,1]`. -/
lemma one_sub_pow_le_mul_one_sub {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (r : ℕ) :
    1 - x ^ r ≤ (r : ℝ) * (1 - x) := by
  induction r with
  | zero => simp
  | succ r ih =>
      have hxpow : x ^ r ≤ 1 := pow_le_one₀ hx₀ hx₁
      have hterm : x ^ r * (1 - x) ≤ 1 - x :=
        by simpa using mul_le_mul_of_nonneg_right hxpow (sub_nonneg.mpr hx₁)
      calc
        1 - x ^ (r + 1) = (1 - x ^ r) + x ^ r * (1 - x) := by ring
        _ ≤ (r : ℝ) * (1 - x) + (1 - x) := add_le_add ih hterm
        _ = ((r + 1 : ℕ) : ℝ) * (1 - x) := by push_cast; ring

lemma jumpMass_nonneg {m : ℕ} (hm : 2 ≤ m) {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n i : ℕ) :
    0 ≤ jumpMass hm Y p n i := by
  unfold jumpMass
  exact div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg m) _) ENNReal.toReal_nonneg)
    (pow_nonneg (g_pos hh hp₀ hp₁ n).le _)

lemma jumpMass_zero {m : ℕ} (hm : 2 ≤ m) (Y : PMF ℕ) (p : ℝ) (n : ℕ) :
    jumpMass hm Y p n 0 = (prob m Y p n 0 / g m Y p n) ^ (m - 1) := by
  simp [jumpMass, sumLaw_apply_zero, div_pow, prob]

lemma one_sub_jumpMass_zero_le {m : ℕ} (hm : 2 ≤ m) {Y : PMF ℕ}
    (hh : StandingHyp m Y) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) :
    1 - jumpMass hm Y p n 0 ≤ (m : ℝ) * (g m Y p n - 1) := by
  have hg : 0 < g m Y p n := g_pos hh hp₀ hp₁ n
  have hg₁ : 1 ≤ g m Y p n := one_le_g hh hp₀ hp₁ n
  have hz₀ : 0 ≤ prob m Y p n 0 := prob_nonneg m Y p n 0
  have hz₁ : prob m Y p n 0 ≤ 1 := prob_le_one m Y p n 0
  have hx₀ : 0 ≤ prob m Y p n 0 / g m Y p n := div_nonneg hz₀ hg.le
  have hx₁ : prob m Y p n 0 / g m Y p n ≤ 1 := (div_le_one₀ hg).2 (hz₁.trans hg₁)
  have hpow := one_sub_pow_le_mul_one_sub hx₀ hx₁ (m - 1)
  have hkey := one_sub_prob_mul_le_g_sub_one hh hp₀ hp₁ n
  have hprod : ((m - 1 : ℕ) : ℝ) * (g m Y p n - prob m Y p n 0) ≤
      (m : ℝ) * (g m Y p n - 1) * g m Y p n := by
    rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one] at ⊢
    calc
      ((m : ℝ) - 1) * (g m Y p n - prob m Y p n 0) =
          ((m : ℝ) - 1) * (g m Y p n - 1) +
            ((m : ℝ) - 1) * (1 - prob m Y p n 0) := by ring
      _ ≤ ((m : ℝ) - 1) * (g m Y p n - 1) + (g m Y p n - 1) :=
        add_le_add_right hkey _
      _ = (m : ℝ) * (g m Y p n - 1) := by ring
      _ ≤ (m : ℝ) * (g m Y p n - 1) * g m Y p n :=
        le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr hg₁)) hg₁
  rw [jumpMass_zero]
  calc
    _ ≤ ((m - 1 : ℕ) : ℝ) * (1 - prob m Y p n 0 / g m Y p n) := hpow
    _ = ((m - 1 : ℕ) : ℝ) * (g m Y p n - prob m Y p n 0) / g m Y p n := by
      field_simp [hg.ne']
      <;> ring
    _ ≤ (m : ℝ) * (g m Y p n - 1) := (div_le_iff₀ hg).2 hprod

lemma realPGF_sumLaw (μ : PMF ℕ) (r : ℕ) {z : ℝ} (hz : 0 ≤ z)
    (hfin : extPGF μ (ENNReal.ofReal z) ≠ ∞) :
    realPGF (sumLaw μ r) z = realPGF μ z ^ r := by
  have hs : extPGF (sumLaw μ r) (ENNReal.ofReal z) ≠ ∞ := by
    rw [extPGF_sumLaw]
    exact ENNReal.pow_ne_top hfin
  have h := extPGF_toReal (sumLaw μ r) hz hs
  rw [extPGF_sumLaw, ENNReal.toReal_pow, extPGF_toReal μ hz hfin] at h
  exact h.symm

/-- The first tilted moment is additive under independent convolution. -/
lemma extTiltedMoment_bind_add_one (μ ν : PMF ℕ) (z : ℝ≥0∞) :
    extTiltedMoment (μ.bind fun a => ν.map (a + ·)) 1 z =
      extTiltedMoment μ 1 z * extPGF ν z + extPGF μ z * extTiltedMoment ν 1 z := by
  rw [extTiltedMoment_bind]
  calc
    _ = ∑' a : ℕ, ∑' b : ℕ, μ a * ν b * ((a + b : ℕ) : ℝ≥0∞) * z ^ (a + b) := by
      simp_rw [extTiltedMoment_map]
      apply tsum_congr
      intro a
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro b
      simp only [pow_one]
      ring
    _ = ∑' a : ℕ, ∑' b : ℕ,
        (((a : ℝ≥0∞) * μ a * z ^ a) * (ν b * z ^ b) +
          (μ a * z ^ a) * ((b : ℝ≥0∞) * ν b * z ^ b)) := by
      apply tsum_congr
      intro a
      apply tsum_congr
      intro b
      rw [Nat.cast_add, pow_add]
      ring
    _ = ((∑' a : ℕ, (a : ℝ≥0∞) * μ a * z ^ a) * (∑' b : ℕ, ν b * z ^ b)) +
        ((∑' a : ℕ, μ a * z ^ a) * (∑' b : ℕ, (b : ℝ≥0∞) * ν b * z ^ b)) := by
      simp only [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    _ = _ := by simp only [extTiltedMoment, extPGF, pow_one]

/-- The first tilted moment of an independent sum, in subtraction-free form. -/
lemma extTiltedMoment_sumLaw_one (μ : PMF ℕ) (r : ℕ) (z : ℝ≥0∞) :
    extTiltedMoment (sumLaw μ r) 1 z =
      (r : ℝ≥0∞) * extPGF μ z ^ (r - 1) * extTiltedMoment μ 1 z := by
  induction r with
  | zero => simp [extTiltedMoment_pure]
  | succ r ih =>
      rw [sumLaw, extTiltedMoment_bind_add_one, ih, extPGF_sumLaw]
      cases r with
      | zero => simp
      | succ r =>
          simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
          ring

/-- Real form of the first tilted moment of an independent sum. -/
lemma realTiltedMoment_sumLaw_one (μ : PMF ℕ) (r : ℕ) {z : ℝ} (hz : 1 ≤ z)
    (hfin : extTiltedMoment μ 1 (ENNReal.ofReal z) ≠ ∞) :
    realTiltedMoment (sumLaw μ r) 1 z =
      (r : ℝ) * realPGF μ z ^ (r - 1) * realTiltedMoment μ 1 z := by
  have hz₀ : 0 ≤ z := zero_le_one.trans hz
  have hpgf : extPGF μ (ENNReal.ofReal z) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hfin⟩)
      (extPGF_le_add_extTiltedMoment μ le_rfl (ENNReal.one_le_ofReal.mpr hz))
  have hsum : extTiltedMoment (sumLaw μ r) 1 (ENNReal.ofReal z) ≠ ∞ :=
    extTiltedMoment_sumLaw_ne_top μ le_rfl (ENNReal.one_le_ofReal.mpr hz)
      ENNReal.ofReal_ne_top hfin r
  have h := extTiltedMoment_toReal (sumLaw μ r) 1 hz₀ hsum
  rw [extTiltedMoment_sumLaw_one] at h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    extPGF_toReal μ hz₀ hpgf, extTiltedMoment_toReal μ 1 hz₀ hfin] at h
  exact h.symm

lemma jumpMass_tsum {m : ℕ} (hm : 2 ≤ m) {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) :
    ∑' i : ℕ, jumpMass hm Y p n i = 1 := by
  have htilt := summable_tilted_law_of_le_three hh hp₀ hp₁ (j := 0) (by omega) n
  have hfin : extPGF (law m Y p n) (ENNReal.ofReal (m : ℝ)) ≠ ∞ :=
    (summable_realPGF_iff (law m Y p n) (Nat.cast_nonneg m)).mp
      (by simpa [prob] using htilt)
  have hr := realPGF_sumLaw (law m Y p n) (m - 1) (Nat.cast_nonneg m) hfin
  have hgp : 0 < g m Y p n ^ (m - 1) := pow_pos (g_pos hh hp₀ hp₁ n) _
  change realPGF (sumLaw (law m Y p n) (m - 1)) (m : ℝ) = g m Y p n ^ (m - 1) at hr
  simp only [jumpMass]
  calc
    _ = (∑' i : ℕ, (m : ℝ) ^ i * (sumLaw (law m Y p n) (m - 1) i).toReal) /
        g m Y p n ^ (m - 1) := tsum_div_const
    _ = g m Y p n ^ (m - 1) / g m Y p n ^ (m - 1) := by
      change realPGF (sumLaw (law m Y p n) (m - 1)) (m : ℝ) /
        g m Y p n ^ (m - 1) = g m Y p n ^ (m - 1) / g m Y p n ^ (m - 1)
      rw [hr]
    _ = 1 := div_self hgp.ne'

/-- The normalized independent-sum jump has mean `1 + d / g`. -/
theorem tilted_jump_mass_mean {m : ℕ} (hm : 2 ≤ m) {Y : PMF ℕ}
    (hh : StandingHyp m Y) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) :
    ∑' i : ℕ, (i : ℝ) * jumpMass hm Y p n i =
      1 + d m Y p n / g m Y p n := by
  have htilt := summable_tilted_law_of_le_three hh hp₀ hp₁ (j := 1) (by omega) n
  have hfin : extTiltedMoment (law m Y p n) 1 (ENNReal.ofReal (m : ℝ)) ≠ ∞ :=
    (summable_realTiltedMoment_iff (law m Y p n) 1 (Nat.cast_nonneg m)).mp
      (by simpa only [pow_one, prob] using htilt)
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hr := realTiltedMoment_sumLaw_one (law m Y p n) (m - 1) hmr hfin
  have hd : ((m : ℝ) - 1) * realTiltedMoment (law m Y p n) 1 (m : ℝ) =
      g m Y p n + d m Y p n := by
    simp only [d, realTiltedMoment, pow_one, prob]
    ring
  have hgp : 0 < g m Y p n := g_pos hh hp₀ hp₁ n
  have hpow : g m Y p n ^ (m - 1) =
      g m Y p n ^ (m - 1 - 1) * g m Y p n := by
    rw [← pow_succ]
    congr 1
    omega
  simp only [jumpMass]
  calc
    _ = (∑' i : ℕ, (i : ℝ) * (m : ℝ) ^ i *
        (sumLaw (law m Y p n) (m - 1) i).toReal) / g m Y p n ^ (m - 1) := by
      rw [← tsum_div_const]
      apply tsum_congr
      intro i
      ring
    _ = realTiltedMoment (sumLaw (law m Y p n) (m - 1)) 1 (m : ℝ) /
        g m Y p n ^ (m - 1) := by simp only [realTiltedMoment, pow_one]
    _ = ((m - 1 : ℕ) : ℝ) * realPGF (law m Y p n) (m : ℝ) ^ (m - 1 - 1) *
        realTiltedMoment (law m Y p n) 1 (m : ℝ) / g m Y p n ^ (m - 1) := by rw [hr]
    _ = (((m : ℝ) - 1) * realTiltedMoment (law m Y p n) 1 (m : ℝ)) /
        g m Y p n := by
      rw [hpow, Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
      change ((m : ℝ) - 1) * g m Y p n ^ (m - 1 - 1) *
        realTiltedMoment (law m Y p n) 1 (m : ℝ) /
          (g m Y p n ^ (m - 1 - 1) * g m Y p n) = _
      field_simp [hgp.ne', pow_ne_zero _ hgp.ne']
      <;> ring
    _ = (g m Y p n + d m Y p n) / g m Y p n := by rw [hd]
    _ = 1 + d m Y p n / g m Y p n := by
      field_simp [hgp.ne']
      <;> ring

/-- `eq:nu-transport`: normalized tail derivatives are transported by the killed skip-free walk. -/
theorem normalized_kernel_transport {m : ℕ} (hm : 2 ≤ m) {Y : PMF ℕ}
    (hh : StandingHyp m Y) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n k : ℕ) :
    (m : ℝ) ^ (k + 1) * tailDeriv hm Y p (n + 1) (k + 1) / tiltedPi m Y p (n + 1) =
      ∑ j ∈ Finset.range (k + 2),
        ((m : ℝ) ^ (j + 1) * tailDeriv hm Y p n (j + 1) / tiltedPi m Y p n) *
          jumpMass hm Y p n (k + 1 - j) := by
  rw [tail_deriv_convolution hm Y ⟨hp₀, hp₁⟩]
  have hgp : 0 < g m Y p n ^ (m - 1) := pow_pos (g_pos hh hp₀ hp₁ n) _
  have hpi : 0 < tiltedPi m Y p n := tiltedPi_pos_of_standing hh hp₀ hp₁ n
  simp only [jumpMass, tiltedPi_succ]
  field_simp [hgp.ne', hpi.ne']
  simp only [pow_add, pow_one]
  ring_nf
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j ≤ k + 1 := by
    simp only [Finset.mem_range, Nat.lt_succ_iff] at hj
    omega
  have hpow : (m : ℝ) ^ (k + 1) = (m : ℝ) ^ j * (m : ℝ) ^ (k + 1 - j) := by
    rw [← pow_add, Nat.add_sub_of_le hjk]
  rw [show (m : ℝ) ^ 2 * (m : ℝ) ^ k = (m : ℝ) * (m : ℝ) ^ (k + 1) by ring]
  rw [hpow]
  field_simp [hpi.ne', hgp.ne']
  rw [one_div, inv_pow]
  have hc : g m Y p n ^ (m - 1) * (g m Y p n ^ (m - 1))⁻¹ = 1 :=
    mul_inv_cancel₀ hgp.ne'
  rw [← inv_pow]
  simp only [Nat.add_comm 1 k, Nat.add_comm 1 j]
  calc
    _ = ((m : ℝ) ^ (k + 1 - j) * tailDeriv hm Y p n (j + 1) *
        (sumLaw (law m Y p n) (m - 1) (k + 1 - j)).toReal) *
        (g m Y p n ^ (m - 1) * (g m Y p n ^ (m - 1))⁻¹) := by rw [hc, mul_one]
    _ = _ := by ring


/-- The finite convolution appearing in a Cauchy product. -/
noncomputable def cauchyProduct (a b : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (q + 1), a j * b (q - j)

lemma summable_cauchyProduct_of_norm {a b : ℕ → ℝ}
    (ha : Summable fun j => ‖a j‖) (hb : Summable fun i => ‖b i‖) :
    Summable (cauchyProduct a b) := by
  apply Summable.of_norm
  simpa only [cauchyProduct] using summable_norm_sum_mul_range_of_summable_norm ha hb

lemma tsum_cauchyProduct_of_norm {a b : ℕ → ℝ}
    (ha : Summable fun j => ‖a j‖) (hb : Summable fun i => ‖b i‖) :
    ∑' q, cauchyProduct a b q = (∑' j, a j) * ∑' i, b i := by
  simpa only [cauchyProduct] using (tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha hb).symm

lemma nat_mul_cauchyProduct (a b : ℕ → ℝ) (q : ℕ) :
    (q : ℝ) * cauchyProduct a b q =
      cauchyProduct (fun j => ((j + 1 : ℕ) : ℝ) * a j) b q +
        cauchyProduct a (fun i => (i : ℝ) * b i) q - cauchyProduct a b q := by
  simp only [cauchyProduct, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hjq : j ≤ q := by
    simp only [Finset.mem_range, Nat.lt_succ_iff] at hj
    exact hj
  have hcast : (q : ℝ) = (j : ℝ) + ((q - j : ℕ) : ℝ) := by
    exact_mod_cast (Nat.add_sub_of_le hjq).symm
  rw [hcast]
  push_cast
  ring

lemma summable_nat_mul_cauchyProduct_of_norm {a b : ℕ → ℝ}
    (ha : Summable fun j => ‖a j‖)
    (ha₁ : Summable fun j => ‖((j + 1 : ℕ) : ℝ) * a j‖)
    (hb : Summable fun i => ‖b i‖) (hb₁ : Summable fun i : ℕ => ‖(i : ℝ) * b i‖) :
    Summable fun q : ℕ => (q : ℝ) * cauchyProduct a b q := by
  have hA := summable_cauchyProduct_of_norm
    (a := fun j => ((j + 1 : ℕ) : ℝ) * a j) (b := b) ha₁ hb
  have hB := summable_cauchyProduct_of_norm
    (a := a) (b := fun i => (i : ℝ) * b i) ha hb₁
  have hC := summable_cauchyProduct_of_norm (a := a) (b := b) ha hb
  exact ((hA.add hB).sub hC).congr (fun q => (nat_mul_cauchyProduct a b q).symm)

lemma tsum_nat_mul_cauchyProduct_of_norm {a b : ℕ → ℝ}
    (ha : Summable fun j => ‖a j‖)
    (ha₁ : Summable fun j => ‖((j + 1 : ℕ) : ℝ) * a j‖)
    (hb : Summable fun i => ‖b i‖) (hb₁ : Summable fun i : ℕ => ‖(i : ℝ) * b i‖) :
    ∑' q : ℕ, (q : ℝ) * cauchyProduct a b q =
      (∑' j, ((j + 1 : ℕ) : ℝ) * a j) * (∑' i, b i) +
        (∑' j, a j) * (∑' i : ℕ, (i : ℝ) * b i) - (∑' j, a j) * (∑' i, b i) := by
  have hA := summable_cauchyProduct_of_norm
    (a := fun j => ((j + 1 : ℕ) : ℝ) * a j) (b := b) ha₁ hb
  have hB := summable_cauchyProduct_of_norm
    (a := a) (b := fun i => (i : ℝ) * b i) ha hb₁
  have hC := summable_cauchyProduct_of_norm (a := a) (b := b) ha hb
  calc
    _ = ∑' q, (cauchyProduct (fun j => ((j + 1 : ℕ) : ℝ) * a j) b q +
        cauchyProduct a (fun i => (i : ℝ) * b i) q - cauchyProduct a b q) :=
      tsum_congr (nat_mul_cauchyProduct a b)
    _ = (∑' q, (cauchyProduct (fun j => ((j + 1 : ℕ) : ℝ) * a j) b q +
        cauchyProduct a (fun i => (i : ℝ) * b i) q)) - ∑' q, cauchyProduct a b q :=
      (hA.add hB).tsum_sub hC
    _ = _ := by
      rw [hA.tsum_add hB, tsum_cauchyProduct_of_norm ha₁ hb,
        tsum_cauchyProduct_of_norm ha hb₁, tsum_cauchyProduct_of_norm ha hb]

lemma summable_jumpMass {m : ℕ} (hm : 2 ≤ m) {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) :
    Summable (jumpMass hm Y p n) := by
  have htilt := summable_tilted_law_of_le_three hh hp₀ hp₁ (j := 0) (by omega) n
  have hfin : extPGF (law m Y p n) (ENNReal.ofReal (m : ℝ)) ≠ ∞ :=
    (summable_realPGF_iff (law m Y p n) (Nat.cast_nonneg m)).mp
      (by simpa [prob] using htilt)
  have hsum : extPGF (sumLaw (law m Y p n) (m - 1)) (ENNReal.ofReal (m : ℝ)) ≠ ∞ := by
    rw [extPGF_sumLaw]
    exact ENNReal.pow_ne_top hfin
  have hs := summable_realPGF (sumLaw (law m Y p n) (m - 1)) (Nat.cast_nonneg m) hsum
  have hs' := hs.mul_right (g m Y p n ^ (m - 1))⁻¹
  apply hs'.congr
  intro i
  simp only [jumpMass, div_eq_mul_inv]

lemma summable_jumpMass_firstMoment {m : ℕ} (hm : 2 ≤ m) {Y : PMF ℕ}
    (hh : StandingHyp m Y) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) :
    Summable fun i : ℕ => (i : ℝ) * jumpMass hm Y p n i := by
  have htilt := summable_tilted_law_of_le_three hh hp₀ hp₁ (j := 1) (by omega) n
  have hfin : extTiltedMoment (law m Y p n) 1 (ENNReal.ofReal (m : ℝ)) ≠ ∞ :=
    (summable_realTiltedMoment_iff (law m Y p n) 1 (Nat.cast_nonneg m)).mp
      (by simpa only [pow_one, prob] using htilt)
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hsum : extTiltedMoment (sumLaw (law m Y p n) (m - 1)) 1
      (ENNReal.ofReal (m : ℝ)) ≠ ∞ :=
    extTiltedMoment_sumLaw_ne_top (law m Y p n) le_rfl (ENNReal.one_le_ofReal.mpr hmr)
      ENNReal.ofReal_ne_top hfin (m - 1)
  have hs := summable_realTiltedMoment (sumLaw (law m Y p n) (m - 1)) 1
    (Nat.cast_nonneg m) hsum
  have hs' := hs.mul_right (g m Y p n ^ (m - 1))⁻¹
  apply hs'.congr
  intro i
  simp only [jumpMass, pow_one, div_eq_mul_inv]
  ring

/-- The real probability of being strictly greater than `k`. -/
noncomputable def realTail (μ : PMF ℕ) (k : ℕ) : ℝ :=
  1 - ∑ j ∈ Finset.range (k + 1), (μ j).toReal

lemma realTail_eq_tsum (μ : PMF ℕ) (k : ℕ) :
    realTail μ k = ∑' i : ℕ, (μ (i + (k + 1))).toReal := by
  have h := (summable_pmf_toReal μ).sum_add_tsum_nat_add (k + 1)
  have htot : ∑' i : ℕ, (μ i).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun i => PMF.apply_ne_top μ i), μ.tsum_coe,
      ENNReal.toReal_one]
  rw [htot] at h
  unfold realTail
  linarith

lemma realTail_nonneg (μ : PMF ℕ) (k : ℕ) : 0 ≤ realTail μ k := by
  rw [realTail_eq_tsum]
  exact tsum_nonneg fun _ => ENNReal.toReal_nonneg

lemma tailProb_zero_eq {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (k : ℕ) :
    tailProb m Y p 0 (k + 1) = p * realTail Y k := by
  simp only [tailProb, law_zero, prob, realTail]
  rw [Finset.sum_range_succ', initLaw_toReal_apply_zero Y hp₀ hp₁]
  simp_rw [initLaw_toReal_apply_succ Y hp₀ hp₁]
  rw [← Finset.mul_sum, Finset.sum_range_succ', hh.apply_zero]
  simp only [ENNReal.toReal_zero, add_zero, mul_zero, zero_add]
  ring

lemma tailDeriv_zero_eq {m : ℕ} (hm : 2 ≤ m) {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    tailDeriv hm Y p 0 (k + 1) = realTail Y k := by
  have hlin : HasDerivWithinAt (fun q => q * realTail Y k) (realTail Y k)
      (Set.Icc (0 : ℝ) 1) p := by
    simpa using (hasDerivWithinAt_id p (Set.Icc (0 : ℝ) 1)).mul_const (realTail Y k)
  have htail : HasDerivWithinAt (fun q => tailProb m Y q 0 (k + 1)) (realTail Y k)
      (Set.Icc (0 : ℝ) 1) p := by
    apply hlin.congr
    · intro q hq
      exact tailProb_zero_eq hh hq.1 hq.2 k
    · exact tailProb_zero_eq hh hp.1 hp.2 k
  have hpoly := hasDerivWithinAt_tailProb hm Y hp 0 (k + 1)
  have hu := uniqueDiffOn_Icc_zero_one.uniqueDiffWithinAt hp
  exact (hpoly.derivWithin hu).symm.trans (htail.derivWithin hu)

set_option maxHeartbeats 800000 in
lemma realTail_third_moment_bound {m : ℕ} (hm : 2 ≤ m) {Y : PMF ℕ}
    (hh : StandingHyp m Y) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) ^ 3 * ((m : ℝ) ^ (k + 1) * realTail Y k) ≤
      realTiltedMoment Y 3 (m : ℝ) := by
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hshift : Summable fun i : ℕ => ((i + (k + 1) : ℕ) : ℝ) ^ 3 *
      (m : ℝ) ^ (i + (k + 1)) * (Y (i + (k + 1))).toReal :=
    (summable_nat_add_iff (k + 1)).mpr hh.tilted_third
  have hle (i : ℕ) : ((k + 1 : ℕ) : ℝ) ^ 3 * (m : ℝ) ^ (k + 1) *
      (Y (i + (k + 1))).toReal ≤ ((i + (k + 1) : ℕ) : ℝ) ^ 3 *
        (m : ℝ) ^ (i + (k + 1)) * (Y (i + (k + 1))).toReal := by
    have hidx : k + 1 ≤ i + (k + 1) := Nat.le_add_left _ _
    have hx : ((k + 1 : ℕ) : ℝ) ^ 3 ≤ ((i + (k + 1) : ℕ) : ℝ) ^ 3 := by
      apply pow_le_pow_left₀ (by positivity) _ 3
      exact_mod_cast hidx
    have hpow : (m : ℝ) ^ (k + 1) ≤ (m : ℝ) ^ (i + (k + 1)) :=
      pow_le_pow_right₀ hmr hidx
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hx hpow (pow_nonneg (Nat.cast_nonneg m) _) (pow_nonneg (by positivity) _))
      ENNReal.toReal_nonneg
  have hleft : Summable fun i : ℕ => ((k + 1 : ℕ) : ℝ) ^ 3 *
      (m : ℝ) ^ (k + 1) * (Y (i + (k + 1))).toReal :=
    Summable.of_nonneg_of_le (fun i => by positivity) hle hshift
  calc
    _ = ∑' i : ℕ, ((k + 1 : ℕ) : ℝ) ^ 3 * (m : ℝ) ^ (k + 1) *
        (Y (i + (k + 1))).toReal := by
      rw [realTail_eq_tsum, ← tsum_mul_left, ← tsum_mul_left]
      apply tsum_congr
      intro i
      ring
    _ ≤ ∑' i : ℕ, ((i + (k + 1) : ℕ) : ℝ) ^ 3 *
        (m : ℝ) ^ (i + (k + 1)) * (Y (i + (k + 1))).toReal :=
      hleft.tsum_le_tsum hle hshift
    _ ≤ realTiltedMoment Y 3 (m : ℝ) := by
      have hdecomp := hh.tilted_third.sum_add_tsum_nat_add (k + 1)
      change (∑ i ∈ Finset.range (k + 1), (i : ℝ) ^ 3 * (m : ℝ) ^ i * (Y i).toReal) +
        (∑' i : ℕ, ((i + (k + 1) : ℕ) : ℝ) ^ 3 *
          (m : ℝ) ^ (i + (k + 1)) * (Y (i + (k + 1))).toReal) =
        realTiltedMoment Y 3 (m : ℝ) at hdecomp
      rw [← hdecomp]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => by positivity)

/-- The normalized tail at state `k + 1`, shifted to make transport a Cauchy product. -/
noncomputable def normalizedTail {m : ℕ} (hm : 2 ≤ m) (Y : PMF ℕ) (p : ℝ) (n k : ℕ) : ℝ :=
  (m : ℝ) ^ (k + 1) * tailDeriv hm Y p n (k + 1) / tiltedPi m Y p n

lemma normalizedTail_nonneg {m : ℕ} (hm : 2 ≤ m) {Y : PMF ℕ}
    (hh : StandingHyp m Y) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n k : ℕ) :
    0 ≤ normalizedTail hm Y p n k := by
  unfold normalizedTail
  exact div_nonneg
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg m) _)
      (tailDeriv_nonneg hm Y ⟨hp₀, hp₁⟩ n (k + 1)))
    (tiltedPi_pos_of_standing hh hp₀ hp₁ n).le

lemma normalizedTail_zero {m : ℕ} (hm : 2 ≤ m) {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (k : ℕ) :
    normalizedTail hm Y p 0 k = (m : ℝ) ^ (k + 1) * realTail Y k := by
  unfold normalizedTail
  rw [tailDeriv_zero_eq hm hh ⟨hp₀, hp₁⟩, tiltedPi_zero, div_one]

lemma summable_shifted_nat_pow_inv {r : ℕ} (hr : 1 < r) :
    Summable fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ r)⁻¹ := by
  have h := Real.summable_nat_pow_inv.mpr hr
  exact (summable_nat_add_iff 1).mpr h

lemma normalizedTail_zero_le {m : ℕ} (hm : 2 ≤ m) {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (k : ℕ) :
    normalizedTail hm Y p 0 k ≤ realTiltedMoment Y 3 (m : ℝ) *
      (((k + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
  rw [normalizedTail_zero hm hh hp₀ hp₁, ← div_eq_mul_inv]
  have hx : 0 < ((k + 1 : ℕ) : ℝ) ^ 3 := by positivity
  apply (le_div_iff₀ hx).2
  calc
    (m : ℝ) ^ (k + 1) * realTail Y k * ((k + 1 : ℕ) : ℝ) ^ 3 =
        ((k + 1 : ℕ) : ℝ) ^ 3 * ((m : ℝ) ^ (k + 1) * realTail Y k) := by ring
    _ ≤ realTiltedMoment Y 3 (m : ℝ) := realTail_third_moment_bound hm hh k

lemma summable_normalizedTail_zero {m : ℕ} (hm : 2 ≤ m) {Y : PMF ℕ}
    (hh : StandingHyp m Y) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    Summable (normalizedTail hm Y p 0) := by
  have hmajor := (summable_shifted_nat_pow_inv (r := 3) (by omega)).mul_left
    (realTiltedMoment Y 3 (m : ℝ))
  exact Summable.of_nonneg_of_le (normalizedTail_nonneg hm hh hp₀ hp₁ 0)
    (normalizedTail_zero_le hm hh hp₀ hp₁) hmajor

lemma normalizedTail_zero_firstMoment_le {m : ℕ} (hm : 2 ≤ m) {Y : PMF ℕ}
    (hh : StandingHyp m Y) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * normalizedTail hm Y p 0 k ≤ realTiltedMoment Y 3 (m : ℝ) *
      (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
  have h := normalizedTail_zero_le hm hh hp₀ hp₁ k
  have hx : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  calc
    _ ≤ ((k + 1 : ℕ) : ℝ) * (realTiltedMoment Y 3 (m : ℝ) *
        (((k + 1 : ℕ) : ℝ) ^ 3)⁻¹) := mul_le_mul_of_nonneg_left h hx.le
    _ = _ := by
      field_simp [hx.ne']
      <;> ring

lemma summable_normalizedTail_zero_firstMoment {m : ℕ} (hm : 2 ≤ m) {Y : PMF ℕ}
    (hh : StandingHyp m Y) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    Summable fun k => ((k + 1 : ℕ) : ℝ) * normalizedTail hm Y p 0 k := by
  have hmajor := (summable_shifted_nat_pow_inv (r := 2) (by omega)).mul_left
    (realTiltedMoment Y 3 (m : ℝ))
  exact Summable.of_nonneg_of_le
    (fun k => mul_nonneg (Nat.cast_nonneg _) (normalizedTail_nonneg hm hh hp₀ hp₁ 0 k))
    (normalizedTail_zero_firstMoment_le hm hh hp₀ hp₁) hmajor

/-- Total normalized tail mass on positive states. -/
noncomputable def killedMass {m : ℕ} (hm : 2 ≤ m) (Y : PMF ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  ∑' k, normalizedTail hm Y p n k

/-- First moment of the normalized tail on positive states. -/
noncomputable def killedFirstMoment {m : ℕ} (hm : 2 ≤ m) (Y : PMF ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  ∑' k, ((k + 1 : ℕ) : ℝ) * normalizedTail hm Y p n k

lemma normalizedTail_succ {m : ℕ} (hm : 2 ≤ m) {Y : PMF ℕ}
    (hh : StandingHyp m Y) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n k : ℕ) :
    normalizedTail hm Y p (n + 1) k =
      cauchyProduct (normalizedTail hm Y p n) (jumpMass hm Y p n) (k + 1) := by
  simpa only [normalizedTail, cauchyProduct] using
    normalized_kernel_transport hm hh hp₀ hp₁ n k

/-- Summability of the killed mass and first moment at every finite generation. -/
theorem summable_normalizedTail {m : ℕ} (hm : 2 ≤ m) {Y : PMF ℕ}
    (hh : StandingHyp m Y) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) :
    Summable (normalizedTail hm Y p n) ∧
      Summable fun k => ((k + 1 : ℕ) : ℝ) * normalizedTail hm Y p n k := by
  induction n with
  | zero => exact ⟨summable_normalizedTail_zero hm hh hp₀ hp₁,
      summable_normalizedTail_zero_firstMoment hm hh hp₀ hp₁⟩
  | succ n ih =>
      have hna : Summable fun k => ‖normalizedTail hm Y p n k‖ := by
        apply ih.1.congr
        intro k
        rw [Real.norm_eq_abs, abs_of_nonneg (normalizedTail_nonneg hm hh hp₀ hp₁ n k)]
      have hna₁ : Summable fun k => ‖((k + 1 : ℕ) : ℝ) * normalizedTail hm Y p n k‖ := by
        apply ih.2.congr
        intro k
        rw [Real.norm_eq_abs, abs_of_nonneg]
        exact mul_nonneg (Nat.cast_nonneg _) (normalizedTail_nonneg hm hh hp₀ hp₁ n k)
      have hnb : Summable fun i => ‖jumpMass hm Y p n i‖ := by
        have hb := summable_jumpMass hm hh hp₀ hp₁ n
        apply hb.congr
        intro i
        rw [Real.norm_eq_abs, abs_of_nonneg (jumpMass_nonneg hm hh hp₀ hp₁ n i)]
      have hnb₁ : Summable fun i : ℕ => ‖(i : ℝ) * jumpMass hm Y p n i‖ := by
        have hb₁ := summable_jumpMass_firstMoment hm hh hp₀ hp₁ n
        apply hb₁.congr
        intro i
        rw [Real.norm_eq_abs, abs_of_nonneg]
        exact mul_nonneg (Nat.cast_nonneg _) (jumpMass_nonneg hm hh hp₀ hp₁ n i)
      have hc := summable_cauchyProduct_of_norm
        (a := normalizedTail hm Y p n) (b := jumpMass hm Y p n) hna hnb
      have hq := summable_nat_mul_cauchyProduct_of_norm
        (a := normalizedTail hm Y p n) (b := jumpMass hm Y p n) hna hna₁ hnb hnb₁
      constructor
      · apply ((summable_nat_add_iff 1).mpr hc).congr
        intro k
        exact (normalizedTail_succ hm hh hp₀ hp₁ n k).symm
      · apply ((summable_nat_add_iff 1).mpr hq).congr
        intro k
        rw [normalizedTail_succ hm hh hp₀ hp₁ n k]

lemma killedMass_nonneg {m : ℕ} (hm : 2 ≤ m) {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) : 0 ≤ killedMass hm Y p n := by
  exact tsum_nonneg (normalizedTail_nonneg hm hh hp₀ hp₁ n)

lemma killedFirstMoment_nonneg {m : ℕ} (hm : 2 ≤ m) {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) : 0 ≤ killedFirstMoment hm Y p n := by
  exact tsum_nonneg fun k =>
    mul_nonneg (Nat.cast_nonneg _) (normalizedTail_nonneg hm hh hp₀ hp₁ n k)

/-- The initial first moment is strictly positive. -/
theorem killedFirstMoment_zero_pos {m : ℕ} (hm : 2 ≤ m) {Y : PMF ℕ}
    (hh : StandingHyp m Y) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    0 < killedFirstMoment hm Y p 0 := by
  obtain ⟨k, hk⟩ := Y.support_nonempty
  have hk₀ : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro hzero
    subst k
    exact hk hh.apply_zero
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₀.ne'
  have hY : 0 < (Y (j + 1)).toReal :=
    ENNReal.toReal_pos hk (PMF.apply_ne_top _ _)
  have htail : 0 < realTail Y j := by
    rw [realTail_eq_tsum]
    exact ((summable_nat_add_iff (j + 1)).mpr (summable_pmf_toReal Y)).tsum_pos
      (fun i => ENNReal.toReal_nonneg) 0 (by simpa using hY)
  have hν : 0 < normalizedTail hm Y p 0 j := by
    rw [normalizedTail_zero hm hh hp₀ hp₁]
    exact mul_pos (pow_pos (by exact_mod_cast (show 0 < m by omega)) _) htail
  exact (summable_normalizedTail hm hh hp₀ hp₁ 0).2.tsum_pos
    (fun k => mul_nonneg (Nat.cast_nonneg _) (normalizedTail_nonneg hm hh hp₀ hp₁ 0 k))
    j (mul_pos (by exact_mod_cast Nat.succ_pos j) hν)

/-- Exact one-step mass transport; the subtracted term is the unique killed transition. -/
theorem killedMass_succ {m : ℕ} (hm : 2 ≤ m) {Y : PMF ℕ}
    (hh : StandingHyp m Y) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ)
    (hs : Summable (normalizedTail hm Y p n)) :
    killedMass hm Y p (n + 1) = killedMass hm Y p n -
      normalizedTail hm Y p n 0 * jumpMass hm Y p n 0 := by
  have hna : Summable fun k => ‖normalizedTail hm Y p n k‖ := by
    apply hs.congr
    intro k
    rw [Real.norm_eq_abs, abs_of_nonneg (normalizedTail_nonneg hm hh hp₀ hp₁ n k)]
  have hnb : Summable fun i => ‖jumpMass hm Y p n i‖ := by
    have hb := summable_jumpMass hm hh hp₀ hp₁ n
    apply hb.congr
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (jumpMass_nonneg hm hh hp₀ hp₁ n i)]
  have hc := summable_cauchyProduct_of_norm
    (a := normalizedTail hm Y p n) (b := jumpMass hm Y p n) hna hnb
  have hfull : ∑' q, cauchyProduct (normalizedTail hm Y p n) (jumpMass hm Y p n) q =
      killedMass hm Y p n := by
    rw [tsum_cauchyProduct_of_norm hna hnb]
    change killedMass hm Y p n * (∑' i, jumpMass hm Y p n i) = killedMass hm Y p n
    rw [jumpMass_tsum hm hh hp₀ hp₁ n, mul_one]
  calc
    killedMass hm Y p (n + 1) =
        ∑' k, cauchyProduct (normalizedTail hm Y p n) (jumpMass hm Y p n) (k + 1) :=
      tsum_congr (normalizedTail_succ hm hh hp₀ hp₁ n)
    _ = (∑' q, cauchyProduct (normalizedTail hm Y p n) (jumpMass hm Y p n) q) -
        cauchyProduct (normalizedTail hm Y p n) (jumpMass hm Y p n) 0 := by
      rw [hc.tsum_eq_zero_add]
      ring
    _ = killedMass hm Y p n -
        cauchyProduct (normalizedTail hm Y p n) (jumpMass hm Y p n) 0 := by rw [hfull]
    _ = _ := by simp [cauchyProduct]

/-- Killed mass is nonincreasing. -/
theorem killedMass_succ_le {m : ℕ} (hm : 2 ≤ m) {Y : PMF ℕ}
    (hh : StandingHyp m Y) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ)
    (hs : Summable (normalizedTail hm Y p n)) :
    killedMass hm Y p (n + 1) ≤ killedMass hm Y p n := by
  rw [killedMass_succ hm hh hp₀ hp₁ n hs]
  exact sub_le_self _ (mul_nonneg (normalizedTail_nonneg hm hh hp₀ hp₁ n 0)
    (jumpMass_nonneg hm hh hp₀ hp₁ n 0))

/-- First-moment transport for the killed walk. -/
theorem killedFirstMoment_succ {m : ℕ} (hm : 2 ≤ m) {Y : PMF ℕ}
    (hh : StandingHyp m Y) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ)
    (hs : Summable (normalizedTail hm Y p n))
    (hs₁ : Summable fun k => ((k + 1 : ℕ) : ℝ) * normalizedTail hm Y p n k) :
    killedFirstMoment hm Y p (n + 1) = killedFirstMoment hm Y p n +
      (d m Y p n / g m Y p n) * killedMass hm Y p n := by
  have hna : Summable fun k => ‖normalizedTail hm Y p n k‖ := by
    apply hs.congr
    intro k
    rw [Real.norm_eq_abs, abs_of_nonneg (normalizedTail_nonneg hm hh hp₀ hp₁ n k)]
  have hna₁ : Summable fun k => ‖((k + 1 : ℕ) : ℝ) * normalizedTail hm Y p n k‖ := by
    apply hs₁.congr
    intro k
    rw [Real.norm_eq_abs, abs_of_nonneg]
    exact mul_nonneg (Nat.cast_nonneg _) (normalizedTail_nonneg hm hh hp₀ hp₁ n k)
  have hnb : Summable fun i => ‖jumpMass hm Y p n i‖ := by
    have hb := summable_jumpMass hm hh hp₀ hp₁ n
    apply hb.congr
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (jumpMass_nonneg hm hh hp₀ hp₁ n i)]
  have hnb₁ : Summable fun i : ℕ => ‖(i : ℝ) * jumpMass hm Y p n i‖ := by
    have hb₁ := summable_jumpMass_firstMoment hm hh hp₀ hp₁ n
    apply hb₁.congr
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg]
    exact mul_nonneg (Nat.cast_nonneg _) (jumpMass_nonneg hm hh hp₀ hp₁ n i)
  have hq := summable_nat_mul_cauchyProduct_of_norm
    (a := normalizedTail hm Y p n) (b := jumpMass hm Y p n) hna hna₁ hnb hnb₁
  have hshift : killedFirstMoment hm Y p (n + 1) =
      ∑' q : ℕ, (q : ℝ) * cauchyProduct (normalizedTail hm Y p n) (jumpMass hm Y p n) q := by
    calc
      killedFirstMoment hm Y p (n + 1) = ∑' k, ((k + 1 : ℕ) : ℝ) *
          cauchyProduct (normalizedTail hm Y p n) (jumpMass hm Y p n) (k + 1) := by
        apply tsum_congr
        intro k
        rw [normalizedTail_succ hm hh hp₀ hp₁ n k]
      _ = _ := by simpa using hq.tsum_eq_zero_add.symm
  rw [hshift, tsum_nat_mul_cauchyProduct_of_norm hna hna₁ hnb hnb₁]
  change killedFirstMoment hm Y p n * (∑' i, jumpMass hm Y p n i) +
    killedMass hm Y p n * (∑' i : ℕ, (i : ℝ) * jumpMass hm Y p n i) -
      killedMass hm Y p n * (∑' i, jumpMass hm Y p n i) = _
  rw [jumpMass_tsum hm hh hp₀ hp₁ n, tilted_jump_mass_mean hm hh hp₀ hp₁ n]
  ring

/-- Backward survival probabilities for a time-varying skip-free walk on positive states.
The shifted state `j` represents the integer `j + 1`. -/
noncomputable def skipFreeSurvival (b : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | t + 1, j =>
      (if j = 0 then 0 else b 0 0 * skipFreeSurvival (fun u => b (u + 1)) t (j - 1)) +
        ∑' i : ℕ, b 0 (i + 1) * skipFreeSurvival (fun u => b (u + 1)) t (j + i)

lemma skipFreeSurvival_nonneg (b : ℕ → ℕ → ℝ) (hb : ∀ u i, 0 ≤ b u i) (t j : ℕ) :
    0 ≤ skipFreeSurvival b t j := by
  induction t generalizing b j with
  | zero => simp [skipFreeSurvival]
  | succ t ih =>
      simp only [skipFreeSurvival]
      apply add_nonneg
      · split_ifs with hj
        · exact le_rfl
        · exact mul_nonneg (hb 0 0) (ih (fun u => b (u + 1)) (fun u i => hb (u + 1) i) (j - 1))
      · exact tsum_nonneg fun i => mul_nonneg (hb 0 (i + 1))
          (ih (fun u => b (u + 1)) (fun u i => hb (u + 1) i) (j + i))

/-- The one-step row-mass recursion in subtraction-free form. -/
lemma skipFreeSurvival_step_le (b : ℕ → ℕ → ℝ) (hb : Summable (b 0))
    (hb₀ : ∀ u i, 0 ≤ b u i) (hbmass : ∑' i, b 0 i ≤ 1) {t j : ℕ}
    (hS : ∀ k, skipFreeSurvival (fun u => b (u + 1)) t k ≤ 1) :
    skipFreeSurvival b (t + 1) j ≤
      (if j = 0 then 0 else b 0 0 * skipFreeSurvival (fun u => b (u + 1)) t (j - 1)) +
        (1 - b 0 0) := by
  have hshift : Summable fun i => b 0 (i + 1) := (summable_nat_add_iff 1).mpr hb
  have hle (i : ℕ) : b 0 (i + 1) * skipFreeSurvival (fun u => b (u + 1)) t (j + i) ≤
      b 0 (i + 1) := by
    simpa using mul_le_mul_of_nonneg_left (hS (j + i)) (hb₀ 0 (i + 1))
  have hweighted : Summable fun i : ℕ =>
      b 0 (i + 1) * skipFreeSurvival (fun u => b (u + 1)) t (j + i) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (hb₀ 0 (i + 1))
      (skipFreeSurvival_nonneg (fun u => b (u + 1)) (fun u i => hb₀ (u + 1) i) t (j + i)))
      hle hshift
  have hdecomp := hb.tsum_eq_zero_add
  have hshift_tsum : ∑' i, b 0 (i + 1) = (∑' i, b 0 i) - b 0 0 := by
    rw [hdecomp]
    ring
  simp only [skipFreeSurvival]
  apply add_le_add_right
  calc
    _ ≤ ∑' i, b 0 (i + 1) := hweighted.tsum_le_tsum hle hshift
    _ = (∑' i, b 0 i) - b 0 0 := hshift_tsum
    _ ≤ 1 - b 0 0 := sub_le_sub_right hbmass _

lemma skipFreeSurvival_le_one (b : ℕ → ℕ → ℝ) (hb : ∀ u, Summable (b u))
    (hb₀ : ∀ u i, 0 ≤ b u i) (hbmass : ∀ u, ∑' i, b u i ≤ 1) (t j : ℕ) :
    skipFreeSurvival b t j ≤ 1 := by
  induction t generalizing b j with
  | zero => simp [skipFreeSurvival]
  | succ t ih =>
      calc
        _ ≤ (if j = 0 then 0 else
            b 0 0 * skipFreeSurvival (fun u => b (u + 1)) t (j - 1)) + (1 - b 0 0) :=
          skipFreeSurvival_step_le b (hb 0) hb₀ (hbmass 0)
            (ih (fun u => b (u + 1)) (fun u => hb (u + 1))
              (fun u i => hb₀ (u + 1) i) (fun u => hbmass (u + 1)))
        _ ≤ 1 := by
          split_ifs with hj
          · simp only [zero_add]
            linarith [hb₀ 0 0]
          · have hrec := ih (fun u => b (u + 1)) (fun u => hb (u + 1))
              (fun u i => hb₀ (u + 1) i) (fun u => hbmass (u + 1)) (j - 1)
            have hbz := hb₀ 0 0
            nlinarith

/-- R1: `j + 1` initial zero jumps kill a row started at shifted state `j`.
The bound is a finite sum of the positive-jump probabilities. -/
theorem skipFreeSurvival_zero_skip (b : ℕ → ℕ → ℝ) (hb : ∀ u, Summable (b u))
    (hb₀ : ∀ u i, 0 ≤ b u i) (hbmass : ∀ u, ∑' i, b u i ≤ 1) (j : ℕ) :
    skipFreeSurvival b (j + 1) j ≤ ∑ u ∈ Finset.range (j + 1), (1 - b u 0) := by
  induction j generalizing b with
  | zero =>
      simpa [skipFreeSurvival] using
        skipFreeSurvival_step_le b (hb 0) hb₀ (hbmass 0) (t := 0) (j := 0)
          (fun k => by simp [skipFreeSurvival])
  | succ j ih =>
      have hone := skipFreeSurvival_step_le b (hb 0) hb₀ (hbmass 0)
        (t := j + 1) (j := j + 1)
        (fun k => skipFreeSurvival_le_one (fun u => b (u + 1)) (fun u => hb (u + 1))
          (fun u i => hb₀ (u + 1) i) (fun u => hbmass (u + 1)) (j + 1) k)
      have hzero := ih (b := fun u => b (u + 1)) (fun u => hb (u + 1))
        (fun u i => hb₀ (u + 1) i) (fun u => hbmass (u + 1))
      have hb_le_one (u : ℕ) : b u 0 ≤ 1 := by
        have hdecomp := (hb u).tsum_eq_zero_add
        have htail : 0 ≤ ∑' i, b u (i + 1) := tsum_nonneg fun i => hb₀ u (i + 1)
        have htotal := hbmass u
        nlinarith
      have hsum_nonneg : 0 ≤ ∑ u ∈ Finset.range (j + 1), (1 - b (u + 1) 0) :=
        Finset.sum_nonneg fun u _ => sub_nonneg.mpr (hb_le_one (u + 1))
      simp only [Nat.add_eq_zero, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel] at hone
      calc
        _ ≤ b 0 0 * skipFreeSurvival (fun u => b (u + 1)) (j + 1) j + (1 - b 0 0) := hone
        _ ≤ b 0 0 * (∑ u ∈ Finset.range (j + 1), (1 - b (u + 1) 0)) + (1 - b 0 0) :=
          add_le_add_left (mul_le_mul_of_nonneg_left hzero (hb₀ 0 0)) _
        _ ≤ _ := by
          conv_rhs => rw [Finset.sum_range_succ']
          nlinarith [hb_le_one 0]

private lemma nonnegative_tsum_swap {F : ℕ → ℕ → ℝ}
    (hF : ∀ i j, 0 ≤ F i j) (hrow : ∀ i, Summable (F i))
    (htotal : Summable fun i => ∑' j, F i j) :
    (∀ j, Summable fun i => F i j) ∧
      (Summable fun j => ∑' i, F i j) ∧
      (∑' i, ∑' j, F i j) = ∑' j, ∑' i, F i j := by
  have hp : Summable (fun ij : ℕ × ℕ => F ij.1 ij.2) :=
    (summable_prod_of_nonneg (fun ij => hF ij.1 ij.2)).2 ⟨hrow, htotal⟩
  have hq : Summable (fun ij : ℕ × ℕ => F ij.2 ij.1) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hp
  obtain ⟨hcol, hsum⟩ :=
    (summable_prod_of_nonneg (fun ij => hF ij.2 ij.1)).1 hq
  exact ⟨hcol, hsum, (hp.tsum_comm' hrow hcol).symm⟩

private lemma tail_sum_by_parts (μ : PMF ℕ) (f : ℕ → ℝ)
    (hf : Monotone f) (hs : Summable fun x => f x * (μ x).toReal) :
    (Summable fun k => (f (k + 1) - f k) * realTail μ k) ∧
      (∑' k, (f (k + 1) - f k) * realTail μ k) =
        (∑' x, f x * (μ x).toReal) - f 0 := by
  let F (x k : ℕ) := if k < x then (f (k + 1) - f k) * (μ x).toReal else 0
  have hF (x k : ℕ) : 0 ≤ F x k := by
    dsimp [F]
    split_ifs
    · exact mul_nonneg (sub_nonneg.mpr (hf (Nat.le_succ _))) ENNReal.toReal_nonneg
    · exact le_rfl
  have hsupport (x k : ℕ) (hk : k ∉ Finset.range x) : F x k = 0 := by
    exact ite_eq_right (fun h => hk (Finset.mem_range.mpr h))
  have hrow (x : ℕ) : Summable (F x) := summable_of_ne_finset_zero (hsupport x)
  have hroweq (x : ℕ) : (∑' k, F x k) = f x * (μ x).toReal - f 0 * (μ x).toReal := by
    rw [tsum_eq_sum (hsupport x)]
    calc
      _ = ∑ k ∈ Finset.range x, (f (k + 1) - f k) * (μ x).toReal :=
        Finset.sum_congr rfl (fun k hk => ite_eq_left (Finset.mem_range.mp hk))
      _ = _ := by rw [← Finset.sum_mul, Finset.sum_range_sub]; ring
  have hmass := summable_pmf_toReal μ
  have hmass_eq : ∑' x, (μ x).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun x => PMF.apply_ne_top μ x), μ.tsum_coe,
      ENNReal.toReal_one]
  obtain ⟨hcol, hsum, hswap⟩ :=
    nonnegative_tsum_swap hF hrow ((hs.sub (hmass.mul_left (f 0))).congr
      fun x => (hroweq x).symm)
  have hcoleq (k : ℕ) : (∑' x, F x k) = (f (k + 1) - f k) * realTail μ k := by
    rw [← (hcol k).sum_add_tsum_nat_add (k + 1), realTail_eq_tsum]
    have hzero : ∑ x ∈ Finset.range (k + 1), F x k = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      apply ite_eq_right
      have := Finset.mem_range.mp hx
      omega
    rw [hzero, zero_add, ← tsum_mul_left]
    apply tsum_congr
    intro x
    apply ite_eq_left
    omega
  refine ⟨hsum.congr hcoleq, ?_⟩
  simp_rw [← hcoleq, ← hswap, hroweq]
  rw [hs.tsum_sub (hmass.mul_left _), tsum_mul_left, hmass_eq, mul_one]

/-- Summation by parts expresses the excess of the generating function as tilted tail mass. -/
theorem g_tail_series {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    let a (k : ℕ) := ((m : ℝ) - 1) / m * (m : ℝ) ^ (k + 1)
    Summable (fun k => a k * tailProb m Y p n (k + 1)) ∧
      g m Y p n - 1 = ∑' k, a k * tailProb m Y p n (k + 1) := by
  have hm : (1 : ℝ) ≤ m := by
    exact_mod_cast (show 1 ≤ m from le_trans (by decide : 1 ≤ 2) hh.two_le)
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  have h := tail_sum_by_parts (law m Y p n) (fun k => (m : ℝ) ^ k)
    (fun _ _ hk => pow_le_pow_right₀ hm hk)
    (summable_pgf hh hp.1 hp.2 (Nat.cast_nonneg m) le_rfl n)
  have heq (k : ℕ) : (m : ℝ) ^ (k + 1) - (m : ℝ) ^ k =
      ((m : ℝ) - 1) / m * (m : ℝ) ^ (k + 1) := by
    rw [pow_succ]
    field_simp
  simpa only [heq, pow_zero, realTail, tailProb, prob, g, realPGF, eq_comm] using h

/-- Summation by parts expresses the signed defect plus one as a weighted tilted tail mass. -/
theorem d_tail_series {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    let a (k : ℕ) := ((m : ℝ) - 1) ^ 2 / m * (k + 1 : ℝ) * (m : ℝ) ^ (k + 1)
    Summable (fun k => a k * tailProb m Y p n (k + 1)) ∧
      d m Y p n + 1 = ∑' k, a k * tailProb m Y p n (k + 1) := by
  let f (k : ℕ) := (((m : ℝ) - 1) * k - 1) * (m : ℝ) ^ k
  have hm : (1 : ℝ) ≤ m := by
    exact_mod_cast (show 1 ≤ m from le_trans (by decide : 1 ≤ 2) hh.two_le)
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  have hinc (k : ℕ) : f (k + 1) - f k =
      ((m : ℝ) - 1) ^ 2 / m * (k + 1 : ℝ) * (m : ℝ) ^ (k + 1) := by
    dsimp [f]
    rw [pow_succ]
    push_cast
    field_simp
    ring
  have hmono : Monotone f := by
    apply monotone_nat_of_le_succ
    intro k
    apply sub_nonneg.mp
    rw [hinc]
    positivity
  have h0 := summable_pgf hh hp.1 hp.2 (Nat.cast_nonneg m) le_rfl n
  have h1 : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * prob m Y p n k := by
    simpa using summable_tilted_law_of_le_three hh hp.1 hp.2 (j := 1) (by omega) n
  have heq (k : ℕ) : f k * (law m Y p n k).toReal =
      ((m : ℝ) - 1) * ((k : ℝ) * (m : ℝ) ^ k * prob m Y p n k) -
        (m : ℝ) ^ k * prob m Y p n k := by simp only [f, prob]; ring
  have hs : Summable fun k => f k * (law m Y p n k).toReal :=
    ((h1.mul_left _).sub h0).congr fun k => (heq k).symm
  obtain ⟨ht, he⟩ := tail_sum_by_parts (law m Y p n) f hmono hs
  simp only [hinc] at ht he
  rw [show f 0 = -1 by simp [f], sub_neg_eq_add] at he
  simp_rw [heq] at he
  rw [(h1.mul_left ((m : ℝ) - 1)).tsum_sub h0, tsum_mul_left] at he
  exact ⟨ht, he.symm⟩

private lemma integrate_weighted_tails {m : ℕ} (hm : 2 ≤ m) (Y : PMF ℕ)
    {q₁ q₂ : ℝ} (h₁ : q₁ ∈ Icc (0 : ℝ) 1) (h₂ : q₂ ∈ Icc (0 : ℝ) 1)
    (hle : q₁ ≤ q₂) (n : ℕ) (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hs₁ : Summable fun k => a k * tailProb m Y q₁ n (k + 1))
    (hs₂ : Summable fun k => a k * tailProb m Y q₂ n (k + 1))
    (hs : ∀ q ∈ Icc q₁ q₂, Summable fun k => a k * tailDeriv hm Y q n (k + 1)) :
    IntervalIntegrable (fun q => ∑' k, a k * tailDeriv hm Y q n (k + 1)) volume q₁ q₂ ∧
      (∫ q in q₁..q₂, ∑' k, a k * tailDeriv hm Y q n (k + 1)) =
        (∑' k, a k * tailProb m Y q₂ n (k + 1)) -
          ∑' k, a k * tailProb m Y q₁ n (k + 1) := by
  let μ := volume.restrict (Ioc q₁ q₂)
  let F (k : ℕ) (q : ℝ) := a k * tailDeriv hm Y q n (k + 1)
  have hcont (k : ℕ) : Continuous (F k) := continuous_iff_continuousAt.mpr fun q =>
    continuousAt_const.mul ((tailPolynomial hm Y n (k + 1)).derivative.hasDerivAt q).continuousAt
  have hi (k : ℕ) : Integrable (F k) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 ((hcont k).intervalIntegrable q₁ q₂)
  have hder (k : ℕ) : (∫ q, F k q ∂μ) =
      a k * tailProb m Y q₂ n (k + 1) - a k * tailProb m Y q₁ n (k + 1) := by
    have hinterval : (∫ q in q₁..q₂, F k q) = (∫ q, F k q ∂μ) :=
      intervalIntegral.integral_of_le hle
    rw [← hinterval]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun q => a k * (tailPolynomial hm Y n (k + 1)).eval q)
      (fun q _ => (hasDerivAt_tailDeriv_polynomial hm Y q n (k + 1)).const_mul (a k))
      ((hcont k).intervalIntegrable q₁ q₂)]
    rw [tailPolynomial_eval hm Y h₁, tailPolynomial_eval hm Y h₂]
  have hmem : ∀ᵐ q ∂μ, q ∈ Ioc q₁ q₂ := ae_restrict_mem measurableSet_Ioc
  have hnonneg (k : ℕ) {q : ℝ} (hq : q ∈ Ioc q₁ q₂) : 0 ≤ F k q :=
    mul_nonneg (ha k) (tailDeriv_nonneg hm Y ⟨h₁.1.trans hq.1.le, hq.2.trans h₂.2⟩ n _)
  have hsum : Summable fun k => ∫ q, F k q ∂μ :=
    (hs₂.sub hs₁).congr fun k => (hder k).symm
  have hn (k : ℕ) : 0 ≤ᵐ[μ] F k := hmem.mono fun _ hq => hnonneg k hq
  have hnorm (k : ℕ) : (∫ q, ‖F k q‖ ∂μ) = ∫ q, F k q ∂μ :=
    integral_congr_ae ((hn k).mono fun _ hq => Real.norm_of_nonneg hq)
  have hmeas : Measurable (fun q => ∑' k, F k q) := Measurable.tsum fun k => (hcont k).measurable
  have hpos : 0 ≤ᵐ[μ] fun q => ∑' k, F k q :=
    hmem.mono fun _ hq => tsum_nonneg fun k => hnonneg k hq
  have hInt : Integrable (fun q => ∑' k, F k q) μ := by
    apply (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable hpos).mp
    calc
      (∫⁻ q, ENNReal.ofReal (∑' k, F k q) ∂μ) =
          ∫⁻ q, ∑' k, ENNReal.ofReal (F k q) ∂μ := by
        apply lintegral_congr_ae
        exact hmem.mono fun q hq => ENNReal.ofReal_tsum_of_nonneg (fun k => hnonneg k hq)
          (hs q (Ioc_subset_Icc_self hq))
      _ = ∑' k, ∫⁻ q, ENNReal.ofReal (F k q) ∂μ :=
        lintegral_tsum fun k => (hcont k).measurable.ennreal_ofReal.aemeasurable
      _ = ENNReal.ofReal (∑' k, ∫ q, F k q ∂μ) := by
        simp_rw [← ofReal_integral_eq_lintegral_ofReal (hi _) (hn _)]
        exact (ENNReal.ofReal_tsum_of_nonneg
          (fun k => integral_nonneg_of_ae (hn k)) hsum).symm
      _ ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hle).2 hInt, ?_⟩
  rw [intervalIntegral.integral_of_le hle]
  change (∫ q, (∑' k, F k q) ∂μ) = _
  rw [← integral_tsum_of_summable_integral_norm hi (hsum.congr fun k => (hnorm k).symm)]
  simp_rw [hder]
  exact hs₂.tsum_sub hs₁

private lemma killed_derivative_integrand {m : ℕ} (hm : 2 ≤ m) {Y : PMF ℕ}
    (hh : StandingHyp m Y) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (n : ℕ)
    (c : ℝ) (b : ℕ → ℝ) (hb : Summable fun k => b k * normalizedTail hm Y q n k) :
    (Summable fun k => (c * b k * (m : ℝ) ^ (k + 1)) * tailDeriv hm Y q n (k + 1)) ∧
      (∑' k, (c * b k * (m : ℝ) ^ (k + 1)) * tailDeriv hm Y q n (k + 1)) =
        c * (tiltedPi m Y q n * ∑' k, b k * normalizedTail hm Y q n k) := by
  have heq (k : ℕ) :
      (c * b k * (m : ℝ) ^ (k + 1)) * tailDeriv hm Y q n (k + 1) =
        (c * tiltedPi m Y q n) * (b k * normalizedTail hm Y q n k) := by
    unfold normalizedTail
    field_simp [(tiltedPi_pos_of_standing hh hq.1 hq.2 n).ne']
  simp_rw [heq, tsum_mul_left]
  exact ⟨hb.mul_left _, by ring⟩

/-- Parameter integration for the generating function, including intervals meeting 0 or 1. -/
theorem integrate_tail_derivatives_g {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {q₁ q₂ : ℝ} (h₁ : q₁ ∈ Icc (0 : ℝ) 1) (h₂ : q₂ ∈ Icc (0 : ℝ) 1)
    (hle : q₁ ≤ q₂) (n : ℕ) :
    let c := ((m : ℝ) - 1) / m
    let F (q : ℝ) := c * (tiltedPi m Y q n * killedMass hh.two_le Y q n)
    IntervalIntegrable F volume q₁ q₂ ∧
      g m Y q₂ n - g m Y q₁ n = ∫ q in q₁..q₂, F q := by
  let c := ((m : ℝ) - 1) / m
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast hh.two_le
  have hc : 0 ≤ c := div_nonneg (by linarith) (Nat.cast_nonneg m)
  have H (q : ℝ) (hq : q ∈ Icc q₁ q₂) :=
    killed_derivative_integrand hh.two_le hh
      (show q ∈ Icc (0 : ℝ) 1 from ⟨h₁.1.trans hq.1, hq.2.trans h₂.2⟩) n c
      (fun _ => 1) (by simpa using
        (summable_normalizedTail hh.two_le hh (h₁.1.trans hq.1) (hq.2.trans h₂.2) n).1)
  have h₁s := g_tail_series hh h₁ n
  have h₂s := g_tail_series hh h₂ n
  obtain ⟨hi, he⟩ := integrate_weighted_tails hh.two_le Y h₁ h₂ hle n
    (fun k => c * (m : ℝ) ^ (k + 1)) (fun k => by positivity)
    h₁s.1 h₂s.1 (fun q hq => by simpa only [mul_one] using (H q hq).1)
  have hcongr : EqOn (fun q => ∑' k, (c * (m : ℝ) ^ (k + 1)) *
      tailDeriv hh.two_le Y q n (k + 1))
      (fun q => c * (tiltedPi m Y q n * killedMass hh.two_le Y q n)) (Icc q₁ q₂) := by
    intro q hq
    simpa only [mul_one, one_mul, killedMass] using (H q hq).2
  refine ⟨hi.congr (fun q hq => hcongr (by rw [uIoc_of_le hle] at hq; exact Ioc_subset_Icc_self hq)), ?_⟩
  rw [← intervalIntegral.integral_congr (by simpa only [uIcc_of_le hle] using hcongr),
    he, ← h₁s.2, ← h₂s.2]
  ring

/-- Parameter integration for the signed defect, using the killed first moment. -/
theorem integrate_tail_derivatives_d {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {q₁ q₂ : ℝ} (h₁ : q₁ ∈ Icc (0 : ℝ) 1) (h₂ : q₂ ∈ Icc (0 : ℝ) 1)
    (hle : q₁ ≤ q₂) (n : ℕ) :
    let c := ((m : ℝ) - 1) ^ 2 / m
    let F (q : ℝ) := c * (tiltedPi m Y q n * killedFirstMoment hh.two_le Y q n)
    IntervalIntegrable F volume q₁ q₂ ∧
      d m Y q₂ n - d m Y q₁ n = ∫ q in q₁..q₂, F q := by
  let c := ((m : ℝ) - 1) ^ 2 / m
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast hh.two_le
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have H (q : ℝ) (hq : q ∈ Icc q₁ q₂) :=
    killed_derivative_integrand hh.two_le hh
      (show q ∈ Icc (0 : ℝ) 1 from ⟨h₁.1.trans hq.1, hq.2.trans h₂.2⟩) n c
      (fun k : ℕ => (k : ℝ) + 1) (by simpa only [Nat.cast_add, Nat.cast_one] using
        (summable_normalizedTail hh.two_le hh (h₁.1.trans hq.1) (hq.2.trans h₂.2) n).2)
  have h₁s := d_tail_series hh h₁ n
  have h₂s := d_tail_series hh h₂ n
  obtain ⟨hi, he⟩ := integrate_weighted_tails hh.two_le Y h₁ h₂ hle n
    (fun k => c * (k + 1 : ℝ) * (m : ℝ) ^ (k + 1)) (fun k => by positivity)
    h₁s.1 h₂s.1 (fun q hq => (H q hq).1)
  have hcongr : EqOn (fun q => ∑' k : ℕ, (c * ((k : ℝ) + 1) * (m : ℝ) ^ (k + 1)) *
      tailDeriv hh.two_le Y q n (k + 1))
      (fun q => c * (tiltedPi m Y q n * killedFirstMoment hh.two_le Y q n)) (Icc q₁ q₂) := by
    intro q hq
    simpa only [killedFirstMoment, Nat.cast_add, Nat.cast_one] using (H q hq).2
  refine ⟨hi.congr (fun q hq => hcongr (by rw [uIoc_of_le hle] at hq; exact Ioc_subset_Icc_self hq)), ?_⟩
  rw [← intervalIntegral.integral_congr (by simpa only [uIcc_of_le hle] using hcongr),
    he, ← h₁s.2, ← h₂s.2]
  ring

/-- The difference of generating functions is controlled by the difference of signed defects
when survival mass is bounded by the first moment along the parameter interval. -/
theorem g_sub_le_of_killedMass_le {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {q₁ q₂ : ℝ} (h₁ : q₁ ∈ Icc (0 : ℝ) 1) (h₂ : q₂ ∈ Icc (0 : ℝ) 1)
    (hle : q₁ ≤ q₂) (n : ℕ) {D : ℝ}
    (hD : ∀ q ∈ Icc q₁ q₂, killedMass hh.two_le Y q n ≤ D * killedFirstMoment hh.two_le Y q n) :
    g m Y q₂ n - g m Y q₁ n ≤ D / ((m : ℝ) - 1) * (d m Y q₂ n - d m Y q₁ n) := by
  obtain ⟨hg, hg_eq⟩ := integrate_tail_derivatives_g hh h₁ h₂ hle n
  obtain ⟨hd, hd_eq⟩ := integrate_tail_derivatives_d hh h₁ h₂ hle n
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast hh.two_le
  have hb : 0 < (m : ℝ) - 1 := by linarith
  rw [hg_eq, hd_eq, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hle hg (hd.const_mul _) ?_
  intro q hq
  have hq' : q ∈ Icc (0 : ℝ) 1 := ⟨h₁.1.trans hq.1, hq.2.trans h₂.2⟩
  have hP := (tiltedPi_pos_of_standing hh hq'.1 hq'.2 n).le
  have hc : 0 ≤ ((m : ℝ) - 1) / m := by positivity
  calc
    _ ≤ ((m : ℝ) - 1) / m * (tiltedPi m Y q n * (D * killedFirstMoment hh.two_le Y q n)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hD q hq) hP) hc
    _ = _ := by field_simp [hb.ne']

private lemma weighted_cauchyProduct {a b f : ℕ → ℝ} (ha : Summable a) (hb : Summable b)
    (ha₀ : ∀ j, 0 ≤ a j) (hb₀ : ∀ i, 0 ≤ b i) (hf : ∀ q, 0 ≤ f q) (hf₁ : ∀ q, f q ≤ 1) :
    (∑' q, cauchyProduct a b q * f q) = ∑' j, a j * ∑' i, b i * f (j + i) := by
  let F (q j : ℕ) := if j ≤ q then a j * b (q - j) * f q else 0
  have hF (q j : ℕ) : 0 ≤ F q j := by
    dsimp [F]
    split_ifs
    · exact mul_nonneg (mul_nonneg (ha₀ j) (hb₀ _)) (hf q)
    · exact le_rfl
  have hsupport (q j : ℕ) (hj : j ∉ Finset.range (q + 1)) : F q j = 0 := by
    apply ite_eq_right
    exact fun h => hj (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  have hrow (q : ℕ) : Summable (F q) := summable_of_ne_finset_zero (hsupport q)
  have hroweq (q : ℕ) : (∑' j, F q j) = cauchyProduct a b q * f q := by
    rw [tsum_eq_sum (hsupport q), cauchyProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj => ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have hna : Summable fun j => ‖a j‖ := ha.congr fun j => (Real.norm_of_nonneg (ha₀ j)).symm
  have hnb : Summable fun i => ‖b i‖ := hb.congr fun i => (Real.norm_of_nonneg (hb₀ i)).symm
  have hc₀ (q : ℕ) : 0 ≤ cauchyProduct a b q :=
    Finset.sum_nonneg fun j _ => mul_nonneg (ha₀ j) (hb₀ _)
  have hs : Summable fun q => cauchyProduct a b q * f q :=
    Summable.of_nonneg_of_le (fun q => mul_nonneg (hc₀ q) (hf q))
      (fun q => mul_le_of_le_one_right (hc₀ q) (hf₁ q))
      (summable_cauchyProduct_of_norm hna hnb)
  obtain ⟨hcol, _, hswap⟩ := nonnegative_tsum_swap hF hrow (hs.congr fun q => (hroweq q).symm)
  have hcoleq (j : ℕ) : (∑' q, F q j) = a j * ∑' i, b i * f (j + i) := by
    rw [← (hcol j).sum_add_tsum_nat_add j]
    have hzero : ∑ q ∈ Finset.range j, F q j = 0 :=
      Finset.sum_eq_zero fun q hq => ite_eq_right (Nat.not_le_of_lt (Finset.mem_range.mp hq))
    rw [hzero, zero_add, ← tsum_mul_left]
    apply tsum_congr
    intro i
    simp only [F, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
    rw [Nat.add_comm i j]
    ring
  simp_rw [← hroweq, hswap, hcoleq]

private lemma tsum_survival_step {a : ℕ → ℝ} (b : ℕ → ℕ → ℝ)
    (ha : Summable a) (ha₀ : ∀ j, 0 ≤ a j) (hb : ∀ u, Summable (b u))
    (hb₀ : ∀ u i, 0 ≤ b u i) (hbmass : ∀ u, ∑' i, b u i ≤ 1) (t : ℕ) :
    (∑' k, cauchyProduct a (b 0) (k + 1) * skipFreeSurvival (fun u => b (u + 1)) t k) =
      ∑' j, a j * skipFreeSurvival b (t + 1) j := by
  let S := skipFreeSurvival (fun u => b (u + 1)) t
  let f : ℕ → ℝ
    | 0 => 0
    | k + 1 => S k
  have hf (q : ℕ) : 0 ≤ f q := by
    cases q with
    | zero => exact le_rfl
    | succ q => exact skipFreeSurvival_nonneg _ (fun u i => hb₀ (u + 1) i) _ _
  have hf₁ (q : ℕ) : f q ≤ 1 := by
    cases q with
    | zero => exact zero_le_one
    | succ q =>
        exact skipFreeSurvival_le_one _ (fun u => hb (u + 1))
          (fun u i => hb₀ (u + 1) i) (fun u => hbmass (u + 1)) t q
  have hna : Summable fun j => ‖a j‖ := ha.congr fun j => (Real.norm_of_nonneg (ha₀ j)).symm
  have hnb : Summable fun i => ‖b 0 i‖ := (hb 0).congr fun i => (Real.norm_of_nonneg (hb₀ 0 i)).symm
  have hc (q : ℕ) : 0 ≤ cauchyProduct a (b 0) q :=
    Finset.sum_nonneg fun j _ => mul_nonneg (ha₀ j) (hb₀ 0 _)
  have hs : Summable fun q => cauchyProduct a (b 0) q * f q :=
    Summable.of_nonneg_of_le (fun q => mul_nonneg (hc q) (hf q))
      (fun q => mul_le_of_le_one_right (hc q) (hf₁ q))
      (summable_cauchyProduct_of_norm hna hnb)
  have hshift := hs.tsum_eq_zero_add
  change (∑' q, cauchyProduct a (b 0) q * f q) =
    cauchyProduct a (b 0) 0 * 0 + ∑' k, cauchyProduct a (b 0) (k + 1) * S k at hshift
  rw [mul_zero, zero_add] at hshift
  rw [← hshift, weighted_cauchyProduct ha (hb 0) ha₀ (hb₀ 0) hf hf₁]
  apply tsum_congr
  intro j
  have hj : Summable fun i => b 0 i * f (j + i) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (hb₀ 0 i) (hf (j + i)))
      (fun i => mul_le_of_le_one_right (hb₀ 0 i) (hf₁ (j + i))) (hb 0)
  rw [hj.tsum_eq_zero_add, skipFreeSurvival]
  congr 1
  cases j <;> simp [f, S]

/-- Forward killed mass is the initial mass weighted by the backward survival rows. -/
theorem killedMass_eq_survival {m : ℕ} (hm : 2 ≤ m) {Y : PMF ℕ}
    (hh : StandingHyp m Y) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (r t : ℕ) :
    killedMass hm Y p (r + t) =
      ∑' j, normalizedTail hm Y p r j * skipFreeSurvival (fun u => jumpMass hm Y p (r + u)) t j := by
  induction t generalizing r with
  | zero => simp [killedMass, skipFreeSurvival]
  | succ t ih =>
      rw [show r + (t + 1) = (r + 1) + t by omega, ih]
      simp_rw [normalizedTail_succ hm hh hp.1 hp.2 r]
      let b (u : ℕ) := jumpMass hm Y p (r + u)
      have heq : (fun u => jumpMass hm Y p (r + 1 + u)) = fun u => b (u + 1) := by
        funext u
        dsimp [b]
        congr 1
        omega
      rw [heq]
      exact tsum_survival_step b (summable_normalizedTail hm hh hp.1 hp.2 r).1
        (normalizedTail_nonneg hm hh hp.1 hp.2 r)
        (fun u => summable_jumpMass hm hh hp.1 hp.2 (r + u))
        (fun u => jumpMass_nonneg hm hh hp.1 hp.2 (r + u))
        (fun u => (jumpMass_tsum hm hh hp.1 hp.2 (r + u)).le) t

private lemma skipFreeSurvival_le_of_jump_bound (b : ℕ → ℕ → ℝ) (hb : ∀ u, Summable (b u))
    (hb₀ : ∀ u i, 0 ≤ b u i) (hbmass : ∀ u, ∑' i, b u i ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (t j : ℕ) (hj : j < t) (hδb : ∀ u < t, 1 - b u 0 ≤ δ) :
    skipFreeSurvival b t j ≤ δ * (j + 1 : ℝ) := by
  induction t generalizing b j with
  | zero => omega
  | succ t ih =>
      have hstep := skipFreeSurvival_step_le b (hb 0) hb₀ (hbmass 0) (t := t) (j := j)
        (skipFreeSurvival_le_one _ (fun u => hb (u + 1))
          (fun u i => hb₀ (u + 1) i) (fun u => hbmass (u + 1)) t)
      have hz := hδb 0 (Nat.zero_lt_succ t)
      cases j with
      | zero =>
          exact (by simpa using hstep : skipFreeSurvival b (t + 1) 0 ≤ 1 - b 0 0).trans
            (by simpa using hz)
      | succ j =>
          have hrec := ih (fun u => b (u + 1)) (fun u => hb (u + 1)) (fun u i => hb₀ (u + 1) i)
            (fun u => hbmass (u + 1)) j (by omega) (fun u hu => hδb (u + 1) (by omega))
          have hzero : b 0 0 ≤ 1 := by
            have h := (hb 0).tsum_eq_zero_add
            have ht : 0 ≤ ∑' i, b 0 (i + 1) := tsum_nonneg fun i => hb₀ 0 (i + 1)
            linarith [hbmass 0]
          have hmul := mul_le_mul_of_nonneg_left hrec (hb₀ 0 0)
          have hcoef := mul_le_mul_of_nonneg_right hzero (show 0 ≤ δ * (j + 1 : ℝ) by positivity)
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, Nat.cast_succ, one_mul] at *
          linarith

/-- The mass surviving the second half of a time block is bounded by the earlier first moment. -/
theorem half_block_survival {m : ℕ} {Y : PMF ℕ}
    (hh : StandingHyp m Y) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ i, n / 2 ≤ i → i < n → g m Y p i - 1 ≤ A / (i + 1 : ℝ)) :
    killedMass hh.two_le Y p n ≤
      (2 * max 1 ((m : ℝ) * A) / (n + 1 : ℝ)) * killedFirstMoment hh.two_le Y p (n / 2) := by
  let r := n / 2
  let t := n - r
  let D := 2 * max 1 ((m : ℝ) * A) / (n + 1 : ℝ)
  let b (u : ℕ) := jumpMass hh.two_le Y p (r + u)
  have hn : r + t = n := by dsimp [r, t]; omega
  have hD : 0 ≤ D := div_nonneg (mul_nonneg zero_le_two (zero_le_one.trans (le_max_left ..))) (by positivity)
  have hb (u : ℕ) := summable_jumpMass hh.two_le hh hp.1 hp.2 (r + u)
  have hb₀ (u i : ℕ) := jumpMass_nonneg hh.two_le hh hp.1 hp.2 (r + u) i
  have hbmass (u : ℕ) := (jumpMass_tsum hh.two_le hh hp.1 hp.2 (r + u)).le
  have hpositive (u : ℕ) (hu : u < t) : 1 - b u 0 ≤ D := by
    have hi : r + u < n := by omega
    have hscale : (n + 1 : ℝ) ≤ 2 * (↑(r + u) + 1) := by
      exact_mod_cast (show n + 1 ≤ 2 * (r + u + 1) by dsimp [r]; omega)
    calc
      _ ≤ (m : ℝ) * (g m Y p (r + u) - 1) := one_sub_jumpMass_zero_le hh.two_le hh hp.1 hp.2 _
      _ ≤ (m : ℝ) * (A / (↑(r + u) + 1)) :=
        mul_le_mul_of_nonneg_left (h _ (Nat.le_add_right ..) hi) (Nat.cast_nonneg _)
      _ ≤ D := by
        rw [← mul_div_assoc]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        calc
          _ ≤ ((m : ℝ) * A) * (2 * (↑(r + u) + 1)) :=
            mul_le_mul_of_nonneg_left hscale (mul_nonneg (Nat.cast_nonneg _) hA)
          _ ≤ _ := by
            rw [← mul_assoc, mul_comm ((m : ℝ) * A) 2]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_max_right 1 ((m : ℝ) * A)) zero_le_two) (by positivity)
  have hS (j : ℕ) : skipFreeSurvival b t j ≤ D * ((j + 1 : ℕ) : ℝ) := by
    by_cases hj : j < t
    · simpa only [Nat.cast_add, Nat.cast_one] using
        skipFreeSurvival_le_of_jump_bound b hb hb₀ hbmass hD t j hj hpositive
    · have hsize : (n + 1 : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show n + 1 ≤ 2 * (j + 1) by dsimp [r, t] at hj; omega)
      apply (skipFreeSurvival_le_one b hb hb₀ hbmass t j).trans
      dsimp [D]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < (n + 1 : ℝ)), one_mul]
      exact hsize.trans (by
        have H : 1 ≤ max 1 ((m : ℝ) * A) := le_max_left ..
        nlinarith [mul_nonneg (sub_nonneg.mpr H) (show 0 ≤ ((j + 1 : ℕ) : ℝ) by positivity)])
  rw [show killedMass hh.two_le Y p n = killedMass hh.two_le Y p (r + t) by rw [hn],
    killedMass_eq_survival hh.two_le hh hp]
  change (∑' j, normalizedTail hh.two_le Y p r j * skipFreeSurvival b t j) ≤
    D * killedFirstMoment hh.two_le Y p r
  rw [killedFirstMoment, ← tsum_mul_left]
  have hν := (summable_normalizedTail hh.two_le hh hp.1 hp.2 r)
  have hs : Summable fun j => normalizedTail hh.two_le Y p r j * skipFreeSurvival b t j :=
    Summable.of_nonneg_of_le
      (fun j => mul_nonneg (normalizedTail_nonneg hh.two_le hh hp.1 hp.2 r j)
        (skipFreeSurvival_nonneg b hb₀ t j))
      (fun j => mul_le_of_le_one_right (normalizedTail_nonneg hh.two_le hh hp.1 hp.2 r j)
        (skipFreeSurvival_le_one b hb hb₀ hbmass t j)) hν.1
  refine hs.tsum_le_tsum (fun j => ?_) (hν.2.mul_left D)
  calc
    _ ≤ normalizedTail hh.two_le Y p r j * (D * ((j + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (hS j) (normalizedTail_nonneg hh.two_le hh hp.1 hp.2 r j)
    _ = _ := by ring

/-- The generating function is nondecreasing in the mixing parameter. -/
theorem parameter_g_mono {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) (hle : p ≤ q)
    (n : ℕ) : g m Y p n ≤ g m Y q n := by
  obtain ⟨hps, hpe⟩ := g_tail_series hh hp n
  obtain ⟨hqs, hqe⟩ := g_tail_series hh hq n
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast hh.two_le
  suffices g m Y p n - 1 ≤ g m Y q n - 1 by linarith
  rw [hpe, hqe]
  exact hps.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left
    (parameter_stochastic_order hh.two_le Y hp hq hle n (k + 1))
    (mul_nonneg (div_nonneg (by linarith : 0 ≤ (m : ℝ) - 1) (Nat.cast_nonneg m))
      (pow_nonneg (Nat.cast_nonneg m) _))) hqs

/-- The product of tilted generating functions is nondecreasing in the parameter. -/
theorem parameter_tiltedPi_mono {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) (hle : p ≤ q)
    (n : ℕ) : tiltedPi m Y p n ≤ tiltedPi m Y q n := by
  unfold tiltedPi
  exact Finset.prod_le_prod₀ (fun j _ => pow_nonneg (g_pos hh hp.1 hp.2 j).le _)
    (fun j _ => pow_le_pow_left₀ (g_pos hh hp.1 hp.2 j).le (parameter_g_mono hh hp hq hle j) _)

private lemma abs_log_sub_le_abs_sub {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| := by
  wlog h : y ≤ x generalizing x y with H
  · rw [abs_sub_comm (Real.log x), abs_sub_comm x]
    exact H hy hx (le_of_not_ge h)
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hy₀ : 0 < y := zero_lt_one.trans_le hy
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy₀ h)), abs_of_nonneg (sub_nonneg.mpr h),
    ← Real.log_div hx₀.ne' hy₀.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hx₀ hy₀)).trans ?_
  have heq : x / y - 1 = (x - y) / y := by field_simp
  rw [heq, div_le_iff₀ hy₀]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy)]

private lemma log_tiltedPi {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    Real.log (tiltedPi m Y p n) = ((m : ℝ) - 1) *
      ∑ j ∈ Finset.range n, Real.log (g m Y p j) := by
  have hm : 1 ≤ m := le_trans (by decide) hh.two_le
  unfold tiltedPi
  rw [Real.log_prod (fun j _ => pow_ne_zero _ (g_pos hh hp.1 hp.2 j).ne'), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Real.log_pow, Nat.cast_sub hm, Nat.cast_one]

private lemma log_tiltedPi_ratio_le {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) (n : ℕ)
    {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ j < n, |g m Y p j - g m Y q j| ≤ L * (j + 1 : ℝ)) :
    |Real.log (tiltedPi m Y p n / tiltedPi m Y q n)| ≤
      ((m : ℝ) - 1) * L * (n + 1 : ℝ) ^ 2 := by
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast hh.two_le
  have hβ : 0 ≤ (m : ℝ) - 1 := by linarith
  rw [Real.log_div (tiltedPi_pos_of_standing hh hp.1 hp.2 n).ne'
    (tiltedPi_pos_of_standing hh hq.1 hq.2 n).ne', log_tiltedPi hh hp, log_tiltedPi hh hq,
    ← mul_sub, abs_mul, abs_of_nonneg hβ, ← Finset.sum_sub_distrib, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hβ
  calc
    _ ≤ ∑ j ∈ Finset.range n, |Real.log (g m Y p j) - Real.log (g m Y q j)| :=
      Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _ ∈ Finset.range n, L * (n + 1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      refine (abs_log_sub_le_abs_sub (one_le_g hh hp.1 hp.2 j) (one_le_g hh hq.1 hq.2 j)).trans
        ((h j hj').trans ?_)
      gcongr
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hnn : 0 ≤ L * (n + 1 : ℝ) := by positivity
      nlinarith

private lemma killedFirstMoment_mono_sign {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) {r n : ℕ} (hrn : r ≤ n) :
    (criticalParameter m Y ≤ p → killedFirstMoment hh.two_le Y p r ≤ killedFirstMoment hh.two_le Y p n) ∧
    (p ≤ criticalParameter m Y → killedFirstMoment hh.two_le Y p n ≤ killedFirstMoment hh.two_le Y p r) := by
  have hpc := criticalParameter_pos hh
  have hstep (i : ℕ) :=
    killedFirstMoment_succ hh.two_le hh hp.1 hp.2 i
      (summable_normalizedTail hh.two_le hh hp.1 hp.2 i).1
      (summable_normalizedTail hh.two_le hh hp.1 hp.2 i).2
  have hplus (hp' : criticalParameter m Y ≤ p) (i : ℕ) : 0 ≤ d m Y p i := by
    rw [d_eq_criticalParameter_mul_tiltedPi hh hp.1 hp.2]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hp') (tiltedPi_pos_of_standing hh hp.1 hp.2 i).le) hpc.le
  have hminus (hp' : p ≤ criticalParameter m Y) (i : ℕ) : d m Y p i ≤ 0 := by
    rw [d_eq_criticalParameter_mul_tiltedPi hh hp.1 hp.2]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp') (tiltedPi_pos_of_standing hh hp.1 hp.2 i).le) hpc.le
  constructor <;> intro hp'
  · refine monotone_nat_of_le_succ (fun i => ?_) hrn
    rw [hstep i]
    exact le_add_of_nonneg_right (mul_nonneg (div_nonneg (hplus hp' i) (g_pos hh hp.1 hp.2 i).le)
      (killedMass_nonneg hh.two_le hh hp.1 hp.2 i))
  · refine antitone_nat_of_succ_le (fun i => ?_) hrn
    rw [hstep i]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (hminus hp' i) (g_pos hh hp.1 hp.2 i).le)
      (killedMass_nonneg hh.two_le hh hp.1 hp.2 i))

private lemma pc_mem_Icc {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y) :
    criticalParameter m Y ∈ Icc (0 : ℝ) 1 :=
  ⟨(criticalParameter_pos hh).le, hh.criticalParameter_lt_one.le⟩

/-- Above criticality, the generating function matches its critical value throughout the window. -/
theorem upper_side_window_bootstrap {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {A B C η : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hg : ∀ j, g m Y (criticalParameter m Y) j - 1 ≤ A / (j + 1 : ℝ))
    (hpi : ∀ j, tiltedPi m Y (criticalParameter m Y) j ≤ B * (j + 1 : ℝ) ^ 2)
    (hC : 2 * max 1 ((m : ℝ) * (2 * A)) * (Real.exp 1 * B) /
      (((m : ℝ) - 1) * criticalParameter m Y) ≤ C)
    (hη₁ : ((m : ℝ) - 1) * C * η ≤ 1) (hη₂ : C * η ≤ A)
    (n : ℕ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hp' : criticalParameter m Y ≤ p)
    (hwin : (p - criticalParameter m Y) * (n + 1 : ℝ) ^ 2 ≤ η) :
    g m Y p n - g m Y (criticalParameter m Y) n ≤ C * (p - criticalParameter m Y) * (n + 1 : ℝ) := by
  let pc := criticalParameter m Y
  let D := 2 * max 1 ((m : ℝ) * (2 * A))
  have hpc := criticalParameter_pos hh
  have hpc' := pc_mem_Icc hh
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast hh.two_le
  have hβ : 0 < (m : ℝ) - 1 := by linarith
  have hD : 0 < D := mul_pos zero_lt_two (zero_lt_one.trans_le (le_max_left ..))
  have hC₀ : 0 ≤ C :=
    (div_pos (mul_pos hD (mul_pos (Real.exp_pos 1) hB)) (mul_pos hβ hpc)).le.trans hC
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    have hscale (q : ℝ) (hq : q ∈ Icc pc p) (j : ℕ) (hj : j ≤ n) :
        (q - pc) * (j + 1 : ℝ) ^ 2 ≤ η := by
      refine le_trans ?_ hwin
      have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
      have hq₀ : 0 ≤ q - pc := sub_nonneg.mpr hq.1
      have hqp : q - pc ≤ p - pc := sub_le_sub_right hq.2 pc
      gcongr
    have hearly (q : ℝ) (hq : q ∈ Icc pc p) (j : ℕ) (hj : j < n) :
        |g m Y q j - g m Y pc j| ≤ C * (q - pc) * (j + 1 : ℝ) := by
      have hq' : q ∈ Icc (0 : ℝ) 1 := ⟨hpc'.1.trans hq.1, hq.2.trans hp.2⟩
      rw [abs_of_nonneg (sub_nonneg.mpr (parameter_g_mono hh hpc' hq' hq.1 j))]
      exact ih j hj hq' hq.1 (hscale q hq j hj.le)
    have hlog := log_tiltedPi_ratio_le hh hp hpc' n
      (mul_nonneg hC₀ (sub_nonneg.mpr hp')) (fun j hj => hearly p ⟨hp', le_rfl⟩ j hj)
    have hpibound : tiltedPi m Y p n ≤ (Real.exp 1 * B) * (n + 1 : ℝ) ^ 2 := by
      have hratio : tiltedPi m Y p n / tiltedPi m Y pc n ≤ Real.exp 1 := by
        rw [← Real.log_le_iff_le_exp (div_pos (tiltedPi_pos_of_standing hh hp.1 hp.2 n)
          (tiltedPi_pos_of_standing hh hpc'.1 hpc'.2 n))]
        apply (le_abs_self _).trans (hlog.trans ?_)
        calc
          _ = (((m : ℝ) - 1) * C) * ((p - pc) * (n + 1 : ℝ) ^ 2) := by ring
          _ ≤ _ := (mul_le_mul_of_nonneg_left hwin (mul_nonneg hβ.le hC₀)).trans hη₁
      have H := (div_le_iff₀ (tiltedPi_pos_of_standing hh hpc'.1 hpc'.2 n)).mp hratio
      exact H.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hpi n) (Real.exp_pos 1).le)
    have hmass (q : ℝ) (hq : q ∈ Icc pc p) :
        killedMass hh.two_le Y q n ≤ (D / (n + 1 : ℝ)) * killedFirstMoment hh.two_le Y q n := by
      have hq' : q ∈ Icc (0 : ℝ) 1 := ⟨hpc'.1.trans hq.1, hq.2.trans hp.2⟩
      have hsmall (j : ℕ) (hj : j < n) : g m Y q j - 1 ≤ (2 * A) / (j + 1 : ℝ) := by
        have hdiff := (le_abs_self _).trans (hearly q hq j hj)
        have hbound : C * (q - pc) * (j + 1 : ℝ) ≤ A / (j + 1 : ℝ) := by
          apply (le_div_iff₀ (by positivity)).2
          rw [show C * (q - pc) * (j + 1 : ℝ) * (j + 1 : ℝ) =
            C * ((q - pc) * (j + 1 : ℝ) ^ 2) by ring]
          exact (mul_le_mul_of_nonneg_left (hscale q hq j hj.le) hC₀).trans hη₂
        have hg' := hg j
        rw [mul_div_assoc]
        linarith
      refine (half_block_survival hh hq' n (by positivity) (fun j _ hj => hsmall j hj)).trans ?_
      exact mul_le_mul_of_nonneg_left
        ((killedFirstMoment_mono_sign hh hq' (Nat.div_le_self n 2)).1 hq.1)
        (div_nonneg hD.le (by positivity))
    have H := g_sub_le_of_killedMass_le hh hpc' hp hp' n hmass
    rw [d_critical_eq_zero hh, sub_zero, d_eq_criticalParameter_mul_tiltedPi hh hp.1 hp.2] at H
    refine H.trans ?_
    calc
      _ ≤ (D / (n + 1 : ℝ)) / ((m : ℝ) - 1) *
          (((p - pc) * ((Real.exp 1 * B) * (n + 1 : ℝ) ^ 2)) / pc) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpibound (sub_nonneg.mpr hp')) hpc.le
      _ = (D * (Real.exp 1 * B) / (((m : ℝ) - 1) * pc)) * (p - pc) * (n + 1 : ℝ) := by
        field_simp [hβ.ne', hpc.ne', (show (n + 1 : ℝ) ≠ 0 by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC (sub_nonneg.mpr hp')) (by positivity)

private lemma lower_side_mass_bounds {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hg : ∀ j, g m Y (criticalParameter m Y) j - 1 ≤ A / (j + 1 : ℝ))
    (hpi : ∀ j, tiltedPi m Y (criticalParameter m Y) j ≤ B * (j + 1 : ℝ) ^ 2)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hp' : p ≤ criticalParameter m Y) (n : ℕ) :
    let D := 2 * max 1 ((m : ℝ) * A)
    let L := D * (B / criticalParameter m Y)
    let M₀ := killedFirstMoment hh.two_le Y p 0
    killedMass hh.two_le Y p n ≤ (D / (n + 1 : ℝ)) * M₀ ∧
      M₀ - L * (criticalParameter m Y - p) * (n + 1 : ℝ) ^ 2 * M₀ ≤
        killedFirstMoment hh.two_le Y p n := by
  let pc := criticalParameter m Y
  let D := 2 * max 1 ((m : ℝ) * A)
  let L := D * (B / pc)
  let M₀ := killedFirstMoment hh.two_le Y p 0
  have hpc := criticalParameter_pos hh
  have hpc' := pc_mem_Icc hh
  have hD : 0 ≤ D := mul_nonneg zero_le_two (zero_le_one.trans (le_max_left ..))
  have hL : 0 ≤ L := mul_nonneg hD (div_nonneg hB hpc.le)
  have hM : 0 ≤ M₀ := killedFirstMoment_nonneg hh.two_le hh hp.1 hp.2 0
  have hmass (j : ℕ) : killedMass hh.two_le Y p j ≤ (D / (j + 1 : ℝ)) * M₀ := by
    refine (half_block_survival hh hp j hA (fun i _ _ => ?_)).trans ?_
    · exact (sub_le_sub_right (parameter_g_mono hh hp hpc' hp' i) 1).trans (hg i)
    · exact mul_le_mul_of_nonneg_left
        ((killedFirstMoment_mono_sign hh hp (Nat.zero_le (j / 2))).2 hp')
        (div_nonneg hD (by positivity))
  refine ⟨hmass n, ?_⟩
  have hfall (j : ℕ) :
      killedFirstMoment hh.two_le Y p j - killedFirstMoment hh.two_le Y p (j + 1) ≤
        L * (pc - p) * (j + 1 : ℝ) * M₀ := by
    have hpi' : tiltedPi m Y p j ≤ B * (j + 1 : ℝ) ^ 2 :=
      (parameter_tiltedPi_mono hh hp hpc' hp' j).trans (hpi j)
    have hd : -d m Y p j = ((pc - p) * tiltedPi m Y p j) / pc := by
      rw [d_eq_criticalParameter_mul_tiltedPi hh hp.1 hp.2]
      ring
    have hd₀ : 0 ≤ -d m Y p j := by
      rw [hd]
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hp')
        (tiltedPi_pos_of_standing hh hp.1 hp.2 j).le) hpc.le
    have hdefect : (-d m Y p j) / g m Y p j ≤ (B / pc) * (pc - p) * (j + 1 : ℝ) ^ 2 := by
      calc
        _ ≤ -d m Y p j := div_le_self hd₀ (one_le_g hh hp.1 hp.2 j)
        _ ≤ ((pc - p) * (B * (j + 1 : ℝ) ^ 2)) / pc := by
          rw [hd]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpi' (sub_nonneg.mpr hp')) hpc.le
        _ = _ := by ring
    rw [killedFirstMoment_succ hh.two_le hh hp.1 hp.2 j
      (summable_normalizedTail hh.two_le hh hp.1 hp.2 j).1
      (summable_normalizedTail hh.two_le hh hp.1 hp.2 j).2]
    calc
      _ = ((-d m Y p j) / g m Y p j) * killedMass hh.two_le Y p j := by ring
      _ ≤ ((B / pc) * (pc - p) * (j + 1 : ℝ) ^ 2) * ((D / (j + 1 : ℝ)) * M₀) := by
        apply mul_le_mul hdefect (hmass j)
        · exact killedMass_nonneg hh.two_le hh hp.1 hp.2 j
        · exact mul_nonneg (mul_nonneg (div_nonneg hB hpc.le) (sub_nonneg.mpr hp')) (sq_nonneg _)
      _ = _ := by
        dsimp [L]
        field_simp [(show (j + 1 : ℝ) ≠ 0 by positivity)]
  induction n with
  | zero =>
      exact sub_le_self _ (mul_nonneg
        (mul_nonneg (mul_nonneg hL (sub_nonneg.mpr hp')) (sq_nonneg _)) hM)
  | succ j ih =>
      have hgap : (j + 1 : ℝ) ^ 2 + (j + 1 : ℝ) ≤ ((j + 1 : ℕ) + 1 : ℝ) ^ 2 := by
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have H := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hgap (mul_nonneg hL (sub_nonneg.mpr hp'))) hM
      linarith [hfall j]

/-- Below criticality, the generating function matches its critical value throughout the window. -/
theorem lower_side_window_bootstrap {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {A B C η : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hg : ∀ j, g m Y (criticalParameter m Y) j - 1 ≤ A / (j + 1 : ℝ))
    (hpi : ∀ j, tiltedPi m Y (criticalParameter m Y) j ≤ B * (j + 1 : ℝ) ^ 2)
    (hC : 2 * (2 * max 1 ((m : ℝ) * A)) * B /
      (((m : ℝ) - 1) * criticalParameter m Y) ≤ C)
    (hη : (2 * max 1 ((m : ℝ) * A) * (B / criticalParameter m Y)) * η ≤ 1 / 2)
    (n : ℕ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hp' : p ≤ criticalParameter m Y)
    (hwin : (criticalParameter m Y - p) * (n + 1 : ℝ) ^ 2 ≤ η) :
    g m Y (criticalParameter m Y) n - g m Y p n ≤ C * (criticalParameter m Y - p) * (n + 1 : ℝ) := by
  let pc := criticalParameter m Y
  let D := 2 * max 1 ((m : ℝ) * A)
  let L := D * (B / pc)
  have hpc := criticalParameter_pos hh
  have hpc' := pc_mem_Icc hh
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast hh.two_le
  have hβ : 0 < (m : ℝ) - 1 := by linarith
  have hD : 0 ≤ D := mul_nonneg zero_le_two (zero_le_one.trans (le_max_left ..))
  have hL : 0 ≤ L := mul_nonneg hD (div_nonneg hB hpc.le)
  have hmass (q : ℝ) (hq : q ∈ Icc p pc) :
      killedMass hh.two_le Y q n ≤ (2 * D / (n + 1 : ℝ)) * killedFirstMoment hh.two_le Y q n := by
    have hq' : q ∈ Icc (0 : ℝ) 1 := ⟨hp.1.trans hq.1, hq.2.trans hpc'.2⟩
    obtain ⟨hv, hM⟩ := lower_side_mass_bounds hh hA hB hg hpi hq' hq.2 n
    let M₀ := killedFirstMoment hh.two_le Y q 0
    have hM₀ : 0 ≤ M₀ := killedFirstMoment_nonneg hh.two_le hh hq'.1 hq'.2 0
    have hsmall : L * (pc - q) * (n + 1 : ℝ) ^ 2 ≤ 1 / 2 := by
      rw [mul_assoc]
      apply le_trans _ hη
      apply mul_le_mul_of_nonneg_left _ hL
      exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hq.1 pc) (sq_nonneg _)).trans hwin
    have hhalf : M₀ ≤ 2 * killedFirstMoment hh.two_le Y q n := by
      have H := mul_le_mul_of_nonneg_right hsmall hM₀
      linarith
    refine hv.trans ?_
    calc
      (D / (n + 1 : ℝ)) * M₀ ≤ (D / (n + 1 : ℝ)) * (2 * killedFirstMoment hh.two_le Y q n) :=
        mul_le_mul_of_nonneg_left hhalf (div_nonneg hD (by positivity))
      _ = _ := by ring
  have H := g_sub_le_of_killedMass_le hh hp hpc' hp' n hmass
  rw [d_critical_eq_zero hh, d_eq_criticalParameter_mul_tiltedPi hh hp.1 hp.2] at H
  have heq : 0 - (p - pc) * tiltedPi m Y p n / pc = (pc - p) * tiltedPi m Y p n / pc := by ring
  change g m Y pc n - g m Y p n ≤ (2 * D / (n + 1 : ℝ)) / ((m : ℝ) - 1) *
    (0 - (p - pc) * tiltedPi m Y p n / pc) at H
  rw [heq] at H
  refine H.trans ?_
  calc
    _ ≤ (2 * D / (n + 1 : ℝ)) / ((m : ℝ) - 1) *
        (((pc - p) * (B * (n + 1 : ℝ) ^ 2)) / pc) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_right _ hpc.le
      exact mul_le_mul_of_nonneg_left ((parameter_tiltedPi_mono hh hp hpc' hp' n).trans (hpi n))
        (sub_nonneg.mpr hp')
    _ = (2 * D * B / (((m : ℝ) - 1) * pc)) * (pc - p) * (n + 1 : ℝ) := by
      field_simp [hβ.ne', hpc.ne', (show (n + 1 : ℝ) ≠ 0 by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (sub_nonneg.mpr hp')) (by positivity)

/-- Bounds on the generating function, product, and defect in a common two-sided window. -/
theorem window_basic_matching {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y) :
    ∃ η L U C : ℝ, 0 < η ∧ 0 < L ∧ 0 < U ∧ 1 ≤ C ∧
      ∀ (p : ℝ) (n : ℕ), p ∈ Icc (0 : ℝ) 1 →
        |p - criticalParameter m Y| * (n + 1 : ℝ) ^ 2 ≤ η →
        |g m Y p n - g m Y (criticalParameter m Y) n| ≤ C * |p - criticalParameter m Y| * (n + 1 : ℝ) ∧
        |Real.log (tiltedPi m Y p n / tiltedPi m Y (criticalParameter m Y) n)| ≤
          C * |p - criticalParameter m Y| * (n + 1 : ℝ) ^ 2 ∧
        L * (n + 1 : ℝ) ^ 2 ≤ tiltedPi m Y p n ∧ tiltedPi m Y p n ≤ U * (n + 1 : ℝ) ^ 2 ∧
        |d m Y p n| ≤ C * |p - criticalParameter m Y| * (n + 1 : ℝ) ^ 2 ∧
        |d m Y p n| ≤ 1 ∧ g m Y p n - 1 ≤ C / (n + 1 : ℝ) := by
  obtain ⟨a, A, b, B, _, hA, hb, hB, H⟩ := critical_coarse_bounds hh
  let pc := criticalParameter m Y
  let β : ℝ := (m : ℝ) - 1
  let D := 2 * max 1 ((m : ℝ) * A)
  let D' := 2 * max 1 ((m : ℝ) * (2 * A))
  let U := Real.exp 1 * B
  let L := Real.exp (-1) * b
  let C₀ := max 1 (max (D' * U / (β * pc)) (2 * D * B / (β * pc)))
  let C := max C₀ (max (β * C₀) (max (U / pc) (2 * A)))
  let T := D * (B / pc)
  let η := min (A / C) (min (1 / C) (1 / (2 * (T + 1))))
  have hpc := criticalParameter_pos hh
  have hpc' := pc_mem_Icc hh
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast hh.two_le
  have hβ : 0 < β := by dsimp [β]; linarith
  have hD : 0 ≤ D := mul_nonneg zero_le_two (zero_le_one.trans (le_max_left ..))
  have hT : 0 ≤ T := mul_nonneg hD (div_nonneg hB.le hpc.le)
  have hU : 0 < U := mul_pos (Real.exp_pos _) hB
  have hL : 0 < L := mul_pos (Real.exp_pos _) hb
  have hC₀ : 1 ≤ C₀ := le_max_left ..
  have hC : 1 ≤ C := hC₀.trans (le_max_left ..)
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hη : 0 < η := lt_min (div_pos hA hCpos)
    (lt_min (div_pos zero_lt_one hCpos) (div_pos zero_lt_one (by positivity)))
  have hηA : C * η ≤ A := by
    rw [mul_comm]
    exact (le_div_iff₀ hCpos).1 (min_le_left ..)
  have hηC : C * η ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hCpos).1 ((min_le_right ..).trans (min_le_left ..))
  have hηT : T * η ≤ 1 / 2 := by
    have Hη : η ≤ 1 / (2 * (T + 1)) := (min_le_right ..).trans (min_le_right ..)
    have Hmul := (le_div_iff₀ (by positivity : 0 < 2 * (T + 1))).1 Hη
    nlinarith
  have hCβ : β * C₀ ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hC₀C : C₀ ≤ C := le_max_left ..
  have hCU : U / pc ≤ C := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hCA : 2 * A ≤ C := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hg (j : ℕ) := (H j).2.1
  have hpi (j : ℕ) := (H j).2.2.2
  have hmatch (p : ℝ) (n : ℕ) (hp : p ∈ Icc (0 : ℝ) 1)
      (hw : |p - pc| * (n + 1 : ℝ) ^ 2 ≤ η) :
      |g m Y p n - g m Y pc n| ≤ C₀ * |p - pc| * (n + 1 : ℝ) := by
    rcases le_total pc p with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h),
        abs_of_nonneg (sub_nonneg.mpr (parameter_g_mono hh hpc' hp h n))]
      rw [abs_of_nonneg (sub_nonneg.mpr h)] at hw
      exact upper_side_window_bootstrap hh hA hB hg hpi
        ((le_max_left ..).trans (le_max_right ..))
        ((mul_le_mul_of_nonneg_right hCβ hη.le).trans hηC)
        ((mul_le_mul_of_nonneg_right hC₀C hη.le).trans hηA) n hp h hw
    · rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos
        (sub_nonpos.mpr (parameter_g_mono hh hp hpc' h n)), neg_sub, neg_sub]
      rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub] at hw
      exact lower_side_window_bootstrap hh hA.le hB.le hg hpi
        ((le_max_right ..).trans (le_max_right ..)) hηT n hp h hw
  refine ⟨η, L, U, C, hη, hL, hU, hC, ?_⟩
  intro p n hp hw
  have hε : 0 ≤ |p - pc| := abs_nonneg _
  have Hmatch := hmatch p n hp hw
  have hscale (j : ℕ) (hj : j ≤ n) :
      |p - pc| * (j + 1 : ℝ) ^ 2 ≤ η := by
    refine le_trans ?_ hw
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
    gcongr
  have hlog := log_tiltedPi_ratio_le hh hp hpc' n
    (mul_nonneg (zero_le_one.trans hC₀) hε) (fun j hj => hmatch p j hp (hscale j hj.le))
  have hlog' : |Real.log (tiltedPi m Y p n / tiltedPi m Y pc n)| ≤
      C * |p - pc| * (n + 1 : ℝ) ^ 2 := by
    refine hlog.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCβ hε) (sq_nonneg _)
  have hlog₁ : |Real.log (tiltedPi m Y p n / tiltedPi m Y pc n)| ≤ 1 :=
    hlog'.trans (by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hw hCpos.le).trans hηC)
  have hπpos := tiltedPi_pos_of_standing hh hp.1 hp.2 n
  have hπcpos := tiltedPi_pos_of_standing hh hpc'.1 hpc'.2 n
  have hlo := Real.exp_le_exp.mpr (abs_le.mp hlog₁).1
  have hhi := Real.exp_le_exp.mpr (abs_le.mp hlog₁).2
  rw [Real.exp_log (div_pos hπpos hπcpos)] at hlo hhi
  have hlow : L * (n + 1 : ℝ) ^ 2 ≤ tiltedPi m Y p n := calc
    _ = Real.exp (-1) * (b * (n + 1 : ℝ) ^ 2) := by dsimp [L]; ring
    _ ≤ Real.exp (-1) * tiltedPi m Y pc n :=
      mul_le_mul_of_nonneg_left (H n).2.2.1 (Real.exp_pos _).le
    _ ≤ _ := (le_div_iff₀ hπcpos).1 hlo
  have hupp : tiltedPi m Y p n ≤ U * (n + 1 : ℝ) ^ 2 := calc
    _ ≤ Real.exp 1 * tiltedPi m Y pc n := (div_le_iff₀ hπcpos).1 hhi
    _ ≤ Real.exp 1 * (B * (n + 1 : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (hpi n) (Real.exp_pos _).le
    _ = _ := by dsimp [U]; ring
  have hd : |d m Y p n| ≤ C * |p - pc| * (n + 1 : ℝ) ^ 2 := by
    rw [d_eq_criticalParameter_mul_tiltedPi hh hp.1 hp.2, abs_div, abs_mul,
      abs_of_pos hπpos, abs_of_pos hpc]
    calc
      _ ≤ |p - pc| * (U * (n + 1 : ℝ) ^ 2) / pc :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hupp hε) hpc.le
      _ = U / pc * |p - pc| * (n + 1 : ℝ) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCU hε) (sq_nonneg _)
  refine ⟨Hmatch.trans (by gcongr), hlog', hlow, hupp, hd, hd.trans ?_, ?_⟩
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hw hCpos.le).trans hηC
  · have hdiff := (le_abs_self _).trans Hmatch
    have Hsmall : C₀ * |p - pc| * (n + 1 : ℝ) ≤ A / (n + 1 : ℝ) := by
      apply (le_div_iff₀ (by positivity)).2
      calc
        _ = C₀ * (|p - pc| * (n + 1 : ℝ) ^ 2) := by ring
        _ ≤ C₀ * η := mul_le_mul_of_nonneg_left hw (zero_le_one.trans hC₀)
        _ ≤ C * η := mul_le_mul_of_nonneg_right hC₀C hη.le
        _ ≤ A := hηA
    have H' : g m Y p n - 1 ≤ (2 * A) / (n + 1 : ℝ) := by
      have hg' := hg n
      rw [mul_div_assoc]
      linarith
    exact H'.trans (div_le_div_of_nonneg_right hCA (by positivity))

private lemma positive_weight_moments {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    let f (j : ℕ) := criticalWeight m (law m Y p n) (j + 1)
    (Summable f ∧ (∑' j, f j) = prob m Y p n 0 + d m Y p n) ∧
    (Summable (fun j => ((j + 1 : ℕ) : ℝ) * f j) ∧
      (∑' j, ((j + 1 : ℕ) : ℝ) * f j) = K m Y p n) ∧
    (Summable (fun j => ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 1) * f j) ∧
      (∑' j, ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 1) * f j) = P m Y p n) := by
  let f := criticalWeight m (law m Y p n)
  let F (k : ℕ) := (k : ℝ) * (k + 1) * f k
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast hh.two_le
  have hf₀ (k : ℕ) (hk : k ≠ 0) : 0 ≤ f k := criticalWeight_nonneg hh.two_le hk
  have h0 := summable_pgf hh hp.1 hp.2 (Nat.cast_nonneg m) le_rfl n
  have h1 : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * prob m Y p n k := by
    simpa using summable_tilted_law_of_le_three hh hp.1 hp.2 (j := 1) (by omega) n
  have h3 := summable_tilted_law_of_le_three hh hp.1 hp.2 (j := 3) le_rfl n
  have hfEq (k : ℕ) : f k =
      ((m : ℝ) - 1) * ((k : ℝ) * (m : ℝ) ^ k * prob m Y p n k) -
      (m : ℝ) ^ k * prob m Y p n k := by
    dsimp [f, criticalWeight, prob]
    ring
  have hf : Summable f := ((h1.mul_left _).sub h0).congr fun k => (hfEq k).symm
  have hft : (∑' k, f k) = d m Y p n := by
    simp_rw [hfEq]
    rw [(h1.mul_left ((m : ℝ) - 1)).tsum_sub h0, tsum_mul_left]
    rfl
  have hF : Summable F := by
    refine Summable.of_nonneg_of_le (g := F) ?_ ?_ (h3.mul_left (2 * (m : ℝ)))
    · intro k
      cases k with
      | zero => simp [F]
      | succ k => exact mul_nonneg (by positivity) (hf₀ _ (Nat.succ_ne_zero _))
    · intro k
      cases k with
      | zero => simp [F]
      | succ k =>
        have hk : 1 ≤ ((k + 1 : ℕ) : ℝ) := by simp
        have hfirst : (((k + 1 : ℕ) : ℝ) + 1) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by linarith
        have hsecond : ((m : ℝ) - 1) * ((k + 1 : ℕ) : ℝ) - 1 ≤ (m : ℝ) * ((k + 1 : ℕ) : ℝ) := by linarith
        have hmul : ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) *
            (((m : ℝ) - 1) * ((k + 1 : ℕ) : ℝ) - 1) ≤
            ((k + 1 : ℕ) : ℝ) * (2 * ((k + 1 : ℕ) : ℝ)) * ((m : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hfirst (by positivity)) hsecond
          · have hprod := mul_le_mul_of_nonneg_left hk (show 0 ≤ (m : ℝ) - 1 by linarith)
            linarith
          · positivity
        dsimp [F, f, criticalWeight, prob]
        convert mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hmul (pow_nonneg (Nat.cast_nonneg m) (k + 1)))
          (prob_nonneg m Y p n (k + 1)) using 1 <;> simp only [prob] <;> ring
  have hK : Summable fun k : ℕ => (k : ℝ) * f k := by
    refine Summable.of_nonneg_of_le ?_ ?_ hF
    · intro k
      cases k with
      | zero => simp
      | succ k => exact mul_nonneg (Nat.cast_nonneg _) (hf₀ _ (Nat.succ_ne_zero _))
    · intro k
      cases k with
      | zero => simp [F]
      | succ k =>
        exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) (k + 1)])
          (hf₀ _ (Nat.succ_ne_zero _))
  refine ⟨⟨(summable_nat_add_iff 1).mpr hf, ?_⟩,
    ⟨(summable_nat_add_iff 1).mpr hK, ?_⟩, ⟨(summable_nat_add_iff 1).mpr hF, ?_⟩⟩
  · have H := hf.tsum_eq_zero_add
    have hzero : f 0 = -prob m Y p n 0 := criticalWeight_zero _ _
    rw [hft, hzero] at H
    linarith
  · have H := hK.tsum_eq_zero_add
    simp only [Nat.cast_zero, zero_mul, zero_add] at H
    rw [← H]
    unfold K
    apply tsum_congr
    intro k
    dsimp [f, criticalWeight, prob]
    ring
  · have H := hF.tsum_eq_zero_add
    have hzero : F 0 = 0 := by simp [F]
    rw [hzero, zero_add] at H
    rw [← H, P]
    apply tsum_congr
    intro k
    simp only [F, f, criticalWeight, prob]
    ring

/-- Cauchy–Schwarz for the positive weights in the quadratic and cubic moments. -/
theorem K_sq_le_defect_mul_P {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    0 ≤ K m Y p n ∧ 0 ≤ P m Y p n ∧
      K m Y p n ^ 2 ≤ (prob m Y p n 0 + d m Y p n) * P m Y p n := by
  let f (j : ℕ) := criticalWeight m (law m Y p n) (j + 1)
  let a (j : ℕ) := ((j + 1 : ℕ) : ℝ) * f j
  let b (j : ℕ) := ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 1) * f j
  obtain ⟨⟨hf, hfeq⟩, ⟨ha, haeq⟩, ⟨hb, hbeq⟩⟩ := positive_weight_moments hh hp n
  have hf₀ (j : ℕ) : 0 ≤ f j := criticalWeight_nonneg hh.two_le (Nat.succ_ne_zero j)
  have ha₀ (j : ℕ) : 0 ≤ a j := mul_nonneg (by positivity) (hf₀ j)
  have hb₀ (j : ℕ) : 0 ≤ b j := mul_nonneg (by positivity) (hf₀ j)
  change (∑' j, f j) = prob m Y p n 0 + d m Y p n at hfeq
  change (∑' j, a j) = K m Y p n at haeq
  change (∑' j, b j) = P m Y p n at hbeq
  rw [← hfeq, ← haeq, ← hbeq]
  refine ⟨tsum_nonneg ha₀, tsum_nonneg hb₀, ?_⟩
  apply le_of_tendsto (ha.hasSum.tendsto_sum_nat.pow 2)
  filter_upwards [] with N
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range N)
    (fun j _ => hf₀ j) (fun j _ => hb₀ j) (r := a) (fun j _ => by
      dsimp [a, b]
      nlinarith [mul_nonneg (show 0 ≤ ((j + 1 : ℕ) : ℝ) by positivity) (sq_nonneg (f j))])
  exact hcs.trans (mul_le_mul (hf.sum_le_tsum _ (fun j _ => hf₀ j))
    (hb.sum_le_tsum _ (fun j _ => hb₀ j)) (Finset.sum_nonneg (fun j _ => hb₀ j)) (tsum_nonneg hf₀))

/-- The cubic mass normalized by the product has the increment in the manuscript. -/
theorem cubic_ratio_increment {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    let D := (p - criticalParameter m Y) / criticalParameter m Y
    let G := g m Y p n
    let dₙ := d m Y p n
    P m Y p (n + 1) / tiltedPi m Y p (n + 1) - P m Y p n / tiltedPi m Y p n =
      3 * D * (K m Y p n / G) + (((m : ℝ) - 2) / ((m : ℝ) - 1)) * D *
        (dₙ / G + (dₙ / G) ^ 2) := by
  have hG := (g_pos hh hp.1 hp.2 n).ne'
  have hPi := (tiltedPi_pos_of_standing hh hp.1 hp.2 n).ne'
  have hpc := (criticalParameter_pos hh).ne'
  have htwo := hh.two_le
  have hd := d_eq_criticalParameter_mul_tiltedPi hh hp.1 hp.2 n
  dsimp only
  rw [tiltedPi_succ]
  by_cases hm : m = 2
  · subst m
    rw [P_succ_two hh hp.1 hp.2, hd]
    norm_num
    field_simp [hG, hPi, hpc]
    ring
  · have hm₃ : 3 ≤ m := by omega
    rw [P_succ_of_three_le hh hm₃ hp.1 hp.2]
    rw [show m - 1 = (m - 3) + 2 by omega, show m - 2 = (m - 3) + 1 by omega,
      pow_add, pow_succ, hd]
    have hβ : (m : ℝ) - 1 ≠ 0 := by
      have hmr : (3 : ℝ) ≤ m := by exact_mod_cast hm₃
      linarith
    field_simp [hG, hPi, hpc, hβ]
    ring

private lemma cubic_ratio_zero {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    P m Y p 0 / tiltedPi m Y p 0 = p * (cubicConstant m Y / criticalParameter m Y) := by
  have hpc := criticalParameter_pos hh
  have H := P_zero hh hpc.le hh.criticalParameter_lt_one.le
  rw [P_zero_critical hh] at H
  rw [tiltedPi_zero, div_one, P_zero hh hp.1 hp.2, H]
  field_simp [hpc.ne']

private lemma window_positive_coeff_bounds {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    let W := ∑' k, wPos m Y p n k
    let B := ∑' k : ℕ, (k : ℝ) ^ 3 * wPos m Y p n k
    W ≤ (m : ℝ) * (g m Y p n - 1) ∧ B ≤ 2 * P m Y p n + W := by
  let β : ℝ := (m : ℝ) - 1
  let a (k : ℕ) := (m : ℝ) ^ k * prob m Y p n k
  let w := wPos m Y p n
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast hh.two_le
  have hβ : 1 ≤ β := by dsimp [β]; linarith
  have ha₀ (k : ℕ) : 0 ≤ a k := mul_nonneg (by positivity) (prob_nonneg m Y p n k)
  have hw (k : ℕ) (hk : k ≠ 0) : w k = β * a k := by
    change wPos m Y p n k = β * a k
    rw [wPos_of_ne_zero m Y p n hk]
    simp [coeff, β, a, mul_assoc]
  have ha : Summable a := summable_pgf hh hp.1 hp.2 (Nat.cast_nonneg m) le_rfl n
  have hWshift : Summable fun k => w (k + 1) :=
    (((summable_nat_add_iff 1).mpr ha).mul_left β).congr fun k => (hw _ (Nat.succ_ne_zero k)).symm
  have hW : Summable w := (summable_nat_add_iff 1).mp hWshift
  have hWeq : (∑' k, w k) = β * (g m Y p n - prob m Y p n 0) := by
    have H := ha.tsum_eq_zero_add
    change g m Y p n = a 0 + _ at H
    have ha0 : a 0 = prob m Y p n 0 := by simp [a]
    rw [ha0] at H
    rw [hW.tsum_eq_zero_add, show w 0 = 0 from wPos_zero .., zero_add]
    simp_rw [hw _ (Nat.succ_ne_zero _), tsum_mul_left]
    congr 1
    linarith
  refine ⟨?_, ?_⟩
  · rw [hWeq]
    have H := one_sub_prob_mul_le_g_sub_one hh hp.1 hp.2 n
    dsimp [β]
    linarith
  · let f (j : ℕ) := ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 1) *
        criticalWeight m (law m Y p n) (j + 1)
    have hf := (positive_weight_moments hh hp n).2.2.1
    have hfeq : (∑' j, f j) = P m Y p n := (positive_weight_moments hh hp n).2.2.2
    let c (k : ℕ) := (k : ℝ) ^ 3 * w k
    have hc₀ (j : ℕ) : 0 ≤ c (j + 1) := by
      unfold c
      rw [hw _ (Nat.succ_ne_zero _)]
      exact mul_nonneg (by positivity) (mul_nonneg (zero_le_one.trans hβ) (ha₀ _))
    have hcomp (j : ℕ) : c (j + 1) ≤ 2 * f j + w (j + 1) := by
      have hfe (j : ℕ) : f j =
          (((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 1) *
            (β * ((j + 1 : ℕ) : ℝ) - 1)) * a (j + 1) := by
        dsimp [f, criticalWeight, β, a, prob]
        ring
      unfold c
      rw [hw _ (Nat.succ_ne_zero _), hfe]
      by_cases hj : j = 0
      · subst j
        norm_num
        nlinarith [mul_nonneg (sub_nonneg.mpr hβ) (ha₀ 1)]
      · let x : ℝ := ((j + 1 : ℕ) : ℝ)
        have hx : 2 ≤ x := by
          dsimp [x]
          exact_mod_cast (show 2 ≤ j + 1 by omega)
        have hβx : 2 ≤ β * x := by nlinarith [mul_nonneg (sub_nonneg.mpr hβ) (show 0 ≤ x by linarith)]
        have hpoly : x ^ 3 * β ≤ 2 * (x * (x + 1) * (β * x - 1)) + β := by
          have H := mul_nonneg (sq_nonneg x) (show 0 ≤ β * x - 2 by linarith)
          have H' := mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ β * x - 1 by linarith)
          nlinarith
        have H := mul_le_mul_of_nonneg_right hpoly (ha₀ (j + 1))
        change x ^ 3 * (β * a (j + 1)) ≤ 2 * (x * (x + 1) * (β * x - 1) * a (j + 1)) +
          β * a (j + 1)
        linarith
    have hf' : Summable f := hf
    have hs := (hf'.mul_left 2).add hWshift
    have hcshift := Summable.of_nonneg_of_le hc₀ hcomp hs
    have hc : Summable c := (summable_nat_add_iff 1).mp hcshift
    change (∑' k, c k) ≤ 2 * P m Y p n + ∑' k, w k
    rw [hc.tsum_eq_zero_add, hW.tsum_eq_zero_add, show c 0 = 0 by simp [c],
      show w 0 = 0 from wPos_zero .., zero_add, zero_add, ← hfeq, ← tsum_mul_left,
      ← (hf'.mul_left 2).tsum_add hWshift]
    exact hcshift.tsum_le_tsum hcomp hs

private lemma le_linear_of_sq_le {k x c : ℝ} (hx : 0 < x)
    (h : k ^ 2 ≤ 2 * c * x ^ 2) : k ≤ (1 + c) * x := by
  apply (mul_le_mul_iff_right₀ hx).1
  nlinarith only [h, sq_nonneg (k - x), sq_nonneg x]

private lemma cubic_ratio_step_bound {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (j : ℕ) {U : ℝ} (hU : 0 ≤ U)
    (hPi : tiltedPi m Y p j ≤ U * (j + 1 : ℝ) ^ 2) (hd : |d m Y p j| ≤ 1) :
    let u (n : ℕ) := P m Y p n / tiltedPi m Y p n
    let T := (3 * (1 + U) + 2) / criticalParameter m Y
    |u (j + 1) - u j| ≤ T * |p - criticalParameter m Y| * (j + 1 : ℝ) * (1 + u j) := by
  let u (n : ℕ) := P m Y p n / tiltedPi m Y p n
  let pc := criticalParameter m Y
  let ε := |p - pc|
  let α := ((m : ℝ) - 2) / ((m : ℝ) - 1)
  let T := (3 * (1 + U) + 2) / pc
  let x : ℝ := (j : ℝ) + 1
  let X := d m Y p j / g m Y p j
  let D := ε / pc
  have hpc := criticalParameter_pos hh
  have hD : 0 ≤ D := div_nonneg (abs_nonneg _) hpc.le
  have hx : 1 ≤ x := by dsimp [x]; linarith only [Nat.cast_nonneg (α := ℝ) j]
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast hh.two_le
  have hβ : 0 < (m : ℝ) - 1 := by linarith
  have hα : 0 ≤ α ∧ α ≤ 1 := ⟨div_nonneg (by linarith) hβ.le, (div_le_one₀ hβ).2 (by linarith)⟩
  obtain ⟨hK, hP, hcs⟩ := K_sq_le_defect_mul_P hh hp j
  have hπ := tiltedPi_pos_of_standing hh hp.1 hp.2 j
  have hu : 0 ≤ u j := div_nonneg hP hπ.le
  have hPbound : P m Y p j ≤ U * x ^ 2 * u j := by
    calc
      _ = tiltedPi m Y p j * u j := by dsimp [u]; field_simp [hπ.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hPi hu
  have hcs' : K m Y p j ^ 2 ≤ 2 * P m Y p j := by
    apply hcs.trans
    apply mul_le_mul_of_nonneg_right _ hP
    linarith [prob_le_one m Y p j 0, (le_abs_self (d m Y p j)).trans hd]
  have hKu : K m Y p j ≤ x * ((1 + U) * (1 + u j)) := by
    have hsq : K m Y p j ^ 2 ≤ 2 * (U * u j) * x ^ 2 := calc
      _ ≤ 2 * (U * x ^ 2 * u j) := hcs'.trans (mul_le_mul_of_nonneg_left hPbound zero_le_two)
      _ = _ := by ring
    have H' : 1 + U * u j ≤ (1 + U) * (1 + u j) := by linarith only [hU, hu]
    exact (le_linear_of_sq_le (zero_lt_one.trans_le hx) hsq).trans
      (by rw [mul_comm x]; exact mul_le_mul_of_nonneg_right H' hx₀)
  have hG := g_pos hh hp.1 hp.2 j
  have hG₁ := one_le_g hh hp.1 hp.2 j
  have hX : |X| ≤ 1 := by
    dsimp [X]
    rw [abs_div, abs_of_pos hG]
    exact (div_le_self (abs_nonneg _) hG₁).trans hd
  have hX₂ : |X + X ^ 2| ≤ 2 := by
    calc
      _ ≤ |X| + |X ^ 2| := abs_add_le ..
      _ ≤ 2 := by rw [abs_pow]; nlinarith [mul_nonneg (abs_nonneg X) (sub_nonneg.mpr hX)]
  have hDp : |(p - pc) / pc| = D := by
    rw [abs_div, abs_of_pos hpc]
  have hKq : |K m Y p j / g m Y p j| ≤ K m Y p j := by
    rw [abs_of_nonneg (div_nonneg hK hG.le)]
    exact div_le_self hK hG₁
  change |P m Y p (j + 1) / tiltedPi m Y p (j + 1) - P m Y p j / tiltedPi m Y p j| ≤ _
  rw [cubic_ratio_increment hh hp j]
  change |3 * ((p - pc) / pc) * (K m Y p j / g m Y p j) + α * ((p - pc) / pc) *
    (X + X ^ 2)| ≤ T * ε * x * (1 + u j)
  calc
    _ ≤ |3 * ((p - pc) / pc) * (K m Y p j / g m Y p j)| + |α * ((p - pc) / pc) * (X + X ^ 2)| :=
      abs_add_le ..
    _ ≤ 3 * D * K m Y p j + D * 2 := by
      simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_of_nonneg hα.1, hDp]
      exact add_le_add (mul_le_mul_of_nonneg_left hKq (by positivity))
        (mul_le_mul (by simpa using mul_le_mul_of_nonneg_right hα.2 hD)
          hX₂ (abs_nonneg _) hD)
    _ ≤ 3 * D * (x * ((1 + U) * (1 + u j))) + D * (2 * x * (1 + u j)) := by
      apply add_le_add (mul_le_mul_of_nonneg_left hKu (by positivity))
      apply mul_le_mul_of_nonneg_left _ hD
      nlinarith [mul_nonneg hx₀ hu]
    _ = _ := by dsimp [D, T]; ring

private lemma cubic_ratio_gronwall (u : ℕ → ℝ) (a H E : ℝ) (N : ℕ)
    (ha : 0 ≤ a) (hH : 0 ≤ H) (hE : a * (N + 1 : ℝ) ^ 2 ≤ E)
    (h₀ : 1 + u 0 ≤ H)
    (h : ∀ j < N, |u (j + 1) - u j| ≤ a * (j + 1 : ℝ) * (1 + u j)) :
    (∀ j ≤ N, 1 + u j ≤ H * Real.exp E) ∧
      |u N - u 0| ≤ a * (H * Real.exp E) * (N + 1 : ℝ) ^ 2 := by
  have hbound (j : ℕ) (hj : j ≤ N) : 1 + u j ≤ H * Real.exp (a * (j + 1 : ℝ) ^ 2) := by
    induction j with
    | zero =>
        exact h₀.trans (by
          have Hexp : 1 ≤ Real.exp (a * (0 + 1 : ℝ) ^ 2) := Real.one_le_exp (by positivity)
          simpa using mul_le_mul_of_nonneg_left Hexp hH)
    | succ j ih =>
        have hj' : j < N := by omega
        have hstep := (le_abs_self _).trans (h j hj')
        have hj₀ : (0 : ℝ) ≤ j := Nat.cast_nonneg _
        have hmul : 0 ≤ 1 + a * (j + 1 : ℝ) := by positivity
        have he : a * (j + 1 : ℝ) ^ 2 + a * (j + 1 : ℝ) ≤ a * ((j + 1 : ℕ) + 1 : ℝ) ^ 2 := by
          push_cast
          nlinarith [mul_nonneg ha hj₀]
        calc
          _ ≤ (1 + u j) * (1 + a * (j + 1 : ℝ)) := by linarith
          _ ≤ (H * Real.exp (a * (j + 1 : ℝ) ^ 2)) * (1 + a * (j + 1 : ℝ)) :=
            mul_le_mul_of_nonneg_right (ih hj'.le) hmul
          _ ≤ (H * Real.exp (a * (j + 1 : ℝ) ^ 2)) * Real.exp (a * (j + 1 : ℝ)) :=
            mul_le_mul_of_nonneg_left (by simpa only [add_comm] using Real.add_one_le_exp (a * (j + 1 : ℝ)))
              (mul_nonneg hH (Real.exp_pos _).le)
          _ ≤ _ := by
            rw [mul_assoc, ← Real.exp_add]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hH
  have hQ (j : ℕ) (hj : j ≤ N) : 1 + u j ≤ H * Real.exp E := by
    refine (hbound j hj).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hH)
    have hj' : (j : ℝ) ≤ N := by exact_mod_cast hj
    exact le_trans (by gcongr) hE
  refine ⟨hQ, ?_⟩
  have hdiff (j : ℕ) (hj : j ≤ N) : |u j - u 0| ≤ a * (H * Real.exp E) * (j + 1 : ℝ) ^ 2 := by
    induction j with
    | zero => rw [sub_self, abs_zero]; positivity
    | succ j ih =>
        have hj' : j < N := by omega
        have hstep : |u (j + 1) - u j| ≤ a * (H * Real.exp E) * (j + 1 : ℝ) := by
          calc
            _ ≤ a * (j + 1 : ℝ) * (1 + u j) := h j hj'
            _ ≤ a * (j + 1 : ℝ) * (H * Real.exp E) :=
              mul_le_mul_of_nonneg_left (hQ j hj'.le) (by positivity)
            _ = _ := by ring
        have hgap : (j + 1 : ℝ) + (j + 1 : ℝ) ^ 2 ≤ ((j + 1 : ℕ) + 1 : ℝ) ^ 2 := by
          push_cast
          nlinarith [Nat.cast_nonneg (α := ℝ) j]
        exact (abs_sub_le _ (u j) _).trans ((add_le_add hstep (ih hj'.le)).trans (by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left hgap (by positivity)))
  exact hdiff N le_rfl

set_option maxHeartbeats 400000 in
/-- Lemma 2.3 (window bounds), with uniform constants on both sides of criticality. -/
theorem matching {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y) :
    ∃ η C : ℝ, 0 < η ∧ 1 ≤ C ∧
      ∀ (p : ℝ) (n : ℕ), p ∈ Icc (0 : ℝ) 1 →
        |p - criticalParameter m Y| * (n + 1 : ℝ) ^ 2 ≤ η →
        |g m Y p n - g m Y (criticalParameter m Y) n| ≤ C * |p - criticalParameter m Y| * (n + 1 : ℝ) ∧
        |Real.log (tiltedPi m Y p n / tiltedPi m Y (criticalParameter m Y) n)| ≤
          C * |p - criticalParameter m Y| * (n + 1 : ℝ) ^ 2 ∧
        |P m Y p n / tiltedPi m Y p n - cubicConstant m Y| ≤ C * |p - criticalParameter m Y| * (n + 1 : ℝ) ^ 2 ∧
        0 ≤ K m Y p n ∧ K m Y p n ≤ C * (n + 1 : ℝ) ∧
        C⁻¹ * (n + 1 : ℝ) ^ 2 ≤ P m Y p n ∧ P m Y p n ≤ C * (n + 1 : ℝ) ^ 2 ∧
        |d m Y p n| ≤ C * |p - criticalParameter m Y| * (n + 1 : ℝ) ^ 2 ∧
        (∑' k, wPos m Y p n k) ≤ C / (n + 1 : ℝ) ∧
        (∑' k : ℕ, (k : ℝ) ^ 3 * wPos m Y p n k) ≤ C * (n + 1 : ℝ) ^ 2 := by
  obtain ⟨η₀, L, U, C₀, hη₀, hL, hU, hC₀, H⟩ := window_basic_matching hh
  let pc := criticalParameter m Y
  let Pc := cubicConstant m Y
  let T := (3 * (1 + U) + 2) / pc
  let S := Pc / pc
  let Q := (1 + S) * Real.exp (T * η₀)
  let R := T * Q + S
  let Plo := (Pc / 2) * L
  let Phi := (3 * Pc / 2) * U
  let Khi := (1 + U) * (1 + Q)
  let Whi := (m : ℝ) * C₀
  let η := min η₀ (Pc / (2 * R))
  let C := 1 + C₀ + R + Plo⁻¹ + Khi + 2 * Phi + Whi
  have hpc := criticalParameter_pos hh
  have hPc := cubicConstant_pos hh
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hT : 0 < T := by dsimp [T]; positivity
  have hS : 0 < S := div_pos hPc hpc
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hPlo : 0 < Plo := by dsimp [Plo]; positivity
  have hPhi : 0 < Phi := by dsimp [Phi]; positivity
  have hKhi : 0 ≤ Khi := by dsimp [Khi]; positivity
  have hWhi : 0 ≤ Whi := mul_nonneg hm (zero_le_one.trans hC₀)
  have hPinv : 0 < Plo⁻¹ := inv_pos.mpr hPlo
  have hη : 0 < η := lt_min hη₀ (div_pos hPc (by positivity))
  have hC : 1 ≤ C := by dsimp [C]; linarith
  have hCbase : C₀ ≤ C := by dsimp [C]; linarith
  have hCR : R ≤ C := by dsimp [C]; linarith
  have hClo : Plo⁻¹ ≤ C := by dsimp [C]; linarith
  have hChi : Phi ≤ C := by dsimp [C]; linarith
  have hCK : Khi ≤ C := by dsimp [C]; linarith
  have hCW : Whi ≤ C := by dsimp [C]; linarith
  have hCB : 2 * Phi + Whi ≤ C := by dsimp [C]; linarith
  refine ⟨η, C, hη, hC, ?_⟩
  intro p n hp hw
  let ε := |p - pc|
  let u (j : ℕ) := P m Y p j / tiltedPi m Y p j
  have hε : 0 ≤ ε := abs_nonneg _
  have hwin (j : ℕ) (hj : j ≤ n) : ε * (j + 1 : ℝ) ^ 2 ≤ η₀ := by
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
    exact (show ε * (j + 1 : ℝ) ^ 2 ≤ ε * (n + 1 : ℝ) ^ 2 by gcongr).trans
      (hw.trans (min_le_left ..))
  obtain ⟨hg, hlog, hpilo, hpihi, hd, hd₁, hg₁⟩ := H p n hp (hwin n le_rfl)
  have hu₀ : 1 + u 0 ≤ 1 + S := by
    change 1 + P m Y p 0 / tiltedPi m Y p 0 ≤ 1 + S
    rw [cubic_ratio_zero hh hp]
    have H₀ := mul_le_mul_of_nonneg_right hp.2 hS.le
    linarith
  have hu (j : ℕ) : 0 ≤ u j :=
    div_nonneg (K_sq_le_defect_mul_P hh hp j).2.1 (tiltedPi_pos_of_standing hh hp.1 hp.2 j).le
  have ha : 0 ≤ T * ε := mul_nonneg hT.le hε
  have hbudget : (T * ε) * (n + 1 : ℝ) ^ 2 ≤ T * η₀ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hwin n le_rfl) hT.le
  obtain ⟨hQbound, hQdiff⟩ := cubic_ratio_gronwall u (T * ε) (1 + S) (T * η₀) n
    ha (by positivity) hbudget hu₀ (fun j hj => by
      obtain ⟨_, _, _, hjPi, _, hjd, _⟩ := H p j hp (hwin j hj.le)
      exact cubic_ratio_step_bound hh hp j hU.le hjPi hjd)
  have hinit : |u 0 - Pc| = S * ε := by
    change |P m Y p 0 / tiltedPi m Y p 0 - Pc| = _
    have hSpc : S * pc = Pc := div_mul_cancel₀ _ hpc.ne'
    have heq : p * (Pc / pc) - Pc = S * (p - pc) := by
      change p * S - Pc = S * (p - pc)
      rw [mul_sub, hSpc, mul_comm p S]
    rw [cubic_ratio_zero hh hp, heq, abs_mul, abs_of_pos hS]
  have hratio : |u n - Pc| ≤ R * ε * (n + 1 : ℝ) ^ 2 := by
    have hs : S * ε ≤ S * ε * (n + 1 : ℝ) ^ 2 := by
      have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      exact le_mul_of_one_le_right (mul_nonneg hS.le hε) (by nlinarith)
    calc
      _ ≤ |u n - u 0| + |u 0 - Pc| := abs_sub_le ..
      _ ≤ (T * ε) * Q * (n + 1 : ℝ) ^ 2 + S * ε * (n + 1 : ℝ) ^ 2 :=
        add_le_add hQdiff (hinit.le.trans hs)
      _ = _ := by dsimp [R]; ring
  have hclose : |u n - Pc| ≤ Pc / 2 := by
    refine hratio.trans ?_
    rw [mul_assoc]
    have Hη : ε * (n + 1 : ℝ) ^ 2 ≤ Pc / (2 * R) := hw.trans (min_le_right ..)
    have H' := (le_div_iff₀ (by positivity : 0 < 2 * R)).1 Hη
    linarith
  have hπ := tiltedPi_pos_of_standing hh hp.1 hp.2 n
  have hpu : P m Y p n = u n * tiltedPi m Y p n := by dsimp [u]; field_simp [hπ.ne']
  have hplo : Plo * (n + 1 : ℝ) ^ 2 ≤ P m Y p n := by
    rw [hpu, show Plo * (n + 1 : ℝ) ^ 2 = (Pc / 2) * (L * (n + 1 : ℝ) ^ 2) by dsimp [Plo]; ring]
    exact mul_le_mul (by linarith [(abs_le.mp hclose).1]) hpilo
      (mul_nonneg hL.le (sq_nonneg _)) (hu n)
  have hphi : P m Y p n ≤ Phi * (n + 1 : ℝ) ^ 2 := by
    rw [hpu, show Phi * (n + 1 : ℝ) ^ 2 = (3 * Pc / 2) * (U * (n + 1 : ℝ) ^ 2) by dsimp [Phi]; ring]
    exact mul_le_mul (by linarith [(abs_le.mp hclose).2]) hpihi hπ.le (by positivity)
  obtain ⟨hk₀, hP₀, hkcs⟩ := K_sq_le_defect_mul_P hh hp n
  have hk : K m Y p n ≤ Khi * (n + 1 : ℝ) := by
    let x : ℝ := (n : ℝ) + 1
    have hx : 0 < x := by dsimp [x]; positivity
    have hPq : P m Y p n ≤ U * x ^ 2 * Q := by
      have hUQ : u n ≤ Q := by linarith [hQbound n le_rfl]
      rw [hpu, mul_comm (u n)]
      exact mul_le_mul hpihi hUQ (hu n) (by positivity)
    have hk₂ : K m Y p n ^ 2 ≤ 2 * P m Y p n :=
      hkcs.trans (mul_le_mul_of_nonneg_right
        (by linarith [prob_le_one m Y p n 0, (le_abs_self _).trans hd₁]) hP₀)
    have hsq : K m Y p n ^ 2 ≤ 2 * (U * Q) * x ^ 2 := calc
      _ ≤ 2 * (U * x ^ 2 * Q) := hk₂.trans (mul_le_mul_of_nonneg_left hPq zero_le_two)
      _ = _ := by ring
    have hk' : 1 + U * Q ≤ Khi := by dsimp [Khi]; linarith only [hU, hQ]
    exact (le_linear_of_sq_le hx hsq).trans (mul_le_mul_of_nonneg_right hk' hx.le)
  obtain ⟨hW, hB⟩ := window_positive_coeff_bounds hh hp n
  have hW' : (∑' k, wPos m Y p n k) ≤ Whi / (n + 1 : ℝ) :=
    hW.trans ((mul_le_mul_of_nonneg_left hg₁ hm).trans_eq (by dsimp [Whi]; ring))
  have hB' : (∑' k : ℕ, (k : ℝ) ^ 3 * wPos m Y p n k) ≤ (2 * Phi + Whi) * (n + 1 : ℝ) ^ 2 := by
    refine hB.trans ((add_le_add (mul_le_mul_of_nonneg_left hphi zero_le_two) hW').trans ?_)
    have H' : Whi / (n + 1 : ℝ) ≤ Whi :=
      div_le_self hWhi (by linarith only [Nat.cast_nonneg (α := ℝ) n])
    have H'' : Whi ≤ Whi * (n + 1 : ℝ) ^ 2 :=
      le_mul_of_one_le_right hWhi (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    rw [add_mul, mul_assoc 2 Phi]
    exact add_le_add_right (H'.trans H'') _
  have hlo : C⁻¹ ≤ Plo := by
    have h := inv_anti₀ hPinv hClo
    simpa only [inv_inv] using h
  exact ⟨hg.trans (by gcongr), hlog.trans (by gcongr), hratio.trans (by gcongr), hk₀,
    hk.trans (by gcongr), (mul_le_mul_of_nonneg_right hlo (sq_nonneg _)).trans hplo,
    hphi.trans (by gcongr), hd.trans (by gcongr),
    hW'.trans (div_le_div_of_nonneg_right hCW (by positivity)), hB'.trans (by gcongr)⟩

end DerridaRetaux
