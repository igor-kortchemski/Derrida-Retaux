module

public import DerridaRetaux.Model.Law
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Basic.ENNReal.Real

/-!
# Generating functions of natural-valued probability laws

Extended nonnegative generating functions are defined for every law and every nonnegative
extended argument.  Real-valued generating functions and moments are related to them only
through explicitly proved finiteness and summability statements.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace DerridaRetaux

/-- The nonnegative extended probability generating function `z ↦ E[z^X]`. -/
noncomputable def extPGF (μ : PMF ℕ) (z : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' k : ℕ, μ k * z ^ k

/-- The real generating function of a natural-valued law, at a real argument. -/
noncomputable def realPGF (μ : PMF ℕ) (z : ℝ) : ℝ :=
  ∑' k : ℕ, z ^ k * (μ k).toReal

/-- The extended tilted moment `E[X^j z^X]`. -/
noncomputable def extTiltedMoment (μ : PMF ℕ) (j : ℕ) (z : ℝ≥0∞) : ℝ≥0∞ :=
  ∑' k : ℕ, (k : ℝ≥0∞) ^ j * μ k * z ^ k

/-- The real tilted moment `∑ k, k^j z^k P(X=k)`. -/
noncomputable def realTiltedMoment (μ : PMF ℕ) (j : ℕ) (z : ℝ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) ^ j * z ^ k * (μ k).toReal

/-- The `j`-th factorial moment, tilted by `z`. -/
noncomputable def factorialMoment (μ : PMF ℕ) (j : ℕ) (z : ℝ) : ℝ :=
  ∑' k : ℕ, (k.descFactorial j : ℝ) * z ^ (k - j) * (μ k).toReal

@[simp] theorem extPGF_zero (μ : PMF ℕ) : extPGF μ 0 = μ 0 := by
  classical
  simp only [extPGF]
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow hk]

@[simp] theorem extPGF_one (μ : PMF ℕ) : extPGF μ 1 = 1 := by
  simp [extPGF, PMF.tsum_coe]

@[simp] theorem extTiltedMoment_zero_order (μ : PMF ℕ) (z : ℝ≥0∞) :
    extTiltedMoment μ 0 z = extPGF μ z := by
  simp [extTiltedMoment, extPGF]

@[simp] theorem extTiltedMoment_zero (μ : PMF ℕ) (j : ℕ) :
    extTiltedMoment μ j 0 = 0 ^ j * μ 0 := by
  classical
  simp only [extTiltedMoment]
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    simp [zero_pow hk]

theorem extPGF_pure (a : ℕ) (z : ℝ≥0∞) : extPGF (PMF.pure a) z = z ^ a := by
  classical
  simp [extPGF, PMF.pure_apply]

/-- Extended generating functions turn `bind` into a weighted sum of generating functions. -/
theorem extPGF_bind {α : Type*} (μ : PMF α) (f : α → PMF ℕ) (z : ℝ≥0∞) :
    extPGF (μ.bind f) z = ∑' a, μ a * extPGF (f a) z := by
  classical
  simp only [extPGF, PMF.bind_apply]
  calc
    ∑' k, (∑' a, μ a * f a k) * z ^ k
        = ∑' k, ∑' a, μ a * (f a k * z ^ k) := by
            apply tsum_congr
            intro k
            rw [← ENNReal.tsum_mul_right]
            apply tsum_congr
            intro a
            rw [mul_assoc]
    _ = ∑' a, ∑' k, μ a * (f a k * z ^ k) := ENNReal.tsum_comm
    _ = ∑' a, μ a * ∑' k, f a k * z ^ k := by
            apply tsum_congr
            intro a
            rw [ENNReal.tsum_mul_left]

/-- Extended generating functions under a deterministic map. -/
theorem extPGF_map {α : Type*} (μ : PMF α) (f : α → ℕ) (z : ℝ≥0∞) :
    extPGF (μ.map f) z = ∑' a, μ a * z ^ f a := by
  rw [PMF.map, extPGF_bind]
  apply tsum_congr
  intro a
  change μ a * extPGF (PMF.pure (f a)) z = μ a * z ^ f a
  rw [extPGF_pure]

/-- The PGF of an independent sum is the product of the PGFs. -/
theorem extPGF_sumLaw (μ : PMF ℕ) (r : ℕ) (z : ℝ≥0∞) :
    extPGF (sumLaw μ r) z = extPGF μ z ^ r := by
  induction r with
  | zero => simp [extPGF_pure]
  | succ r ih =>
      rw [sumLaw, extPGF_bind]
      calc
        (∑' a, sumLaw μ r a * extPGF (μ.map (a + ·)) z)
            = ∑' a, sumLaw μ r a * (extPGF μ z * z ^ a) := by
                apply tsum_congr
                intro a
                rw [extPGF_map]
                simp_rw [pow_add]
                congr 1
                calc
                  (∑' b, μ b * (z ^ a * z ^ b)) =
                      (∑' b, μ b * z ^ b) * z ^ a := by
                        conv_rhs => rw [← ENNReal.tsum_mul_right]
                        apply tsum_congr
                        intro b
                        ring
                  _ = extPGF μ z * z ^ a := rfl
        _ = extPGF (sumLaw μ r) z * extPGF μ z := by
                simp only [extPGF]
                conv_rhs => rw [← ENNReal.tsum_mul_right]
                apply tsum_congr
                intro a
                ring
        _ = extPGF μ z ^ (r + 1) := by rw [ih, pow_succ]

@[simp] theorem sumLaw_apply_zero (μ : PMF ℕ) (r : ℕ) : sumLaw μ r 0 = μ 0 ^ r := by
  have h := extPGF_sumLaw μ r 0
  simpa using h

/-- Subtraction-free one-step PGF recurrence, valid for finite and infinite values. -/
theorem extPGF_step_recurrence (m : ℕ) (μ : PMF ℕ) {z : ℝ≥0∞} (hz : z ≠ 0) :
    z * extPGF (step m μ) z + μ 0 ^ m =
      extPGF μ z ^ m + z * μ 0 ^ m := by
  rw [← extPGF_sumLaw, ← sumLaw_apply_zero]
  rw [step, extPGF_map]
  have hpoint (a : ℕ) : z * (sumLaw μ m a * z ^ (a - 1)) +
      (if a = 0 then sumLaw μ m 0 else 0) =
      sumLaw μ m a * z ^ a + z * (if a = 0 then sumLaw μ m 0 else 0) := by
    by_cases ha : a = 0
    · subst a
      simp [add_comm]
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
      simp only [Nat.succ_sub_one, Nat.succ_ne_zero, ↓reduceIte, add_zero]
      rw [pow_succ]
      ring
  have hite : (∑' a : ℕ, if a = 0 then sumLaw μ m 0 else 0) = sumLaw μ m 0 := by
    classical
    simp
  calc
    z * (∑' a, sumLaw μ m a * z ^ (a - 1)) + sumLaw μ m 0
        = ∑' a, (z * (sumLaw μ m a * z ^ (a - 1)) +
            if a = 0 then sumLaw μ m 0 else 0) := by
              calc
                _ = (∑' a, z * (sumLaw μ m a * z ^ (a - 1))) + sumLaw μ m 0 := by
                      rw [ENNReal.tsum_mul_left]
                _ = (∑' a, z * (sumLaw μ m a * z ^ (a - 1))) +
                      ∑' a, (if a = 0 then sumLaw μ m 0 else 0) := by rw [hite]
                _ = _ := ENNReal.tsum_add.symm
    _ = ∑' a, (sumLaw μ m a * z ^ a +
          z * (if a = 0 then sumLaw μ m 0 else 0)) := tsum_congr hpoint
    _ = (∑' a, sumLaw μ m a * z ^ a) + z * sumLaw μ m 0 := by
          rw [ENNReal.tsum_add]
          congr 1
          rw [ENNReal.tsum_mul_left, hite]
    _ = extPGF (sumLaw μ m) z + z * sumLaw μ m 0 := rfl

/-- The same recurrence for successive generations. -/
theorem extPGF_law_recurrence (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ)
    {z : ℝ≥0∞} (hz : z ≠ 0) :
    z * extPGF (law m Y p (n + 1)) z + (law m Y p n 0) ^ m =
      extPGF (law m Y p n) z ^ m + z * (law m Y p n 0) ^ m := by
  rw [law_succ]
  exact extPGF_step_recurrence m (law m Y p n) hz

/-- Finiteness of the extended PGF is equivalent to summability of its real coefficients. -/
theorem summable_realPGF_iff (μ : PMF ℕ) {z : ℝ} (hz : 0 ≤ z) :
    Summable (fun k : ℕ => z ^ k * (μ k).toReal) ↔
      extPGF μ (ENNReal.ofReal z) ≠ ∞ := by
  have hcoe (k : ℕ) :
      ENNReal.ofReal (z ^ k * (μ k).toReal) = μ k * (ENNReal.ofReal z) ^ k := by
    rw [ENNReal.ofReal_mul (pow_nonneg hz _), ENNReal.ofReal_pow hz,
      ENNReal.ofReal_toReal (PMF.apply_ne_top μ k)]
    ring
  have hreal (k : ℕ) : (μ k * (ENNReal.ofReal z) ^ k).toReal =
      z ^ k * (μ k).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hz]
    ring
  constructor
  · intro hs
    have htop := hs.tsum_ofReal_ne_top
    simpa only [hcoe, extPGF] using htop
  · intro hfin
    have hs := ENNReal.summable_toReal hfin
    exact hs.congr (fun k => hreal k)

/-- At a finite extended PGF value, `toReal` recovers exactly the real PGF. -/
theorem extPGF_toReal (μ : PMF ℕ) {z : ℝ} (hz : 0 ≤ z)
    (hfin : extPGF μ (ENNReal.ofReal z) ≠ ∞) :
    (extPGF μ (ENNReal.ofReal z)).toReal = realPGF μ z := by
  rw [realPGF, extPGF, ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro k
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hz]
    ring
  · intro k
    exact ENNReal.mul_ne_top (PMF.apply_ne_top μ k)
      (ENNReal.pow_ne_top (ENNReal.ofReal_ne_top))

theorem summable_realPGF (μ : PMF ℕ) {z : ℝ} (hz : 0 ≤ z)
    (hfin : extPGF μ (ENNReal.ofReal z) ≠ ∞) :
    Summable (fun k : ℕ => z ^ k * (μ k).toReal) :=
  (summable_realPGF_iff μ hz).mpr hfin

/-- Finiteness of a tilted moment is equivalent to summability of its real defining family. -/
theorem summable_realTiltedMoment_iff (μ : PMF ℕ) (j : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    Summable (fun k : ℕ => (k : ℝ) ^ j * z ^ k * (μ k).toReal) ↔
      extTiltedMoment μ j (ENNReal.ofReal z) ≠ ∞ := by
  have hcoe (k : ℕ) :
      ENNReal.ofReal ((k : ℝ) ^ j * z ^ k * (μ k).toReal) =
        (k : ℝ≥0∞) ^ j * μ k * (ENNReal.ofReal z) ^ k := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow hz, ENNReal.ofReal_pow (Nat.cast_nonneg k),
      ENNReal.ofReal_toReal (PMF.apply_ne_top μ k), ENNReal.ofReal_natCast]
    ring
  have hreal (k : ℕ) : ((k : ℝ≥0∞) ^ j * μ k * (ENNReal.ofReal z) ^ k).toReal =
      (k : ℝ) ^ j * z ^ k * (μ k).toReal := by
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal hz]
    ring
  constructor
  · intro hs
    have htop := hs.tsum_ofReal_ne_top
    simpa only [hcoe, extTiltedMoment] using htop
  · intro hfin
    have hs := ENNReal.summable_toReal hfin
    exact hs.congr (fun k => hreal k)

theorem extTiltedMoment_toReal (μ : PMF ℕ) (j : ℕ) {z : ℝ} (hz : 0 ≤ z)
    (hfin : extTiltedMoment μ j (ENNReal.ofReal z) ≠ ∞) :
    (extTiltedMoment μ j (ENNReal.ofReal z)).toReal = realTiltedMoment μ j z := by
  rw [realTiltedMoment, extTiltedMoment, ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro k
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal hz]
    ring
  · intro k
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top k))
        (PMF.apply_ne_top μ k)) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

theorem summable_realTiltedMoment (μ : PMF ℕ) (j : ℕ) {z : ℝ} (hz : 0 ≤ z)
    (hfin : extTiltedMoment μ j (ENNReal.ofReal z) ≠ ∞) :
    Summable (fun k : ℕ => (k : ℝ) ^ j * z ^ k * (μ k).toReal) :=
  (summable_realTiltedMoment_iff μ j hz).mpr hfin

/-- The project `pgf` is the generic real PGF of the corresponding generation. -/
theorem realPGF_law (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) (z : ℝ) :
    realPGF (law m Y p n) z = pgf m Y p n z := by
  rfl

/-- Finite signed form of `eq:G` for a general law. -/
theorem realPGF_step_recurrence (m : ℕ) (μ : PMF ℕ) {z : ℝ} (hz : 0 < z)
    (hfin : extPGF μ (ENNReal.ofReal z) ≠ ∞) :
    z * realPGF (step m μ) z = realPGF μ z ^ m + (z - 1) * (μ 0).toReal ^ m := by
  have hzenn : ENNReal.ofReal z ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hz
  have hstep : extPGF (step m μ) (ENNReal.ofReal z) ≠ ∞ := by
    have hrec := extPGF_step_recurrence m μ hzenn
    intro htop
    rw [htop] at hrec
    have hleft : ENNReal.ofReal z * ∞ + μ 0 ^ m = ∞ := by
      rw [ENNReal.mul_top hzenn, top_add]
    rw [hleft] at hrec
    have hright : extPGF μ (ENNReal.ofReal z) ^ m + ENNReal.ofReal z * μ 0 ^ m ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.pow_ne_top hfin,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (PMF.apply_ne_top μ 0))⟩
    exact hright hrec.symm
  have he := extPGF_step_recurrence m μ hzenn
  have hleft :
      (ENNReal.ofReal z * extPGF (step m μ) (ENNReal.ofReal z) + μ 0 ^ m).toReal =
        z * (extPGF (step m μ) (ENNReal.ofReal z)).toReal + (μ 0).toReal ^ m := by
    rw [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hz.le]
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hstep
    · exact ENNReal.pow_ne_top (PMF.apply_ne_top μ 0)
  have hright :
      (extPGF μ (ENNReal.ofReal z) ^ m + ENNReal.ofReal z * μ 0 ^ m).toReal =
        (extPGF μ (ENNReal.ofReal z)).toReal ^ m + z * (μ 0).toReal ^ m := by
    rw [ENNReal.toReal_add, ENNReal.toReal_pow, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hz.le]
    · exact ENNReal.pow_ne_top hfin
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.pow_ne_top (PMF.apply_ne_top μ 0))
  have hrec := hleft.symm.trans ((congrArg ENNReal.toReal he).trans hright)
  rw [extPGF_toReal μ hz.le hfin, extPGF_toReal (step m μ) hz.le hstep] at hrec
  linarith

/-- Finite signed form of `eq:G` at every generation. -/
theorem pgf_law_recurrence (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) {z : ℝ} (hz : 0 < z)
    (hfin : extPGF (law m Y p n) (ENNReal.ofReal z) ≠ ∞) :
    z * pgf m Y p (n + 1) z = pgf m Y p n z ^ m +
      (z - 1) * prob m Y p n 0 ^ m := by
  rw [← realPGF_law, ← realPGF_law, law_succ]
  exact realPGF_step_recurrence m (law m Y p n) hz hfin

end DerridaRetaux
