module

public import DerridaRetaux.Model.PGF
public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Cast
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Propagation of fixed-order moments

All propagation results assume only the stated moment at the stated tilt.  In particular,
no moment at a larger exponential tilt and no analyticity beyond the tilt are used.
-/

@[expose] public section

open scoped ENNReal NNReal Topology

namespace DerridaRetaux

open Filter

/-- Tilted moments transform explicitly under a deterministic map. -/
theorem extTiltedMoment_map {α : Type*} (μ : PMF α) (f : α → ℕ) (j : ℕ) (z : ℝ≥0∞) :
    extTiltedMoment (μ.map f) j z = ∑' a : α, μ a * (f a : ℝ≥0∞) ^ j * z ^ f a := by
  simp only [extTiltedMoment, PMF.map_apply]
  calc
    _ = ∑' k, ∑' a, μ a * (if k = f a then (k : ℝ≥0∞) ^ j * z ^ k else 0) := by
            apply tsum_congr
            intro k
            rw [mul_assoc, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
            apply tsum_congr
            intro a
            split_ifs <;> ring
    _ = ∑' a, ∑' k, μ a * (if k = f a then (k : ℝ≥0∞) ^ j * z ^ k else 0) :=
          ENNReal.tsum_comm
    _ = ∑' a : α, μ a * (f a : ℝ≥0∞) ^ j * z ^ f a := by
          apply tsum_congr
          intro a
          rw [tsum_eq_single (f a)]
          · simp [mul_assoc]
          · intro k hk
            split_ifs with h
            · exact (hk h).elim
            · simp

/-- Tilted moments turn `bind` into a weighted sum of tilted moments. -/
theorem extTiltedMoment_bind {α : Type*} (μ : PMF α) (f : α → PMF ℕ) (r : ℕ) (z : ℝ≥0∞) :
    extTiltedMoment (μ.bind f) r z = ∑' a : α, μ a * extTiltedMoment (f a) r z := by
  classical
  simp only [extTiltedMoment, PMF.bind_apply]
  calc
    _ = ∑' k : ℕ, ∑' a : α, μ a * (f a k * (k : ℝ≥0∞) ^ r * z ^ k) := by
          apply tsum_congr
          intro k
          rw [mul_assoc, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
          apply tsum_congr
          intro a
          ring
    _ = ∑' a : α, ∑' k : ℕ, μ a * (f a k * (k : ℝ≥0∞) ^ r * z ^ k) := ENNReal.tsum_comm
    _ = ∑' a : α, μ a * ∑' k : ℕ, (k : ℝ≥0∞) ^ r * f a k * z ^ k := by
          apply tsum_congr
          intro a
          rw [← ENNReal.tsum_mul_left]
          apply tsum_congr
          intro k
          ring

theorem extTiltedMoment_pure (a : ℕ) (r : ℕ) (z : ℝ≥0∞) :
    extTiltedMoment (PMF.pure a) r z = (a : ℝ≥0∞) ^ r * z ^ a := by
  classical
  simp only [extTiltedMoment, PMF.pure_apply]
  rw [tsum_eq_single a]
  · simp
  · intro k hk
    split_ifs with h
    · exact (hk h).elim
    · simp

/-- The elementary convolution estimate underlying fixed-order moment propagation. -/
theorem extTiltedMoment_bind_add_le (μ ν : PMF ℕ) (r : ℕ) (z : ℝ≥0∞) :
    extTiltedMoment (μ.bind fun a => ν.map (a + ·)) r z ≤
      (2 : ℝ≥0∞) ^ (r - 1) *
        (extTiltedMoment μ r z * extPGF ν z + extPGF μ z * extTiltedMoment ν r z) := by
  have hpow (a b : ℕ) : ((a + b : ℕ) : ℝ≥0∞) ^ r ≤
      (2 : ℝ≥0∞) ^ (r - 1) * ((a : ℝ≥0∞) ^ r + (b : ℝ≥0∞) ^ r) := by
    have h := add_pow_le (show 0 ≤ (a : ℝ) by positivity) (show 0 ≤ (b : ℝ) by positivity) r
    have hof := ENNReal.ofReal_le_ofReal h
    simpa only [Nat.cast_add,
      ENNReal.ofReal_pow (add_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)),
      ENNReal.ofReal_add (Nat.cast_nonneg a) (Nat.cast_nonneg b),
      ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 ^ (r - 1) by positivity),
      ENNReal.ofReal_add (pow_nonneg (Nat.cast_nonneg a) r)
        (pow_nonneg (Nat.cast_nonneg b) r),
      ENNReal.ofReal_pow (Nat.cast_nonneg a), ENNReal.ofReal_pow (Nat.cast_nonneg b),
      ENNReal.ofReal_pow (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.ofReal_natCast,
      ENNReal.ofReal_ofNat] using hof
  rw [extTiltedMoment_bind]
  calc
    _ = ∑' a : ℕ, ∑' b : ℕ, μ a * ν b * ((a + b : ℕ) : ℝ≥0∞) ^ r * z ^ (a + b) := by
            simp_rw [extTiltedMoment_map]
            apply tsum_congr
            intro a
            rw [← ENNReal.tsum_mul_left]
            apply tsum_congr
            intro b
            ring
    _ ≤ ∑' a : ℕ, ∑' b : ℕ, (2 : ℝ≥0∞) ^ (r - 1) *
          (((a : ℝ≥0∞) ^ r * μ a * z ^ a) * (ν b * z ^ b) +
            (μ a * z ^ a) * ((b : ℝ≥0∞) ^ r * ν b * z ^ b)) := by
          apply ENNReal.tsum_le_tsum
          intro a
          apply ENNReal.tsum_le_tsum
          intro b
          have h := hpow a b
          calc
            μ a * ν b * ((a + b : ℕ) : ℝ≥0∞) ^ r * z ^ (a + b)
                ≤ μ a * ν b * ((2 : ℝ≥0∞) ^ (r - 1) *
                    ((a : ℝ≥0∞) ^ r + (b : ℝ≥0∞) ^ r)) * (z ^ a * z ^ b) := by
                  rw [pow_add]
                  gcongr
            _ = _ := by ring
    _ = (2 : ℝ≥0∞) ^ (r - 1) *
          (((∑' a : ℕ, (a : ℝ≥0∞) ^ r * μ a * z ^ a) * (∑' b : ℕ, ν b * z ^ b)) +
            (∑' a : ℕ, μ a * z ^ a) * (∑' b : ℕ, (b : ℝ≥0∞) ^ r * ν b * z ^ b)) := by
          simp_rw [mul_add]
          simp only [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    _ = _ := rfl

/-- A finite positive-order tilted moment controls the PGF at the same tilt. -/
theorem extPGF_le_add_extTiltedMoment (μ : PMF ℕ) {r : ℕ} (hr : 1 ≤ r)
    {z : ℝ≥0∞} (hz : 1 ≤ z) :
    extPGF μ z ≤ 1 + extTiltedMoment μ r z := by
  rw [extPGF, extTiltedMoment, ← PMF.tsum_coe μ, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro k
  cases k with
  | zero => simp [extTiltedMoment]
  | succ k =>
      have hk : (1 : ℝ≥0∞) ≤ ((k + 1 : ℕ) : ℝ≥0∞) ^ r := by
        apply one_le_pow₀
        exact_mod_cast Nat.succ_pos k
      calc
        μ (k + 1) * z ^ (k + 1) ≤ ((k + 1 : ℕ) : ℝ≥0∞) ^ r * μ (k + 1) * z ^ (k + 1) := by
          have hzz : z ^ (k + 1) ≤ ((k + 1 : ℕ) : ℝ≥0∞) ^ r * z ^ (k + 1) := by
            calc
              z ^ (k + 1) = 1 * z ^ (k + 1) := (one_mul _).symm
              _ ≤ ((k + 1 : ℕ) : ℝ≥0∞) ^ r * z ^ (k + 1) :=
                mul_le_mul_of_nonneg_right hk (zero_le : (0 : ℝ≥0∞) ≤ z ^ (k + 1))
          calc
            μ (k + 1) * z ^ (k + 1) ≤ μ (k + 1) * (((k + 1 : ℕ) : ℝ≥0∞) ^ r * z ^ (k + 1)) := by
              gcongr
            _ = ((k + 1 : ℕ) : ℝ≥0∞) ^ r * μ (k + 1) * z ^ (k + 1) := by ring
        _ ≤ μ (k + 1) + ((k + 1 : ℕ) : ℝ≥0∞) ^ r * μ (k + 1) * z ^ (k + 1) := by
          exact le_add_of_nonneg_left (zero_le : 0 ≤ μ (k + 1))

/-- The positive-part step decreases every fixed-order moment at tilt at least one. -/
theorem extTiltedMoment_step_le (m : ℕ) (μ : PMF ℕ) (r : ℕ)
    {z : ℝ≥0∞} (hz : 1 ≤ z) :
    extTiltedMoment (step m μ) r z ≤ extTiltedMoment (sumLaw μ m) r z := by
  rw [step, extTiltedMoment_map]
  apply ENNReal.tsum_le_tsum
  intro a
  have ha : a - 1 ≤ a := Nat.sub_le _ _
  have hcast : ((a - 1 : ℕ) : ℝ≥0∞) ≤ (a : ℝ≥0∞) := by exact_mod_cast ha
  have hpow : ((a - 1 : ℕ) : ℝ≥0∞) ^ r ≤ (a : ℝ≥0∞) ^ r := by gcongr
  have hzpow : z ^ (a - 1) ≤ z ^ a := by
    exact pow_le_pow_right' hz ha
  calc
    sumLaw μ m a * ((a - 1 : ℕ) : ℝ≥0∞) ^ r * z ^ (a - 1)
        ≤ sumLaw μ m a * (a : ℝ≥0∞) ^ r * z ^ a := by gcongr
    _ = (a : ℝ≥0∞) ^ r * sumLaw μ m a * z ^ a := by ring

/-- Finiteness of a fixed-order tilted moment propagates to every independent-sum law. -/
theorem extTiltedMoment_sumLaw_ne_top (μ : PMF ℕ) {r : ℕ} (hr : 1 ≤ r)
    {z : ℝ≥0∞} (hz : 1 ≤ z) (hztop : z ≠ ∞)
    (hμ : extTiltedMoment μ r z ≠ ∞) (k : ℕ) :
    extTiltedMoment (sumLaw μ k) r z ≠ ∞ := by
  have hpgf : extPGF μ z ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hμ⟩)
      (extPGF_le_add_extTiltedMoment μ hr hz)
  induction k with
  | zero =>
      rw [sumLaw_zero, extTiltedMoment_pure]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top 0)) (ENNReal.pow_ne_top hztop)
  | succ k ih =>
      have hsum : extTiltedMoment ((sumLaw μ k).bind fun a => μ.map (a + ·)) r z ≤
          (2 : ℝ≥0∞) ^ (r - 1) *
            (extTiltedMoment (sumLaw μ k) r z * extPGF μ z +
              extPGF (sumLaw μ k) z * extTiltedMoment μ r z) :=
        extTiltedMoment_bind_add_le (sumLaw μ k) μ r z
      apply ne_top_of_le_ne_top (b := (2 : ℝ≥0∞) ^ (r - 1) *
        (extTiltedMoment (sumLaw μ k) r z * extPGF μ z +
          extPGF (sumLaw μ k) z * extTiltedMoment μ r z))
      · apply ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
        apply ENNReal.add_ne_top.mpr
        constructor
        · exact ENNReal.mul_ne_top ih hpgf
        · rw [extPGF_sumLaw]
          exact ENNReal.mul_ne_top (ENNReal.pow_ne_top hpgf) hμ
      · simpa only [sumLaw] using hsum

/-- Finiteness of a fixed-order tilted moment propagates through one model step. -/
theorem extTiltedMoment_step_ne_top {m : ℕ} (μ : PMF ℕ) {r : ℕ} (hr : 1 ≤ r)
    {z : ℝ≥0∞} (hz : 1 ≤ z) (hztop : z ≠ ∞)
    (hμ : extTiltedMoment μ r z ≠ ∞) : extTiltedMoment (step m μ) r z ≠ ∞ := by
  exact ne_top_of_le_ne_top (extTiltedMoment_sumLaw_ne_top μ hr hz hztop hμ m)
    (extTiltedMoment_step_le m μ r hz)

/-- Real masses of a PMF are summable. -/
theorem summable_pmf_toReal (μ : PMF ℕ) : Summable fun k : ℕ => (μ k).toReal := by
  apply ENNReal.summable_toReal μ.tsum_coe_ne_top

/-- Lower-order tilted moments are controlled by a higher-order one at the same tilt. -/
theorem summable_realTiltedMoment_of_le (μ : PMF ℕ) {j r : ℕ} (hjr : j ≤ r)
    {z : ℝ} (hz : 0 ≤ z)
    (h : Summable fun k : ℕ => (k : ℝ) ^ r * z ^ k * (μ k).toReal) :
    Summable fun k : ℕ => (k : ℝ) ^ j * z ^ k * (μ k).toReal := by
  have hprob : Summable fun k : ℕ => z ^ k * (μ k).toReal := by
    apply Summable.of_nonneg_of_le (fun k => by positivity) _ ((summable_pmf_toReal μ).add h)
    intro k
    cases k with
    | zero =>
        simpa using (show 0 ≤ (0 : ℝ) ^ r * (μ 0).toReal by positivity)
    | succ k =>
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ r :=
          one_le_pow₀ (by exact_mod_cast Nat.succ_pos k)
        calc
          z ^ (k + 1) * (μ (k + 1)).toReal =
              (1 * z ^ (k + 1)) * (μ (k + 1)).toReal := by rw [one_mul]
          _ ≤ (((k + 1 : ℕ) : ℝ) ^ r * z ^ (k + 1)) * (μ (k + 1)).toReal := by
            gcongr
          _ ≤ (μ (k + 1)).toReal + ((k + 1 : ℕ) : ℝ) ^ r * z ^ (k + 1) * (μ (k + 1)).toReal :=
            le_add_of_nonneg_left ENNReal.toReal_nonneg
  apply Summable.of_nonneg_of_le (fun k => by positivity) _ (hprob.add h)
  intro k
  have hk : (k : ℝ) ^ j ≤ 1 + (k : ℝ) ^ r := by
    cases k with
    | zero =>
        cases j with
        | zero => simpa using (show 0 ≤ (0 : ℝ) ^ r by positivity)
        | succ j =>
            have hnonneg : 0 ≤ 1 + (0 : ℝ) ^ r := add_nonneg zero_le_one (pow_nonneg (le_refl 0) _)
            simpa using hnonneg
    | succ k =>
        have hbase : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        have hp : ((k + 1 : ℕ) : ℝ) ^ j ≤ ((k + 1 : ℕ) : ℝ) ^ r := pow_le_pow_right₀ hbase hjr
        exact hp.trans (le_add_of_nonneg_left (zero_le_one : (0 : ℝ) ≤ 1))
  calc
    (k : ℝ) ^ j * z ^ k * (μ k).toReal
        ≤ (1 + (k : ℝ) ^ r) * z ^ k * (μ k).toReal := by gcongr
    _ = z ^ k * (μ k).toReal + (k : ℝ) ^ r * z ^ k * (μ k).toReal := by ring

/-- The initial mixture inherits every fixed-order tilted moment from `Y`. -/
theorem summable_realTiltedMoment_initLaw (Y : PMF ℕ) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (r : ℕ) (z : ℝ)
    (h : Summable fun k : ℕ => (k : ℝ) ^ r * z ^ k * (Y k).toReal) :
    Summable fun k : ℕ => (k : ℝ) ^ r * z ^ k * (initLaw Y p k).toReal := by
  apply (summable_nat_add_iff 1).mp
  have hp := (summable_nat_add_iff 1).mpr (h.mul_left p)
  apply hp.congr
  intro k
  rw [initLaw_toReal_apply_succ Y hp₀ hp₁]
  ring

/-- The required tilted moment propagates through one step, as a real summability statement. -/
theorem summable_realTiltedMoment_step {m : ℕ} (hm : 1 ≤ m) (μ : PMF ℕ) {r : ℕ} (hr : 1 ≤ r)
    (h : Summable fun k : ℕ => (k : ℝ) ^ r * (m : ℝ) ^ k * (μ k).toReal) :
    Summable fun k : ℕ => (k : ℝ) ^ r * (m : ℝ) ^ k * (step m μ k).toReal := by
  apply (summable_realTiltedMoment_iff (step m μ) r (Nat.cast_nonneg m)).mpr
  apply extTiltedMoment_step_ne_top μ hr
  · exact_mod_cast hm
  · exact ENNReal.ofReal_ne_top
  · exact (summable_realTiltedMoment_iff μ r (Nat.cast_nonneg m)).mp h

/-- Every fixed-order tilted moment propagates to every generation. -/
theorem summable_realTiltedMoment_law {m : ℕ} (hm : 1 ≤ m) (Y : PMF ℕ)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {r : ℕ} (hr : 1 ≤ r)
    (h : Summable fun k : ℕ => (k : ℝ) ^ r * (m : ℝ) ^ k * (Y k).toReal) (n : ℕ) :
    Summable fun k : ℕ => (k : ℝ) ^ r * (m : ℝ) ^ k * prob m Y p n k := by
  induction n with
  | zero => exact summable_realTiltedMoment_initLaw Y hp₀ hp₁ r (m : ℝ) h
  | succ n ih =>
      simpa only [prob, law_succ] using
        (summable_realTiltedMoment_step hm (law m Y p n) hr ih)

/-- Ordinary moments propagate through `step m` at tilt one. -/
theorem summable_realMoment_step (m : ℕ) (μ : PMF ℕ) {r : ℕ} (hr : 1 ≤ r)
    (h : Summable fun k : ℕ => (k : ℝ) ^ r * (μ k).toReal) :
    Summable fun k : ℕ => (k : ℝ) ^ r * (step m μ k).toReal := by
  have h' : Summable fun k : ℕ => (k : ℝ) ^ r * (1 : ℝ) ^ k * (μ k).toReal := by simpa using h
  have hμ1 : extTiltedMoment μ r 1 ≠ ∞ := by
    simpa using (summable_realTiltedMoment_iff μ r zero_le_one).mp h'
  have hfin : extTiltedMoment (step m μ) r (ENNReal.ofReal 1) ≠ ∞ := by
    simpa using (extTiltedMoment_step_ne_top (m := m) μ hr (z := 1) le_rfl ENNReal.one_ne_top hμ1)
  simpa using (summable_realTiltedMoment_iff (step m μ) r zero_le_one).mpr hfin

/-- Every fixed-order ordinary moment propagates to every generation. -/
theorem summable_realMoment_law (m : ℕ) (Y : PMF ℕ)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {r : ℕ} (hr : 1 ≤ r)
    (h : Summable fun k : ℕ => (k : ℝ) ^ r * (Y k).toReal) (n : ℕ) :
    Summable fun k : ℕ => (k : ℝ) ^ r * prob m Y p n k := by
  induction n with
  | zero =>
      simpa only [prob, law_zero, one_pow, mul_one] using
        (summable_realTiltedMoment_initLaw Y hp₀ hp₁ r 1 (by simpa using h))
  | succ n ih =>
      simpa only [prob, law_succ] using
        (summable_realMoment_step m (law m Y p n) hr ih)


/-- A tilt at least one controls the corresponding ordinary moment. -/
theorem summable_realMoment_of_tilted {m : ℕ} (hm : 1 ≤ m) (μ : PMF ℕ) (r : ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) ^ r * (m : ℝ) ^ k * (μ k).toReal) :
    Summable fun k : ℕ => (k : ℝ) ^ r * (μ k).toReal := by
  apply Summable.of_nonneg_of_le (fun k => by positivity) _ h
  intro k
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  calc
    (k : ℝ) ^ r * (μ k).toReal = (k : ℝ) ^ r * 1 ^ k * (μ k).toReal := by simp
    _ ≤ (k : ℝ) ^ r * (m : ℝ) ^ k * (μ k).toReal := by gcongr

/-- The standing third tilted moment propagates to every generation. -/
theorem summable_tilted_third_law {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) :
    Summable fun k : ℕ => (k : ℝ) ^ 3 * (m : ℝ) ^ k * prob m Y p n k :=
  summable_realTiltedMoment_law (by exact (show 1 ≤ 2 by decide).trans h.two_le) Y hp₀ hp₁ (by decide : 1 ≤ 3)
    h.tilted_third n

/-- Every tilted moment of order at most three is summable in every generation. -/
theorem summable_tilted_law_of_le_three {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {j : ℕ} (hj : j ≤ 3) (n : ℕ) :
    Summable fun k : ℕ => (k : ℝ) ^ j * (m : ℝ) ^ k * prob m Y p n k :=
  summable_realTiltedMoment_of_le (law m Y p n) hj (Nat.cast_nonneg m)
    (summable_tilted_third_law h hp₀ hp₁ n)

/-- The real PGF on `[0,m]` is summable at every argument. -/
theorem summable_pgf {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {s : ℝ} (hs₀ : 0 ≤ s) (hs : s ≤ m) (n : ℕ) :
    Summable fun k : ℕ => s ^ k * prob m Y p n k := by
  have hm : (0 : ℝ) ≤ m := by exact_mod_cast (by omega : 0 ≤ m)
  apply Summable.of_nonneg_of_le
    (fun k => mul_nonneg (pow_nonneg hs₀ _) (prob_nonneg m Y p n k)) _
    (summable_tilted_law_of_le_three h hp₀ hp₁ (j := 0) (by omega) n)
  intro k
  simpa using mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hs₀ hs k) (prob_nonneg m Y p n k)

/-- Every ordinary moment of order at most three is summable in every generation. -/
theorem summable_moment_law_of_le_three {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {j : ℕ} (hj : j ≤ 3) (n : ℕ) :
    Summable fun k : ℕ => (k : ℝ) ^ j * prob m Y p n k := by
  have htilt : Summable fun k : ℕ => (k : ℝ) ^ 3 * (m : ℝ) ^ k * (Y k).toReal := h.tilted_third
  have hbase : Summable fun k : ℕ => (k : ℝ) ^ 3 * (Y k).toReal :=
    summable_realMoment_of_tilted (by exact (show 1 ≤ 2 by decide).trans h.two_le) Y 3 htilt
  have hthree := summable_realMoment_law m Y hp₀ hp₁ (by decide : 1 ≤ 3) hbase n
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg (Nat.cast_nonneg k) _)
    (prob_nonneg m Y p n k)) _ ((summable_pmf_toReal (law m Y p n)).add hthree)
  intro k
  have hk : (k : ℝ) ^ j ≤ 1 + (k : ℝ) ^ 3 := by
    cases k with
    | zero =>
        cases j with
        | zero => simp
        | succ j =>
            have hn : 0 ≤ 1 + (0 : ℝ) ^ 3 := add_nonneg zero_le_one (pow_nonneg (le_refl 0) _)
            simpa using hn
    | succ k =>
        have hb : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        exact (pow_le_pow_right₀ hb hj).trans (le_add_of_nonneg_left zero_le_one)
  calc
    (k : ℝ) ^ j * prob m Y p n k ≤ (1 + (k : ℝ) ^ 3) * prob m Y p n k := by
      exact mul_le_mul_of_nonneg_right hk (prob_nonneg m Y p n k)
    _ = prob m Y p n k + (k : ℝ) ^ 3 * prob m Y p n k := by ring

/-- The defining family of `mean` is summable under the standing hypothesis. -/
theorem summable_mean {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) :
    Summable fun k : ℕ => (k : ℝ) * prob m Y p n k := by
  simpa using summable_moment_law_of_le_three h hp₀ hp₁ (j := 1) (by omega) n

/-- The defining family of the project `tiltedMoment` is summable for `j ≤ 3`. -/
theorem summable_tiltedMoment {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {j : ℕ} (hj : j ≤ 3) (n : ℕ) :
    Summable fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ j * coeff m Y p n (k + 1)) := by
  have hs := (summable_nat_add_iff 1).mpr
    (summable_tilted_law_of_le_three h hp₀ hp₁ hj n)
  have hc := hs.mul_left ((m : ℝ) - 1)
  apply hc.congr
  intro k
  simp only [prob, coeff, pow_succ, Nat.cast_add, Nat.cast_one]
  ring

/-- Real powers up to the standing third moment are summable; `q > 3` is not covered by
`StandingHyp` and must not be asserted from that hypothesis alone. -/
theorem summable_rpow_moment {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {q : ℝ} (hq : 0 < q) (hq3 : q ≤ 3) (n : ℕ) :
    Summable fun k : ℕ => (k : ℝ) ^ q * prob m Y p n k := by
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)
    (prob_nonneg m Y p n k)) _ ((summable_pmf_toReal (law m Y p n)).add
      (summable_moment_law_of_le_three h hp₀ hp₁ (j := 3) (by omega) n))
  intro k
  cases k with
  | zero => simp [Real.zero_rpow hq.ne']
  | succ k =>
      have hb : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      calc
        ((k + 1 : ℕ) : ℝ) ^ q * prob m Y p n (k + 1)
            ≤ ((k + 1 : ℕ) : ℝ) ^ (3 : ℝ) * prob m Y p n (k + 1) :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hb hq3)
                (prob_nonneg m Y p n (k + 1))
        _ = ((k + 1 : ℕ) : ℝ) ^ 3 * prob m Y p n (k + 1) := rfl
        _ ≤ prob m Y p n (k + 1) + ((k + 1 : ℕ) : ℝ) ^ 3 * prob m Y p n (k + 1) := by
              simp only [prob]
              simpa only [Real.rpow_ofNat] using
                (le_add_of_nonneg_left
                  (a := ((k + 1 : ℕ) : ℝ) ^ (3 : ℕ) * (law m Y p n (k + 1)).toReal)
                  (b := (law m Y p n (k + 1)).toReal) (prob_nonneg m Y p n (k + 1)))

/-- The standard power-slope bound used for dominated differentiation at a positive tilt. -/
theorem norm_slope_pow_mul_le {c z x : ℝ} (hc : 0 ≤ c) (hz : 0 < z)
    (hx : |x| < z) (k : ℕ) :
    ‖slope (fun y : ℝ => y ^ k * c) z x‖ ≤ (k : ℝ) * z ^ (k - 1) * c := by
  have hxne : x ≠ z := by
    intro h
    subst x
    exact (lt_irrefl |z|) (by simpa [abs_of_pos hz] using hx)
  have hdiff : x - z ≠ 0 := sub_ne_zero.mpr hxne
  have hmax : max |x| |z| = z := by
    rw [abs_of_pos hz, max_eq_right hx.le]
  have hp := abs_pow_sub_pow_le (a := x) (b := z) (n := k)
  rw [hmax] at hp
  simp only [slope, vsub_eq_sub, smul_eq_mul, ← sub_mul, Real.norm_eq_abs, abs_mul,
    abs_inv, abs_of_nonneg hc]
  calc
    |x - z|⁻¹ * (|x ^ k - z ^ k| * c)
        ≤ |x - z|⁻¹ * ((|x - z| * (k : ℝ) * z ^ (k - 1)) * c) := by
          gcongr
    _ = (k : ℝ) * z ^ (k - 1) * c := by
          field_simp
          <;> ring

/-- The power-slope bound with independent center, evaluation and dominating tilt. -/
theorem norm_slope_pow_mul_le_of_lt {c a x z : ℝ} (hc : 0 ≤ c) (hz : 0 < z)
    (ha : |a| < z) (hx : |x| < z) (k : ℕ) :
    ‖slope (fun y : ℝ => y ^ k * c) a x‖ ≤ (k : ℝ) * z ^ (k - 1) * c := by
  by_cases hxa : x = a
  · subst x
    simp [slope]
    positivity
  have hdiff : x - a ≠ 0 := sub_ne_zero.mpr hxa
  have hmax : max |x| |a| ≤ z := max_le hx.le ha.le
  have hp := abs_pow_sub_pow_le (a := x) (b := a) (n := k)
  simp only [slope, vsub_eq_sub, smul_eq_mul, ← sub_mul, Real.norm_eq_abs, abs_mul,
    abs_inv, abs_of_nonneg hc]
  calc
    |x - a|⁻¹ * (|x ^ k - a ^ k| * c)
        ≤ |x - a|⁻¹ * ((|x - a| * (k : ℝ) * max |x| |a| ^ (k - 1)) * c) := by
          gcongr
    _ ≤ |x - a|⁻¹ * ((|x - a| * (k : ℝ) * z ^ (k - 1)) * c) := by
          gcongr
    _ = (k : ℝ) * z ^ (k - 1) * c := by
          field_simp
          <;> ring

/-- Left derivatives of a real PGF at a positive tilt require only the finite first tilted
moment.  The proof uses dominated difference quotients, not analyticity beyond the tilt. -/
theorem hasDerivWithinAt_realPGF (μ : PMF ℕ) {z : ℝ} (hz : 0 < z)
    (h₀ : Summable fun k : ℕ => z ^ k * (μ k).toReal)
    (h₁ : Summable fun k : ℕ => (k : ℝ) * z ^ (k - 1) * (μ k).toReal) :
    HasDerivWithinAt (realPGF μ)
      (∑' k : ℕ, (k : ℝ) * z ^ (k - 1) * (μ k).toReal) (Set.Iic z) z := by
  have hlimit (k : ℕ) : Tendsto (slope (fun y : ℝ => y ^ k * (μ k).toReal) z)
      (𝓝[<] z) (𝓝 ((k : ℝ) * z ^ (k - 1) * (μ k).toReal)) := by
    exact ((hasDerivAt_pow k z).mul_const (μ k).toReal).tendsto_slope.mono_left
      (nhdsLT_le_nhdsNE z)
  have hbound : ∀ᶠ x in 𝓝[<] z, ∀ k : ℕ,
      ‖slope (fun y : ℝ => y ^ k * (μ k).toReal) z x‖ ≤
        (k : ℝ) * z ^ (k - 1) * (μ k).toReal := by
    filter_upwards [Ioo_mem_nhdsLT (show -z < z by linarith)] with x hx k
    exact norm_slope_pow_mul_le ENNReal.toReal_nonneg hz
      ((abs_lt).mpr ⟨hx.1, hx.2⟩) k
  have ht := tendsto_tsum_of_dominated_convergence h₁ hlimit hbound
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.Iic_sdiff_right]
  apply ht.congr'
  filter_upwards [Ioo_mem_nhdsLT (show -z < z by linarith)] with x hx
  symm
  have hxne : x ≠ z := hx.2.ne
  have hX : Summable fun k : ℕ => x ^ k * (μ k).toReal := by
    apply Summable.of_norm_bounded h₀
    intro k
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg x) ((abs_lt).mpr ⟨hx.1, hx.2⟩).le k)
      ENNReal.toReal_nonneg
  have hZ : Summable fun k : ℕ => z ^ k * (μ k).toReal := h₀
  have hsub := hX.hasSum.sub hZ.hasSum
  have hdiv := hsub.mul_left (x - z)⁻¹
  calc
    slope (realPGF μ) z x = (x - z)⁻¹ * (realPGF μ x - realPGF μ z) := rfl
    _ = ∑' k : ℕ, (x - z)⁻¹ * (x ^ k * (μ k).toReal - z ^ k * (μ k).toReal) :=
      hdiv.tsum_eq.symm
    _ = ∑' k : ℕ, slope (fun y : ℝ => y ^ k * (μ k).toReal) z x := by
      apply tsum_congr
      intro k
      rfl


/-- A finite shifted power series with nonnegative coefficients. -/
noncomputable def shiftedPGF (c : ℕ → ℝ) (q : ℕ) (z : ℝ) : ℝ :=
  ∑' k : ℕ, c k * z ^ (k - q)

/-- The termwise derivative of `shiftedPGF`. -/
noncomputable def shiftedPGFDeriv (c : ℕ → ℝ) (q : ℕ) (z : ℝ) : ℝ :=
  ∑' k : ℕ, ((k - q : ℕ) : ℝ) * c k * z ^ (k - q - 1)

/-- Left termwise differentiation of a shifted series by Tannery dominated convergence. -/
theorem hasDerivWithinAt_shiftedPGF (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k)
    (q : ℕ) {z : ℝ} (hz : 0 < z)
    (h₀ : Summable fun k : ℕ => c k * z ^ (k - q))
    (h₁ : Summable fun k : ℕ => ((k - q : ℕ) : ℝ) * c k * z ^ (k - q - 1)) :
    HasDerivWithinAt (shiftedPGF c q) (shiftedPGFDeriv c q z) (Set.Iic z) z := by
  have hlimit (k : ℕ) : Tendsto (slope (fun y : ℝ => y ^ (k - q) * c k) z)
      (𝓝[<] z) (𝓝 (((k - q : ℕ) : ℝ) * c k * z ^ (k - q - 1))) := by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      ((hasDerivAt_pow (k - q) z).mul_const (c k)).tendsto_slope.mono_left
        (nhdsLT_le_nhdsNE z)
  have hbound : ∀ᶠ x in 𝓝[<] z, ∀ k : ℕ,
      ‖slope (fun y : ℝ => y ^ (k - q) * c k) z x‖ ≤
        ((k - q : ℕ) : ℝ) * c k * z ^ (k - q - 1) := by
    filter_upwards [Ioo_mem_nhdsLT (show -z < z by linarith)] with x hx k
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      (norm_slope_pow_mul_le (hc k) hz ((abs_lt).mpr ⟨hx.1, hx.2⟩) (k - q))
  have ht := tendsto_tsum_of_dominated_convergence h₁ hlimit hbound
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.Iic_sdiff_right]
  apply ht.congr'
  filter_upwards [Ioo_mem_nhdsLT (show -z < z by linarith)] with x hx
  symm
  have hxne : x ≠ z := hx.2.ne
  have hX : Summable fun k : ℕ => c k * x ^ (k - q) := by
    apply Summable.of_norm_bounded h₀
    intro k
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hc k)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg x) ((abs_lt).mpr ⟨hx.1, hx.2⟩).le (k - q)) (hc k)
  have hZ : Summable fun k : ℕ => c k * z ^ (k - q) := h₀
  have hsub := hX.hasSum.sub hZ.hasSum
  have hdiv := hsub.mul_left (x - z)⁻¹
  calc
    slope (shiftedPGF c q) z x = (x - z)⁻¹ * (shiftedPGF c q x - shiftedPGF c q z) := rfl
    _ = ∑' k : ℕ, (x - z)⁻¹ * (c k * x ^ (k - q) - c k * z ^ (k - q)) :=
      hdiv.tsum_eq.symm
    _ = ∑' k : ℕ, slope (fun y : ℝ => y ^ (k - q) * c k) z x := by
      apply tsum_congr
      intro k
      simp only [slope, vsub_eq_sub, smul_eq_mul, mul_sub]
      ring

/-- Factorial moments are summable from an ordinary power moment of at least the same order. -/
theorem summable_factorialMoment_of_tilted (μ : PMF ℕ) {j r : ℕ} (hjr : j ≤ r)
    {z : ℝ} (hz : 1 ≤ z)
    (h : Summable fun k : ℕ => (k : ℝ) ^ r * z ^ k * (μ k).toReal) :
    Summable fun k : ℕ => (k.descFactorial j : ℝ) * z ^ (k - j) * (μ k).toReal := by
  have h0 : Summable fun k : ℕ => z ^ k * (μ k).toReal := by
    simpa only [pow_zero, one_mul] using
      (summable_realTiltedMoment_of_le μ (j := 0) (r := r) (z := z) (Nat.zero_le r) (by linarith) h)
  apply Summable.of_nonneg_of_le (fun k => by positivity) _ (h0.add h)
  intro k
  cases k with
  | zero =>
      cases j with
      | zero =>
          have hn : 0 ≤ (0 : ℝ) ^ r * z ^ 0 * (μ 0).toReal := by positivity
          simpa using hn
      | succ j =>
          have hn : 0 ≤ (μ 0).toReal + (0 : ℝ) ^ r * (μ 0).toReal := by positivity
          simpa using hn
  | succ k =>
      have hb : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hd : (((k + 1).descFactorial j : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ j := by
        exact_mod_cast Nat.descFactorial_le_pow (k + 1) j
      have hk : (((k + 1).descFactorial j : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ r :=
        hd.trans (pow_le_pow_right₀ hb hjr)
      calc
        (((k + 1).descFactorial j : ℕ) : ℝ) * z ^ (k + 1 - j) * (μ (k + 1)).toReal
            ≤ ((k + 1 : ℕ) : ℝ) ^ r * z ^ (k + 1) * (μ (k + 1)).toReal := by
              apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
              calc
                (((k + 1).descFactorial j : ℕ) : ℝ) * z ^ (k + 1 - j)
                    ≤ ((k + 1 : ℕ) : ℝ) ^ r * z ^ (k + 1 - j) :=
                      mul_le_mul_of_nonneg_right hk (pow_nonneg (by linarith) _)
                _ ≤ z ^ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ r := by
                      have hp : z ^ (k + 1 - j) ≤ z ^ (k + 1) :=
                        pow_le_pow_right₀ hz (Nat.sub_le (k + 1) j)
                      have hmul : z ^ (k + 1 - j) * ((k + 1 : ℕ) : ℝ) ^ r ≤
                          z ^ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ r :=
                        mul_le_mul_of_nonneg_right hp (by positivity)
                      simpa only [mul_comm] using hmul
                _ = ((k + 1 : ℕ) : ℝ) ^ r * z ^ (k + 1) := by ring
        _ ≤ z ^ (k + 1) * (μ (k + 1)).toReal +
              ((k + 1 : ℕ) : ℝ) ^ r * z ^ (k + 1) * (μ (k + 1)).toReal :=
            le_add_of_nonneg_left (by positivity)

/-- Factorial-moment summability is monotone in the nonnegative tilt. -/
theorem summable_factorialMoment_mono (μ : PMF ℕ) (j : ℕ) {x z : ℝ}
    (hx : 0 ≤ x) (hxz : x ≤ z)
    (h : Summable fun k : ℕ => (k.descFactorial j : ℝ) * z ^ (k - j) * (μ k).toReal) :
    Summable fun k : ℕ => (k.descFactorial j : ℝ) * x ^ (k - j) * (μ k).toReal := by
  apply Summable.of_nonneg_of_le (fun k => by positivity) _ h
  intro k
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxz (k - j)) (by positivity))
    ENNReal.toReal_nonneg

/-- Left derivatives of factorial-moment series at every positive point dominated by a larger
tilt. -/
theorem hasDerivWithinAt_factorialMoment (μ : PMF ℕ) (j : ℕ) {x z : ℝ}
    (hx : 0 < x) (hxz : x ≤ z)
    (h₀ : Summable fun k : ℕ => (k.descFactorial j : ℝ) * z ^ (k - j) * (μ k).toReal)
    (h₁ : Summable fun k : ℕ =>
      (k.descFactorial (j + 1) : ℝ) * z ^ (k - (j + 1)) * (μ k).toReal) :
    HasDerivWithinAt (factorialMoment μ j) (factorialMoment μ (j + 1) x) (Set.Iic x) x := by
  let c : ℕ → ℝ := fun k => (k.descFactorial j : ℝ) * (μ k).toReal
  have hc : ∀ k, 0 ≤ c k := fun k => by positivity
  have h0' : Summable fun k : ℕ => c k * x ^ (k - j) := by
    apply (summable_factorialMoment_mono μ j hx.le hxz h₀).congr
    intro k
    simp only [c]
    ring
  have hraw : Summable fun k : ℕ => ((k - j : ℕ) : ℝ) * c k * x ^ (k - j - 1) := by
    have hnext := summable_factorialMoment_mono μ (j + 1) hx.le hxz h₁
    apply hnext.congr
    intro k
    simp only [c, Nat.descFactorial_succ, Nat.cast_mul, Nat.sub_sub]
    ring
  have h := hasDerivWithinAt_shiftedPGF c hc j hx h0' hraw
  have hF : shiftedPGF c j = factorialMoment μ j := by
    funext y
    apply tsum_congr
    intro k
    simp only [shiftedPGF, factorialMoment, c]
    ring
  have hD : shiftedPGFDeriv c j = factorialMoment μ (j + 1) := by
    funext y
    apply tsum_congr
    intro k
    simp only [shiftedPGFDeriv, factorialMoment, c, Nat.descFactorial_succ,
      Nat.cast_mul, Nat.sub_sub]
    ring
  rwa [hF, hD] at h

/-- Full termwise differentiation at a point strictly below a dominating tilt. -/
theorem hasDerivAt_shiftedPGF_of_lt (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k)
    (q : ℕ) {x z : ℝ} (hxz : |x| < z) (hz : 0 < z)
    (h₀ : Summable fun k : ℕ => c k * z ^ (k - q))
    (h₁ : Summable fun k : ℕ => ((k - q : ℕ) : ℝ) * c k * z ^ (k - q - 1)) :
    HasDerivAt (shiftedPGF c q) (shiftedPGFDeriv c q x) x := by
  have hlimit (k : ℕ) : Tendsto (slope (fun y : ℝ => y ^ (k - q) * c k) x)
      (𝓝[≠] x) (𝓝 (((k - q : ℕ) : ℝ) * c k * x ^ (k - q - 1))) := by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      ((hasDerivAt_pow (k - q) x).mul_const (c k)).tendsto_slope
  have hbound : ∀ᶠ y in 𝓝[≠] x, ∀ k : ℕ,
      ‖slope (fun y : ℝ => y ^ (k - q) * c k) x y‖ ≤
        ((k - q : ℕ) : ℝ) * c k * z ^ (k - q - 1) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds
      (show -z < x from (abs_lt.mp hxz).1) (show x < z from (abs_lt.mp hxz).2))] with y hy k
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      (norm_slope_pow_mul_le_of_lt (hc k) hz hxz ((abs_lt).mpr ⟨hy.1, hy.2⟩) (k - q))
  have ht := tendsto_tsum_of_dominated_convergence h₁ hlimit hbound
  rw [hasDerivAt_iff_tendsto_slope]
  apply ht.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds
      (show -z < x from (abs_lt.mp hxz).1) (show x < z from (abs_lt.mp hxz).2))] with y hy
  symm
  have hY : Summable fun k : ℕ => c k * y ^ (k - q) := by
    apply Summable.of_norm_bounded h₀
    intro k
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hc k)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg y) ((abs_lt).mpr ⟨hy.1, hy.2⟩).le (k - q)) (hc k)
  have hX : Summable fun k : ℕ => c k * x ^ (k - q) := by
    apply Summable.of_norm_bounded h₀
    intro k
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hc k)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg x) hxz.le (k - q)) (hc k)
  have hsub := hY.hasSum.sub hX.hasSum
  have hdiv := hsub.mul_left (y - x)⁻¹
  calc
    slope (shiftedPGF c q) x y = (y - x)⁻¹ * (shiftedPGF c q y - shiftedPGF c q x) := rfl
    _ = ∑' k : ℕ, (y - x)⁻¹ * (c k * y ^ (k - q) - c k * x ^ (k - q)) := by
      rw [shiftedPGF, shiftedPGF]
      exact hdiv.tsum_eq.symm
    _ = ∑' k : ℕ, slope (fun y : ℝ => y ^ (k - q) * c k) x y := by
      apply tsum_congr
      intro k
      simp only [slope, vsub_eq_sub, smul_eq_mul, mul_sub]
      ring

/-- Full derivatives of factorial-moment series strictly below a dominating tilt. -/
theorem hasDerivAt_factorialMoment_of_lt (μ : PMF ℕ) (j : ℕ) {x z : ℝ}
    (hxz : |x| < z) (hz : 0 < z)
    (h₀ : Summable fun k : ℕ => (k.descFactorial j : ℝ) * z ^ (k - j) * (μ k).toReal)
    (h₁ : Summable fun k : ℕ =>
      (k.descFactorial (j + 1) : ℝ) * z ^ (k - (j + 1)) * (μ k).toReal) :
    HasDerivAt (factorialMoment μ j) (factorialMoment μ (j + 1) x) x := by
  let c : ℕ → ℝ := fun k => (k.descFactorial j : ℝ) * (μ k).toReal
  have hc : ∀ k, 0 ≤ c k := fun k => by positivity
  have h0' : Summable fun k : ℕ => c k * z ^ (k - j) := by
    apply h₀.congr
    intro k
    simp only [c]
    ring
  have hraw : Summable fun k : ℕ => ((k - j : ℕ) : ℝ) * c k * z ^ (k - j - 1) := by
    apply h₁.congr
    intro k
    simp only [c, Nat.descFactorial_succ, Nat.cast_mul, Nat.sub_sub]
    ring
  have h := hasDerivAt_shiftedPGF_of_lt c hc j hxz hz h0' hraw
  have hF : shiftedPGF c j = factorialMoment μ j := by
    funext y
    apply tsum_congr
    intro k
    simp only [shiftedPGF, factorialMoment, c]
    ring
  have hD : shiftedPGFDeriv c j = factorialMoment μ (j + 1) := by
    funext y
    apply tsum_congr
    intro k
    simp only [shiftedPGFDeriv, factorialMoment, c, Nat.descFactorial_succ,
      Nat.cast_mul, Nat.sub_sub]
    ring
  rwa [hF, hD] at h

/-- All iterated left derivatives up to a finite tilted moment order equal the factorial-moment
series.  No exponential moment beyond the tilt is required. -/
theorem iteratedDerivWithin_realPGF (μ : PMF ℕ) {z : ℝ} (hz : 1 ≤ z) {r : ℕ}
    (h : Summable fun k : ℕ => (k : ℝ) ^ r * z ^ k * (μ k).toReal)
    {j : ℕ} (hjr : j ≤ r) :
    iteratedDerivWithin j (realPGF μ) (Set.Iic z) z = factorialMoment μ j z := by
  have hz0 : 0 < z := zero_lt_one.trans_le hz
  suffices H : ∀ x : ℝ, 0 < x → x ≤ z →
      iteratedDerivWithin j (realPGF μ) (Set.Iic z) x = factorialMoment μ j x by
    exact H z hz0 le_rfl
  induction j with
  | zero =>
      intro x hx hxz
      simp only [iteratedDerivWithin_zero, factorialMoment, Nat.descFactorial_zero,
        Nat.cast_one, Nat.sub_zero, one_mul, realPGF]
  | succ j ih =>
      intro x hx hxz
      have hj : j + 1 ≤ r := hjr
      have hj0 : j ≤ r := by omega
      have h0z := summable_factorialMoment_of_tilted μ hj0 hz h
      have h1z := summable_factorialMoment_of_tilted μ hj hz h
      have hd : HasDerivWithinAt (factorialMoment μ j) (factorialMoment μ (j + 1) x)
          (Set.Iic x) x := hasDerivWithinAt_factorialMoment μ j hx hxz h0z h1z
      have hdz : HasDerivWithinAt (factorialMoment μ j) (factorialMoment μ (j + 1) x)
          (Set.Iic z) x := by
        by_cases hxe : x = z
        · simpa [hxe] using hd
        · have hlt : x < z := lt_of_le_of_ne hxz hxe
          exact (hasDerivAt_factorialMoment_of_lt μ j
            (by rw [abs_of_pos hx]; exact hlt) hz0 h0z h1z).hasDerivWithinAt
      have heq : factorialMoment μ j =ᶠ[𝓝[Set.Iic z] x]
          iteratedDerivWithin j (realPGF μ) (Set.Iic z) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx), self_mem_nhdsWithin]
          with y hy hyz
        exact (ih hj0 y hy hyz).symm
      have hd' := (heq.hasDerivWithinAt_iff (ih hj0 x hx hxz).symm).mp hdz
      rw [iteratedDerivWithin_succ]
      exact hd'.derivWithin (uniqueDiffOn_Iic z x hxz)

end DerridaRetaux
