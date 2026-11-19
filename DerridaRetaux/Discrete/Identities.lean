module

public import DerridaRetaux.Model.Moments
public import DerridaRetaux.Model.CriticalData
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Exact identities for the tilted generating functions

This module formalizes Lemma 2.1 (`lem:identities`).  All powers with a real exponent are
`Real.rpow`; powers occurring in the recursions use the corresponding natural exponent.
-/

@[expose] public section

open scoped ENNReal NNReal Topology BigOperators

namespace DerridaRetaux

open Filter Set

/-- `g_n = G_n(m)`. -/
noncomputable def g (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  realPGF (law m Y p n) (m : ℝ)

/-- `h_n(v) = (1+v) G_n(m (1+v)^(-β))`, with `β = m-1`. -/
noncomputable def h (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) (v : ℝ) : ℝ :=
  (1 + v) * realPGF (law m Y p n)
    ((m : ℝ) * (1 + v) ^ (-((m : ℝ) - 1)))

/-- `φ(v) = m(1+v) - (1+v)^m`. -/
noncomputable def varphi (m : ℕ) (v : ℝ) : ℝ :=
  (m : ℝ) * (1 + v) - (1 + v) ^ m

/-- `d_n = β E[X_n m^X_n] - g_n`. -/
noncomputable def d (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  ((m : ℝ) - 1) * (∑' k : ℕ, (k : ℝ) * (m : ℝ) ^ k * prob m Y p n k) - g m Y p n

/-- `K_n = E[X_n (β X_n - 1) m^X_n]`. -/
noncomputable def K (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) * (((m : ℝ) - 1) * k - 1) * (m : ℝ) ^ k * prob m Y p n k

/-- `P_n = E[X_n (X_n+1) (β X_n - 1) m^X_n]`. -/
noncomputable def P (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) * (k + 1) * (((m : ℝ) - 1) * k - 1) * (m : ℝ) ^ k *
    prob m Y p n k

/-- `Π_n = ∏_{j<n} g_j^β`; the exponent is the natural number `m-1`. -/
noncomputable def tiltedPi (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, g m Y p j ^ (m - 1)

@[simp] theorem tiltedPi_zero (m : ℕ) (Y : PMF ℕ) (p : ℝ) : tiltedPi m Y p 0 = 1 := by
  simp [tiltedPi]

@[simp] theorem tiltedPi_succ (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) :
    tiltedPi m Y p (n + 1) = tiltedPi m Y p n * g m Y p n ^ (m - 1) := by
  simp [tiltedPi, Finset.prod_range_succ, mul_comm]

/-- The subtraction-free extended form of `eq:G`, valid also for infinite values. -/
theorem extPGF_excess_identity (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ)
    {z : ℝ≥0∞} (hz : z ≠ 0) :
    z * extPGF (law m Y p (n + 1)) z + (law m Y p n 0) ^ m =
      extPGF (law m Y p n) z ^ m + z * (law m Y p n 0) ^ m :=
  extPGF_law_recurrence m Y p n hz

/-- The finite real form of `eq:G`, with division by the positive argument. -/
theorem pgf_identity {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) {z : ℝ} (hz : 0 < z) (hzm : z ≤ m) :
    realPGF (law m Y p (n + 1)) z = z⁻¹ * realPGF (law m Y p n) z ^ m +
      (1 - z⁻¹) * prob m Y p n 0 ^ m := by
  have hsum := summable_pgf h hp₀ hp₁ hz.le hzm n
  have hfin : extPGF (law m Y p n) (ENNReal.ofReal z) ≠ ∞ :=
    (summable_realPGF_iff (law m Y p n) hz.le).mp hsum
  have hrec := pgf_law_recurrence m Y p n hz hfin
  rw [← realPGF_law, ← realPGF_law] at hrec
  field_simp
  linarith

/-- The excess identity `z (G_{n+1}-ζ_n^m) = G_n^m-ζ_n^m`. -/
theorem pgf_excess_identity {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) {z : ℝ} (hz : 0 < z) (hzm : z ≤ m) :
    z * (realPGF (law m Y p (n + 1)) z - prob m Y p n 0 ^ m) =
      realPGF (law m Y p n) z ^ m - prob m Y p n 0 ^ m := by
  rw [pgf_identity h hp₀ hp₁ n hz hzm]
  field_simp
  ring

/-- The tilt argument `q(v) = m(1+v)^(-β)`. -/
private noncomputable def q (m : ℕ) (v : ℝ) : ℝ :=
  (m : ℝ) * (1 + v) ^ (-((m : ℝ) - 1))

private lemma q_pos {m : ℕ} (hm : 2 ≤ m) {v : ℝ} (hv : 0 ≤ v) : 0 < q m v := by
  have hm0 : (0 : ℝ) < m := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hm)
  exact mul_pos hm0 (Real.rpow_pos_of_pos (by linarith) _)

private lemma q_le_tilt {m : ℕ} (hm : 2 ≤ m) {v : ℝ} (hv : 0 ≤ v) : q m v ≤ m := by
  have hm0 : (0 : ℝ) < m := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hm)
  have hβ : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    linarith
  have hp : (1 + v : ℝ) ^ (-((m : ℝ) - 1)) ≤ 1 := by
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  simpa [q] using mul_le_of_le_one_right hm0.le hp

/-- `eq:h`, the recurrence after the change of variables. -/
theorem h_identity {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    h m Y p (n + 1) v = (m : ℝ)⁻¹ *
      (h m Y p n v ^ m + prob m Y p n 0 ^ m * varphi m v) := by
  have hm0 : (0 : ℝ) < m := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hh.two_le)
  have hq : q m v = (m : ℝ) * (1 + v) ^ (-((m : ℝ) - 1)) := rfl
  have hr := pgf_identity hh hp₀ hp₁ n (q_pos hh.two_le hv) (q_le_tilt hh.two_le hv)
  have hz : q m v ≠ 0 := ne_of_gt (q_pos hh.two_le hv)
  have hqp : q m v * (1 + v) ^ ((m : ℝ) - 1) = m := by
    rw [hq, mul_assoc, ← Real.rpow_add (by linarith : (0 : ℝ) < 1 + v)]
    simp
  have hqinv : (q m v)⁻¹ = (m : ℝ)⁻¹ * (1 + v) ^ ((m : ℝ) - 1) := by
    field_simp [hz, hm0.ne']
    nlinarith [hqp]
  have hβ : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub ((by decide : 1 ≤ 2).trans hh.two_le), Nat.cast_one]
  have hpowβ : (1 + v : ℝ) ^ ((m : ℝ) - 1) = (1 + v) ^ (m - 1) := by
    rw [hβ, Real.rpow_natCast]
  have hpow : (1 + v) * (1 + v) ^ (m - 1) = (1 + v) ^ m := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
      (ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) hh.two_le))
    simp [pow_succ']
  change (1 + v) * realPGF (law m Y p (n + 1)) (q m v) = (m : ℝ)⁻¹ *
    (((1 + v) * realPGF (law m Y p n) (q m v)) ^ m +
      prob m Y p n 0 ^ m * varphi m v)
  rw [hr, hqinv, hpowβ, mul_pow, varphi]
  field_simp [hm0.ne']
  linear_combination (realPGF (law m Y p n) (q m v) ^ m) * hpow -
    prob m Y p n 0 ^ m * hpow

private noncomputable def qDeriv (m : ℕ) (v : ℝ) : ℝ :=
  -(m : ℝ) * ((m : ℝ) - 1) * (1 + v) ^ (-((m : ℝ) - 1) - 1)

private noncomputable def qDeriv2 (m : ℕ) (v : ℝ) : ℝ :=
  (m : ℝ) * ((m : ℝ) - 1) * m * (1 + v) ^ (-((m : ℝ) - 1) - 2)

private noncomputable def qDeriv3 (m : ℕ) (v : ℝ) : ℝ :=
  -(m : ℝ) * ((m : ℝ) - 1) * m * (m + 1) *
    (1 + v) ^ (-((m : ℝ) - 1) - 3)

private noncomputable def hDeriv1 (m : ℕ) (μ : PMF ℕ) (v : ℝ) : ℝ :=
  realPGF μ (q m v) + (1 + v) * factorialMoment μ 1 (q m v) * qDeriv m v

private noncomputable def hDeriv2 (m : ℕ) (μ : PMF ℕ) (v : ℝ) : ℝ :=
  2 * factorialMoment μ 1 (q m v) * qDeriv m v +
    (1 + v) * (factorialMoment μ 2 (q m v) * qDeriv m v ^ 2 +
      factorialMoment μ 1 (q m v) * qDeriv2 m v)

private noncomputable def hDeriv3 (m : ℕ) (μ : PMF ℕ) (v : ℝ) : ℝ :=
  3 * (factorialMoment μ 2 (q m v) * qDeriv m v ^ 2 +
      factorialMoment μ 1 (q m v) * qDeriv2 m v) +
    (1 + v) * (factorialMoment μ 3 (q m v) * qDeriv m v ^ 3 +
      3 * factorialMoment μ 2 (q m v) * qDeriv m v * qDeriv2 m v +
      factorialMoment μ 1 (q m v) * qDeriv3 m v)

private lemma hasDerivAt_one_add (v : ℝ) : HasDerivAt (fun w : ℝ => 1 + w) 1 v := by
  simpa using (hasDerivAt_id v).const_add (1 : ℝ)

private lemma hasDerivAt_q {m : ℕ} (_hm : 2 ≤ m) {v : ℝ} (hv : 0 ≤ v) :
    HasDerivAt (q m) (qDeriv m v) v := by
  have hr := (hasDerivAt_one_add v).rpow_const
    (p := -((m : ℝ) - 1)) (Or.inl (by linarith : 1 + v ≠ 0))
  have hd := hr.const_mul (m : ℝ)
  convert hd using 1
  · rfl
  · simp only [qDeriv]
    ring

private lemma hasDerivAt_qDeriv {m : ℕ} (_hm : 2 ≤ m) {v : ℝ} (hv : 0 ≤ v) :
    HasDerivAt (qDeriv m) (qDeriv2 m v) v := by
  have hr := (hasDerivAt_one_add v).rpow_const
    (p := -((m : ℝ) - 1) - 1) (Or.inl (by linarith : 1 + v ≠ 0))
  have hd := hr.const_mul (-(m : ℝ) * ((m : ℝ) - 1))
  convert hd using 1
  · rfl
  · simp only [qDeriv2]
    ring

private lemma hasDerivAt_qDeriv2 {m : ℕ} (_hm : 2 ≤ m) {v : ℝ} (hv : 0 ≤ v) :
    HasDerivAt (qDeriv2 m) (qDeriv3 m v) v := by
  have hr := (hasDerivAt_one_add v).rpow_const
    (p := -((m : ℝ) - 1) - 2) (Or.inl (by linarith : 1 + v ≠ 0))
  have hd := hr.const_mul ((m : ℝ) * ((m : ℝ) - 1) * m)
  convert hd using 1
  · rfl
  · simp only [qDeriv3]
    ring

private lemma factorialMoment_zero_eq (μ : PMF ℕ) (z : ℝ) :
    factorialMoment μ 0 z = realPGF μ z := by
  simp [factorialMoment, realPGF]

private lemma hasDerivWithinAt_factorialMoment_tilt {m : ℕ} (hm : 2 ≤ m)
    (μ : PMF ℕ) (j : ℕ) (hj : j + 1 ≤ 3)
    (htilt : Summable fun k : ℕ => (k : ℝ) ^ 3 * (m : ℝ) ^ k * (μ k).toReal)
    {x : ℝ} (hx : 0 < x) (hxm : x ≤ m) :
    HasDerivWithinAt (factorialMoment μ j) (factorialMoment μ (j + 1) x)
      (Set.Iic (m : ℝ)) x := by
  have hm0 : (0 : ℝ) < m := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hm)
  have hm1 : (1 : ℝ) ≤ m := by
    exact_mod_cast ((by decide : 1 ≤ 2).trans hm)
  have h0 := summable_factorialMoment_of_tilted μ (j := j) (r := 3) (by omega) hm1 htilt
  have h1 := summable_factorialMoment_of_tilted μ (j := j + 1) (r := 3) hj hm1 htilt
  by_cases hxe : x = m
  · subst x
    exact hasDerivWithinAt_factorialMoment μ j hx hxm h0 h1
  · have hlt : x < m := lt_of_le_of_ne hxm hxe
    exact (hasDerivAt_factorialMoment_of_lt μ j
      (by rw [abs_of_pos hx]; exact hlt) hm0 h0 h1).hasDerivWithinAt

private lemma hasDerivWithinAt_comp_factorial {m : ℕ} (hm : 2 ≤ m)
    (μ : PMF ℕ) (j : ℕ) (hj : j + 1 ≤ 3)
    (htilt : Summable fun k : ℕ => (k : ℝ) ^ 3 * (m : ℝ) ^ k * (μ k).toReal)
    {v : ℝ} (hv : 0 ≤ v) :
    HasDerivWithinAt (fun w => factorialMoment μ j (q m w))
      (factorialMoment μ (j + 1) (q m v) * qDeriv m v) (Set.Ici 0) v := by
  have hf := hasDerivWithinAt_factorialMoment_tilt hm μ j hj htilt (q_pos hm hv) (q_le_tilt hm hv)
  exact hf.comp v (hasDerivAt_q hm hv).hasDerivWithinAt (fun _ hw => q_le_tilt hm hw)

private lemma hasDerivWithinAt_h_normal {m : ℕ} (hm : 2 ≤ m)
    (μ : PMF ℕ)
    (htilt : Summable fun k : ℕ => (k : ℝ) ^ 3 * (m : ℝ) ^ k * (μ k).toReal)
    {v : ℝ} (hv : 0 ≤ v) :
    HasDerivWithinAt (fun w => (1 + w) * realPGF μ (q m w))
      (hDeriv1 m μ v) (Set.Ici 0) v := by
  have hG := hasDerivWithinAt_comp_factorial hm μ 0 (by omega) htilt hv
  simp_rw [factorialMoment_zero_eq] at hG
  have hd := (hasDerivAt_one_add v).hasDerivWithinAt.mul hG
  convert hd using 1
  dsimp [hDeriv1]
  ring

private lemma hasDerivWithinAt_hDeriv1_normal {m : ℕ} (hm : 2 ≤ m)
    (μ : PMF ℕ)
    (htilt : Summable fun k : ℕ => (k : ℝ) ^ 3 * (m : ℝ) ^ k * (μ k).toReal)
    {v : ℝ} (hv : 0 ≤ v) :
    HasDerivWithinAt (hDeriv1 m μ) (hDeriv2 m μ v) (Set.Ici 0) v := by
  have hG := hasDerivWithinAt_comp_factorial hm μ 0 (by omega) htilt hv
  simp_rw [factorialMoment_zero_eq] at hG
  have h1 := hasDerivWithinAt_comp_factorial hm μ 1 (by omega) htilt hv
  norm_num at hG h1
  have hd := hG.add ((hasDerivAt_one_add v).hasDerivWithinAt.mul
    (h1.mul (hasDerivAt_qDeriv hm hv).hasDerivWithinAt))
  convert hd using 1
  · funext w
    simp only [hDeriv1, Pi.add_apply, Pi.mul_apply]
    ring
  · dsimp [hDeriv2]
    ring

private lemma hasDerivWithinAt_hDeriv2_normal {m : ℕ} (hm : 2 ≤ m)
    (μ : PMF ℕ)
    (htilt : Summable fun k : ℕ => (k : ℝ) ^ 3 * (m : ℝ) ^ k * (μ k).toReal)
    {v : ℝ} (hv : 0 ≤ v) :
    HasDerivWithinAt (hDeriv2 m μ) (hDeriv3 m μ v) (Set.Ici 0) v := by
  have h1 := hasDerivWithinAt_comp_factorial hm μ 1 (by omega) htilt hv
  have h2 := hasDerivWithinAt_comp_factorial hm μ 2 (by omega) htilt hv
  norm_num at h1 h2
  have hq : HasDerivWithinAt (qDeriv m) (qDeriv2 m v) (Set.Ici 0) v :=
    (hasDerivAt_qDeriv hm hv).hasDerivWithinAt
  have hq2 : HasDerivWithinAt (qDeriv2 m) (qDeriv3 m v) (Set.Ici 0) v :=
    (hasDerivAt_qDeriv2 hm hv).hasDerivWithinAt
  have hfirst := (h1.mul hq).const_mul 2
  have hA := h2.mul (hq.pow 2)
  have hB := h1.mul hq2
  have hd := hfirst.add ((hasDerivAt_one_add v).hasDerivWithinAt.mul (hA.add hB))
  convert hd using 1
  · funext w
    simp only [hDeriv2, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    ring
  · dsimp [hDeriv3]
    ring

private lemma pow_mul_factorialMoment_tilt {m : ℕ} (_hm : 0 < m) (μ : PMF ℕ) (j : ℕ)
    (hF : Summable fun k : ℕ => (k.descFactorial j : ℝ) * (m : ℝ) ^ (k - j) * (μ k).toReal) :
    (m : ℝ) ^ j * factorialMoment μ j (m : ℝ) =
      ∑' k : ℕ, (k.descFactorial j : ℝ) * (m : ℝ) ^ k * (μ k).toReal := by
  rw [factorialMoment, ← hF.tsum_mul_left ((m : ℝ) ^ j)]
  apply tsum_congr
  intro k
  by_cases hkj : k < j
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hkj]
    simp
  · have hp : (m : ℝ) ^ j * (m : ℝ) ^ (k - j) = (m : ℝ) ^ k := by
      rw [← pow_add]
      congr 1
      omega
    calc
      (m : ℝ) ^ j * ((k.descFactorial j : ℝ) * (m : ℝ) ^ (k - j) * (μ k).toReal) =
          (k.descFactorial j : ℝ) * ((m : ℝ) ^ j * (m : ℝ) ^ (k - j)) * (μ k).toReal := by ring
      _ = (k.descFactorial j : ℝ) * (m : ℝ) ^ k * (μ k).toReal := by rw [hp]

private lemma summable_factorial_tilt_of_third {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (htilt : Summable fun k : ℕ => (k : ℝ) ^ 3 * (m : ℝ) ^ k * (μ k).toReal)
    {j : ℕ} (hj : j ≤ 3) :
    Summable fun k : ℕ => (k.descFactorial j : ℝ) * (m : ℝ) ^ (k - j) * (μ k).toReal := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast ((by decide : 1 ≤ 2).trans hm)
  exact summable_factorialMoment_of_tilted μ hj hm1 htilt

private lemma summable_moment_tilt_of_third {m : ℕ} (_hm : 2 ≤ m) (μ : PMF ℕ)
    (htilt : Summable fun k : ℕ => (k : ℝ) ^ 3 * (m : ℝ) ^ k * (μ k).toReal)
    {j : ℕ} (hj : j ≤ 3) :
    Summable fun k : ℕ => (k : ℝ) ^ j * (m : ℝ) ^ k * (μ k).toReal :=
  summable_realTiltedMoment_of_le μ hj (Nat.cast_nonneg m) htilt

private lemma tilt_mul_factorialMoment_one {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (htilt : Summable fun k : ℕ => (k : ℝ) ^ 3 * (m : ℝ) ^ k * (μ k).toReal) :
    (m : ℝ) * factorialMoment μ 1 (m : ℝ) = realTiltedMoment μ 1 (m : ℝ) := by
  have hm0 : 0 < m := lt_of_lt_of_le (by decide : 0 < 2) hm
  simpa [realTiltedMoment] using
    (pow_mul_factorialMoment_tilt hm0 μ 1
      (summable_factorial_tilt_of_third hm μ htilt (by omega)))

private lemma cast_descFactorial_two_real (k : ℕ) :
    (k.descFactorial 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
  cases k with
  | zero => simp
  | succ k => simp [Nat.descFactorial_succ]; ring

private lemma tilt_mul_factorialMoment_two {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (htilt : Summable fun k : ℕ => (k : ℝ) ^ 3 * (m : ℝ) ^ k * (μ k).toReal) :
    (m : ℝ) ^ 2 * factorialMoment μ 2 (m : ℝ) =
      realTiltedMoment μ 2 (m : ℝ) - realTiltedMoment μ 1 (m : ℝ) := by
  have hm0 : 0 < m := lt_of_lt_of_le (by decide : 0 < 2) hm
  have h1 := summable_moment_tilt_of_third hm μ htilt (j := 1) (by omega)
  have h2 := summable_moment_tilt_of_third hm μ htilt (j := 2) (by omega)
  have hs := (h2.hasSum.sub h1.hasSum).tsum_eq
  rw [pow_mul_factorialMoment_tilt hm0 μ 2
      (summable_factorial_tilt_of_third hm μ htilt (by omega)),
    realTiltedMoment, realTiltedMoment, ← hs]
  apply tsum_congr
  intro k
  rw [cast_descFactorial_two_real]
  ring

private lemma cast_descFactorial_three (k : ℕ) :
    (k.descFactorial 3 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
  cases k with
  | zero => simp
  | succ k =>
      cases k with
      | zero => simp
      | succ k =>
          simp [Nat.descFactorial_succ]
          ring

private lemma tilt_mul_factorialMoment_three {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (htilt : Summable fun k : ℕ => (k : ℝ) ^ 3 * (m : ℝ) ^ k * (μ k).toReal) :
    (m : ℝ) ^ 3 * factorialMoment μ 3 (m : ℝ) =
      realTiltedMoment μ 3 (m : ℝ) - 3 * realTiltedMoment μ 2 (m : ℝ) +
        2 * realTiltedMoment μ 1 (m : ℝ) := by
  have hm0 : 0 < m := lt_of_lt_of_le (by decide : 0 < 2) hm
  have h1 := summable_moment_tilt_of_third hm μ htilt (j := 1) (by omega)
  have h2 := summable_moment_tilt_of_third hm μ htilt (j := 2) (by omega)
  have h3 := summable_moment_tilt_of_third hm μ htilt (j := 3) (by omega)
  have hs := ((h3.hasSum.sub (h2.hasSum.mul_left 3)).add (h1.hasSum.mul_left 2)).tsum_eq
  rw [pow_mul_factorialMoment_tilt hm0 μ 3
      (summable_factorial_tilt_of_third hm μ htilt (by omega)),
    realTiltedMoment, realTiltedMoment, realTiltedMoment, ← hs]
  apply tsum_congr
  intro k
  rw [cast_descFactorial_three]
  ring

private lemma hDeriv1_zero {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (htilt : Summable fun k : ℕ => (k : ℝ) ^ 3 * (m : ℝ) ^ k * (μ k).toReal) :
    hDeriv1 m μ 0 =
      realPGF μ (m : ℝ) - ((m : ℝ) - 1) * realTiltedMoment μ 1 (m : ℝ) := by
  rw [← tilt_mul_factorialMoment_one hm μ htilt]
  simp [hDeriv1, q, qDeriv]
  ring

private lemma hDeriv2_zero {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (htilt : Summable fun k : ℕ => (k : ℝ) ^ 3 * (m : ℝ) ^ k * (μ k).toReal) :
    hDeriv2 m μ 0 = ((m : ℝ) - 1) *
      (((m : ℝ) - 1) * realTiltedMoment μ 2 (m : ℝ) - realTiltedMoment μ 1 (m : ℝ)) := by
  calc
    hDeriv2 m μ 0 = ((m : ℝ) - 1) ^ 2 *
        (realTiltedMoment μ 2 (m : ℝ) - realTiltedMoment μ 1 (m : ℝ)) +
        ((m : ℝ) - 1) * (((m : ℝ) - 1) - 1) * realTiltedMoment μ 1 (m : ℝ) := by
      rw [← tilt_mul_factorialMoment_two hm μ htilt, ← tilt_mul_factorialMoment_one hm μ htilt]
      simp [hDeriv2, q, qDeriv, qDeriv2]
      ring
    _ = _ := by ring

private lemma hDeriv3_zero {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (htilt : Summable fun k : ℕ => (k : ℝ) ^ 3 * (m : ℝ) ^ k * (μ k).toReal) :
    hDeriv3 m μ 0 = -((m : ℝ) - 1) ^ 3 * realTiltedMoment μ 3 (m : ℝ) +
      ((m : ℝ) - 1) * realTiltedMoment μ 1 (m : ℝ) := by
  calc
    hDeriv3 m μ 0 = -((m : ℝ) - 1) ^ 3 *
        (realTiltedMoment μ 3 (m : ℝ) - 3 * realTiltedMoment μ 2 (m : ℝ) +
          2 * realTiltedMoment μ 1 (m : ℝ)) -
        3 * ((m : ℝ) - 1) ^ 3 *
          (realTiltedMoment μ 2 (m : ℝ) - realTiltedMoment μ 1 (m : ℝ)) -
        ((m : ℝ) - 1) * (((m : ℝ) - 1) ^ 2 - 1) * realTiltedMoment μ 1 (m : ℝ) := by
      rw [← tilt_mul_factorialMoment_three hm μ htilt,
        ← tilt_mul_factorialMoment_two hm μ htilt, ← tilt_mul_factorialMoment_one hm μ htilt]
      simp [hDeriv3, q, qDeriv, qDeriv2, qDeriv3]
      ring
    _ = _ := by ring

private lemma K_eq_moments {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (htilt : Summable fun k : ℕ => (k : ℝ) ^ 3 * (m : ℝ) ^ k * (μ k).toReal)
    (Y : PMF ℕ) (p : ℝ) (n : ℕ) (hμ : μ = law m Y p n) :
    K m Y p n = ((m : ℝ) - 1) * realTiltedMoment μ 2 (m : ℝ) -
      realTiltedMoment μ 1 (m : ℝ) := by
  subst μ
  have h1 := summable_moment_tilt_of_third hm (law m Y p n) htilt (j := 1) (by omega)
  have h2 := summable_moment_tilt_of_third hm (law m Y p n) htilt (j := 2) (by omega)
  have hs := ((h2.hasSum.mul_left ((m : ℝ) - 1)).sub h1.hasSum).tsum_eq
  rw [K, realTiltedMoment, realTiltedMoment, ← hs]
  apply tsum_congr
  intro k
  simp [prob]
  ring

private lemma P_eq_moments {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (htilt : Summable fun k : ℕ => (k : ℝ) ^ 3 * (m : ℝ) ^ k * (μ k).toReal)
    (Y : PMF ℕ) (p : ℝ) (n : ℕ) (hμ : μ = law m Y p n) :
    P m Y p n = ((m : ℝ) - 1) * realTiltedMoment μ 3 (m : ℝ) +
      ((m : ℝ) - 2) * realTiltedMoment μ 2 (m : ℝ) - realTiltedMoment μ 1 (m : ℝ) := by
  subst μ
  have h1 := summable_moment_tilt_of_third hm (law m Y p n) htilt (j := 1) (by omega)
  have h2 := summable_moment_tilt_of_third hm (law m Y p n) htilt (j := 2) (by omega)
  have h3 := summable_moment_tilt_of_third hm (law m Y p n) htilt (j := 3) (by omega)
  have hs := (((h3.hasSum.mul_left ((m : ℝ) - 1)).add
    (h2.hasSum.mul_left ((m : ℝ) - 2))).sub h1.hasSum).tsum_eq
  rw [P, realTiltedMoment, realTiltedMoment, realTiltedMoment, ← hs]
  apply tsum_congr
  intro k
  simp [prob]
  ring

private lemma hasDerivWithinAt_h {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    HasDerivWithinAt (h m Y p n) (hDeriv1 m (law m Y p n) v) (Set.Ici 0) v := by
  exact hasDerivWithinAt_h_normal hh.two_le (law m Y p n)
    (summable_tilted_third_law hh hp₀ hp₁ n) hv

private lemma derivWithin_h_eq {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    derivWithin (h m Y p n) (Set.Ici 0) v = hDeriv1 m (law m Y p n) v :=
  (hasDerivWithinAt_h hh hp₀ hp₁ n hv).derivWithin (uniqueDiffOn_Ici 0 v hv)

private lemma hasDerivWithinAt_derivWithin_h {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    HasDerivWithinAt (derivWithin (h m Y p n) (Set.Ici 0))
      (hDeriv2 m (law m Y p n) v) (Set.Ici 0) v := by
  have heq : derivWithin (h m Y p n) (Set.Ici 0) =ᶠ[𝓝[Set.Ici 0] v]
      hDeriv1 m (law m Y p n) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact derivWithin_h_eq hh hp₀ hp₁ n hw
  exact (heq.hasDerivWithinAt_iff (derivWithin_h_eq hh hp₀ hp₁ n hv)).mpr
    (hasDerivWithinAt_hDeriv1_normal hh.two_le (law m Y p n)
      (summable_tilted_third_law hh hp₀ hp₁ n) hv)

private lemma derivWithin_derivWithin_h_eq {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    derivWithin (derivWithin (h m Y p n) (Set.Ici 0)) (Set.Ici 0) v =
      hDeriv2 m (law m Y p n) v :=
  (hasDerivWithinAt_derivWithin_h hh hp₀ hp₁ n hv).derivWithin (uniqueDiffOn_Ici 0 v hv)

/-- The first right derivative in Lemma 2.1(iii): `h_n'(0) = -d_n`. -/
theorem hasDerivWithinAt_h_zero {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) :
    HasDerivWithinAt (h m Y p n) (-d m Y p n) (Set.Ici 0) 0 := by
  have htilt := summable_tilted_third_law hh hp₀ hp₁ n
  have hd := hasDerivWithinAt_h hh hp₀ hp₁ n (le_refl 0)
  have hval : hDeriv1 m (law m Y p n) 0 = -d m Y p n := by
    rw [hDeriv1_zero hh.two_le (law m Y p n) htilt]
    simp only [d, g, realTiltedMoment, pow_one, prob]
    ring
  rw [← hval]
  exact hd

/-- The second right derivative in Lemma 2.1(iii): `h_n''(0) = β K_n`. -/
theorem hasDerivWithinAt_derivWithin_h_zero {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) :
    HasDerivWithinAt (derivWithin (h m Y p n) (Set.Ici 0))
      (((m : ℝ) - 1) * K m Y p n) (Set.Ici 0) 0 := by
  have htilt := summable_tilted_third_law hh hp₀ hp₁ n
  have hd := hasDerivWithinAt_derivWithin_h hh hp₀ hp₁ n (le_refl 0)
  rw [K_eq_moments hh.two_le (law m Y p n) htilt Y p n rfl]
  rw [← hDeriv2_zero hh.two_le (law m Y p n) htilt]
  exact hd

/-- The third right derivative in Lemma 2.1(iii):
`h_n³(0) = -β² P_n + (m-2)β K_n`. -/
theorem hasDerivWithinAt_derivWithin_derivWithin_h_zero {m : ℕ} {Y : PMF ℕ}
    (hh : StandingHyp m Y) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) :
    HasDerivWithinAt (derivWithin (derivWithin (h m Y p n) (Set.Ici 0)) (Set.Ici 0))
      (-((m : ℝ) - 1) ^ 2 * P m Y p n + ((m : ℝ) - 2) * ((m : ℝ) - 1) * K m Y p n)
      (Set.Ici 0) 0 := by
  have htilt := summable_tilted_third_law hh hp₀ hp₁ n
  have heq : derivWithin (derivWithin (h m Y p n) (Set.Ici 0)) (Set.Ici 0) =ᶠ[𝓝[Set.Ici 0] 0]
      hDeriv2 m (law m Y p n) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact derivWithin_derivWithin_h_eq hh hp₀ hp₁ n hw
  have hd := (heq.hasDerivWithinAt_iff (derivWithin_derivWithin_h_eq hh hp₀ hp₁ n (le_refl 0))).mpr
    (hasDerivWithinAt_hDeriv2_normal hh.two_le (law m Y p n) htilt (le_refl 0))
  rw [K_eq_moments hh.two_le (law m Y p n) htilt Y p n rfl,
    P_eq_moments hh.two_le (law m Y p n) htilt Y p n rfl]
  convert hd using 1
  rw [hDeriv3_zero hh.two_le (law m Y p n) htilt]
  ring

private noncomputable def varphiDeriv (m : ℕ) (v : ℝ) : ℝ :=
  (m : ℝ) * (1 - (1 + v) ^ (m - 1))

private noncomputable def varphiDeriv2 (m : ℕ) (v : ℝ) : ℝ :=
  -(m : ℝ) * ((m : ℝ) - 1) * (1 + v) ^ (m - 2)

private noncomputable def varphiDeriv3 (m : ℕ) (v : ℝ) : ℝ :=
  -(m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * (1 + v) ^ (m - 3)

private noncomputable def recH (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) (v : ℝ) : ℝ :=
  (m : ℝ)⁻¹ * (h m Y p n v ^ m + prob m Y p n 0 ^ m * varphi m v)

private noncomputable def recHDeriv1 (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) (v : ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ((m : ℝ) * h m Y p n v ^ (m - 1) * hDeriv1 m (law m Y p n) v +
    prob m Y p n 0 ^ m * varphiDeriv m v)

private noncomputable def recHDeriv2 (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) (v : ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ((m : ℝ) * ((m : ℝ) - 1) * h m Y p n v ^ (m - 2) *
      hDeriv1 m (law m Y p n) v ^ 2 +
    (m : ℝ) * h m Y p n v ^ (m - 1) * hDeriv2 m (law m Y p n) v +
    prob m Y p n 0 ^ m * varphiDeriv2 m v)

private noncomputable def recHDeriv3 (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) (v : ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * h m Y p n v ^ (m - 3) *
      hDeriv1 m (law m Y p n) v ^ 3 +
    3 * (m : ℝ) * ((m : ℝ) - 1) * h m Y p n v ^ (m - 2) *
      hDeriv1 m (law m Y p n) v * hDeriv2 m (law m Y p n) v +
    (m : ℝ) * h m Y p n v ^ (m - 1) * hDeriv3 m (law m Y p n) v +
    prob m Y p n 0 ^ m * varphiDeriv3 m v)

private lemma hasDerivAt_varphi (m : ℕ) (v : ℝ) :
    HasDerivAt (varphi m) (varphiDeriv m v) v := by
  have hd := ((hasDerivAt_one_add v).const_mul (m : ℝ)).sub ((hasDerivAt_one_add v).pow m)
  convert hd using 1
  · rfl
  · dsimp [varphiDeriv]
    ring

private lemma hasDerivAt_varphiDeriv {m : ℕ} (hm : 2 ≤ m) (v : ℝ) :
    HasDerivAt (varphiDeriv m) (varphiDeriv2 m v) v := by
  have hp := ((hasDerivAt_one_add v).pow (m - 1)).const_sub (1 : ℝ)
  have hd := hp.const_mul (m : ℝ)
  convert hd using 1
  · rfl
  · dsimp [varphiDeriv2]
    have he : m - 1 - 1 = m - 2 := by omega
    rw [he, Nat.cast_sub ((by decide : 1 ≤ 2).trans hm), Nat.cast_one]
    ring

private lemma hasDerivAt_varphiDeriv2 {m : ℕ} (hm : 2 ≤ m) (v : ℝ) :
    HasDerivAt (varphiDeriv2 m) (varphiDeriv3 m v) v := by
  have hd := ((hasDerivAt_one_add v).pow (m - 2)).const_mul
    (-(m : ℝ) * ((m : ℝ) - 1))
  convert hd using 1
  · rfl
  · dsimp [varphiDeriv3]
    have he : m - 2 - 1 = m - 3 := by omega
    rw [he, Nat.cast_sub hm]
    norm_num
    ring

private lemma hasDerivWithinAt_recH {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    HasDerivWithinAt (recH m Y p n) (recHDeriv1 m Y p n v) (Set.Ici 0) v := by
  have hn := hasDerivWithinAt_h hh hp₀ hp₁ n hv
  have hd := (hn.pow m).add
    (((hasDerivAt_varphi m v).hasDerivWithinAt).const_mul (prob m Y p n 0 ^ m))
  have hd' := hd.const_mul (m : ℝ)⁻¹
  convert hd' using 1 <;> rfl

private lemma hasDerivWithinAt_recHDeriv1 {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    HasDerivWithinAt (recHDeriv1 m Y p n) (recHDeriv2 m Y p n v) (Set.Ici 0) v := by
  have hn := hasDerivWithinAt_h hh hp₀ hp₁ n hv
  have hn1 := hasDerivWithinAt_hDeriv1_normal hh.two_le (law m Y p n)
    (summable_tilted_third_law hh hp₀ hp₁ n) hv
  have hA := ((hn.pow (m - 1)).mul hn1).const_mul (m : ℝ)
  have hB := ((hasDerivAt_varphiDeriv hh.two_le v).hasDerivWithinAt (s := Set.Ici 0)).const_mul
    (prob m Y p n 0 ^ m)
  have hd := (hA.add hB).const_mul (m : ℝ)⁻¹
  convert hd using 1
  · funext w
    simp only [recHDeriv1, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    ring
  · dsimp [recHDeriv1, recHDeriv2]
    have he : m - 1 - 1 = m - 2 := by omega
    rw [he]
    rw [Nat.cast_sub ((by decide : 1 ≤ 2).trans hh.two_le), Nat.cast_one]
    ring

private lemma hasDerivWithinAt_recHDeriv2 {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    HasDerivWithinAt (recHDeriv2 m Y p n) (recHDeriv3 m Y p n v) (Set.Ici 0) v := by
  have hn := hasDerivWithinAt_h hh hp₀ hp₁ n hv
  have hn1 := hasDerivWithinAt_hDeriv1_normal hh.two_le (law m Y p n)
    (summable_tilted_third_law hh hp₀ hp₁ n) hv
  have hn2 := hasDerivWithinAt_hDeriv2_normal hh.two_le (law m Y p n)
    (summable_tilted_third_law hh hp₀ hp₁ n) hv
  have hA := (((hn.pow (m - 2)).mul (hn1.pow 2)).const_mul
    ((m : ℝ) * ((m : ℝ) - 1)))
  have hB := (((hn.pow (m - 1)).mul hn2).const_mul (m : ℝ))
  have hC := ((hasDerivAt_varphiDeriv2 hh.two_le v).hasDerivWithinAt (s := Set.Ici 0)).const_mul
    (prob m Y p n 0 ^ m)
  have hd := ((hA.add hB).add hC).const_mul (m : ℝ)⁻¹
  convert hd using 1
  · funext w
    simp only [recHDeriv2, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    ring
  · dsimp [recHDeriv2, recHDeriv3]
    have he1 : m - 2 - 1 = m - 3 := by omega
    have he2 : m - 1 - 1 = m - 2 := by omega
    rw [he1, he2]
    rw [Nat.cast_sub ((by decide : 1 ≤ 2).trans hh.two_le), Nat.cast_one,
      Nat.cast_sub hh.two_le]
    norm_num
    ring
    simp

private lemma h_apply_zero (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) : h m Y p n 0 = g m Y p n := by
  simp [h, g]

private lemma hasDerivWithinAt_h_eq_recH {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    HasDerivWithinAt (h m Y p (n + 1)) (recHDeriv1 m Y p n v) (Set.Ici 0) v := by
  have heq : h m Y p (n + 1) =ᶠ[𝓝[Set.Ici 0] v] recH m Y p n := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact h_identity hh hp₀ hp₁ n hw
  have hzero : h m Y p (n + 1) v = recH m Y p n v := h_identity hh hp₀ hp₁ n hv
  exact (heq.hasDerivWithinAt_iff hzero).mpr (hasDerivWithinAt_recH hh hp₀ hp₁ n hv)

private lemma recH_first_normal {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) :
    hDeriv1 m (law m Y p (n + 1)) 0 = recHDeriv1 m Y p n 0 := by
  rw [← derivWithin_h_eq hh hp₀ hp₁ (n + 1) (le_refl 0)]
  exact (hasDerivWithinAt_h_eq_recH hh hp₀ hp₁ n (le_refl 0)).derivWithin
    (uniqueDiffOn_Ici 0 0 (le_refl 0))

private lemma derivWithin_h_eq_recHDeriv1 {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    derivWithin (h m Y p (n + 1)) (Set.Ici 0) v = recHDeriv1 m Y p n v :=
  (hasDerivWithinAt_h_eq_recH hh hp₀ hp₁ n hv).derivWithin (uniqueDiffOn_Ici 0 v hv)

private lemma hasDerivWithinAt_derivWithin_h_eq_recHDeriv2 {m : ℕ} {Y : PMF ℕ}
    (hh : StandingHyp m Y) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ)
    {v : ℝ} (hv : 0 ≤ v) :
    HasDerivWithinAt (derivWithin (h m Y p (n + 1)) (Set.Ici 0))
      (recHDeriv2 m Y p n v) (Set.Ici 0) v := by
  have heq : derivWithin (h m Y p (n + 1)) (Set.Ici 0) =ᶠ[𝓝[Set.Ici 0] v]
      recHDeriv1 m Y p n := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact derivWithin_h_eq_recHDeriv1 hh hp₀ hp₁ n hw
  exact (heq.hasDerivWithinAt_iff (derivWithin_h_eq_recHDeriv1 hh hp₀ hp₁ n hv)).mpr
    (hasDerivWithinAt_recHDeriv1 hh hp₀ hp₁ n hv)

private lemma recH_second_normal {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) :
    hDeriv2 m (law m Y p (n + 1)) 0 = recHDeriv2 m Y p n 0 := by
  rw [← derivWithin_derivWithin_h_eq hh hp₀ hp₁ (n + 1) (le_refl 0)]
  exact (hasDerivWithinAt_derivWithin_h_eq_recHDeriv2 hh hp₀ hp₁ n (le_refl 0)).derivWithin
    (uniqueDiffOn_Ici 0 0 (le_refl 0))

private lemma derivWithin_derivWithin_h_eq_recHDeriv2 {m : ℕ} {Y : PMF ℕ}
    (hh : StandingHyp m Y) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ)
    {v : ℝ} (hv : 0 ≤ v) :
    derivWithin (derivWithin (h m Y p (n + 1)) (Set.Ici 0)) (Set.Ici 0) v =
      recHDeriv2 m Y p n v :=
  (hasDerivWithinAt_derivWithin_h_eq_recHDeriv2 hh hp₀ hp₁ n hv).derivWithin
    (uniqueDiffOn_Ici 0 v hv)

private lemma recH_third_normal {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) :
    hDeriv3 m (law m Y p (n + 1)) 0 = recHDeriv3 m Y p n 0 := by
  have heq : derivWithin (derivWithin (h m Y p (n + 1)) (Set.Ici 0)) (Set.Ici 0) =ᶠ[𝓝[Set.Ici 0] 0]
      recHDeriv2 m Y p n := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact derivWithin_derivWithin_h_eq_recHDeriv2 hh hp₀ hp₁ n hw
  have hd := (heq.hasDerivWithinAt_iff
    (derivWithin_derivWithin_h_eq_recHDeriv2 hh hp₀ hp₁ n (le_refl 0))).mpr
    (hasDerivWithinAt_recHDeriv2 hh hp₀ hp₁ n (le_refl 0))
  have heq' : derivWithin (derivWithin (h m Y p (n + 1)) (Set.Ici 0)) (Set.Ici 0) =ᶠ[𝓝[Set.Ici 0] 0]
      hDeriv2 m (law m Y p (n + 1)) := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact derivWithin_derivWithin_h_eq hh hp₀ hp₁ (n + 1) hw
  have hd' := (heq'.hasDerivWithinAt_iff
    (derivWithin_derivWithin_h_eq hh hp₀ hp₁ (n + 1) (le_refl 0))).mpr
    (hasDerivWithinAt_hDeriv2_normal hh.two_le (law m Y p (n + 1))
      (summable_tilted_third_law hh hp₀ hp₁ (n + 1)) (le_refl 0))
  calc
    hDeriv3 m (law m Y p (n + 1)) 0 =
        derivWithin (derivWithin (derivWithin (h m Y p (n + 1)) (Set.Ici 0))
          (Set.Ici 0)) (Set.Ici 0) 0 := hd'.derivWithin (uniqueDiffOn_Ici 0 0 (le_refl 0)) |>.symm
    _ = recHDeriv3 m Y p n 0 := hd.derivWithin (uniqueDiffOn_Ici 0 0 (le_refl 0))

private lemma hDeriv1_eq_neg_d {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) :
    hDeriv1 m (law m Y p n) 0 = -d m Y p n := by
  rw [hDeriv1_zero hh.two_le (law m Y p n) (summable_tilted_third_law hh hp₀ hp₁ n)]
  simp only [d, g, realTiltedMoment, pow_one, prob]
  ring

private lemma hDeriv2_eq_beta_K {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) :
    hDeriv2 m (law m Y p n) 0 = ((m : ℝ) - 1) * K m Y p n := by
  have htilt := summable_tilted_third_law hh hp₀ hp₁ n
  rw [K_eq_moments hh.two_le (law m Y p n) htilt Y p n rfl]
  exact hDeriv2_zero hh.two_le (law m Y p n) htilt

private lemma hDeriv3_eq_cubic {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) :
    hDeriv3 m (law m Y p n) 0 =
      -((m : ℝ) - 1) ^ 2 * P m Y p n + ((m : ℝ) - 2) * ((m : ℝ) - 1) * K m Y p n := by
  have htilt := summable_tilted_third_law hh hp₀ hp₁ n
  rw [K_eq_moments hh.two_le (law m Y p n) htilt Y p n rfl,
    P_eq_moments hh.two_le (law m Y p n) htilt Y p n rfl,
    hDeriv3_zero hh.two_le (law m Y p n) htilt]
  ring

/-- The first tilted-moment recursion, `d_{n+1} = g_n^β d_n`. -/
theorem d_succ {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) :
    d m Y p (n + 1) = g m Y p n ^ (m - 1) * d m Y p n := by
  have H := recH_first_normal hh hp₀ hp₁ n
  rw [hDeriv1_eq_neg_d hh hp₀ hp₁ (n + 1), recHDeriv1, h_apply_zero,
    hDeriv1_eq_neg_d hh hp₀ hp₁ n] at H
  have hm : (m : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) hh.two_le))
  simp [varphiDeriv] at H
  field_simp [hm] at H
  linear_combination H

/-- The second tilted-moment recursion, `K_{n+1}=g_n^βK_n+g_n^(m-2)d_n²-ζ_n^m`. -/
theorem K_succ {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) :
    K m Y p (n + 1) = g m Y p n ^ (m - 1) * K m Y p n +
      g m Y p n ^ (m - 2) * d m Y p n ^ 2 - prob m Y p n 0 ^ m := by
  have H := recH_second_normal hh hp₀ hp₁ n
  rw [hDeriv2_eq_beta_K hh hp₀ hp₁ (n + 1)] at H
  have hm : (m : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) hh.two_le))
  have hβ : (m : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hh.two_le)
    linarith
  apply mul_left_cancel₀ hβ
  calc
    ((m : ℝ) - 1) * K m Y p (n + 1) = recHDeriv2 m Y p n 0 := H
    _ = ((m : ℝ) - 1) * (g m Y p n ^ (m - 1) * K m Y p n +
        g m Y p n ^ (m - 2) * d m Y p n ^ 2 - prob m Y p n 0 ^ m) := by
      dsimp [recHDeriv2]
      rw [h_apply_zero, hDeriv1_eq_neg_d hh hp₀ hp₁ n, hDeriv2_eq_beta_K hh hp₀ hp₁ n]
      simp [varphiDeriv2]
      field_simp [hm]
      ring

/-- The cubic recursion at `m=2`; the correction term containing `m-2` is absent. -/
theorem P_succ_two {Y : PMF ℕ} (hh : StandingHyp 2 Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) :
    P 2 Y p (n + 1) = g 2 Y p n * P 2 Y p n + 3 * d 2 Y p n * K 2 Y p n := by
  have H := recH_third_normal hh hp₀ hp₁ n
  rw [hDeriv3_eq_cubic hh hp₀ hp₁ (n + 1), recHDeriv3, h_apply_zero,
    hDeriv1_eq_neg_d hh hp₀ hp₁ n, hDeriv2_eq_beta_K hh hp₀ hp₁ n,
    hDeriv3_eq_cubic hh hp₀ hp₁ n] at H
  norm_num [recHDeriv3, varphiDeriv3] at H
  linarith [H]

/-- The cubic recursion for `m≥3`, with the natural exponent `m-3` used only in this case. -/
theorem P_succ_of_three_le {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    (hm3 : 3 ≤ m) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) :
    P m Y p (n + 1) = g m Y p n ^ (m - 1) * P m Y p n +
      3 * g m Y p n ^ (m - 2) * d m Y p n * K m Y p n +
      (((m : ℝ) - 2) / ((m : ℝ) - 1)) * g m Y p n ^ (m - 3) *
        d m Y p n ^ 2 * (g m Y p n + d m Y p n) := by
  have H := recH_third_normal hh hp₀ hp₁ n
  rw [hDeriv3_eq_cubic hh hp₀ hp₁ (n + 1), recHDeriv3, h_apply_zero,
    hDeriv1_eq_neg_d hh hp₀ hp₁ n, hDeriv2_eq_beta_K hh hp₀ hp₁ n,
    hDeriv3_eq_cubic hh hp₀ hp₁ n, K_succ hh hp₀ hp₁ n] at H
  have hm : (m : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) hh.two_le))
  have hβ : (m : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hh.two_le)
    linarith
  have hp1 : g m Y p n ^ (m - 1) = g m Y p n ^ (m - 2) * g m Y p n := by
    rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]
  have hp2 : g m Y p n ^ (m - 2) = g m Y p n ^ (m - 3) * g m Y p n := by
    rw [show m - 2 = (m - 3) + 1 by omega, pow_succ]
  simp [varphiDeriv3] at H
  rw [hp1, hp2] at H ⊢
  field_simp [hm, hβ] at H ⊢
  nlinarith [H]

private lemma initLaw_tsum {Y : PMF ℕ} {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hY0 : Y 0 = 0) (f : ℕ → ℝ)
    (hf : Summable fun k : ℕ => f (k + 1) * (Y (k + 1)).toReal) :
    (∑' k : ℕ, f k * (initLaw Y p k).toReal) =
      f 0 * (1 - p) + p * ∑' k : ℕ, f k * (Y k).toReal := by
  have hfi : Summable fun k : ℕ => f (k + 1) * (initLaw Y p (k + 1)).toReal := by
    apply (hf.mul_left p).congr
    intro k
    rw [initLaw_toReal_apply_succ Y hp₀ hp₁]
    ring
  have hfi0 : Summable fun k : ℕ => f k * (initLaw Y p k).toReal :=
    (summable_nat_add_iff 1).mp hfi
  have hf0 : Summable fun k : ℕ => f k * (Y k).toReal :=
    (summable_nat_add_iff 1).mp hf
  have hs : (∑' k : ℕ, f (k + 1) * (initLaw Y p (k + 1)).toReal) =
      p * ∑' k : ℕ, f (k + 1) * (Y (k + 1)).toReal := by
    rw [← hf.tsum_mul_left p]
    apply tsum_congr
    intro k
    rw [initLaw_toReal_apply_succ Y hp₀ hp₁]
    ring
  rw [hfi0.tsum_eq_zero_add, hf0.tsum_eq_zero_add, hY0,
    initLaw_toReal_apply_zero Y hp₀ hp₁]
  simp only [ENNReal.toReal_zero]
  rw [hs]
  simp [hY0]

private lemma initLaw_tsum_tilted {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (j : ℕ) (hj : j ≤ 3) :
    (∑' k : ℕ, (k : ℝ) ^ j * (m : ℝ) ^ k * (initLaw Y p k).toReal) =
      (0 : ℝ) ^ j * (1 - p) + p * ∑' k : ℕ, (k : ℝ) ^ j * (m : ℝ) ^ k * (Y k).toReal := by
  have hf : Summable fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ j * (m : ℝ) ^ (k + 1) *
      (Y (k + 1)).toReal :=
    (summable_nat_add_iff 1).mpr (summable_realTiltedMoment_of_le Y hj (Nat.cast_nonneg m) hh.tilted_third)
  simpa using initLaw_tsum hp₀ hp₁ hh.apply_zero (fun k => (k : ℝ) ^ j * (m : ℝ) ^ k) hf

private lemma criticalWeight_tsum_moments {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y) :
    (∑' k : ℕ, criticalWeight m Y k) =
      ((m : ℝ) - 1) * realTiltedMoment Y 1 (m : ℝ) - realPGF Y (m : ℝ) := by
  have h0 : Summable fun k : ℕ => (m : ℝ) ^ k * (Y k).toReal := by
    simpa using summable_realTiltedMoment_of_le Y (j := 0) (r := 3) (by omega)
      (Nat.cast_nonneg m) hh.tilted_third
  have h1 : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (Y k).toReal := by
    simpa using summable_realTiltedMoment_of_le Y (j := 1) (r := 3) (by omega)
      (Nat.cast_nonneg m) hh.tilted_third
  have hs := ((h1.hasSum.mul_left ((m : ℝ) - 1)).sub h0.hasSum).tsum_eq
  rw [realTiltedMoment, realPGF]
  simp only [pow_one]
  rw [← hs]
  apply tsum_congr
  intro k
  simp [criticalWeight]
  ring

/-- The initial value `d₀=p(1+E[(βY-1)m^Y])-1=(p-pc)/pc`. -/
theorem d_zero {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    d m Y p 0 = (p - criticalParameter m Y) / criticalParameter m Y := by
  have hM := initLaw_tsum_tilted hh hp₀ hp₁ 1 (by omega)
  have hG := initLaw_tsum_tilted hh hp₀ hp₁ 0 (by omega)
  have hA := criticalWeight_tsum_moments hh
  have hpc := criticalParameter_pos hh
  have hden : (1 : ℝ) + ∑' k : ℕ, criticalWeight m Y k ≠ 0 := by
    intro hd
    have hd' : (1 : ℝ) + ∑' k : ℕ, (((m : ℝ) - 1) * k - 1) * (m : ℝ) ^ k *
        (Y k).toReal = 0 := by simpa only [criticalWeight] using hd
    have hz : criticalParameter m Y = 0 := by simp [criticalParameter, hd']
    linarith
  have hpcmul : criticalParameter m Y *
      (1 + ∑' k : ℕ, criticalWeight m Y k) = 1 := by
    change (1 / (1 + ∑' k : ℕ, (((m : ℝ) - 1) * k - 1) * (m : ℝ) ^ k * (Y k).toReal)) *
      (1 + ∑' k : ℕ, criticalWeight m Y k) = 1
    rw [show (∑' k : ℕ, (((m : ℝ) - 1) * k - 1) * (m : ℝ) ^ k * (Y k).toReal) =
      ∑' k : ℕ, criticalWeight m Y k from rfl]
    simpa only [one_div] using inv_mul_cancel₀ hden
  simp only [d, g, law_zero, realPGF, prob]
  rw [show (∑' k : ℕ, (k : ℝ) * (m : ℝ) ^ k * (initLaw Y p k).toReal) =
      p * ∑' k : ℕ, (k : ℝ) * (m : ℝ) ^ k * (Y k).toReal by simpa using hM]
  rw [show (∑' k : ℕ, (m : ℝ) ^ k * (initLaw Y p k).toReal) =
      (1 - p) + p * ∑' k : ℕ, (m : ℝ) ^ k * (Y k).toReal by simpa using hG]
  have hA' : (∑' k : ℕ, criticalWeight m Y k) =
      ((m : ℝ) - 1) * (∑' k : ℕ, (k : ℝ) * (m : ℝ) ^ k * (Y k).toReal) -
        ∑' k : ℕ, (m : ℝ) ^ k * (Y k).toReal := by
    simpa [realTiltedMoment, realPGF] using hA
  rw [show ((m : ℝ) - 1) * (p * ∑' k : ℕ, (k : ℝ) * (m : ℝ) ^ k * (Y k).toReal) -
      (1 - p + p * ∑' k : ℕ, (m : ℝ) ^ k * (Y k).toReal) =
      p * (1 + (((m : ℝ) - 1) * (∑' k : ℕ, (k : ℝ) * (m : ℝ) ^ k * (Y k).toReal) -
        ∑' k : ℕ, (m : ℝ) ^ k * (Y k).toReal)) - 1 by ring]
  rw [← hA']
  field_simp [hpc.ne']
  nlinarith [hpcmul]

/-- The initial cubic moment as a multiple of the cubic series for `Y`. -/
theorem P_zero {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    P m Y p 0 = p * ∑' k : ℕ, cubicWeight m Y k := by
  have hY := summable_cubicWeight_of_standing hh
  have hf : Summable fun k : ℕ => cubicWeight m Y (k + 1) :=
    (summable_nat_add_iff 1).mpr hY
  rw [P]
  change (∑' k : ℕ, cubicWeight m (initLaw Y p) k) = _
  simp only [cubicWeight] at *
  have hi := initLaw_tsum hp₀ hp₁ hh.apply_zero
    (fun k => (k : ℝ) * (k + 1) * (((m : ℝ) - 1) * k - 1) * (m : ℝ) ^ k) hf
  simpa [cubicWeight] using hi

/-- `eq:off-d`: the product formula for the signed first tilted moment. -/
theorem d_eq_criticalParameter_mul_tiltedPi {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) :
    d m Y p n = ((p - criticalParameter m Y) * tiltedPi m Y p n) / criticalParameter m Y := by
  induction n with
  | zero => rw [d_zero hh hp₀ hp₁, tiltedPi_zero]; ring
  | succ n ih =>
      rw [d_succ hh hp₀ hp₁ n, tiltedPi_succ, ih]
      ring

/-- At criticality, every signed first tilted moment vanishes. -/
theorem d_critical_eq_zero {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y) (n : ℕ) :
    d m Y (criticalParameter m Y) n = 0 := by
  rw [d_eq_criticalParameter_mul_tiltedPi hh (criticalParameter_pos hh).le
    hh.criticalParameter_lt_one.le]
  ring

/-- The initial cubic moment at criticality is `P_c`. -/
theorem P_zero_critical {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y) :
    P m Y (criticalParameter m Y) 0 = cubicConstant m Y := by
  rw [P_zero hh (criticalParameter_pos hh).le hh.criticalParameter_lt_one.le]
  rfl

/-- Lemma 2.1(v): the cubic invariant `P_n^c=P_c Π_n^c`. -/
theorem P_critical_eq_cubicConstant_mul_tiltedPi {m : ℕ} {Y : PMF ℕ}
    (hh : StandingHyp m Y) (n : ℕ) :
    P m Y (criticalParameter m Y) n = cubicConstant m Y * tiltedPi m Y (criticalParameter m Y) n := by
  have hp₀ := (criticalParameter_pos hh).le
  have hp₁ := hh.criticalParameter_lt_one.le
  induction n with
  | zero => rw [P_zero_critical hh, tiltedPi_zero, mul_one]
  | succ n ih =>
      by_cases hm2 : m = 2
      · subst m
        rw [P_succ_two hh hp₀ hp₁ n, ih, d_critical_eq_zero hh, tiltedPi_succ]
        ring
      · have hmgt : 2 < m := lt_of_le_of_ne hh.two_le (Ne.symm hm2)
        have hm3 : 3 ≤ m := by omega
        rw [P_succ_of_three_le hh hm3 hp₀ hp₁ n, ih, d_critical_eq_zero hh, tiltedPi_succ]
        ring

/-- The cubic moment in terms of the first three factorial moments at the tilt. -/
theorem P_eq_factorial_moments {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) :
    P m Y p n = ((m : ℝ) - 1) * (m : ℝ) ^ 3 * factorialMoment (law m Y p n) 3 (m : ℝ) +
      (4 * (m : ℝ) - 5) * (m : ℝ) ^ 2 * factorialMoment (law m Y p n) 2 (m : ℝ) +
      2 * ((m : ℝ) - 2) * (m : ℝ) * factorialMoment (law m Y p n) 1 (m : ℝ) := by
  have htilt := summable_tilted_third_law hh hp₀ hp₁ n
  rw [P_eq_moments hh.two_le (law m Y p n) htilt Y p n rfl]
  calc
    ((m : ℝ) - 1) * realTiltedMoment (law m Y p n) 3 (m : ℝ) +
        ((m : ℝ) - 2) * realTiltedMoment (law m Y p n) 2 (m : ℝ) -
        realTiltedMoment (law m Y p n) 1 (m : ℝ) =
      ((m : ℝ) - 1) * (realTiltedMoment (law m Y p n) 3 (m : ℝ) -
          3 * realTiltedMoment (law m Y p n) 2 (m : ℝ) +
          2 * realTiltedMoment (law m Y p n) 1 (m : ℝ)) +
        (4 * (m : ℝ) - 5) * (realTiltedMoment (law m Y p n) 2 (m : ℝ) -
          realTiltedMoment (law m Y p n) 1 (m : ℝ)) +
        2 * ((m : ℝ) - 2) * realTiltedMoment (law m Y p n) 1 (m : ℝ) := by ring
    _ = _ := by
      rw [← tilt_mul_factorialMoment_three hh.two_le (law m Y p n) htilt,
        ← tilt_mul_factorialMoment_two hh.two_le (law m Y p n) htilt,
        ← tilt_mul_factorialMoment_one hh.two_le (law m Y p n) htilt]
      ring

/-- The CDHLS form of `P_n`, using left derivatives of `G_n` at the tilt. -/
theorem P_eq_iteratedDerivWithin_realPGF {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) :
    P m Y p n = ((m : ℝ) - 1) * (m : ℝ) ^ 3 *
        iteratedDerivWithin 3 (realPGF (law m Y p n)) (Set.Iic (m : ℝ)) (m : ℝ) +
      (4 * (m : ℝ) - 5) * (m : ℝ) ^ 2 *
        iteratedDerivWithin 2 (realPGF (law m Y p n)) (Set.Iic (m : ℝ)) (m : ℝ) +
      2 * ((m : ℝ) - 2) * (m : ℝ) *
        iteratedDerivWithin 1 (realPGF (law m Y p n)) (Set.Iic (m : ℝ)) (m : ℝ) := by
  have htilt := summable_tilted_third_law hh hp₀ hp₁ n
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast ((by decide : 1 ≤ 2).trans hh.two_le)
  rw [iteratedDerivWithin_realPGF (law m Y p n) hm1 htilt (j := 3) (by omega),
    iteratedDerivWithin_realPGF (law m Y p n) hm1 htilt (j := 2) (by omega),
    iteratedDerivWithin_realPGF (law m Y p n) hm1 htilt (j := 1) (by omega)]
  exact P_eq_factorial_moments hh hp₀ hp₁ n

end DerridaRetaux
