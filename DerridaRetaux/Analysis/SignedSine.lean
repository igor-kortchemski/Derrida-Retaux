module

public import DerridaRetaux.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The signed sine and its exponential profiles

This file develops the analytic API of `signedSine`, its derivative `signedCos`,
and the exponential profile `profile`.
-/

@[expose] public section

open scoped Topology
open Set MeasureTheory

namespace DerridaRetaux

/-- The derivative of the signed sine with respect to time. -/
noncomputable def signedCos (c t : ℝ) : ℝ :=
  if 0 < c then Real.cos (Real.sqrt c * t)
  else if c = 0 then 1
  else Real.cosh (Real.sqrt (-c) * t)

lemma signedSine_of_pos {c : ℝ} (hc : 0 < c) (t : ℝ) :
    signedSine c t = Real.sin (Real.sqrt c * t) / Real.sqrt c := by
  simp [signedSine, hc]

lemma signedSine_zero (t : ℝ) : signedSine 0 t = t := by
  simp [signedSine]

lemma signedSine_of_neg {c : ℝ} (hc : c < 0) (t : ℝ) :
    signedSine c t = Real.sinh (Real.sqrt (-c) * t) / Real.sqrt (-c) := by
  simp [signedSine, hc.not_gt, hc.ne]

lemma signedCos_of_pos {c : ℝ} (hc : 0 < c) (t : ℝ) :
    signedCos c t = Real.cos (Real.sqrt c * t) := by
  simp [signedCos, hc]

lemma signedCos_zero (t : ℝ) : signedCos 0 t = 1 := by
  simp [signedCos]

lemma signedCos_of_neg {c : ℝ} (hc : c < 0) (t : ℝ) :
    signedCos c t = Real.cosh (Real.sqrt (-c) * t) := by
  simp [signedCos, hc.not_gt, hc.ne]


/-- The entire power series representing the signed sine in both signs of the parameter. -/
lemma signedSine_eq_tsum (c t : ℝ) :
    signedSine c t = ∑' n : ℕ, (-c) ^ n * t ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℝ) := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [signedSine_of_neg hc, Real.sinh_eq_tsum, ← tsum_div_const]
    apply tsum_congr
    intro n
    have ha : Real.sqrt (-c) ≠ 0 := (Real.sqrt_pos.2 (neg_pos.2 hc)).ne'
    have hsq : Real.sqrt (-c) ^ 2 = -c := Real.sq_sqrt (neg_nonneg.2 hc.le)
    have hpow : (Real.sqrt (-c) * t) ^ (2 * n + 1) =
        (-c) ^ n * t ^ (2 * n + 1) * Real.sqrt (-c) := by
      rw [pow_add, pow_one, mul_pow, pow_mul, hsq, pow_succ]
      ring
    rw [hpow]
    field_simp
  · simp only [signedSine_zero]
    symm
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [zero_pow hn]
  · rw [signedSine_of_pos hc, Real.sin_eq_tsum, ← tsum_div_const]
    apply tsum_congr
    intro n
    have ha : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hc).ne'
    have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
    have hpow : (Real.sqrt c * t) ^ (2 * n + 1) =
        c ^ n * t ^ (2 * n + 1) * Real.sqrt c := by
      rw [pow_add, pow_one, mul_pow, pow_mul, hsq, pow_succ]
      ring
    rw [hpow, neg_pow]
    field_simp
    ring

/-- The entire power series representing the derivative of the signed sine. -/
lemma signedCos_eq_tsum (c t : ℝ) :
    signedCos c t = ∑' n : ℕ, (-c) ^ n * t ^ (2 * n) / (Nat.factorial (2 * n) : ℝ) := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [signedCos_of_neg hc, Real.cosh_eq_tsum]
    apply tsum_congr
    intro n
    have hsq : Real.sqrt (-c) ^ 2 = -c := Real.sq_sqrt (neg_nonneg.2 hc.le)
    rw [mul_pow, pow_mul, pow_mul, hsq]
  · simp only [signedCos_zero]
    symm
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [zero_pow hn]
  · rw [signedCos_of_pos hc, Real.cos_eq_tsum]
    apply tsum_congr
    intro n
    have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
    rw [mul_pow, pow_mul, pow_mul, hsq]
    rw [neg_pow]
    ring

private lemma continuousOn_signedSineSeries {M : ℝ} (hM : 1 ≤ M) :
    ContinuousOn (fun q : ℝ × ℝ ↦ ∑' n : ℕ,
      (-q.1) ^ n * q.2 ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℝ))
      (Icc (-M) M ×ˢ Icc (-M) M) := by
  apply continuousOn_tsum (fun n ↦ by fun_prop)
    ((Real.summable_pow_div_factorial (M ^ 3)).mul_left M)
  intro n q hq
  have hq1 : |q.1| ≤ M := abs_le.2 ⟨hq.1.1, hq.1.2⟩
  have hq2 : |q.2| ≤ M := abs_le.2 ⟨hq.2.1, hq.2.2⟩
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  simp only [norm_div, norm_mul, norm_pow, norm_neg, Real.norm_eq_abs,
]
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ Nat.factorial (2 * n + 1))]
  calc
    |q.1| ^ n * |q.2| ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℝ) ≤
        M ^ n * M ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℝ) := by
      gcongr
    _ = M * ((M ^ 3) ^ n / (Nat.factorial (2 * n + 1) : ℝ)) := by ring
    _ ≤ M * ((M ^ 3) ^ n / (Nat.factorial n : ℝ)) := by
      gcongr
      omega

private lemma continuousOn_signedCosSeries {M : ℝ} (hM : 1 ≤ M) :
    ContinuousOn (fun q : ℝ × ℝ ↦ ∑' n : ℕ,
      (-q.1) ^ n * q.2 ^ (2 * n) / (Nat.factorial (2 * n) : ℝ))
      (Icc (-M) M ×ˢ Icc (-M) M) := by
  apply continuousOn_tsum (fun n ↦ by fun_prop)
    ((Real.summable_pow_div_factorial (M ^ 3)).mul_left M)
  intro n q hq
  have hq1 : |q.1| ≤ M := abs_le.2 ⟨hq.1.1, hq.1.2⟩
  have hq2 : |q.2| ≤ M := abs_le.2 ⟨hq.2.1, hq.2.2⟩
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  simp only [norm_div, norm_mul, norm_pow, norm_neg, Real.norm_eq_abs,
]
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ Nat.factorial (2 * n))]
  calc
    |q.1| ^ n * |q.2| ^ (2 * n) / (Nat.factorial (2 * n) : ℝ) ≤
        M ^ n * M ^ (2 * n) / (Nat.factorial (2 * n) : ℝ) := by
      gcongr
    _ ≤ M ^ n * M ^ (2 * n + 1) / (Nat.factorial (2 * n) : ℝ) := by
      gcongr
      omega
    _ = M * ((M ^ 3) ^ n / (Nat.factorial (2 * n) : ℝ)) := by ring
    _ ≤ M * ((M ^ 3) ^ n / (Nat.factorial n : ℝ)) := by
      gcongr
      omega

/-- The signed sine is jointly continuous in the parameter and the time, including at `c = 0`. -/
lemma continuous_signedSine : Continuous (fun q : ℝ × ℝ ↦ signedSine q.1 q.2) := by
  simp_rw [signedSine_eq_tsum]
  rw [continuous_iff_continuousAt]
  intro q
  let M := max 1 (|q.1| + |q.2|) + 1
  have hM : 1 ≤ M := by
    dsimp [M]
    linarith [le_max_left (1 : ℝ) (|q.1| + |q.2|)]
  have hq1 : |q.1| < M := by
    have h := le_max_right (1 : ℝ) (|q.1| + |q.2|)
    dsimp [M]
    linarith [abs_nonneg q.1, abs_nonneg q.2]
  have hq2 : |q.2| < M := by
    have h := le_max_right (1 : ℝ) (|q.1| + |q.2|)
    dsimp [M]
    linarith [abs_nonneg q.1, abs_nonneg q.2]
  apply (continuousOn_signedSineSeries hM).continuousAt
  rw [nhds_prod_eq]
  exact Filter.prod_mem_prod (Icc_mem_nhds (abs_lt.1 hq1).1 (abs_lt.1 hq1).2)
    (Icc_mem_nhds (abs_lt.1 hq2).1 (abs_lt.1 hq2).2)

/-- The signed cosine is jointly continuous in the parameter and the time. -/
lemma continuous_signedCos : Continuous (fun q : ℝ × ℝ ↦ signedCos q.1 q.2) := by
  simp_rw [signedCos_eq_tsum]
  rw [continuous_iff_continuousAt]
  intro q
  let M := max 1 (|q.1| + |q.2|) + 1
  have hM : 1 ≤ M := by
    dsimp [M]
    linarith [le_max_left (1 : ℝ) (|q.1| + |q.2|)]
  have hq1 : |q.1| < M := by
    have h := le_max_right (1 : ℝ) (|q.1| + |q.2|)
    dsimp [M]
    linarith [abs_nonneg q.1, abs_nonneg q.2]
  have hq2 : |q.2| < M := by
    have h := le_max_right (1 : ℝ) (|q.1| + |q.2|)
    dsimp [M]
    linarith [abs_nonneg q.1, abs_nonneg q.2]
  apply (continuousOn_signedCosSeries hM).continuousAt
  rw [nhds_prod_eq]
  exact Filter.prod_mem_prod (Icc_mem_nhds (abs_lt.1 hq1).1 (abs_lt.1 hq1).2)
    (Icc_mem_nhds (abs_lt.1 hq2).1 (abs_lt.1 hq2).2)

lemma hasDerivAt_signedSine (c t : ℝ) :
    HasDerivAt (signedSine c) (signedCos c t) t := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have ha : Real.sqrt (-c) ≠ 0 := (Real.sqrt_pos.2 (neg_pos.2 hc)).ne'
    convert (((hasDerivAt_id t).const_mul (Real.sqrt (-c))).sinh.div_const
      (Real.sqrt (-c))) using 1
    · ext s
      exact signedSine_of_neg hc s
    · rw [signedCos_of_neg hc]
      field_simp
      simp only [id_eq]
  · convert hasDerivAt_id t using 1
    · ext s
      exact signedSine_zero s
    · exact signedCos_zero t
  · have ha : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hc).ne'
    convert (((hasDerivAt_id t).const_mul (Real.sqrt c)).sin.div_const (Real.sqrt c)) using 1
    · ext s
      exact signedSine_of_pos hc s
    · rw [signedCos_of_pos hc]
      field_simp
      simp only [id_eq]

lemma hasDerivAt_signedCos (c t : ℝ) :
    HasDerivAt (signedCos c) (-c * signedSine c t) t := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have ha : Real.sqrt (-c) ≠ 0 := (Real.sqrt_pos.2 (neg_pos.2 hc)).ne'
    have hsq : Real.sqrt (-c) * Real.sqrt (-c) = -c := Real.mul_self_sqrt (neg_nonneg.2 hc.le)
    convert ((hasDerivAt_id t).const_mul (Real.sqrt (-c))).cosh using 1
    · ext s
      exact signedCos_of_neg hc s
    · simp only [id_eq]
      rw [signedSine_of_neg hc]
      field_simp [pow_two]
      rw [pow_two, hsq]
      ring
  · convert hasDerivAt_const t (1 : ℝ) using 1
    · ext s
      exact signedCos_zero s
    · simp
  · have ha : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hc).ne'
    have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc.le
    convert ((hasDerivAt_id t).const_mul (Real.sqrt c)).cos using 1
    · ext s
      exact signedCos_of_pos hc s
    · simp only [id_eq]
      rw [signedSine_of_pos hc]
      field_simp [pow_two]
      rw [pow_two, hsq]

@[simp] lemma deriv_signedSine (c t : ℝ) :
    deriv (signedSine c) t = signedCos c t :=
  (hasDerivAt_signedSine c t).deriv

@[simp] lemma deriv_signedCos (c t : ℝ) :
    deriv (signedCos c) t = -c * signedSine c t :=
  (hasDerivAt_signedCos c t).deriv

lemma signedSine_zero_at_zero (c : ℝ) : signedSine c 0 = 0 := by
  rcases lt_trichotomy c 0 with hc | rfl | hc <;>
    simp [signedSine_of_neg, signedSine_of_pos, signedSine_zero, *]

lemma signedCos_zero_at_zero (c : ℝ) : signedCos c 0 = 1 := by
  rcases lt_trichotomy c 0 with hc | rfl | hc <;>
    simp [signedCos_of_neg, signedCos_of_pos, signedCos_zero, *]

/-- The conserved quantity of `u'' + c u = 0` with the standard initial data. -/
lemma signedCos_sq_add_mul_signedSine_sq (c t : ℝ) :
    signedCos c t ^ 2 + c * signedSine c t ^ 2 = 1 := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [signedCos_of_neg hc, signedSine_of_neg hc]
    have ha : Real.sqrt (-c) ≠ 0 := (Real.sqrt_pos.2 (neg_pos.2 hc)).ne'
    have hsq : Real.sqrt (-c) ^ 2 = -c := Real.sq_sqrt (neg_nonneg.2 hc.le)
    field_simp
    nlinarith [Real.cosh_sq_sub_sinh_sq (Real.sqrt (-c) * t)]
  · simp [signedCos_zero, signedSine_zero]
  · rw [signedCos_of_pos hc, signedSine_of_pos hc]
    have ha : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hc).ne'
    have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq (Real.sqrt c * t)]

lemma signedSine_pos_of_admissible {c t : ℝ} (h : Admissible c t) :
    0 < signedSine c t := by
  by_cases hc : 0 < c
  · have hct : Real.sqrt c * t < Real.pi := h.2.resolve_left (not_le.2 hc)
    rw [signedSine_of_pos hc]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi
      (mul_pos (Real.sqrt_pos.2 hc) h.1) hct) (Real.sqrt_pos.2 hc)
  · have hc0 : c ≤ 0 := not_lt.1 hc
    rcases hc0.eq_or_lt with rfl | hcneg
    · simpa [signedSine_zero] using h.1
    · rw [signedSine_of_neg hcneg]
      exact div_pos (Real.sinh_pos_iff.2
        (mul_pos (Real.sqrt_pos.2 (neg_pos.2 hcneg)) h.1))
        (Real.sqrt_pos.2 (neg_pos.2 hcneg))

lemma signedCos_pos_of_momentAdmissible {c t : ℝ} (h : MomentAdmissible c t) :
    0 < signedCos c t := by
  by_cases hc : 0 < c
  · have hct : 2 * (Real.sqrt c * t) < Real.pi := h.2.resolve_left (not_le.2 hc)
    rw [signedCos_of_pos hc]
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have hpos := mul_pos (Real.sqrt_pos.2 hc) h.1
      linarith [Real.pi_pos]
    · linarith
  · have hc0 : c ≤ 0 := not_lt.1 hc
    rcases hc0.eq_or_lt with rfl | hcneg
    · simp [signedCos_zero]
    · rw [signedCos_of_neg hcneg]
      exact Real.cosh_pos _

lemma signedCos_nonpos_of_pos_of_pi_le {c t : ℝ} (hc : 0 < c)
    (hlo : Real.pi ≤ 2 * Real.sqrt c * t) (hhi : Real.sqrt c * t < Real.pi) :
    signedCos c t ≤ 0 := by
  rw [signedCos_of_pos hc]
  exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])

lemma momentAdmissible_of_admissible {c t : ℝ} (_h : Admissible c t)
    (hc : signedCos c t ≤ 0) : ¬ MomentAdmissible c t := by
  intro hm
  exact (not_le.2 (signedCos_pos_of_momentAdmissible hm)) hc


lemma admissible_of_momentAdmissible {c t : ℝ} (h : MomentAdmissible c t) :
    Admissible c t := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with hc | hct
  · exact Or.inl hc
  · have hnonneg : 0 ≤ Real.sqrt c * t := mul_nonneg (Real.sqrt_nonneg _) h.1.le
    refine Or.inr (lt_of_le_of_lt ?_ hct)
    nlinarith

lemma signedSine_pos_of_momentAdmissible {c t : ℝ} (h : MomentAdmissible c t) :
    0 < signedSine c t :=
  signedSine_pos_of_admissible (admissible_of_momentAdmissible h)

/-- The profile written with the explicit signed cosine derivative. -/
lemma profile_eq (c t x : ℝ) :
    profile c t x = 4 / signedSine c t ^ 2 *
      Real.exp (-2 * (signedCos c t / signedSine c t) * x) := by
  simp [profile]

lemma profile_pos_of_admissible {c t : ℝ} (h : Admissible c t) (x : ℝ) :
    0 < profile c t x := by
  rw [profile_eq]
  exact mul_pos (div_pos (by norm_num) (sq_pos_of_pos (signedSine_pos_of_admissible h)))
    (Real.exp_pos _)

/-- Integrability of polynomial times a decaying exponential on the positive half-line. -/
lemma integrableOn_pow_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) (j : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ j * Real.exp (-a * x)) (Ioi 0) := by
  let f : ℝ → ℝ := fun x ↦ x ^ j * Real.exp (-x)
  have hf : IntegrableOn f (Ioi 0) := by
    have h := Real.GammaIntegral_convergent (s := (j : ℝ) + 1) (by positivity)
    simpa [f, Real.rpow_natCast, mul_comm] using h
  have h := (integrableOn_Ioi_comp_mul_left_iff f 0 ha).2 (by simpa using hf)
  have h' := h.const_mul ((a ^ j)⁻¹)
  have hpow : (a ^ j)⁻¹ * a ^ j = 1 := inv_mul_cancel₀ (pow_ne_zero j ha.ne')
  change Integrable (fun x : ℝ ↦ x ^ j * Real.exp (-a * x)) (volume.restrict (Ioi 0))
  simpa only [f, mul_zero, neg_mul, mul_pow, ← mul_assoc, hpow, one_mul] using h' 

/-- The moments of a normalized exponential tail, with rate `a`. -/
lemma integral_pow_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) (j : ℕ) :
    (∫ x in Ioi (0 : ℝ), x ^ j * Real.exp (-a * x)) =
      (1 / a) ^ (j + 1) * (Nat.factorial j : ℝ) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (j : ℝ) + 1) (r := a) (by positivity) ha
  have hcast : (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) := by norm_num
  rw [hcast] at h
  rw [show (∫ x in Ioi (0 : ℝ), x ^ j * Real.exp (-a * x)) =
      a⁻¹ ^ ((j : ℝ) + 1) * (Nat.factorial j : ℝ) by simpa [Real.rpow_natCast, Real.Gamma_nat_eq_factorial] using h]
  rw [show (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp [one_div, inv_pow]

/-- Every moment of an admissible profile with positive signed cosine is integrable. -/
lemma integrableOn_pow_mul_profile_of_momentAdmissible {c t : ℝ}
    (h : MomentAdmissible c t) (j : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ j * profile c t x) (Ioi 0) := by
  have hu := signedSine_pos_of_momentAdmissible h
  have hv := signedCos_pos_of_momentAdmissible h
  have ha : 0 < 2 * signedCos c t / signedSine c t := div_pos (mul_pos two_pos hv) hu
  have hi := (integrableOn_pow_mul_exp_neg_mul ha j).const_mul (4 / signedSine c t ^ 2)
  refine IntegrableOn.congr_fun hi (fun x hx ↦ ?_) measurableSet_Ioi
  rw [profile_eq]
  ring_nf

/-- The polynomial moments of the exponential profile in closed form. -/
lemma integral_pow_mul_profile_of_momentAdmissible {c t : ℝ}
    (h : MomentAdmissible c t) (j : ℕ) :
    (∫ x in Ioi (0 : ℝ), x ^ j * profile c t x) =
      4 / signedSine c t ^ 2 * (Nat.factorial j : ℝ) *
        (signedSine c t / (2 * signedCos c t)) ^ (j + 1) := by
  have hu := signedSine_pos_of_momentAdmissible h
  have hv := signedCos_pos_of_momentAdmissible h
  have ha : 0 < 2 * signedCos c t / signedSine c t := div_pos (mul_pos two_pos hv) hu
  calc
    (∫ x in Ioi (0 : ℝ), x ^ j * profile c t x) =
        ∫ x in Ioi (0 : ℝ), 4 / signedSine c t ^ 2 *
          (x ^ j * Real.exp (-(2 * signedCos c t / signedSine c t) * x)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      change x ^ j * profile c t x = 4 / signedSine c t ^ 2 *
        (x ^ j * Real.exp (-(2 * signedCos c t / signedSine c t) * x))
      rw [profile_eq]
      ring_nf
    _ = 4 / signedSine c t ^ 2 *
        ∫ x in Ioi (0 : ℝ), x ^ j *
          Real.exp (-(2 * signedCos c t / signedSine c t) * x) := by
      rw [integral_const_mul]
    _ = 4 / signedSine c t ^ 2 * (Nat.factorial j : ℝ) *
        (signedSine c t / (2 * signedCos c t)) ^ (j + 1) := by
      rw [integral_pow_mul_exp_neg_mul ha]
      have heq : 1 / (2 * signedCos c t / signedSine c t) =
          signedSine c t / (2 * signedCos c t) := by
        field_simp
      rw [heq]
      ring


/-- The second-order equation satisfied by the signed sine. -/
lemma deriv_deriv_signedSine_add (c t : ℝ) :
    deriv (deriv (signedSine c)) t + c * signedSine c t = 0 := by
  have h : deriv (signedSine c) = signedCos c := funext (deriv_signedSine c)
  rw [h, deriv_signedCos]
  ring

@[simp] lemma deriv_signedSine_at_zero (c : ℝ) : deriv (signedSine c) 0 = 1 := by
  rw [deriv_signedSine, signedCos_zero_at_zero]

/-- Admissible times shrink when the parameter increases. -/
lemma admissible_antitone {c d t : ℝ} (hcd : c ≤ d) (h : Admissible d t) :
    Admissible c t := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with hd | hd
  · exact Or.inl (hcd.trans hd)
  · by_cases hc : c ≤ 0
    · exact Or.inl hc
    · refine Or.inr (lt_of_le_of_lt ?_ hd)
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hcd) h.1.le

/-- Moment-admissible times shrink when the parameter increases. -/
lemma momentAdmissible_antitone {c d t : ℝ} (hcd : c ≤ d) (h : MomentAdmissible d t) :
    MomentAdmissible c t := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with hd | hd
  · exact Or.inl (hcd.trans hd)
  · by_cases hc : c ≤ 0
    · exact Or.inl hc
    · refine Or.inr (lt_of_le_of_lt ?_ hd)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hcd) h.1.le) two_pos.le

/-- The parameter-time admissible domain is open. -/
lemma isOpen_admissible : IsOpen {q : ℝ × ℝ | Admissible q.1 q.2} := by
  have ht : IsOpen {q : ℝ × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
  have hc : IsOpen {q : ℝ × ℝ | q.1 < 0} := isOpen_lt continuous_fst continuous_const
  have hi : IsOpen {q : ℝ × ℝ | Real.sqrt q.1 * q.2 < Real.pi} :=
    isOpen_lt ((Real.continuous_sqrt.comp continuous_fst).mul continuous_snd) continuous_const
  convert ht.inter (hc.union hi) using 1
  ext q
  simp only [mem_ofPred_eq, mem_inter_iff, mem_union]
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    rcases h.2 with hc0 | hi0
    · by_cases hc0' : q.1 < 0
      · exact Or.inl hc0'
      · refine Or.inr ?_
        have hz : q.1 = 0 := le_antisymm hc0 (not_lt.1 hc0')
        simp [hz, Real.pi_pos]
    · exact Or.inr hi0
  · rintro ⟨ht0, hc0 | hi0⟩
    · exact ⟨ht0, Or.inl hc0.le⟩
    · exact ⟨ht0, Or.inr hi0⟩

/-- The parameter-time moment-admissible domain is open. -/
lemma isOpen_momentAdmissible : IsOpen {q : ℝ × ℝ | MomentAdmissible q.1 q.2} := by
  have ht : IsOpen {q : ℝ × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
  have hc : IsOpen {q : ℝ × ℝ | q.1 < 0} := isOpen_lt continuous_fst continuous_const
  have hi : IsOpen {q : ℝ × ℝ | 2 * (Real.sqrt q.1 * q.2) < Real.pi} :=
    isOpen_lt (continuous_const.mul
      ((Real.continuous_sqrt.comp continuous_fst).mul continuous_snd)) continuous_const
  convert ht.inter (hc.union hi) using 1
  ext q
  simp only [mem_ofPred_eq, mem_inter_iff, mem_union]
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    rcases h.2 with hc0 | hi0
    · by_cases hc0' : q.1 < 0
      · exact Or.inl hc0'
      · refine Or.inr ?_
        have hz : q.1 = 0 := le_antisymm hc0 (not_lt.1 hc0')
        simp [hz, Real.pi_pos]
    · exact Or.inr hi0
  · rintro ⟨ht0, hc0 | hi0⟩
    · exact ⟨ht0, Or.inl hc0.le⟩
    · exact ⟨ht0, Or.inr hi0⟩

/-- If the signed cosine is non-positive, every polynomial profile moment diverges. -/
lemma not_integrableOn_pow_mul_profile_of_nonpos {c t : ℝ} (h : Admissible c t)
    (hv : signedCos c t ≤ 0) (j : ℕ) :
    ¬ IntegrableOn (fun x : ℝ ↦ x ^ j * profile c t x) (Ioi 0) := by
  intro hi
  have hu : 0 < signedSine c t := signedSine_pos_of_admissible h
  let A : ℝ := 4 / signedSine c t ^ 2
  have hA : 0 < A := div_pos (by norm_num) (sq_pos_of_pos hu)
  have hi1 : IntegrableOn (fun x : ℝ ↦ x ^ j * profile c t x) (Ioi 1) :=
    hi.mono_set (Ioi_subset_Ioi zero_le_one)
  have hc : IntegrableOn (fun _ : ℝ ↦ A) (Ioi 1) := by
    apply hi1.mono' continuous_const.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1 ≤ x := hx.le
    have hx0 : 0 ≤ x := zero_le_one.trans hx1
    have hquot : signedCos c t / signedSine c t ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hv hu.le
    have hb : 0 ≤ -2 * (signedCos c t / signedSine c t) * x := by
      have hq' : 0 ≤ -(signedCos c t / signedSine c t) := neg_nonneg.2 hquot
      have hxp := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hq') hx0
      simpa [mul_assoc] using hxp
    have he : 1 ≤ Real.exp (-2 * (signedCos c t / signedSine c t) * x) :=
      Real.one_le_exp hb
    have hp : 1 ≤ x ^ j := one_le_pow₀ hx1
    have hfac : 1 ≤ x ^ j * Real.exp (-2 * (signedCos c t / signedSine c t) * x) :=
      one_le_mul_of_one_le_of_one_le hp he
    simp only [Real.norm_eq_abs, abs_of_pos hA]
    calc
      A = A * 1 := by ring
      _ ≤ A * (x ^ j * Real.exp (-2 * (signedCos c t / signedSine c t) * x)) :=
        mul_le_mul_of_nonneg_left hfac hA.le
      _ = x ^ j * profile c t x := by rw [profile_eq]; dsimp [A]; ring
  rw [integrableOn_const_iff] at hc
  simp [hA.ne'] at hc

end DerridaRetaux
