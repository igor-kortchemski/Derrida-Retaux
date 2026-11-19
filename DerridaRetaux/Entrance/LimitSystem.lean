module

public import DerridaRetaux.Defs
public import DerridaRetaux.Model.Law
public import DerridaRetaux.Analysis.SignedSine
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# The entrance limit system: interface `EntranceLimitData` (roadmap F05, draft)

Source: `lem:compact` of the manuscript (statement lines 683–717, proof lines 871–985), in the
normalized form in which §4 consumes it (`eq:limit-constants`, lines 999–1005).

The interface is the conclusion of `lem:compact` for **one** subsequential limit `f`: the
producer (task D07) proves, for constants `T₀, cₑ, Cₑ` chosen from `m`, the law of `Y` and
`sup_N |λ_N|` before extraction, that every sequence has a subsequence and a limit `f` with
`EntranceLimitData T₀ cₑ Cₑ (entranceRatio m Y λ) f`, together with the convergence of the
rescaled coefficients and moments to `f` (not part of this interface). The consumers
(tasks A01–A06: `lem:corrected`, `lem:regular`, `lem:analytic-bounds`, `lem:polynomial`,
`prop:entrance`) prove `f = f_c` on `(0, T₁]` with `T₁` depending only on `T₀, cₑ, Cₑ`.
For this reason the constants and the entrance ratio are **parameters** of the structure,
not existential fields.

Moments and the Laplace transform are *defined* from `f` (`Entrance.moment`, …), never
given as independent fields. The continuum part (positivity, continuity, integrability and
the integrated equations `eq:off-continuum`) is the separate structure `EntranceContinuum`,
which the explicit profiles `profile c` satisfy while `u_c' > 0`
(`entranceContinuum_profile`, the consistency check asked by the roadmap §4.4).

The interface must not assume (roadmap §4.4): the exponential form of `f`, a limit of
`ξ = K̃² / P̃` at zero, or polynomial rigidity. None of the fields below mentions them.
-/

@[expose] public section

open scoped Topology
open Set MeasureTheory Filter Asymptotics

namespace DerridaRetaux

namespace Entrance

/-- The moment `𝓜_j(f(t,·)) = ∫_0^∞ x^j f(t,x) dx` (line 686). A Bochner integral: it is only
meaningful together with the integrability field of `EntranceContinuum`. -/
noncomputable def moment (f : ℝ → ℝ → ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), x ^ j * f t x

/-- The mass `S = 𝓜_0(f)` (line 693). -/
noncomputable def mass (f : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := moment f 0 t

/-- The defect `d = 𝓜_1(f) - 1` (line 693). -/
noncomputable def defect (f : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := moment f 1 t - 1

/-- The second moment `K = 𝓜_2(f)` (line 694). -/
noncomputable def secondMoment (f : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := moment f 2 t

/-- The third moment `P = 𝓜_3(f)` (line 694). -/
noncomputable def thirdMoment (f : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := moment f 3 t

/-- The real Laplace transform `f̂(t,s) = ∫_0^∞ e^{-sx} f(t,x) dx` (lines 695 and 1011,
real parameter). -/
noncomputable def laplace (f : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), Real.exp (-s * x) * f t x

/-- The transform `H(t,s) = f̂(t,s) - S(t) + s` (lines 695 and 1011). -/
noncomputable def transform (f : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  laplace f t s - mass f t + s

end Entrance

open Entrance

/-- **The continuum part of `lem:compact`** (lines 690–702 and 892–964): a nonnegative continuous
`f` on `(0, T₀) × [0, ∞)` with finite moments through order three, continuous moments and
transform, satisfying the integrated form of `eq:off-continuum`
`d' = S d, K' = S K + d² - 1, P' = S P + 3 d K, H_t = S H + H²/2 - s²/2` between any two times
of `(0, T₀)` (line 964: "summing the increments … gives `eq:off-continuum`").

Must not assume: the exponential form of `f`, a limit of `ξ` at zero, polynomial rigidity. -/
structure EntranceContinuum (T₀ : ℝ) (f : ℝ → ℝ → ℝ) : Prop where
  /-- The entrance interval is nonempty: `T₀ > 0` (line 691). -/
  T₀_pos : 0 < T₀
  /-- `f ≥ 0` on `(0, T₀) × [0, ∞)` (line 691). -/
  nonneg : ∀ t ∈ Ioo 0 T₀, ∀ x, 0 ≤ x → 0 ≤ f t x
  /-- `f` is jointly continuous on `(0, T₀) × [0, ∞)`, including at `x = 0` (lines 691, 892). -/
  continuousOn : ContinuousOn (Function.uncurry f) (Ioo 0 T₀ ×ˢ Ici 0)
  /-- The moments through order three are finite (lines 691, 903). -/
  integrableOn_moment :
    ∀ t ∈ Ioo 0 T₀, ∀ j ≤ 3, IntegrableOn (fun x => x ^ j * f t x) (Ioi 0)
  /-- The moments through order three are continuous in time (line 903). -/
  continuousOn_moment : ∀ j ≤ 3, ContinuousOn (moment f j) (Ioo 0 T₀)
  /-- `H(·, s)` is continuous in time for every real `s ≥ 0` (lines 938, 1014, 1028–1029). -/
  continuousOn_transform : ∀ s, 0 ≤ s → ContinuousOn (fun t => transform f t s) (Ioo 0 T₀)
  /-- Integrated `d' = S d` (line 700). -/
  defect_eq : ∀ a ∈ Ioo 0 T₀, ∀ b ∈ Ioo 0 T₀,
    defect f b - defect f a = ∫ u in a..b, mass f u * defect f u
  /-- Integrated `K' = S K + d² - 1` (line 700). -/
  secondMoment_eq : ∀ a ∈ Ioo 0 T₀, ∀ b ∈ Ioo 0 T₀,
    secondMoment f b - secondMoment f a =
      ∫ u in a..b, (mass f u * secondMoment f u + defect f u ^ 2 - 1)
  /-- Integrated `P' = S P + 3 d K` (line 700). -/
  thirdMoment_eq : ∀ a ∈ Ioo 0 T₀, ∀ b ∈ Ioo 0 T₀,
    thirdMoment f b - thirdMoment f a =
      ∫ u in a..b, (mass f u * thirdMoment f u + 3 * defect f u * secondMoment f u)
  /-- Integrated `H_t = S H + H²/2 - s²/2`, for every real `s ≥ 0` (lines 701, 963). -/
  transform_eq : ∀ s, 0 ≤ s → ∀ a ∈ Ioo 0 T₀, ∀ b ∈ Ioo 0 T₀,
    transform f b s - transform f a s =
      ∫ u in a..b, (mass f u * transform f u s + transform f u s ^ 2 / 2 - s ^ 2 / 2)

/-- **`EntranceLimitData T₀ cₑ Cₑ ρ f`: the conclusion of `lem:compact`** (lines 690–717) for one
subsequential limit `f`, in the normalized form `eq:limit-constants` (lines 1000–1005) used by
§4: the continuum part `EntranceContinuum`, the entrance bounds with explicit constants
`0 < cₑ ≤ 1 ≤ Cₑ` on all of `(0, T₀)`, the ratio limit `d/P → ρ` (for the model,
`ρ = λ / (p_c P_c)`, see `entranceRatio`), the normalized small-time cubic concentration
`eq:entrance` and the fixed-`s` Laplace expansion `eq:entrance-expansion`.

The constants `T₀, cₑ, Cₑ` are parameters so that the producer (D07) can choose them before
extraction, common to all subsequences (line 709), and the consumer (`prop:entrance`) can choose
`T₁` from them alone (line 1036).

Must not assume (roadmap §4.4): the exponential form of `f`, a limit of `ξ` at zero, or
polynomial rigidity. -/
structure EntranceLimitData (T₀ cₑ Cₑ ρ : ℝ) (f : ℝ → ℝ → ℝ) : Prop
    extends EntranceContinuum T₀ f where
  /-- `cₑ > 0` (line 1005). -/
  cₑ_pos : 0 < cₑ
  /-- `cₑ ≤ 1` (line 1005). -/
  cₑ_le_one : cₑ ≤ 1
  /-- `Cₑ ≥ 1` (line 1005). -/
  one_le_Cₑ : 1 ≤ Cₑ
  /-- `S ≤ Cₑ / t` on `(0, T₀)` (lines 705, 1001). -/
  mass_le : ∀ t ∈ Ioo 0 T₀, mass f t ≤ Cₑ / t
  /-- `|d| ≤ Cₑ t²` on `(0, T₀)` (lines 705, 1001). -/
  abs_defect_le : ∀ t ∈ Ioo 0 T₀, |defect f t| ≤ Cₑ * t ^ 2
  /-- `cₑ t ≤ K ≤ Cₑ t` on `(0, T₀)` (lines 705, 1002). -/
  secondMoment_mem : ∀ t ∈ Ioo 0 T₀, cₑ * t ≤ secondMoment f t ∧ secondMoment f t ≤ Cₑ * t
  /-- `cₑ t² ≤ P ≤ Cₑ t²` on `(0, T₀)` (lines 706, 1003). -/
  thirdMoment_mem :
    ∀ t ∈ Ioo 0 T₀, cₑ * t ^ 2 ≤ thirdMoment f t ∧ thirdMoment f t ≤ Cₑ * t ^ 2
  /-- The entrance ratio `d(t)/P(t) → ρ` as `t ↓ 0` (line 707). -/
  tendsto_defect_div_thirdMoment :
    Tendsto (fun t => defect f t / thirdMoment f t) (𝓝[>] 0) (𝓝 ρ)
  /-- `eq:entrance`: `P(t)⁻¹ ∫_{x>δ} x³ f(t,x) dx → 0` as `t ↓ 0`, for every `δ > 0`
  (lines 710–713). -/
  tendsto_tail : ∀ δ, 0 < δ →
    Tendsto (fun t => (∫ x in Ioi δ, x ^ 3 * f t x) / thirdMoment f t) (𝓝[>] 0) (𝓝 0)
  /-- `eq:entrance-expansion`: `H(t,s) = -s d + s² K/2 - s³ P/6 + o(P)` as `t ↓ 0`, for every
  fixed real `s > 0` (lines 714–715). -/
  transform_expansion : ∀ s, 0 < s →
    (fun t => transform f t s -
        (-s * defect f t + s ^ 2 / 2 * secondMoment f t - s ^ 3 / 6 * thirdMoment f t))
      =o[𝓝[>] 0] thirdMoment f

/-- The entrance ratio of the model, `λ / (p_c P_c)` (line 707). -/
noncomputable def entranceRatio (m : ℕ) (Y : PMF ℕ) (lam : ℝ) : ℝ :=
  lam / (criticalParameter m Y * cubicConstant m Y)

/-- The entrance ratio is `2c/3` with `c = κ² λ` (line 1039), whenever `p_c P_c ≥ 0` (true under
the standing hypotheses, where `p_c, P_c > 0`). -/
theorem entranceRatio_eq (m : ℕ) (Y : PMF ℕ) (lam : ℝ)
    (h : 0 ≤ criticalParameter m Y * cubicConstant m Y) :
    entranceRatio m Y lam = 2 * (kappa m Y ^ 2 * lam) / 3 := by
  have h2 : 2 * criticalParameter m Y * cubicConstant m Y =
      2 * (criticalParameter m Y * cubicConstant m Y) := by ring
  have h3 : 0 ≤ 3 / (2 * criticalParameter m Y * cubicConstant m Y) := by
    rw [h2]
    exact div_nonneg (by norm_num) (mul_nonneg zero_le_two h)
  rw [entranceRatio, kappa, Real.sq_sqrt h3, h2]
  generalize criticalParameter m Y * cubicConstant m Y = a
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · field_simp

/-! ## Consistency check: the explicit profiles

While `u_c' > 0`, the profile `f_c = profile c` satisfies the continuum part of the interface,
with the moments `eq:fc-moments` (lines 1532–1536, "direct differentiation gives
`eq:off-continuum`"), the transform `4 / (u_c (s u_c + 2 u_c'))` (line 1262), and the entrance
ratio `2c/3` (line 1039). -/

section Profile

private lemma continuous_signedSine_left (c : ℝ) : Continuous (signedSine c) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_signedSine c t).continuousAt

private lemma continuous_signedCos_left (c : ℝ) : Continuous (signedCos c) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_signedCos c t).continuousAt

/-- The moments of the profile, `eq:fc-moments` in general form. -/
theorem moment_profile {c t : ℝ} (h : MomentAdmissible c t) (j : ℕ) :
    moment (profile c) j t = 4 / signedSine c t ^ 2 * (Nat.factorial j : ℝ) *
      (signedSine c t / (2 * signedCos c t)) ^ (j + 1) :=
  integral_pow_mul_profile_of_momentAdmissible h j

/-- `S = 2 / (u_c u_c')` (line 1533). -/
theorem mass_profile {c t : ℝ} (h : MomentAdmissible c t) :
    mass (profile c) t = 2 / (signedSine c t * signedCos c t) := by
  have hu := (signedSine_pos_of_momentAdmissible h).ne'
  have hv := (signedCos_pos_of_momentAdmissible h).ne'
  rw [mass, moment_profile h, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
  field_simp
  ring

/-- `d = 1 / u_c'² - 1 = c u_c² / u_c'²` (lines 1249, 1533). -/
theorem defect_profile {c t : ℝ} (h : MomentAdmissible c t) :
    defect (profile c) t = c * signedSine c t ^ 2 / signedCos c t ^ 2 := by
  have hu := (signedSine_pos_of_momentAdmissible h).ne'
  have hv := (signedCos_pos_of_momentAdmissible h).ne'
  have hi := signedCos_sq_add_mul_signedSine_sq c t
  rw [defect, moment_profile h, Nat.factorial_one, Nat.cast_one]
  simp only [Nat.reduceAdd]
  generalize signedSine c t = u at hu hi ⊢
  generalize signedCos c t = v at hv hi ⊢
  rw [show c = (1 - v ^ 2) / u ^ 2 by field_simp; linarith]
  field_simp
  ring

/-- `K = u_c / u_c'³` (line 1534). -/
theorem secondMoment_profile {c t : ℝ} (h : MomentAdmissible c t) :
    secondMoment (profile c) t = signedSine c t / signedCos c t ^ 3 := by
  have hu := (signedSine_pos_of_momentAdmissible h).ne'
  have hv := (signedCos_pos_of_momentAdmissible h).ne'
  rw [secondMoment, moment_profile h]
  simp only [Nat.factorial_two, Nat.cast_ofNat, Nat.reduceAdd]
  field_simp
  ring

/-- `P = 3 u_c² / (2 u_c'⁴)` (line 1534). -/
theorem thirdMoment_profile {c t : ℝ} (h : MomentAdmissible c t) :
    thirdMoment (profile c) t = 3 * signedSine c t ^ 2 / (2 * signedCos c t ^ 4) := by
  have hu := (signedSine_pos_of_momentAdmissible h).ne'
  have hv := (signedCos_pos_of_momentAdmissible h).ne'
  rw [thirdMoment, moment_profile h,
    show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial_succ]]
  simp only [Nat.reduceAdd]
  field_simp
  ring

/-- `f̂_c(t,s) = 4 / (u_c (s u_c + 2 u_c'))` for real `s ≥ 0` (line 1262). -/
theorem laplace_profile {c t s : ℝ} (h : MomentAdmissible c t) (hs : 0 ≤ s) :
    laplace (profile c) t s =
      4 / (signedSine c t * (s * signedSine c t + 2 * signedCos c t)) := by
  have hu0 := signedSine_pos_of_momentAdmissible h
  have hv0 := signedCos_pos_of_momentAdmissible h
  have hu := hu0.ne'
  have hw : s * signedSine c t + 2 * signedCos c t ≠ 0 :=
    (add_pos_of_nonneg_of_pos (mul_nonneg hs hu0.le) (mul_pos two_pos hv0)).ne'
  have ha : 0 < s + 2 * signedCos c t / signedSine c t :=
    add_pos_of_nonneg_of_pos hs (div_pos (mul_pos two_pos hv0) hu0)
  calc laplace (profile c) t s
      = ∫ x in Ioi (0 : ℝ), 4 / signedSine c t ^ 2 *
          (x ^ 0 * Real.exp (-(s + 2 * signedCos c t / signedSine c t) * x)) := by
        unfold laplace
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x _
        simp only [profile_eq, pow_zero, one_mul]
        rw [show -(s + 2 * signedCos c t / signedSine c t) * x =
          -s * x + -2 * (signedCos c t / signedSine c t) * x by ring, Real.exp_add]
        ring
    _ = 4 / signedSine c t ^ 2 * ∫ x in Ioi (0 : ℝ), x ^ 0 *
          Real.exp (-(s + 2 * signedCos c t / signedSine c t) * x) :=
        integral_const_mul _ _
    _ = 4 / (signedSine c t * (s * signedSine c t + 2 * signedCos c t)) := by
        rw [integral_pow_mul_exp_neg_mul ha 0, Nat.factorial_zero, Nat.cast_one, zero_add,
          pow_one]
        field_simp

/-- `H_c(t,s) = 4 / (u_c (s u_c + 2 u_c')) - 2 / (u_c u_c') + s` for real `s ≥ 0`. -/
theorem transform_profile {c t s : ℝ} (h : MomentAdmissible c t) (hs : 0 ≤ s) :
    transform (profile c) t s =
      4 / (signedSine c t * (s * signedSine c t + 2 * signedCos c t)) -
        2 / (signedSine c t * signedCos c t) + s := by
  rw [transform, laplace_profile h hs, mass_profile h]

private lemma hasDerivAt_defect_closed {c t : ℝ} (h : MomentAdmissible c t) :
    HasDerivAt (fun t => c * signedSine c t ^ 2 / signedCos c t ^ 2)
      (2 / (signedSine c t * signedCos c t) * (c * signedSine c t ^ 2 / signedCos c t ^ 2))
      t := by
  have hu := (signedSine_pos_of_momentAdmissible h).ne'
  have hv := (signedCos_pos_of_momentAdmissible h).ne'
  have hi := signedCos_sq_add_mul_signedSine_sq c t
  have hd := (((hasDerivAt_signedSine c t).fun_pow 2).const_mul c).fun_div
    ((hasDerivAt_signedCos c t).fun_pow 2) (pow_ne_zero 2 hv)
  convert hd using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  generalize signedSine c t = u at hu hi ⊢
  generalize signedCos c t = v at hv hi ⊢
  rw [show c = (1 - v ^ 2) / u ^ 2 by field_simp; linarith]
  field_simp
  ring

private lemma hasDerivAt_secondMoment_closed {c t : ℝ} (h : MomentAdmissible c t) :
    HasDerivAt (fun t => signedSine c t / signedCos c t ^ 3)
      (2 / (signedSine c t * signedCos c t) * (signedSine c t / signedCos c t ^ 3) +
        (c * signedSine c t ^ 2 / signedCos c t ^ 2) ^ 2 - 1) t := by
  have hu := (signedSine_pos_of_momentAdmissible h).ne'
  have hv := (signedCos_pos_of_momentAdmissible h).ne'
  have hi := signedCos_sq_add_mul_signedSine_sq c t
  have hd := (hasDerivAt_signedSine c t).fun_div
    ((hasDerivAt_signedCos c t).fun_pow 3) (pow_ne_zero 3 hv)
  convert hd using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  generalize signedSine c t = u at hu hi ⊢
  generalize signedCos c t = v at hv hi ⊢
  rw [show c = (1 - v ^ 2) / u ^ 2 by field_simp; linarith]
  field_simp
  ring

private lemma hasDerivAt_thirdMoment_closed {c t : ℝ} (h : MomentAdmissible c t) :
    HasDerivAt (fun t => 3 * signedSine c t ^ 2 / (2 * signedCos c t ^ 4))
      (2 / (signedSine c t * signedCos c t) * (3 * signedSine c t ^ 2 / (2 * signedCos c t ^ 4)) +
        3 * (c * signedSine c t ^ 2 / signedCos c t ^ 2) * (signedSine c t / signedCos c t ^ 3))
      t := by
  have hu := (signedSine_pos_of_momentAdmissible h).ne'
  have hv := (signedCos_pos_of_momentAdmissible h).ne'
  have hi := signedCos_sq_add_mul_signedSine_sq c t
  have hd := (((hasDerivAt_signedSine c t).fun_pow 2).const_mul 3).fun_div
    (((hasDerivAt_signedCos c t).fun_pow 4).const_mul 2)
    (mul_ne_zero two_ne_zero (pow_ne_zero 4 hv))
  convert hd using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  generalize signedSine c t = u at hu hi ⊢
  generalize signedCos c t = v at hv hi ⊢
  rw [show c = (1 - v ^ 2) / u ^ 2 by field_simp; linarith]
  field_simp
  ring

private lemma hasDerivAt_transform_closed {c s t : ℝ} (h : MomentAdmissible c t) (hs : 0 ≤ s) :
    HasDerivAt (fun t => 4 / (signedSine c t * (s * signedSine c t + 2 * signedCos c t)) -
        2 / (signedSine c t * signedCos c t) + s)
      (2 / (signedSine c t * signedCos c t) *
          (4 / (signedSine c t * (s * signedSine c t + 2 * signedCos c t)) -
            2 / (signedSine c t * signedCos c t) + s) +
        (4 / (signedSine c t * (s * signedSine c t + 2 * signedCos c t)) -
            2 / (signedSine c t * signedCos c t) + s) ^ 2 / 2 - s ^ 2 / 2) t := by
  have hu0 := signedSine_pos_of_momentAdmissible h
  have hv0 := signedCos_pos_of_momentAdmissible h
  have hu := hu0.ne'
  have hv := hv0.ne'
  have hw : s * signedSine c t + 2 * signedCos c t ≠ 0 :=
    (add_pos_of_nonneg_of_pos (mul_nonneg hs hu0.le) (mul_pos two_pos hv0)).ne'
  have hi := signedCos_sq_add_mul_signedSine_sq c t
  have hS := hasDerivAt_signedSine c t
  have hC := hasDerivAt_signedCos c t
  have h1 := hS.fun_mul ((hS.const_mul s).fun_add (hC.const_mul 2))
  have h2 := hS.fun_mul hC
  have hd := (((hasDerivAt_const t (4 : ℝ)).fun_div h1 (mul_ne_zero hu hw)).fun_sub
    ((hasDerivAt_const t (2 : ℝ)).fun_div h2 (mul_ne_zero hu hv))).add_const s
  convert hd using 1
  generalize signedSine c t = u at hu hw hi ⊢
  generalize signedCos c t = v at hv hw hi ⊢
  rw [show c = (1 - v ^ 2) / u ^ 2 by field_simp; linarith]
  generalize hW : s * u + 2 * v = w at hw ⊢
  rw [show s = (w - 2 * v) / u by field_simp; linarith]
  field_simp
  ring

/-- Fundamental theorem of calculus on `(0, T₀)`, in the form used by the integrated equations. -/
private lemma sub_eq_integral_of_hasDerivAt {T₀ : ℝ} {F G I g : ℝ → ℝ}
    (hG : ∀ t ∈ Ioo 0 T₀, HasDerivAt G (g t) t) (hg : ∀ t ∈ Ioo 0 T₀, ContinuousAt g t)
    (hFG : EqOn F G (Ioo 0 T₀)) (hIg : EqOn I g (Ioo 0 T₀))
    {a b : ℝ} (ha : a ∈ Ioo 0 T₀) (hb : b ∈ Ioo 0 T₀) :
    F b - F a = ∫ u in a..b, I u := by
  have hsub : uIcc a b ⊆ Ioo 0 T₀ := ordConnected_Ioo.uIcc_subset ha hb
  rw [intervalIntegral.integral_congr (fun x hx => hIg (hsub hx)), hFG hb, hFG ha,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hG x (hsub hx))
      (ContinuousOn.intervalIntegrable fun x hx => (hg x (hsub hx)).continuousWithinAt)]

/-- **Consistency check.** On any interval `(0, T₀)` where `u_c' > 0` (that is, `T₀ ≤ T_c/2`
when `c > 0`, and any `T₀` when `c ≤ 0`), the explicit profile `f_c` satisfies the continuum
part of `EntranceLimitData` (lines 1532–1536 and 1262). -/
theorem entranceContinuum_profile {c T₀ : ℝ} (hT₀ : 0 < T₀)
    (hT : ∀ t ∈ Ioo 0 T₀, MomentAdmissible c t) : EntranceContinuum T₀ (profile c) := by
  have hsc := continuous_signedSine_left c
  have hcc := continuous_signedCos_left c
  refine
    { T₀_pos := hT₀
      nonneg := fun t ht x _ =>
        (profile_pos_of_admissible (admissible_of_momentAdmissible (hT t ht)) x).le
      continuousOn := ?_
      integrableOn_moment := fun t ht j _ =>
        integrableOn_pow_mul_profile_of_momentAdmissible (hT t ht) j
      continuousOn_moment := ?_
      continuousOn_transform := ?_
      defect_eq := ?_
      secondMoment_eq := ?_
      thirdMoment_eq := ?_
      transform_eq := ?_ }
  · have hfun : Function.uncurry (profile c) = fun q : ℝ × ℝ =>
        4 / signedSine c q.1 ^ 2 * Real.exp (-2 * (signedCos c q.1 / signedSine c q.1) * q.2) := by
      funext ⟨t, x⟩
      simp only [Function.uncurry_apply_pair]
      exact profile_eq c t x
    rw [hfun]
    intro q hq
    have hu : signedSine c q.1 ≠ 0 := (signedSine_pos_of_momentAdmissible (hT q.1 hq.1)).ne'
    have hu2 : signedSine c q.1 ^ 2 ≠ 0 := pow_ne_zero 2 hu
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  · intro j _
    refine ContinuousOn.congr (f := fun t => 4 / signedSine c t ^ 2 * (Nat.factorial j : ℝ) *
      (signedSine c t / (2 * signedCos c t)) ^ (j + 1)) ?_ fun t ht => moment_profile (hT t ht) j
    intro t ht
    have hu : signedSine c t ≠ 0 := (signedSine_pos_of_momentAdmissible (hT t ht)).ne'
    have hu2 : signedSine c t ^ 2 ≠ 0 := pow_ne_zero 2 hu
    have hv2 : 2 * signedCos c t ≠ 0 :=
      mul_ne_zero two_ne_zero (signedCos_pos_of_momentAdmissible (hT t ht)).ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  · intro s hs
    refine ContinuousOn.congr (f := fun t =>
      4 / (signedSine c t * (s * signedSine c t + 2 * signedCos c t)) -
        2 / (signedSine c t * signedCos c t) + s) ?_ fun t ht => transform_profile (hT t ht) hs
    intro t ht
    have hu0 := signedSine_pos_of_momentAdmissible (hT t ht)
    have hv0 := signedCos_pos_of_momentAdmissible (hT t ht)
    have h1 : signedSine c t * (s * signedSine c t + 2 * signedCos c t) ≠ 0 :=
      mul_ne_zero hu0.ne'
        (add_pos_of_nonneg_of_pos (mul_nonneg hs hu0.le) (mul_pos two_pos hv0)).ne'
    have h2 : signedSine c t * signedCos c t ≠ 0 := mul_ne_zero hu0.ne' hv0.ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  · intro a ha b hb
    refine sub_eq_integral_of_hasDerivAt
      (G := fun t => c * signedSine c t ^ 2 / signedCos c t ^ 2)
      (g := fun t => 2 / (signedSine c t * signedCos c t) *
        (c * signedSine c t ^ 2 / signedCos c t ^ 2))
      (fun t ht => hasDerivAt_defect_closed (hT t ht)) ?_
      (fun t ht => defect_profile (hT t ht)) ?_ ha hb
    · intro t ht
      have hu0 := signedSine_pos_of_momentAdmissible (hT t ht)
      have hv0 := signedCos_pos_of_momentAdmissible (hT t ht)
      have h2 : signedSine c t * signedCos c t ≠ 0 := mul_ne_zero hu0.ne' hv0.ne'
      have h3 : signedCos c t ^ 2 ≠ 0 := pow_ne_zero 2 hv0.ne'
      fun_prop (disch := assumption)
    · intro t ht
      dsimp only
      rw [mass_profile (hT t ht), defect_profile (hT t ht)]
  · intro a ha b hb
    refine sub_eq_integral_of_hasDerivAt
      (G := fun t => signedSine c t / signedCos c t ^ 3)
      (g := fun t => 2 / (signedSine c t * signedCos c t) * (signedSine c t / signedCos c t ^ 3) +
        (c * signedSine c t ^ 2 / signedCos c t ^ 2) ^ 2 - 1)
      (fun t ht => hasDerivAt_secondMoment_closed (hT t ht)) ?_
      (fun t ht => secondMoment_profile (hT t ht)) ?_ ha hb
    · intro t ht
      have hu0 := signedSine_pos_of_momentAdmissible (hT t ht)
      have hv0 := signedCos_pos_of_momentAdmissible (hT t ht)
      have h2 : signedSine c t * signedCos c t ≠ 0 := mul_ne_zero hu0.ne' hv0.ne'
      have h3 : signedCos c t ^ 2 ≠ 0 := pow_ne_zero 2 hv0.ne'
      have h4 : signedCos c t ^ 3 ≠ 0 := pow_ne_zero 3 hv0.ne'
      fun_prop (disch := assumption)
    · intro t ht
      dsimp only
      rw [mass_profile (hT t ht), defect_profile (hT t ht), secondMoment_profile (hT t ht)]
  · intro a ha b hb
    refine sub_eq_integral_of_hasDerivAt
      (G := fun t => 3 * signedSine c t ^ 2 / (2 * signedCos c t ^ 4))
      (g := fun t => 2 / (signedSine c t * signedCos c t) *
          (3 * signedSine c t ^ 2 / (2 * signedCos c t ^ 4)) +
        3 * (c * signedSine c t ^ 2 / signedCos c t ^ 2) * (signedSine c t / signedCos c t ^ 3))
      (fun t ht => hasDerivAt_thirdMoment_closed (hT t ht)) ?_
      (fun t ht => thirdMoment_profile (hT t ht)) ?_ ha hb
    · intro t ht
      have hu0 := signedSine_pos_of_momentAdmissible (hT t ht)
      have hv0 := signedCos_pos_of_momentAdmissible (hT t ht)
      have h2 : signedSine c t * signedCos c t ≠ 0 := mul_ne_zero hu0.ne' hv0.ne'
      have h3 : signedCos c t ^ 2 ≠ 0 := pow_ne_zero 2 hv0.ne'
      have h4 : signedCos c t ^ 3 ≠ 0 := pow_ne_zero 3 hv0.ne'
      have h5 : 2 * signedCos c t ^ 4 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 4 hv0.ne')
      fun_prop (disch := assumption)
    · intro t ht
      dsimp only
      rw [mass_profile (hT t ht), defect_profile (hT t ht), secondMoment_profile (hT t ht),
        thirdMoment_profile (hT t ht)]
  · intro s hs a ha b hb
    refine sub_eq_integral_of_hasDerivAt
      (G := fun t => 4 / (signedSine c t * (s * signedSine c t + 2 * signedCos c t)) -
        2 / (signedSine c t * signedCos c t) + s)
      (g := fun t => 2 / (signedSine c t * signedCos c t) *
          (4 / (signedSine c t * (s * signedSine c t + 2 * signedCos c t)) -
            2 / (signedSine c t * signedCos c t) + s) +
        (4 / (signedSine c t * (s * signedSine c t + 2 * signedCos c t)) -
            2 / (signedSine c t * signedCos c t) + s) ^ 2 / 2 - s ^ 2 / 2)
      (fun t ht => hasDerivAt_transform_closed (hT t ht) hs) ?_
      (fun t ht => transform_profile (hT t ht) hs) ?_ ha hb
    · intro t ht
      have hu0 := signedSine_pos_of_momentAdmissible (hT t ht)
      have hv0 := signedCos_pos_of_momentAdmissible (hT t ht)
      have h1 : signedSine c t * (s * signedSine c t + 2 * signedCos c t) ≠ 0 :=
        mul_ne_zero hu0.ne'
          (add_pos_of_nonneg_of_pos (mul_nonneg hs hu0.le) (mul_pos two_pos hv0)).ne'
      have h2 : signedSine c t * signedCos c t ≠ 0 := mul_ne_zero hu0.ne' hv0.ne'
      fun_prop (disch := assumption)
    · intro t ht
      dsimp only
      rw [mass_profile (hT t ht), transform_profile (hT t ht) hs]

/-- **Consistency check.** The entrance ratio of the profile `f_c` is `2c/3` (line 1039):
`d/P = 2 c u_c'² / 3 → 2c/3` as `t ↓ 0`. -/
theorem tendsto_defect_div_thirdMoment_profile (c : ℝ) :
    Tendsto (fun t => defect (profile c) t / thirdMoment (profile c) t) (𝓝[>] 0)
      (𝓝 (2 * c / 3)) := by
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), MomentAdmissible c t := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), 2 * (Real.sqrt c * t) < Real.pi := by
      have h0 : Tendsto (fun t : ℝ => 2 * (Real.sqrt c * t)) (𝓝 0)
          (𝓝 (2 * (Real.sqrt c * 0))) :=
        (continuous_const.mul (continuous_const.mul continuous_id)).tendsto 0
      rw [mul_zero, mul_zero] at h0
      exact h0.eventually (gt_mem_nhds Real.pi_pos)
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with t ht ht0
    exact ⟨ht0, Or.inr ht⟩
  have hcont : Tendsto (fun t => 2 * c * signedCos c t ^ 2 / 3) (𝓝[>] 0)
      (𝓝 (2 * c / 3)) := by
    have h0 := (continuous_signedCos_left c).tendsto 0
    rw [signedCos_zero_at_zero] at h0
    have h2 := ((h0.pow 2).const_mul (2 * c)).div_const 3
    rw [one_pow, mul_one] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine hcont.congr' ?_
  filter_upwards [hev] with t ht
  have hu := (signedSine_pos_of_momentAdmissible ht).ne'
  have hv := (signedCos_pos_of_momentAdmissible ht).ne'
  rw [defect_profile ht, thirdMoment_profile ht]
  field_simp

end Profile

end DerridaRetaux
