module

public import DerridaRetaux.Entrance.Corrected
public import DerridaRetaux.Analysis.Volterra
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# The regular Volterra system and its entrance flux

This file proves `lem:regular`.  No value, or even continuity, of `correctedXi` at zero is
used: the integral equations are obtained by the endpoint form of the fundamental theorem
of calculus, using the entrance limits of the two fluxes.
-/

@[expose] public section

open scoped Topology NNReal Interval
open Set MeasureTheory Filter Asymptotics

namespace DerridaRetaux.Entrance

private lemma hasDerivAt_exp_neg_mul (w : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => Complex.exp (-(u : ℂ) * w))
      (-w * Complex.exp (-(t : ℂ) * w)) t := by
  have hc : HasDerivAt (fun u : ℂ => Complex.exp (-u * w))
      (-w * Complex.exp (-(t : ℂ) * w)) (t : ℂ) := by
    convert (Complex.hasDerivAt_exp (-(t : ℂ) * w)).comp (t : ℂ)
      ((hasDerivAt_id (t : ℂ)).neg.mul_const w) using 1
    · funext u
      congr 1
    · ring
  exact hc.comp_ofReal

private lemma exp_neg_sub_one_eq_integral (w : ℂ) :
    Complex.exp (-w) - 1 = -w * ∫ t in (0 : ℝ)..1, Complex.exp (-(t : ℂ) * w) := by
  have hi : IntervalIntegrable (fun t : ℝ => -w * Complex.exp (-(t : ℂ) * w)) volume 0 1 :=
    (continuous_const.mul (by fun_prop)).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => Complex.exp (-(t : ℂ) * w))
    (f' := fun t : ℝ => -w * Complex.exp (-(t : ℂ) * w))
    (fun t _ => hasDerivAt_exp_neg_mul w t) hi
  calc
    Complex.exp (-w) - 1 =
        Complex.exp (-((1 : ℝ) : ℂ) * w) - Complex.exp (-((0 : ℝ) : ℂ) * w) := by norm_num
    _ = ∫ t in (0 : ℝ)..1, -w * Complex.exp (-(t : ℂ) * w) := h.symm
    _ = -w * ∫ t in (0 : ℝ)..1, Complex.exp (-(t : ℂ) * w) :=
      intervalIntegral.integral_const_mul _ _

private lemma exp_neg_remainder_eq_integral (w : ℂ) :
    Complex.exp (-w) - 1 + w =
      w ^ 2 * ∫ t in (0 : ℝ)..1, (1 - t : ℝ) * Complex.exp (-(t : ℂ) * w) := by
  let B : ℝ → ℂ := fun t => (w * ((t : ℂ) - 1) + 1) * Complex.exp (-(t : ℂ) * w)
  have hd (t : ℝ) : HasDerivAt B (w ^ 2 * (1 - t : ℝ) * Complex.exp (-(t : ℂ) * w)) t := by
    have h := (((hasDerivAt_id t).ofReal_comp.sub_const 1).const_mul w |>.add_const 1).mul
      (hasDerivAt_exp_neg_mul w t)
    convert h using 1
    · ext u
      simp only [B, id_eq, Pi.mul_apply]
    · simp only [id_eq]
      push_cast
      ring
  have hc : Continuous (fun t : ℝ => w ^ 2 * (1 - t : ℝ) * Complex.exp (-(t : ℂ) * w)) := by
    fun_prop
  have hi : IntervalIntegrable
      (fun t : ℝ => w ^ 2 * (1 - t : ℝ) * Complex.exp (-(t : ℂ) * w)) volume 0 1 :=
    hc.intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := B) (f' := fun t : ℝ => w ^ 2 * (1 - t : ℝ) * Complex.exp (-(t : ℂ) * w))
    (fun t _ => hd t) hi
  calc
    Complex.exp (-w) - 1 + w = B 1 - B 0 := by
      dsimp [B]
      norm_num
      ring
    _ = ∫ t in (0 : ℝ)..1, w ^ 2 * (1 - t : ℝ) * Complex.exp (-(t : ℂ) * w) := h.symm
    _ = w ^ 2 * ∫ t in (0 : ℝ)..1, (1 - t : ℝ) * Complex.exp (-(t : ℂ) * w) := by
      simpa only [mul_assoc] using
        (intervalIntegral.integral_const_mul (μ := volume) (a := (0 : ℝ)) (b := 1)
          (w ^ 2) (fun t : ℝ => (1 - t : ℝ) * Complex.exp (-(t : ℂ) * w)))

private lemma norm_exp_neg_le_one {w : ℂ} (hw : 0 ≤ w.re) (t : ℝ) :
    ‖Complex.exp (-(t : ℂ) * w)‖ ≤ Real.exp (-t * w.re) := by
  rw [Complex.norm_exp]
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  exact le_rfl

private lemma norm_exp_neg_sub_one_le (w : ℂ) (hw : 0 ≤ w.re) :
    ‖Complex.exp (-w) - 1‖ ≤ min 2 ‖w‖ := by
  apply le_min
  · calc
      ‖Complex.exp (-w) - 1‖ ≤ ‖Complex.exp (-w)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
        rw [norm_one]
        have h := norm_exp_neg_le_one (w := w) hw 1
        norm_num at h
        exact add_le_add (h.trans (Real.exp_le_one_iff.2 (neg_nonpos.mpr hw))) (le_refl 1)
      _ = 2 := by norm_num
  · rw [exp_neg_sub_one_eq_integral, norm_mul, norm_neg]
    have hb : ∀ t ∈ Ι (0 : ℝ) 1, ‖Complex.exp (-(t : ℂ) * w)‖ ≤ 1 := by
      intro t ht
      rw [uIoc_of_le zero_le_one, mem_Ioc] at ht
      exact (norm_exp_neg_le_one hw t).trans (Real.exp_le_one_iff.2 (by nlinarith [ht.1]))
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
    norm_num at hi
    simpa only [neg_mul, mul_one] using mul_le_mul_of_nonneg_left hi (norm_nonneg w)

private lemma norm_exp_neg_sub_one_add_le (w : ℂ) (hw : 0 ≤ w.re) :
    ‖Complex.exp (-w) - 1 + w‖ ≤ ‖w‖ ^ 2 / 2 := by
  rw [exp_neg_remainder_eq_integral, norm_mul, Complex.norm_pow]
  have hb : ∀ᵐ t ∂volume, t ∈ Ioc (0 : ℝ) 1 →
      ‖(1 - t : ℝ) * Complex.exp (-(t : ℂ) * w)‖ ≤ 1 - t := by
    filter_upwards [] with t
    intro ht
    rw [mem_Ioc] at ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2] : 0 ≤ 1 - t)]
    have he : ‖Complex.exp (-(t : ℂ) * w)‖ ≤ 1 :=
      (norm_exp_neg_le_one hw t).trans (Real.exp_le_one_iff.2 (by nlinarith [ht.1]))
    nlinarith
  have hr : IntervalIntegrable (fun t : ℝ => (1 - t : ℝ)) volume 0 1 :=
    (continuous_const.sub continuous_id).intervalIntegrable _ _
  have hi := intervalIntegral.norm_integral_le_of_norm_le zero_le_one hb hr
  have hint : (∫ t in (0 : ℝ)..1, (1 - t : ℝ)) = 1 / 2 := by
    have hconst : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 :=
      intervalIntegrable_const
    have hid : IntervalIntegrable (fun t : ℝ => t) volume 0 1 :=
      continuous_id.intervalIntegrable _ _
    calc
      _ = (∫ _t in (0 : ℝ)..1, (1 : ℝ)) - ∫ t in (0 : ℝ)..1, t :=
        intervalIntegral.integral_sub hconst hid
      _ = 1 / 2 := by
        rw [intervalIntegral.integral_const, integral_id]
        norm_num
  rw [hint] at hi
  nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg ‖w‖)]

/-- The complex Laplace transform on the closed right half-plane. -/
noncomputable def complexLaplace (f : ℝ → ℝ → ℝ) (t : ℝ) (z : ℂ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), Complex.exp (-z * x) * f t x

/-- The complex transform `H = \widehat f - S + z`. -/
noncomputable def complexTransform (f : ℝ → ℝ → ℝ) (t : ℝ) (z : ℂ) : ℂ :=
  complexLaplace f t z - mass f t + z

private lemma integrableOn_complexLaplace {T₀ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceContinuum T₀ f) {t : ℝ} (ht : t ∈ Ioo 0 T₀) {z : ℂ} (hz : 0 ≤ z.re) :
    IntegrableOn (fun x : ℝ => Complex.exp (-z * x) * f t x) (Ioi 0) := by
  have h0 := D.integrableOn_moment t ht 0 (by norm_num)
  simp only [pow_zero, one_mul] at h0
  apply Integrable.mono' h0
  · have hfc : ContinuousOn (fun x : ℝ => f t x) (Ioi 0) :=
      D.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun x hx => ⟨ht, le_of_lt hx⟩)
    exact (by fun_prop : ContinuousOn
      (fun x : ℝ => Complex.exp (-z * (x : ℂ))) (Ioi 0)).mul
      (Complex.continuous_ofReal.comp_continuousOn hfc) |>.aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := le_of_lt hx
    have hf := D.nonneg t ht x hx0
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hf]
    have he : ‖Complex.exp (-z * (x : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, mul_zero, sub_zero]
      simpa only [sub_zero] using neg_nonpos.mpr (mul_nonneg hz hx0)
    simpa only [one_mul, mul_one] using mul_le_mul_of_nonneg_right he hf

private lemma complexTransform_add_defect_eq {T₀ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceContinuum T₀ f) {t : ℝ} (ht : t ∈ Ioo 0 T₀) {z : ℂ} (hz : 0 ≤ z.re) :
    complexTransform f t z + z * defect f t =
      ∫ x in Ioi (0 : ℝ), (Complex.exp (-z * x) - 1 + z * x) * f t x := by
  have h0 := D.integrableOn_moment t ht 0 (by norm_num)
  have h1 := D.integrableOn_moment t ht 1 (by norm_num)
  simp only [pow_zero, one_mul] at h0
  simp only [pow_one] at h1
  have he := integrableOn_complexLaplace D ht hz
  rw [complexTransform, complexLaplace]
  have hi : (fun x : ℝ => (Complex.exp (-z * x) - 1 + z * x) * f t x) =
      (fun (x : ℝ) => Complex.exp (-z * x) * f t x - f t x +
        z * ((x * f t x : ℝ) : ℂ)) := by
    funext (x : ℝ)
    push_cast
    ring
  rw [hi]
  calc
    (∫ x in Ioi (0 : ℝ), Complex.exp (-z * (x : ℂ)) * (f t x : ℂ)) -
          (mass f t : ℂ) + z + z * (defect f t : ℂ) =
        (∫ x in Ioi (0 : ℝ), Complex.exp (-z * (x : ℂ)) * (f t x : ℂ)) -
          (∫ x in Ioi (0 : ℝ), (f t x : ℂ)) +
          z * (∫ x in Ioi (0 : ℝ), ((x * f t x : ℝ) : ℂ)) := by
      simp only [mass, defect, moment, pow_zero, pow_one, one_mul]
      push_cast
      have h0i : (∫ x in Ioi (0 : ℝ), (f t x : ℂ)) =
          ((∫ x in Ioi (0 : ℝ), f t x : ℝ) : ℂ) := integral_ofReal
      have h1i : (∫ x in Ioi (0 : ℝ), ((x * f t x : ℝ) : ℂ)) =
          ((∫ x in Ioi (0 : ℝ), x * f t x : ℝ) : ℂ) := integral_ofReal
      rw [← h0i, ← h1i]
      simp only [Complex.ofReal_mul]
      ring
    _ = ∫ x in Ioi (0 : ℝ), Complex.exp (-z * (x : ℂ)) * (f t x : ℂ) - (f t x : ℂ) +
          z * (((x * f t x : ℝ) : ℂ)) := by
      have hadd : (∫ x in Ioi (0 : ℝ), Complex.exp (-z * (x : ℂ)) * (f t x : ℂ) -
          (f t x : ℂ) + z * (((x * f t x : ℝ) : ℂ))) =
          (∫ x in Ioi (0 : ℝ), Complex.exp (-z * (x : ℂ)) * (f t x : ℂ) -
            (f t x : ℂ)) + ∫ x in Ioi (0 : ℝ), z * (((x * f t x : ℝ) : ℂ)) := by
        calc
          _ = ∫ x in Ioi (0 : ℝ),
              ((fun x : ℝ => Complex.exp (-z * (x : ℂ)) * (f t x : ℂ)) -
                (fun x : ℝ => (f t x : ℂ))) x + z * (((x * f t x : ℝ) : ℂ)) := by
            apply integral_congr_ae
            filter_upwards [] with x
            rfl
          _ = _ := integral_add (he.sub h0.ofReal) (h1.ofReal.const_mul z)
      have hsub : (∫ x in Ioi (0 : ℝ), Complex.exp (-z * (x : ℂ)) * (f t x : ℂ) -
          (f t x : ℂ)) =
          (∫ x in Ioi (0 : ℝ), Complex.exp (-z * (x : ℂ)) * (f t x : ℂ)) -
            ∫ x in Ioi (0 : ℝ), (f t x : ℂ) := by
        calc
          _ = ∫ x in Ioi (0 : ℝ),
              ((fun x : ℝ => Complex.exp (-z * (x : ℂ)) * (f t x : ℂ)) -
                (fun x : ℝ => (f t x : ℂ))) x := by
            apply integral_congr_ae
            filter_upwards [] with x
            rfl
          _ = _ := integral_sub he h0.ofReal
      rw [hadd, hsub, integral_const_mul]

/-- `lem:regular`, complex compensated Laplace bound, including the complex version needed
at manuscript line 1170. -/
theorem norm_complexTransform_add_mul_defect_le {T₀ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceContinuum T₀ f) {t : ℝ} (ht : t ∈ Ioo 0 T₀) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖complexTransform f t z + z * defect f t‖ ≤ ‖z‖ ^ 2 * secondMoment f t / 2 := by
  rw [complexTransform_add_defect_eq D ht hz]
  have h2 := D.integrableOn_moment t ht 2 (by norm_num)
  have hg : IntegrableOn (fun x : ℝ => ‖z‖ ^ 2 / 2 * (x ^ 2 * f t x)) (Ioi 0) :=
    h2.const_mul _
  calc
    ‖∫ x in Ioi (0 : ℝ), (Complex.exp (-z * x) - 1 + z * x) * f t x‖
      ≤ ∫ x in Ioi (0 : ℝ), ‖z‖ ^ 2 / 2 * (x ^ 2 * f t x) := by
        apply norm_integral_le_of_norm_le hg
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
        have hx0 : 0 ≤ x := le_of_lt hx
        have hf := D.nonneg t ht x hx0
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hf]
        have hw : 0 ≤ (z * (x : ℂ)).re := by
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
            mul_zero, sub_zero]
          simpa only [sub_zero] using mul_nonneg hz hx0
        have he := norm_exp_neg_sub_one_add_le (z * (x : ℂ)) hw
        rw [← neg_mul] at he
        have hm : ‖z * (x : ℂ)‖ ^ 2 / 2 * f t x =
            (‖z‖ ^ 2 / 2 * (x ^ 2 * f t x)) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
          ring
        calc
          ‖Complex.exp (-z * (x : ℂ)) - 1 + z * (x : ℂ)‖ * f t x
            ≤ (‖z * (x : ℂ)‖ ^ 2 / 2) * f t x := mul_le_mul_of_nonneg_right he hf
          _ = ‖z‖ ^ 2 / 2 * (x ^ 2 * f t x) := hm
    _ = ‖z‖ ^ 2 / 2 * secondMoment f t := by
      rw [integral_const_mul]
      rfl
    _ = ‖z‖ ^ 2 * secondMoment f t / 2 := by ring

private lemma complexTransform_ofReal {f : ℝ → ℝ → ℝ} (t s : ℝ) :
    complexTransform f t (s : ℂ) = (transform f t s : ℂ) := by
  rw [complexTransform, transform, complexLaplace, laplace]
  push_cast
  congr 2
  calc
    _ = ∫ x in Ioi (0 : ℝ), ((Real.exp (-s * x) * f t x : ℝ) : ℂ) := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_neg]
    _ = _ := integral_ofReal

/-- The real transform has the entrance bound `|H| ≤ Cₑ(st²+s²t)`. -/
theorem abs_transform_le {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {s : ℝ} (hs : 0 ≤ s)
    {t : ℝ} (ht : t ∈ Ioo 0 T₀) :
    |transform f t s| ≤ Cₑ * (s * t ^ 2 + s ^ 2 * t) := by
  have hz : 0 ≤ (s : ℂ).re := by simpa
  have hc := norm_complexTransform_add_mul_defect_le D.toEntranceContinuum ht hz
  rw [complexTransform_ofReal] at hc
  have hcomp : |transform f t s + s * defect f t| ≤ s ^ 2 * secondMoment f t / 2 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, Complex.norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hs, ← Complex.ofReal_add, ← Complex.ofReal_mul] using hc
  have hd := D.abs_defect_le t ht
  have hK := D.secondMoment_mem t ht
  have ht0 := ht.1.le
  have hC : 0 ≤ Cₑ := zero_le_one.trans D.one_le_Cₑ
  calc
    |transform f t s| = |(transform f t s + s * defect f t) + (-s * defect f t)| := by
      congr 1
      ring
    _ ≤ |transform f t s + s * defect f t| + |-s * defect f t| := abs_add_le _ _
    _ = |transform f t s + s * defect f t| + s * |defect f t| := by
      rw [abs_mul, abs_neg, abs_of_nonneg hs]
    _ ≤ s ^ 2 * secondMoment f t / 2 + s * (Cₑ * t ^ 2) :=
      add_le_add hcomp (mul_le_mul_of_nonneg_left hd hs)
    _ ≤ Cₑ * (s * t ^ 2 + s ^ 2 * t) := by
      have h1 : s ^ 2 * secondMoment f t / 2 ≤ s ^ 2 * (Cₑ * t) / 2 := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hK.2 (sq_nonneg s)) (by norm_num)
      have h2 : s ^ 2 * (Cₑ * t) / 2 ≤ Cₑ * (s ^ 2 * t) := by
        have hs2 : 0 ≤ s ^ 2 * t := mul_nonneg (sq_nonneg s) ht0
        nlinarith
      nlinarith [mul_nonneg (mul_nonneg hs hC) (sq_nonneg t)]

/-- The integrating factor `Γ(t,s)=exp(-∫₀ᵗH/2)`. -/
noncomputable def regularGamma (f : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * ∫ τ in (0 : ℝ)..t, transform f τ s)

/-- The first regularized flux `Φ`. -/
noncomputable def regularPhi (f : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ :=
  2 * transform f t s * regularGamma f s t / (s ^ 2 * correctedSecondMoment f t)

/-- The second flux, written directly in entrance-regular form. -/
noncomputable def regularPsi (f : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ :=
  regularGamma f s t / correctedThirdMoment f t *
    (2 * transform f t s / s ^ 2 - correctedSecondMoment f t)

private lemma mem_entrance_of_mem_Ioc {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ)) : t ∈ Ioo 0 T₀ :=
  ⟨ht.1, ht.2.trans_lt (correctedTime_lt D.T₀_pos D.cₑ_pos D.one_le_Cₑ)⟩

private lemma intervalIntegrable_transform {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {s : ℝ} (hs : 0 ≤ s) {t : ℝ}
    (ht : t ∈ Ioo 0 T₀) : IntervalIntegrable (fun τ => transform f τ s) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le]
  have hcont : ContinuousOn (fun τ => transform f τ s) (Ioo 0 t) :=
    (D.continuousOn_transform s hs).mono (fun u hu => ⟨hu.1, hu.2.trans ht.2⟩)
  refine IntegrableOn.of_bound measure_Ioo_lt_top
    (hcont.aestronglyMeasurable measurableSet_Ioo) (Cₑ * (s * t ^ 2 + s ^ 2 * t)) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with u hu
  have huT : u ∈ Ioo 0 T₀ := ⟨hu.1, hu.2.trans ht.2⟩
  have h := abs_transform_le D hs huT
  have ht0 : 0 ≤ t := ht.1.le
  have hu0 : 0 ≤ u := hu.1.le
  have huu : u ≤ t := hu.2.le
  have h1 : s * u ^ 2 ≤ s * t ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0 huu 2) hs
  have h2 : s ^ 2 * u ≤ s ^ 2 * t :=
    mul_le_mul_of_nonneg_left huu (sq_nonneg s)
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2)
    (zero_le_one.trans D.one_le_Cₑ))

private lemma hasDerivAt_transform_primitive {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {s : ℝ} (hs : 0 ≤ s) {t : ℝ}
    (ht : t ∈ Ioo 0 T₀) :
    HasDerivAt (fun u => ∫ τ in (0 : ℝ)..u, transform f τ s) (transform f t s) t := by
  have hc : ContinuousOn (fun τ => transform f τ s) (Ioo 0 T₀) :=
    D.continuousOn_transform s hs
  exact intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_transform D hs ht)
    (hc.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hc.continuousAt (isOpen_Ioo.mem_nhds ht))

/-- Differentiation of `Γ`, on positive times. -/
theorem hasDerivAt_regularGamma {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {s : ℝ} (hs : 0 ≤ s) {t : ℝ}
    (ht : t ∈ Ioo 0 T₀) :
    HasDerivAt (regularGamma f s) (-transform f t s * regularGamma f s t / 2) t := by
  unfold regularGamma
  convert (hasDerivAt_transform_primitive D hs ht).const_mul (-(1 / 2 : ℝ)) |>.exp using 1 <;>
    ring

private lemma hasDerivAt_transform_mul_regularGamma {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {s : ℝ} (hs : 0 ≤ s) {t : ℝ}
    (ht : t ∈ Ioo 0 T₀) :
    HasDerivAt (fun u => transform f u s * regularGamma f s u)
      (mass f t * transform f t s * regularGamma f s t - s ^ 2 * regularGamma f s t / 2) t := by
  convert (hasDerivAt_transform D hs ht).mul (hasDerivAt_regularGamma D hs ht) using 1 <;> ring

/-- Positive-time first flux equation, `Φ'=(Φ-Γ)/K̃`. -/
theorem hasDerivAt_regularPhi {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {s : ℝ} (hs : 0 < s) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ)) :
    HasDerivAt (regularPhi f s)
      ((regularPhi f s t - regularGamma f s t) / correctedSecondMoment f t) t := by
  have htT := mem_entrance_of_mem_Ioc D ht
  have hK := (correctedSecondMoment_pos D ht).ne'
  have hs0 : s ≠ 0 := hs.ne'
  have h := (hasDerivAt_transform_mul_regularGamma D hs.le htT).const_mul (2 / s ^ 2) |>.div
    (hasDerivAt_correctedSecondMoment D htT) hK
  unfold regularPhi
  convert h using 1
  · ext u
    simp only [Pi.div_apply]
    ring
  · field_simp [hs0, hK]
    ring

/-- The explicit flux `Ψ` is `ξΦ'`. -/
theorem regularPsi_eq {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {s : ℝ} (hs : 0 < s) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ)) :
    regularPsi f s t = correctedXi f t *
      ((regularPhi f s t - regularGamma f s t) / correctedSecondMoment f t) := by
  have hK := (correctedSecondMoment_pos D ht).ne'
  have hP := (correctedThirdMoment_pos D ht).ne'
  have hs0 : s ≠ 0 := hs.ne'
  rw [regularPsi, regularPhi, correctedXi]
  field_simp [hs0, hK, hP]

/-- Positive-time second flux equation, `Ψ'=s²ξΦ/4`. -/
theorem hasDerivAt_regularPsi {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {s : ℝ} (hs : 0 < s) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ)) :
    HasDerivAt (regularPsi f s)
      (s ^ 2 * correctedXi f t * regularPhi f s t / 4) t := by
  have htT := mem_entrance_of_mem_Ioc D ht
  have hs0 : s ≠ 0 := hs.ne'
  have hK := (correctedSecondMoment_pos D ht).ne'
  have hP := (correctedThirdMoment_pos D ht).ne'
  have hA := (hasDerivAt_transform D hs.le htT).const_mul (2 / s ^ 2) |>.sub
    (hasDerivAt_correctedSecondMoment D htT)
  have hQ := (hasDerivAt_regularGamma D hs.le htT).div
    (hasDerivAt_correctedThirdMoment D htT) hP
  have h := hQ.mul hA
  simp only [Pi.div_apply, Pi.sub_apply] at h
  unfold regularPsi regularPhi correctedXi
  convert h using 1
  · ext u
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.div_apply]
    ring
  · field_simp [hs0, hK, hP]
    ring

private lemma eventually_regularTime {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ) := by
  have hT : 0 < correctedTime T₀ cₑ Cₑ :=
    correctedTime_pos D.T₀_pos D.cₑ_pos D.one_le_Cₑ
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds hT)] with t ht htT
  exact ⟨ht, htT⟩

private lemma tendsto_zero_of_abs_le {q B : ℝ → ℝ}
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), |q t| ≤ B t) (hB : Tendsto B (𝓝[>] 0) (𝓝 0)) :
    Tendsto q (𝓝[>] 0) (𝓝 0) := by
  exact squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using h) hB

/-- The integrating factor has entrance value one. -/
theorem tendsto_regularGamma {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {s : ℝ} (hs : 0 < s) :
    Tendsto (regularGamma f s) (𝓝[>] 0) (𝓝 1) := by
  have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |(∫ τ in (0 : ℝ)..t, transform f τ s)| ≤ Cₑ * (s * t ^ 2 + s ^ 2 * t) * t := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds D.T₀_pos)] with t ht htT
    have hu : ∀ τ ∈ Ι (0 : ℝ) t,
        |transform f τ s| ≤ Cₑ * (s * t ^ 2 + s ^ 2 * t) := by
      intro τ hτ
      rw [uIoc_of_le ht.le, mem_Ioc] at hτ
      have hτT : τ ∈ Ioo 0 T₀ := ⟨hτ.1, hτ.2.trans_lt htT⟩
      have h := abs_transform_le D hs.le hτT
      have h1 : s * τ ^ 2 ≤ s * t ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ.1.le hτ.2 2) hs.le
      have h2 : s ^ 2 * τ ≤ s ^ 2 * t :=
        mul_le_mul_of_nonneg_left hτ.2 (sq_nonneg s)
      exact h.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2)
        (zero_le_one.trans D.one_le_Cₑ))
    have hu' : ∀ τ ∈ Ι (0 : ℝ) t,
        ‖transform f τ s‖ ≤ Cₑ * (s * t ^ 2 + s ^ 2 * t) := by
      simpa only [Real.norm_eq_abs] using hu
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hu' 
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos ht] using h
  have hz : Tendsto (fun t : ℝ => Cₑ * (s * t ^ 2 + s ^ 2 * t) * t)
      (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => Cₑ * (s * t ^ 2 + s ^ 2 * t) * t) := by fun_prop
    convert hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds using 1 <;> norm_num
  have hi : Tendsto (fun t => ∫ τ in (0 : ℝ)..t, transform f τ s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_zero_of_abs_le hbound hz
  have he := hi.const_mul (-(1 / 2 : ℝ)) |>.rexp
  change Tendsto (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) *
    ∫ τ in (0 : ℝ)..t, transform f τ s)) (𝓝[>] 0) (𝓝 1)
  simpa only [zero_mul, mul_zero, Real.exp_zero] using he

private lemma abs_div_le_of_abs_le {A N b : ℝ} (hN : 0 ≤ N) (hb : 0 < b)
    {B : ℝ} (hB : b ≤ B) (hA : |A| ≤ N) : |A / B| ≤ N / b := by
  rw [abs_div, abs_of_pos (hb.trans_le hB)]
  exact (div_le_div_of_nonneg_right hA (hb.trans_le hB).le).trans
    (div_le_div_of_nonneg_left hN hb hB)

private lemma tendsto_second_correction_div_correctedSecondMoment
    {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ} (D : EntranceLimitData T₀ cₑ Cₑ ρ f) :
    Tendsto (fun t => defect f t * defectPrimitive f t / correctedSecondMoment f t)
      (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_zero_of_abs_le (B := fun t : ℝ => (2 * Cₑ ^ 2 / (3 * cₑ)) * t ^ 4)
  · filter_upwards [eventually_regularTime D] with t ht
    have hK := correctedSecondMoment_mem D ht
    have hkp := correctedSecondMoment_pos D ht
    have hnum := abs_defect_mul_defectPrimitive_le D (mem_entrance_of_mem_Ioc D ht)
    have hN : 0 ≤ Cₑ ^ 2 * t ^ 5 / 3 :=
      div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg ht.1.le _)) (by norm_num)
    refine (abs_div_le_of_abs_le hN
      (mul_pos (half_pos D.cₑ_pos) ht.1) hK.1 hnum).trans_eq ?_
    field_simp [D.cₑ_pos.ne', ht.1.ne']
  · have hc : Continuous (fun t : ℝ => (2 * Cₑ ^ 2 / (3 * cₑ)) * t ^ 4) := by fun_prop
    convert hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds using 1 <;> norm_num

private lemma tendsto_second_correction_div_correctedThirdMoment
    {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ} (D : EntranceLimitData T₀ cₑ Cₑ ρ f) :
    Tendsto (fun t => defect f t * defectPrimitive f t / correctedThirdMoment f t)
      (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_zero_of_abs_le (B := fun t : ℝ => (2 * Cₑ ^ 2 / (3 * cₑ)) * t ^ 3)
  · filter_upwards [eventually_regularTime D] with t ht
    have hP := correctedThirdMoment_mem D ht
    have hpp := correctedThirdMoment_pos D ht
    have hnum := abs_defect_mul_defectPrimitive_le D (mem_entrance_of_mem_Ioc D ht)
    have hN : 0 ≤ Cₑ ^ 2 * t ^ 5 / 3 :=
      div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg ht.1.le _)) (by norm_num)
    refine (abs_div_le_of_abs_le hN
      (mul_pos (half_pos D.cₑ_pos) (pow_pos ht.1 2)) hP.1 hnum).trans_eq ?_
    field_simp [D.cₑ_pos.ne', ht.1.ne']
  · have hc : Continuous (fun t : ℝ => (2 * Cₑ ^ 2 / (3 * cₑ)) * t ^ 3) := by fun_prop
    convert hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds using 1 <;> norm_num

private lemma tendsto_thirdMoment_div_correctedSecondMoment
    {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ} (D : EntranceLimitData T₀ cₑ Cₑ ρ f) :
    Tendsto (fun t => thirdMoment f t / correctedSecondMoment f t) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_zero_of_abs_le (B := fun t : ℝ => (2 * Cₑ / cₑ) * t)
  · filter_upwards [eventually_regularTime D] with t ht
    have htT := mem_entrance_of_mem_Ioc D ht
    have hP := D.thirdMoment_mem t htT
    have hK := correctedSecondMoment_mem D ht
    have hp : 0 ≤ thirdMoment f t := (mul_pos D.cₑ_pos (pow_pos ht.1 2)).le.trans hP.1
    have hN : 0 ≤ Cₑ * t ^ 2 :=
      mul_nonneg (zero_le_one.trans D.one_le_Cₑ) (sq_nonneg _)
    refine (abs_div_le_of_abs_le hN
      (mul_pos (half_pos D.cₑ_pos) ht.1) hK.1 (by rw [abs_of_nonneg hp]; exact hP.2)).trans_eq ?_
    field_simp [D.cₑ_pos.ne', ht.1.ne']
  · have hc : Continuous (fun t : ℝ => (2 * Cₑ / cₑ) * t) := by fun_prop
    convert hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds using 1 <;> norm_num

private lemma tendsto_defect_div_correctedSecondMoment
    {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ} (D : EntranceLimitData T₀ cₑ Cₑ ρ f) :
    Tendsto (fun t => defect f t / correctedSecondMoment f t) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_zero_of_abs_le (B := fun t : ℝ => (2 * Cₑ / cₑ) * t)
  · filter_upwards [eventually_regularTime D] with t ht
    have htT := mem_entrance_of_mem_Ioc D ht
    have hK := correctedSecondMoment_mem D ht
    have hN : 0 ≤ Cₑ * t ^ 2 :=
      mul_nonneg (zero_le_one.trans D.one_le_Cₑ) (sq_nonneg _)
    exact (abs_div_le_of_abs_le hN
      (mul_pos (half_pos D.cₑ_pos) ht.1) hK.1 (D.abs_defect_le t htT)).trans_eq (by
        field_simp [D.cₑ_pos.ne', ht.1.ne'])
  · have hc : Continuous (fun t : ℝ => (2 * Cₑ / cₑ) * t) := by fun_prop
    convert hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds using 1 <;> norm_num

private lemma tendsto_secondMoment_div_correctedSecondMoment
    {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ} (D : EntranceLimitData T₀ cₑ Cₑ ρ f) :
    Tendsto (fun t => secondMoment f t / correctedSecondMoment f t) (𝓝[>] 0) (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add
    (tendsto_second_correction_div_correctedSecondMoment D)
  have heq : (fun _t : ℝ => 1 + defect f _t * defectPrimitive f _t /
      correctedSecondMoment f _t) =ᶠ[𝓝[>] 0]
      (fun t => secondMoment f t / correctedSecondMoment f t) := by
    filter_upwards [eventually_regularTime D] with t ht
    have hk := (correctedSecondMoment_pos D ht).ne'
    dsimp only [correctedSecondMoment] at hk ⊢
    field_simp [hk]
    ring
  simpa only [add_zero] using h.congr' heq

private lemma tendsto_thirdMoment_div_correctedThirdMoment
    {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ} (D : EntranceLimitData T₀ cₑ Cₑ ρ f) :
    Tendsto (fun t => thirdMoment f t / correctedThirdMoment f t) (𝓝[>] 0) (𝓝 1) := by
  have h := (tendsto_correctedThirdMoment_div_thirdMoment D).inv₀ one_ne_zero
  have heq : (fun t => (correctedThirdMoment f t / thirdMoment f t)⁻¹) =ᶠ[𝓝[>] 0]
      (fun t => thirdMoment f t / correctedThirdMoment f t) := by
    filter_upwards [eventually_regularTime D] with t ht
    have htT := mem_entrance_of_mem_Ioc D ht
    have hp : thirdMoment f t ≠ 0 := by
      have hlo := (D.thirdMoment_mem t htT).1
      exact (mul_pos D.cₑ_pos (pow_pos ht.1 2)).trans_le hlo |>.ne'
    have hp' := (correctedThirdMoment_pos D ht).ne'
    field_simp [hp, hp']
  simpa only [inv_one] using h.congr' heq

/-- The first regularized flux has entrance value one. -/
theorem tendsto_regularPhi {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {s : ℝ} (hs : 0 < s) :
    Tendsto (regularPhi f s) (𝓝[>] 0) (𝓝 1) := by
  let R := fun t => transform f t s -
    (-s * defect f t + s ^ 2 / 2 * secondMoment f t - s ^ 3 / 6 * thirdMoment f t)
  have hR := (D.transform_expansion s hs).tendsto_div_nhds_zero
  have hRK : Tendsto (fun t => R t / correctedSecondMoment f t) (𝓝[>] 0) (𝓝 0) := by
    have h := hR.mul (tendsto_thirdMoment_div_correctedSecondMoment D)
    have heq : (fun t => R t / thirdMoment f t *
        (thirdMoment f t / correctedSecondMoment f t)) =ᶠ[𝓝[>] 0]
        (fun t => R t / correctedSecondMoment f t) := by
      filter_upwards [eventually_regularTime D] with t ht
      have htT := mem_entrance_of_mem_Ioc D ht
      have hp : thirdMoment f t ≠ 0 := by
        have hlo := (D.thirdMoment_mem t htT).1
        exact (mul_pos D.cₑ_pos (pow_pos ht.1 2)).trans_le hlo |>.ne'
      have hk := (correctedSecondMoment_pos D ht).ne'
      field_simp [hp, hk]
    simpa only [mul_zero] using h.congr' heq
  have hdK := tendsto_defect_div_correctedSecondMoment D
  have hPK := tendsto_thirdMoment_div_correctedSecondMoment D
  have hKK := tendsto_secondMoment_div_correctedSecondMoment D
  have hA : Tendsto (fun t => (2 * transform f t s / s ^ 2) / correctedSecondMoment f t)
      (𝓝[>] 0) (𝓝 1) := by
    have h := ((hKK.sub ((tendsto_const_nhds (x := 2 / s)).mul hdK)).sub
      ((tendsto_const_nhds (x := s / 3)).mul hPK)).add
      ((tendsto_const_nhds (x := 2 / s ^ 2)).mul hRK)
    have heq : (fun t => secondMoment f t / correctedSecondMoment f t -
      2 / s * (defect f t / correctedSecondMoment f t) -
      s / 3 * (thirdMoment f t / correctedSecondMoment f t) +
      2 / s ^ 2 * (R t / correctedSecondMoment f t)) =ᶠ[𝓝[>] 0]
      (fun t => (2 * transform f t s / s ^ 2) / correctedSecondMoment f t) := by
      filter_upwards [eventually_regularTime D] with t ht
      have hk := (correctedSecondMoment_pos D ht).ne'
      have hs0 := hs.ne'
      dsimp [R]
      field_simp [hs0, hk]
      ring
    have h' := h.congr' heq
    norm_num at h'
    exact h' 
  have h := (tendsto_regularGamma D hs).mul hA
  have heq : (fun t => regularGamma f s t *
      (2 * transform f t s / s ^ 2 / correctedSecondMoment f t)) =ᶠ[𝓝[>] 0]
      (regularPhi f s) := by
    filter_upwards [eventually_regularTime D] with t ht
    have hk := (correctedSecondMoment_pos D ht).ne'
    rw [regularPhi]
    field_simp [hk]
  simpa only [one_mul] using h.congr' heq

/-- The second regularized flux has the entrance value predicted by the window parameter. -/
theorem tendsto_regularPsi {T₀ cₑ Cₑ c : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f) {s : ℝ} (hs : 0 < s) :
    Tendsto (regularPsi f s) (𝓝[>] 0) (𝓝 (-s / 3 - 4 * c / (3 * s))) := by
  let R := fun t => transform f t s -
    (-s * defect f t + s ^ 2 / 2 * secondMoment f t - s ^ 3 / 6 * thirdMoment f t)
  have hR := (D.transform_expansion s hs).tendsto_div_nhds_zero
  have hRP := tendsto_thirdMoment_div_correctedThirdMoment D
  have hRt : Tendsto (fun t => R t / correctedThirdMoment f t) (𝓝[>] 0) (𝓝 0) := by
    have h := hR.mul hRP
    have heq : (fun t => R t / thirdMoment f t *
        (thirdMoment f t / correctedThirdMoment f t)) =ᶠ[𝓝[>] 0]
        (fun t => R t / correctedThirdMoment f t) := by
      filter_upwards [eventually_regularTime D] with t ht
      have htT := mem_entrance_of_mem_Ioc D ht
      have hp : thirdMoment f t ≠ 0 := by
        have hlo := (D.thirdMoment_mem t htT).1
        exact (mul_pos D.cₑ_pos (pow_pos ht.1 2)).trans_le hlo |>.ne'
      have hp' := (correctedThirdMoment_pos D ht).ne'
      field_simp [hp, hp']
    simpa only [zero_mul] using h.congr' heq
  have hd : Tendsto (fun t => defect f t / correctedThirdMoment f t)
      (𝓝[>] 0) (𝓝 (2 * c / 3)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_regularTime D] with t ht
    exact (defect_div_correctedThirdMoment D ht).symm
  have hcorr : Tendsto (fun t =>
      (secondMoment f t - correctedSecondMoment f t) / correctedThirdMoment f t)
      (𝓝[>] 0) (𝓝 0) := by
    apply (tendsto_second_correction_div_correctedThirdMoment D).congr'
    filter_upwards [] with t
    rw [correctedSecondMoment]
    ring
  have hB : Tendsto (fun t =>
      (2 * transform f t s / s ^ 2 - correctedSecondMoment f t) / correctedThirdMoment f t)
      (𝓝[>] 0) (𝓝 (-s / 3 - 4 * c / (3 * s))) := by
    have h := ((hcorr.sub ((tendsto_const_nhds (x := 2 / s)).mul hd)).sub
      ((tendsto_const_nhds (x := s / 3)).mul hRP)).add
      ((tendsto_const_nhds (x := 2 / s ^ 2)).mul hRt)
    have heq : (fun t =>
      (secondMoment f t - correctedSecondMoment f t) / correctedThirdMoment f t -
      2 / s * (defect f t / correctedThirdMoment f t) -
      s / 3 * (thirdMoment f t / correctedThirdMoment f t) +
      2 / s ^ 2 * (R t / correctedThirdMoment f t)) =ᶠ[𝓝[>] 0]
      (fun t => (2 * transform f t s / s ^ 2 - correctedSecondMoment f t) /
        correctedThirdMoment f t) := by
      filter_upwards [eventually_regularTime D] with t ht
      have hp := (correctedThirdMoment_pos D ht).ne'
      have hs0 := hs.ne'
      dsimp [R]
      field_simp [hs0, hp]
      ring
    have h' := h.congr' heq
    have hv : 0 - 2 / s * (2 * c / 3) - s / 3 * 1 + 2 / s ^ 2 * 0 =
        -s / 3 - 4 * c / (3 * s) := by
      field_simp [hs.ne']
      ring
    rw [hv] at h'
    exact h' 
  have h := (tendsto_regularGamma D hs).mul hB
  have heq : (fun t => regularGamma f s t *
      ((2 * transform f t s / s ^ 2 - correctedSecondMoment f t) /
        correctedThirdMoment f t)) =ᶠ[𝓝[>] 0] (regularPsi f s) := by
    filter_upwards [eventually_regularTime D] with t ht
    have hp := (correctedThirdMoment_pos D ht).ne'
    rw [regularPsi]
    field_simp [hp]
  simpa only [one_mul] using h.congr' heq

/-- The continuous extension of `Φ`, with value one at zero. -/
noncomputable def regularPhiExtension (f : ℝ → ℝ → ℝ) (s : ℝ) : ℝ → ℝ :=
  Function.update (regularPhi f s) 0 1

/-- The continuous extension of `Ψ`, with its entrance flux at zero. -/
noncomputable def regularPsiExtension (c : ℝ) (f : ℝ → ℝ → ℝ) (s : ℝ) : ℝ → ℝ :=
  Function.update (regularPsi f s) 0 (-s / 3 - 4 * c / (3 * s))

private lemma continuousOn_regularPhi {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {s : ℝ} (hs : 0 < s) :
    ContinuousOn (regularPhi f s) (Ioc 0 (correctedTime T₀ cₑ Cₑ)) := by
  intro t ht
  exact (hasDerivAt_regularPhi D hs ht).continuousAt.continuousWithinAt

private lemma continuousOn_regularPsi {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {s : ℝ} (hs : 0 < s) :
    ContinuousOn (regularPsi f s) (Ioc 0 (correctedTime T₀ cₑ Cₑ)) := by
  intro t ht
  exact (hasDerivAt_regularPsi D hs ht).continuousAt.continuousWithinAt

private lemma continuousOn_correctedXi {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) :
    ContinuousOn (correctedXi f) (Ioc 0 (correctedTime T₀ cₑ Cₑ)) := by
  intro t ht
  exact (hasDerivAt_correctedXi D ht).continuousAt.continuousWithinAt

private lemma continuousOn_phiExtension {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {s : ℝ} (hs : 0 < s) :
    ContinuousOn (regularPhiExtension f s) (Icc 0 (correctedTime T₀ cₑ Cₑ)) := by
  rw [regularPhiExtension, continuousOn_update_iff, Icc_sdiff_left]
  refine ⟨fun t ht => (hasDerivAt_regularPhi D hs ⟨ht.1, ht.2⟩).continuousAt.continuousWithinAt,
    fun _ => (tendsto_regularPhi D hs).mono_left (nhdsWithin_mono _ Ioc_subset_Ioi_self)⟩

private lemma continuousOn_psiExtension {T₀ cₑ Cₑ c : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f) {s : ℝ} (hs : 0 < s) :
    ContinuousOn (regularPsiExtension c f s) (Icc 0 (correctedTime T₀ cₑ Cₑ)) := by
  rw [regularPsiExtension, continuousOn_update_iff, Icc_sdiff_left]
  refine ⟨fun t ht => (hasDerivAt_regularPsi D hs ⟨ht.1, ht.2⟩).continuousAt.continuousWithinAt,
    fun _ => (tendsto_regularPsi D hs).mono_left (nhdsWithin_mono _ Ioc_subset_Ioi_self)⟩

/-- The derivative of `Φ` is `Ψ/ξ`, still only at positive times. -/
theorem hasDerivAt_regularPhi_div {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {s : ℝ} (hs : 0 < s) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ)) :
    HasDerivAt (regularPhi f s) (regularPsi f s t / correctedXi f t) t := by
  convert hasDerivAt_regularPhi D hs ht using 1
  rw [regularPsi_eq D hs ht]
  field_simp [(correctedXi_pos D ht).ne']

private lemma continuousOn_phi_derivative {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {s : ℝ} (hs : 0 < s) :
    ContinuousOn (fun t => regularPsi f s t / correctedXi f t)
      (Ioc 0 (correctedTime T₀ cₑ Cₑ)) :=
  (continuousOn_regularPsi D hs).div (continuousOn_correctedXi D)
    (fun t ht => (correctedXi_pos D ht).ne')

private lemma continuousOn_psi_derivative {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {s : ℝ} (hs : 0 < s) :
    ContinuousOn (fun t => s ^ 2 / 4 * correctedXi f t * regularPhi f s t)
      (Ioc 0 (correctedTime T₀ cₑ Cₑ)) := by
  exact (continuousOn_const.mul (continuousOn_correctedXi D)).mul (continuousOn_regularPhi D hs)

private lemma deriv_regularPhi {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {s : ℝ} (hs : 0 < s) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ)) :
    deriv (regularPhi f s) t = regularPsi f s t / correctedXi f t :=
  (hasDerivAt_regularPhi_div D hs ht).deriv

private lemma bounded_phi_derivative {T₀ cₑ Cₑ c : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, ∀ t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ),
      ‖regularPsi f s t / correctedXi f t‖ ≤ C := by
  obtain ⟨B, hB⟩ := (isCompact_Icc).exists_bound_of_continuousOn
    (continuousOn_psiExtension D hs).norm
  let l := cₑ ^ 2 / (8 * Cₑ)
  have hl : 0 < l := div_pos (sq_pos_of_pos D.cₑ_pos)
    (mul_pos (by norm_num) (zero_lt_one.trans_le D.one_le_Cₑ))
  refine ⟨B / l, fun t ht => ?_⟩
  have hxi := correctedXi_mem D ht
  have hxp := correctedXi_pos D ht
  have hBt : ‖regularPsi f s t‖ ≤ B := by
    simpa only [regularPsiExtension, Function.update_of_ne ht.1.ne', norm_norm] using
      hB t ⟨ht.1.le, ht.2⟩
  rw [norm_div, Real.norm_of_nonneg hxp.le]
  exact (div_le_div_of_nonneg_right hBt hxp.le).trans
    (div_le_div_of_nonneg_left ((norm_nonneg _).trans hBt) hl hxi.1)

private lemma bounded_psi_derivative {T₀ cₑ Cₑ c : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, ∀ t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ),
      ‖s ^ 2 / 4 * correctedXi f t * regularPhi f s t‖ ≤ C := by
  obtain ⟨B, hB⟩ := (isCompact_Icc).exists_bound_of_continuousOn
    (continuousOn_phiExtension D hs).norm
  let u := 8 * Cₑ ^ 2 / cₑ
  refine ⟨s ^ 2 / 4 * u * B, fun t ht => ?_⟩
  have hxi := correctedXi_mem D ht
  have hxp := correctedXi_pos D ht
  have hBt : ‖regularPhi f s t‖ ≤ B := by
    simpa only [regularPhiExtension, Function.update_of_ne ht.1.ne', norm_norm] using
      hB t ⟨ht.1.le, ht.2⟩
  have hu : 0 ≤ u := div_nonneg (by positivity) D.cₑ_pos.le
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ s ^ 2 / 4), Real.norm_of_nonneg hxp.le]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hxi.2 (by positivity)) hBt
    (norm_nonneg _) (by dsimp [u]; positivity)

private lemma lipschitzOnWith_regularPhi {T₀ cₑ Cₑ c : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ≥0, LipschitzOnWith C (regularPhi f s) (Ioc 0 (correctedTime T₀ cₑ Cₑ)) := by
  obtain ⟨C, hC⟩ := bounded_phi_derivative D hs
  have hT : 0 < correctedTime T₀ cₑ Cₑ :=
    correctedTime_pos D.T₀_pos D.cₑ_pos D.one_le_Cₑ
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ ⟨hT, le_rfl⟩)
  refine ⟨⟨C, hC0⟩, convex_Ioc _ _ |>.lipschitzOnWith_of_nnnorm_deriv_le
    (fun t ht => (hasDerivAt_regularPhi_div D hs ht).differentiableAt) ?_⟩
  intro t ht
  rw [deriv_regularPhi D hs ht]
  exact_mod_cast hC t ht

private lemma lipschitzOnWith_regularPsi {T₀ cₑ Cₑ c : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ≥0, LipschitzOnWith C (regularPsi f s) (Ioc 0 (correctedTime T₀ cₑ Cₑ)) := by
  obtain ⟨C, hC⟩ := bounded_psi_derivative D hs
  have hT : 0 < correctedTime T₀ cₑ Cₑ :=
    correctedTime_pos D.T₀_pos D.cₑ_pos D.one_le_Cₑ
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ ⟨hT, le_rfl⟩)
  refine ⟨⟨C, hC0⟩, convex_Ioc _ _ |>.lipschitzOnWith_of_nnnorm_deriv_le
    (fun t ht => (hasDerivAt_regularPsi D hs ht).differentiableAt) ?_⟩
  intro t ht
  rw [(hasDerivAt_regularPsi D hs ht).deriv]
  have heq : s ^ 2 * correctedXi f t * regularPhi f s t / 4 =
      s ^ 2 / 4 * correctedXi f t * regularPhi f s t := by ring
  rw [heq]
  exact_mod_cast hC t ht

/-- The first flux extends Lipschitz-continuously to the closed interval. -/
theorem regularPhi_lipschitz_extension {T₀ cₑ Cₑ c : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ≥0, LipschitzOnWith C (regularPhiExtension f s)
      (Icc 0 (correctedTime T₀ cₑ Cₑ)) := by
  obtain ⟨C, hC⟩ := lipschitzOnWith_regularPhi D hs
  refine ⟨C, ?_⟩
  have hT : correctedTime T₀ cₑ Cₑ ≠ 0 :=
    (correctedTime_pos D.T₀_pos D.cₑ_pos D.one_le_Cₑ).ne'
  have hi : LipschitzOnWith C (regularPhiExtension f s)
      (Ioc 0 (correctedTime T₀ cₑ Cₑ)) := by
    intro a ha b hb
    rw [regularPhiExtension, Function.update_of_ne ha.1.ne',
      Function.update_of_ne hb.1.ne']
    exact hC ha hb
  exact closure_Ioc hT.symm ▸ hi.closure (closure_Ioc hT.symm ▸ continuousOn_phiExtension D hs)

/-- The second flux extends Lipschitz-continuously to the closed interval. -/
theorem regularPsi_lipschitz_extension {T₀ cₑ Cₑ c : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ≥0, LipschitzOnWith C (regularPsiExtension c f s)
      (Icc 0 (correctedTime T₀ cₑ Cₑ)) := by
  obtain ⟨C, hC⟩ := lipschitzOnWith_regularPsi D hs
  refine ⟨C, ?_⟩
  have hT : correctedTime T₀ cₑ Cₑ ≠ 0 :=
    (correctedTime_pos D.T₀_pos D.cₑ_pos D.one_le_Cₑ).ne'
  have hi : LipschitzOnWith C (regularPsiExtension c f s)
      (Ioc 0 (correctedTime T₀ cₑ Cₑ)) := by
    intro a ha b hb
    rw [regularPsiExtension, Function.update_of_ne ha.1.ne',
      Function.update_of_ne hb.1.ne']
    exact hC ha hb
  exact closure_Ioc hT.symm ▸ hi.closure (closure_Ioc hT.symm ▸ continuousOn_psiExtension D hs)

private lemma intervalIntegrable_of_continuousOn_bounded {q : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hq : ContinuousOn q (Ioc 0 T)) {C : ℝ}
    (hC : ∀ t ∈ Ioc 0 T, ‖q t‖ ≤ C) : IntervalIntegrable q volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
  have hcont : ContinuousOn q (Ioo 0 T) := hq.mono Ioo_subset_Ioc_self
  refine IntegrableOn.of_bound measure_Ioo_lt_top
    (hcont.aestronglyMeasurable measurableSet_Ioo) C ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
  simpa only [Real.norm_eq_abs] using hC t ⟨ht.1, ht.2.le⟩

/-- Closed-interval integral equation for `Φ`, with no endpoint assumption on `ξ`. -/
theorem regularPhi_integral {T₀ cₑ Cₑ c : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f) {s : ℝ} (hs : 0 < s) {t : ℝ}
    (ht : t ∈ Icc 0 (correctedTime T₀ cₑ Cₑ)) :
    (∫ u in (0 : ℝ)..t, regularPsi f s u / correctedXi f u) =
    regularPhiExtension f s t - 1 := by
  rcases ht.1.eq_or_lt with ht0 | ht0
  · subst t
    simp [regularPhiExtension]
  have htT : t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ) := ⟨ht0, ht.2⟩
  have hint : IntervalIntegrable (fun u => regularPsi f s u / correctedXi f u) volume 0 t :=
    intervalIntegrable_of_continuousOn_bounded ht0
      ((continuousOn_phi_derivative D hs).mono (fun u hu => ⟨hu.1, hu.2.trans ht.2⟩))
      (fun u hu => (bounded_phi_derivative D hs).choose_spec u ⟨hu.1, hu.2.trans ht.2⟩)
  have hd : ∀ u ∈ Ioo 0 t, HasDerivAt (regularPhi f s)
      (regularPsi f s u / correctedXi f u) u := by
    intro u hu
    exact hasDerivAt_regularPhi_div D hs ⟨hu.1, hu.2.le.trans ht.2⟩
  simpa only [regularPhiExtension, Function.update_of_ne ht0.ne'] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht0 hd hint
      (tendsto_regularPhi D hs)
      ((hasDerivAt_regularPhi_div D hs htT).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

/-- Closed-interval integral equation for `Ψ`, using only bounded measurable integrands. -/
theorem regularPsi_integral {T₀ cₑ Cₑ c : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f) {s : ℝ} (hs : 0 < s) {t : ℝ}
    (ht : t ∈ Icc 0 (correctedTime T₀ cₑ Cₑ)) :
    (∫ u in (0 : ℝ)..t, s ^ 2 / 4 * correctedXi f u * regularPhi f s u) =
      regularPsiExtension c f s t - (-s / 3 - 4 * c / (3 * s)) := by
  rcases ht.1.eq_or_lt with ht0 | ht0
  · subst t
    simp [regularPsiExtension]
  have htT : t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ) := ⟨ht0, ht.2⟩
  have hint : IntervalIntegrable
      (fun u => s ^ 2 / 4 * correctedXi f u * regularPhi f s u) volume 0 t :=
    intervalIntegrable_of_continuousOn_bounded ht0
      ((continuousOn_psi_derivative D hs).mono (fun u hu => ⟨hu.1, hu.2.trans ht.2⟩))
      (fun u hu => (bounded_psi_derivative D hs).choose_spec u ⟨hu.1, hu.2.trans ht.2⟩)
  have hd : ∀ u ∈ Ioo 0 t, HasDerivAt (regularPsi f s)
      (s ^ 2 / 4 * correctedXi f u * regularPhi f s u) u := by
    intro u hu
    convert hasDerivAt_regularPsi D hs ⟨hu.1, hu.2.le.trans ht.2⟩ using 1 <;> ring
  simpa only [regularPsiExtension, Function.update_of_ne ht0.ne'] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht0 hd hint
      (tendsto_regularPsi D hs)
      ((hasDerivAt_regularPsi D hs htT).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

private lemma contDiffOn_one_of_hasDerivAt_Ioc {T : ℝ} {F g : ℝ → ℝ}
    (hd : ∀ t ∈ Ioc 0 T, HasDerivAt F (g t) t) (hg : ContinuousOn g (Ioc 0 T)) :
    ContDiffOn ℝ 1 F (Ioc 0 T) := by
  apply (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioc 0 T)).2
  refine ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt, ?_⟩
  apply hg.congr
  intro t ht
  exact (hd t ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioc 0 T t ht)

private lemma contDiffOn_one_regularPsi {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {s : ℝ} (hs : 0 < s) :
    ContDiffOn ℝ 1 (regularPsi f s) (Ioc 0 (correctedTime T₀ cₑ Cₑ)) := by
  apply contDiffOn_one_of_hasDerivAt_Ioc (fun t ht => hasDerivAt_regularPsi D hs ht)
  exact ((continuousOn_const.mul (continuousOn_correctedXi D)).mul
    (continuousOn_regularPhi D hs)).div_const 4

private lemma contDiffOn_one_correctedXi {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) :
    ContDiffOn ℝ 1 (correctedXi f) (Ioc 0 (correctedTime T₀ cₑ Cₑ)) := by
  have hK : ContinuousOn (correctedSecondMoment f) (Ioc 0 (correctedTime T₀ cₑ Cₑ)) := by
    intro t ht
    exact (hasDerivAt_correctedSecondMoment D (mem_entrance_of_mem_Ioc D ht)).continuousAt.continuousWithinAt
  have hP : ContinuousOn (correctedThirdMoment f) (Ioc 0 (correctedTime T₀ cₑ Cₑ)) := by
    intro t ht
    exact (hasDerivAt_correctedThirdMoment D (mem_entrance_of_mem_Ioc D ht)).continuousAt.continuousWithinAt
  have hS : ContinuousOn (mass f) (Ioc 0 (correctedTime T₀ cₑ Cₑ)) := by
    apply (D.continuousOn_moment 0 (by norm_num)).mono
    intro t ht
    exact mem_entrance_of_mem_Ioc D ht
  apply contDiffOn_one_of_hasDerivAt_Ioc (fun t ht => hasDerivAt_correctedXi D ht)
  exact (((continuousOn_const.mul hK).mul ((hS.mul hK).sub continuousOn_const)).mul hP).sub
      ((hK.pow 2).mul (hS.mul hP)) |>.div (hP.pow 2)
      (fun t ht => pow_ne_zero 2 (correctedThirdMoment_pos D ht).ne')

/-- `Φ` is twice continuously differentiable on positive times of the common horizon. -/
theorem contDiffOn_two_regularPhi {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {s : ℝ} (hs : 0 < s) :
    ContDiffOn ℝ 2 (regularPhi f s) (Ioc 0 (correctedTime T₀ cₑ Cₑ)) := by
  change ContDiffOn ℝ (1 + 1) (regularPhi f s) (Ioc 0 (correctedTime T₀ cₑ Cₑ))
  apply (contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ioc 0 (correctedTime T₀ cₑ Cₑ))).2
  refine ⟨fun t ht => (hasDerivAt_regularPhi_div D hs ht).differentiableAt.differentiableWithinAt,
    ?_, ?_⟩
  · intro h
    norm_num at h
  have hq : ContDiffOn ℝ 1 (fun t => regularPsi f s t / correctedXi f t)
      (Ioc 0 (correctedTime T₀ cₑ Cₑ)) :=
    (contDiffOn_one_regularPsi D hs).div (contDiffOn_one_correctedXi D)
      (fun t ht => (correctedXi_pos D ht).ne')
  apply hq.congr
  intro t ht
  exact (hasDerivAt_regularPhi_div D hs ht).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Ioc 0 (correctedTime T₀ cₑ Cₑ) t ht)

/-- Alternative form `Γ'=-s²K̃Φ/4` of the integrating-factor equation. -/
theorem hasDerivAt_regularGamma_flux {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {s : ℝ} (hs : 0 < s) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ)) :
    HasDerivAt (regularGamma f s)
      (-s ^ 2 * correctedSecondMoment f t * regularPhi f s t / 4) t := by
  convert hasDerivAt_regularGamma D hs.le (mem_entrance_of_mem_Ioc D ht) using 1
  rw [regularPhi]
  have hk := (correctedSecondMoment_pos D ht).ne'
  field_simp [hs.ne', hk]
  ring

/-- A measurable representative of `ξ`: its value outside `(0,T]` is one. -/
noncomputable def regularCoefficient (T : ℝ) (f : ℝ → ℝ → ℝ) : ℝ → ℝ :=
  (Ioc 0 T).piecewise (correctedXi f) (fun _ => 1)

/-- The regular vector `(sΦ,-2Ψ)`. -/
noncomputable def regularVector (c : ℝ) (f : ℝ → ℝ → ℝ) (s : ℝ) : ℝ → Fin 2 → ℂ :=
  fun t => ![(s : ℂ) * regularPhiExtension f s t,
    (-2 : ℂ) * regularPsiExtension c f s t]

/-- The entrance vector of the regular Volterra system. -/
noncomputable def regularInitial (c : ℝ) (s : ℝ) : Fin 2 → ℂ :=
  ![(s : ℂ), (-2 : ℂ) * (-s / 3 - 4 * c / (3 * s) : ℝ)]

/-- The representative is globally measurable. -/
theorem measurable_regularCoefficient {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) :
    Measurable (regularCoefficient (correctedTime T₀ cₑ Cₑ) f) := by
  exact (continuousOn_correctedXi D).measurable_piecewise continuousOn_const measurableSet_Ioc

/-- Positive two-sided bounds for the representative on the Volterra interval. -/
theorem regularCoefficient_mem {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {t : ℝ}
    (ht : t ∈ Ioo 0 (correctedTime T₀ cₑ Cₑ)) :
    cₑ ^ 2 / (8 * Cₑ) ≤ regularCoefficient (correctedTime T₀ cₑ Cₑ) f t ∧
      regularCoefficient (correctedTime T₀ cₑ Cₑ) f t ≤ 8 * Cₑ ^ 2 / cₑ := by
  have hmem : t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ) := ⟨ht.1, ht.2.le⟩
  rw [regularCoefficient, Set.piecewise_eq_of_mem _ _ _ hmem]
  exact correctedXi_mem D ⟨ht.1, ht.2.le⟩

/-- The regular system in the exact `IsVolterraSolution` interface, with `z=s/2`. -/
theorem regular_volterra_on_closed_interval {T₀ cₑ Cₑ c : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f) {s : ℝ} (hs : 0 < s) :
    IsVolterraSolution (regularCoefficient (correctedTime T₀ cₑ Cₑ) f)
      (correctedTime T₀ cₑ Cₑ) (s / 2 : ℂ) (regularInitial c s) (regularVector c f s) := by
  let T := correctedTime T₀ cₑ Cₑ
  let q := -s / 3 - 4 * c / (3 * s)
  have hcont : ContinuousOn (regularVector c f s) (Icc 0 T) := by
    rw [continuousOn_pi]
    intro i
    fin_cases i
    · exact continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_phiExtension D hs))
    · exact continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_psiExtension D hs))
  refine ⟨hcont, fun t ht => ?_⟩
  rcases ht.1.eq_or_lt with ht0 | ht0
  · subst t
    simp [regularVector, regularInitial, regularPhiExtension, regularPsiExtension, q]
  have htT : t ∈ Ioc 0 T := ⟨ht0, ht.2⟩
  have hP := regularPhi_integral D hs ht
  have hQ := regularPsi_integral D hs ht
  let A : ℝ → Fin 2 → ℂ := fun u =>
    ![((regularCoefficient T f u)⁻¹ : ℝ) * regularVector c f s u 1,
      (regularCoefficient T f u : ℂ) * regularVector c f s u 0]
  let I : ℝ → ℂ := fun u => ((-2 * (regularPsi f s u / correctedXi f u) : ℝ) : ℂ)
  let J : ℝ → ℂ := fun u => ((4 / s * (s ^ 2 / 4 * correctedXi f u * regularPhi f s u) : ℝ) : ℂ)
  have heI : (fun u => A u 0) =ᵐ[volume.restrict (Ι (0 : ℝ) t)] I := by
    filter_upwards [self_mem_ae_restrict measurableSet_uIoc] with u hu
    rw [uIoc_of_le ht.1, mem_Ioc] at hu
    have huT : u ∈ Ioc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
    simp only [A, I, regularVector, Matrix.cons_val_zero]
    rw [regularCoefficient, Set.piecewise_eq_of_mem _ _ _ huT]
    rw [regularPsiExtension, Function.update_of_ne hu.1.ne']
    push_cast
    ring
  have heJ : (fun u => A u 1) =ᵐ[volume.restrict (Ι (0 : ℝ) t)] J := by
    filter_upwards [self_mem_ae_restrict measurableSet_uIoc] with u hu
    rw [uIoc_of_le ht.1, mem_Ioc] at hu
    have huT : u ∈ Ioc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
    simp only [A, J, regularVector, Matrix.cons_val_zero]
    rw [regularCoefficient, Set.piecewise_eq_of_mem _ _ _ huT]
    rw [regularPhiExtension, Function.update_of_ne hu.1.ne']
    push_cast
    field_simp [hs.ne']
  have hrealI : IntervalIntegrable (fun u => regularPsi f s u / correctedXi f u) volume 0 t :=
    intervalIntegrable_of_continuousOn_bounded ht0
      ((continuousOn_phi_derivative D hs).mono (fun u hu => ⟨hu.1, hu.2.trans ht.2⟩))
      (fun u hu => (bounded_phi_derivative D hs).choose_spec u ⟨hu.1, hu.2.trans ht.2⟩)
  have hrealJ : IntervalIntegrable
      (fun u => s ^ 2 / 4 * correctedXi f u * regularPhi f s u) volume 0 t :=
    intervalIntegrable_of_continuousOn_bounded ht0
      ((continuousOn_psi_derivative D hs).mono (fun u hu => ⟨hu.1, hu.2.trans ht.2⟩))
      (fun u hu => (bounded_psi_derivative D hs).choose_spec u ⟨hu.1, hu.2.trans ht.2⟩)
  have hrealI2 : IntervalIntegrable (fun u => -2 * (regularPsi f s u / correctedXi f u))
      volume 0 t := hrealI.const_mul (-2)
  have hrealJ2 : IntervalIntegrable
      (fun u => 4 / s * (s ^ 2 / 4 * correctedXi f u * regularPhi f s u)) volume 0 t :=
    hrealJ.const_mul (4 / s)
  have hcI : IntervalIntegrable I volume 0 t := ⟨hrealI2.1.ofReal, hrealI2.2.ofReal⟩
  have hcJ : IntervalIntegrable J volume 0 t := ⟨hrealJ2.1.ofReal, hrealJ2.2.ofReal⟩
  have hA0 : IntervalIntegrable (fun u => A u 0) volume 0 t := hcI.congr_ae heI.symm
  have hA1 : IntervalIntegrable (fun u => A u 1) volume 0 t := hcJ.congr_ae heJ.symm
  let e0 : Fin 2 → ℂ := ![1, 0]
  let e1 : Fin 2 → ℂ := ![0, 1]
  have he0 : IntervalIntegrable (fun u => A u 0 • e0) volume 0 t :=
    ⟨hA0.1.smul_const _, hA0.2.smul_const _⟩
  have he1 : IntervalIntegrable (fun u => A u 1 • e1) volume 0 t :=
    ⟨hA1.1.smul_const _, hA1.2.smul_const _⟩
  have hA : IntervalIntegrable A volume 0 t := by
    apply (he0.add he1).congr_ae
    filter_upwards [] with u
    ext i
    fin_cases i <;> simp [A, e0, e1]
  have hI : (∫ u in (0 : ℝ)..t, I u) =
      (-2 : ℂ) * ((regularPhiExtension f s t - 1 : ℝ) : ℂ) := by
    calc
      _ = (-2 : ℂ) * ∫ u in (0 : ℝ)..t, ((regularPsi f s u / correctedXi f u : ℝ) : ℂ) := by
        dsimp [I]
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro u _
        push_cast
        ring
      _ = (-2 : ℂ) * ((regularPhiExtension f s t - 1 : ℝ) : ℂ) := by
        have hpCast : (∫ u in (0 : ℝ)..t, ((regularPsi f s u / correctedXi f u : ℝ) : ℂ)) =
            ((∫ u in (0 : ℝ)..t, regularPsi f s u / correctedXi f u : ℝ) : ℂ) :=
          RCLike.intervalIntegral_ofReal
        rw [hpCast, hP]
  have hJ : (∫ u in (0 : ℝ)..t, J u) =
      (4 / (s : ℂ)) * ((regularPsiExtension c f s t - q : ℝ) : ℂ) := by
    calc
      _ = (4 / (s : ℂ)) * ∫ u in (0 : ℝ)..t,
          ((s ^ 2 / 4 * correctedXi f u * regularPhi f s u : ℝ) : ℂ) := by
        dsimp [J]
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro u _
        push_cast
        ring
      _ = (4 / (s : ℂ)) * ((regularPsiExtension c f s t - q : ℝ) : ℂ) := by
        have hqCast : (∫ u in (0 : ℝ)..t,
            ((s ^ 2 / 4 * correctedXi f u * regularPhi f s u : ℝ) : ℂ)) =
            ((∫ u in (0 : ℝ)..t, s ^ 2 / 4 * correctedXi f u * regularPhi f s u : ℝ) : ℂ) :=
          RCLike.intervalIntegral_ofReal
        rw [hqCast, hQ]
  have hevalI : (∫ u in (0 : ℝ)..t, A u 0) = ∫ u in (0 : ℝ)..t, I u :=
    intervalIntegral.integral_congr_ae_restrict heI
  have hevalJ : (∫ u in (0 : ℝ)..t, A u 1) = ∫ u in (0 : ℝ)..t, J u :=
    intervalIntegral.integral_congr_ae_restrict heJ
  have heval0 : (∫ u in (0 : ℝ)..t, A u) 0 = ∫ u in (0 : ℝ)..t, A u 0 := by
    exact (ContinuousLinearMap.intervalIntegral_comp_comm
      (ContinuousLinearMap.proj 0 : (Fin 2 → ℂ) →L[ℝ] ℂ) hA).symm
  have heval1 : (∫ u in (0 : ℝ)..t, A u) 1 = ∫ u in (0 : ℝ)..t, A u 1 := by
    exact (ContinuousLinearMap.intervalIntegral_comp_comm
      (ContinuousLinearMap.proj 1 : (Fin 2 → ℂ) →L[ℝ] ℂ) hA).symm
  change regularVector c f s t = regularInitial c s - (s / 2 : ℂ) • ∫ u in (0 : ℝ)..t, A u
  ext i
  fin_cases i
  · simp only [regularVector, regularInitial, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero, Pi.sub_apply, Pi.smul_apply]
    rw [heval0, hevalI, hI]
    push_cast
    ring
  · simp only [regularVector, regularInitial, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val, Pi.sub_apply, Pi.smul_apply]
    rw [heval1, hevalJ, hJ]
    dsimp [q]
    push_cast
    field_simp [hs.ne']
    ring

/-- Total complex transform bound on the closed right half-plane. -/
theorem norm_complexTransform_le {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {t : ℝ} (ht : t ∈ Ioo 0 T₀)
    {z : ℂ} (hz : 0 ≤ z.re) :
    ‖complexTransform f t z‖ ≤ Cₑ * (‖z‖ * t ^ 2 + ‖z‖ ^ 2 * t) := by
  have hc := norm_complexTransform_add_mul_defect_le D.toEntranceContinuum ht hz
  have hd := D.abs_defect_le t ht
  have hK := (D.secondMoment_mem t ht).2
  calc
    ‖complexTransform f t z‖ ≤ ‖complexTransform f t z + z * defect f t‖ + ‖z‖ * |defect f t| := by
      calc
        ‖complexTransform f t z‖ = ‖(complexTransform f t z + z * defect f t) +
            (-z * defect f t)‖ := by congr 1; ring
        _ ≤ _ := by
          simpa only [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs] using
            norm_add_le (complexTransform f t z + z * defect f t) (-z * (defect f t : ℂ))
    _ ≤ ‖z‖ ^ 2 * secondMoment f t / 2 + ‖z‖ * (Cₑ * t ^ 2) :=
      add_le_add hc (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
    _ ≤ Cₑ * (‖z‖ * t ^ 2 + ‖z‖ ^ 2 * t) := by
      have hsecond : ‖z‖ ^ 2 * secondMoment f t / 2 ≤ ‖z‖ ^ 2 * (Cₑ * t) / 2 := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hK (sq_nonneg ‖z‖)) (by norm_num)
      have hC : 0 ≤ Cₑ := zero_le_one.trans D.one_le_Cₑ
      have ht0 := ht.1.le
      have hthird : ‖z‖ ^ 2 * (Cₑ * t) / 2 ≤ Cₑ * (‖z‖ ^ 2 * t) := by
        have hh : 0 ≤ ‖z‖ ^ 2 * t := mul_nonneg (sq_nonneg _) ht0
        nlinarith
      nlinarith

private lemma z_sub_complexTransform_eq {T₀ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceContinuum T₀ f) {t : ℝ} (ht : t ∈ Ioo 0 T₀) {z : ℂ} (hz : 0 ≤ z.re) :
    z - complexTransform f t z = ∫ x in Ioi (0 : ℝ), (1 - Complex.exp (-z * x)) * f t x := by
  have h0 := D.integrableOn_moment t ht 0 (by norm_num)
  simp only [pow_zero, one_mul] at h0
  have he := integrableOn_complexLaplace D ht hz
  rw [complexTransform, complexLaplace]
  calc
    z - ((∫ x in Ioi (0 : ℝ), Complex.exp (-z * (x : ℂ)) * (f t x : ℂ)) -
        (mass f t : ℂ) + z) =
        (∫ x in Ioi (0 : ℝ), (f t x : ℂ)) -
          ∫ x in Ioi (0 : ℝ), Complex.exp (-z * (x : ℂ)) * (f t x : ℂ) := by
      have hm : (∫ x in Ioi (0 : ℝ), (f t x : ℂ)) =
          ((∫ x in Ioi (0 : ℝ), f t x : ℝ) : ℂ) := integral_ofReal
      simp only [mass, moment, pow_zero, one_mul]
      rw [← hm]
      ring
    _ = ∫ x in Ioi (0 : ℝ), ((fun x : ℝ => (f t x : ℂ)) -
        (fun x : ℝ => Complex.exp (-z * (x : ℂ)) * (f t x : ℂ))) x :=
      (integral_sub (μ := volume.restrict (Ioi (0 : ℝ)))
        (f := fun x : ℝ => (f t x : ℂ))
        (g := fun x : ℝ => Complex.exp (-z * (x : ℂ)) * (f t x : ℂ)) h0.ofReal he).symm
    _ = ∫ x in Ioi (0 : ℝ), (1 - Complex.exp (-z * (x : ℂ))) * (f t x : ℂ) := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [Pi.sub_apply]
      ring

/-- The elementary `|1-e^{-zx}|` integrated bound, in its two estimates. -/
theorem norm_z_sub_complexTransform_le {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {t : ℝ} (ht : t ∈ Ioo 0 T₀)
    {z : ℂ} (hz : 0 ≤ z.re) :
    ‖z - complexTransform f t z‖ ≤
      min (2 * mass f t) (‖z‖ * (1 + defect f t)) := by
  rw [z_sub_complexTransform_eq D.toEntranceContinuum ht hz]
  apply le_min
  · have h0 := D.integrableOn_moment t ht 0 (by norm_num)
    simp only [pow_zero, one_mul] at h0
    calc
      _ ≤ ∫ x in Ioi (0 : ℝ), 2 * f t x := by
        apply norm_integral_le_of_norm_le (h0.const_mul 2)
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
        have hx0 : 0 ≤ x := le_of_lt hx
        have hf := D.nonneg t ht x hx0
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hf]
        have he : ‖(1 : ℂ) - Complex.exp (-z * (x : ℂ))‖ ≤ 2 := by
          rw [norm_sub_rev]
          have hw : 0 ≤ (z * (x : ℂ)).re := by
            simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
              using mul_nonneg hz hx0
          simpa only [neg_mul] using (norm_exp_neg_sub_one_le _ hw).trans (min_le_left _ _)
        nlinarith
      _ = 2 * mass f t := by rw [integral_const_mul]; simp [mass, moment]
  · have h1 := D.integrableOn_moment t ht 1 (by norm_num)
    simp only [pow_one] at h1
    calc
      _ ≤ ∫ x in Ioi (0 : ℝ), ‖z‖ * (x * f t x) := by
        apply norm_integral_le_of_norm_le (h1.const_mul _)
        filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
        have hx0 : 0 ≤ x := le_of_lt hx
        have hf := D.nonneg t ht x hx0
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hf]
        have hw : 0 ≤ (z * (x : ℂ)).re := by
          simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using
            mul_nonneg hz hx0
        have he : ‖(1 : ℂ) - Complex.exp (-z * (x : ℂ))‖ ≤ ‖z‖ * x := by
          rw [norm_sub_rev]
          simpa only [neg_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0] using
            (norm_exp_neg_sub_one_le (z * (x : ℂ)) hw).trans (min_le_right _ _)
        nlinarith [norm_nonneg z]
      _ = ‖z‖ * (1 + defect f t) := by
        rw [integral_const_mul]
        simp only [defect, moment, pow_one]
        ring

/-- In the right half-plane, `z-H` has nonnegative real part. -/
theorem zero_le_re_z_sub_complexTransform {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {t : ℝ} (ht : t ∈ Ioo 0 T₀)
    {z : ℂ} (hz : 0 ≤ z.re) : 0 ≤ (z - complexTransform f t z).re := by
  rw [z_sub_complexTransform_eq D.toEntranceContinuum ht hz]
  have h0 := D.integrableOn_moment t ht 0 (by norm_num)
  simp only [pow_zero, one_mul] at h0
  have he := integrableOn_complexLaplace D.toEntranceContinuum ht hz
  have hi : IntegrableOn (fun x : ℝ => (1 - Complex.exp (-z * (x : ℂ))) * (f t x : ℂ)) (Ioi 0) := by
    convert h0.ofReal.sub he using 1
    funext x
    simp only [Pi.sub_apply, sub_mul, one_mul]
    rfl
  have hr : 0 ≤ ∫ x in Ioi (0 : ℝ),
      (((1 - Complex.exp (-z * (x : ℂ))) * (f t x : ℂ)).re) := by
    apply integral_nonneg_of_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := le_of_lt hx
    have hf := D.nonneg t ht x hx0
    have hw : 0 ≤ (z * (x : ℂ)).re := by
      simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using
        mul_nonneg hz hx0
    have hn : ‖Complex.exp (-z * (x : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simpa only [neg_mul, Complex.neg_re, neg_nonpos] using hw
    have hr' : (Complex.exp (-z * (x : ℂ))).re ≤ 1 := (Complex.re_le_norm _).trans hn
    simp only [Pi.zero_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.sub_re, Complex.one_re]
    positivity
  exact le_of_le_of_eq hr (integral_re hi)

/-- The derivative `Φ'=Ψ/ξ` is bounded on the whole positive-time regular horizon. -/
theorem regularPhi_derivative_bounded {T₀ cₑ Cₑ c : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, ∀ t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ),
      ‖regularPsi f s t / correctedXi f t‖ ≤ C :=
  bounded_phi_derivative D hs

/-- The derivative `Ψ'=s²ξΦ/4` is bounded on the whole positive-time regular horizon. -/
theorem regularPsi_derivative_bounded {T₀ cₑ Cₑ c : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, ∀ t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ),
      ‖s ^ 2 / 4 * correctedXi f t * regularPhi f s t‖ ≤ C :=
  bounded_psi_derivative D hs

/-- The real cubic entrance expansion is exactly the one supplied by `EntranceLimitData`. -/
theorem laplace_cubic_entrance {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {s : ℝ} (hs : 0 < s) :
    (fun t => transform f t s -
        (-s * defect f t + s ^ 2 / 2 * secondMoment f t - s ^ 3 / 6 * thirdMoment f t))
      =o[𝓝[>] 0] thirdMoment f :=
  D.transform_expansion s hs

end DerridaRetaux.Entrance
