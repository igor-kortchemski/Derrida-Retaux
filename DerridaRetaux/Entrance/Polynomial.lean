module

public import DerridaRetaux.Entrance.Regular
import DerridaRetaux.Analysis.Volterra
import DerridaRetaux.Analysis.HalfPlane
import DerridaRetaux.Analysis.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! # Polynomial rigidity of the regular entrance transform -/

open Set MeasureTheory
open scoped Topology Interval

namespace DerridaRetaux.Entrance

/-- The regular transform multiplied by `s exp(st/2)` as in the manuscript. -/
@[expose] public noncomputable def regularB (f : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ :=
  s * Real.exp (s * t / 2) * regularPhi f s t

private theorem volterra_linear_combination {a : ℝ → ℝ} {T l u : ℝ}
    (hT : 0 < T) (ha : Measurable a) (hl : 0 < l)
    (hb : ∀ t ∈ Ioo 0 T, l ≤ a t ∧ a t ≤ u) {z : ℂ}
    {v w : Fin 2 → ℂ} {V W : ℝ → Fin 2 → ℂ}
    (hV : IsVolterraSolution a T z v V) (hW : IsVolterraSolution a T z w W)
    (p q : ℂ) :
    IsVolterraSolution a T z (p • v + q • w) (fun t => p • V t + q • W t) := by
  have kernel_int (F : ℝ → Fin 2 → ℂ) (hF : ContinuousOn F (Icc 0 T))
      (t : ℝ) (ht : t ∈ Icc 0 T) :
      IntervalIntegrable (fun r => VolterraAux.coefficient a r (F r)) volume 0 t := by
    let G : C(Icc 0 T, Fin 2 → ℂ) := ⟨fun r => F r, hF.domRestrict⟩
    have hK : 0 ≤ max l⁻¹ u := (inv_nonneg.mpr hl.le).trans (le_max_left _ _)
    have H := VolterraAux.kernelIntegrable hT.le hK
      (VolterraAux.coefficient_measurable ha) (VolterraAux.coefficient_bound hl hb) G
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2
    apply ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).1 H).mono_set
        (Icc_subset_Icc_right ht.2) |>.congr_fun _ measurableSet_Icc
    intro r hr
    dsimp only
    rw [VolterraAux.extend_at _ _ ⟨hr.1, hr.2.trans ht.2⟩]
    rfl
  refine ⟨(hV.1.const_smul p).add (hW.1.const_smul q), ?_⟩
  intro t ht
  have hVt := hV.2 t ht
  have hWt := hW.2 t ht
  have coefficient_apply (r : ℝ) (x : Fin 2 → ℂ) :
      VolterraAux.coefficient a r x = ![((a r)⁻¹ : ℝ) * x 1, (a r : ℂ) * x 0] := by
    simp only [VolterraAux.coefficient, VolterraAux.offDiagonal_apply]
  simp only [← coefficient_apply] at hVt hWt ⊢
  rw [show (fun r => VolterraAux.coefficient a r (p • V r + q • W r)) =
    (fun r => p • VolterraAux.coefficient a r (V r) +
      q • VolterraAux.coefficient a r (W r)) by
    funext r
    simp]
  have hVi : IntervalIntegrable (fun r => p • VolterraAux.coefficient a r (V r)) volume 0 t :=
    (kernel_int V hV.1 t ht).smul p
  have hWi : IntervalIntegrable (fun r => q • VolterraAux.coefficient a r (W r)) volume 0 t :=
    (kernel_int W hW.1 t ht).smul q
  rw [intervalIntegral.integral_add hVi hWi]
  rw [intervalIntegral.integral_smul, intervalIntegral.integral_smul]
  rw [hVt, hWt]
  simp only [smul_sub, smul_add, smul_comm p z, smul_comm q z]
  abel

/-- The real regular transform, multiplied by `s exp(st/2)`, has an entire extension. -/
public theorem regularB_entire {T₀ cₑ Cₑ c : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f) :
    ∃ B : ℝ → ℂ → ℂ,
      (∀ t ∈ Icc 0 (correctedTime T₀ cₑ Cₑ), Differentiable ℂ (B t)) ∧
      (∀ t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ), ∀ s : ℝ, 0 < s →
        B t (s : ℂ) = (regularB f s t : ℂ)) ∧
      ∀ t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ), ∀ ε > 0, ∃ C : ℝ,
        ∀ s, s.re ≤ 0 → ‖B t s‖ ≤ C * Real.exp (ε * ‖s‖) := by
  let T := correctedTime T₀ cₑ Cₑ
  let a := regularCoefficient T f
  have hT : 0 < T := correctedTime_pos D.T₀_pos D.cₑ_pos D.one_le_Cₑ
  have ha : Measurable a := measurable_regularCoefficient D
  have hl : 0 < cₑ ^ 2 / (8 * Cₑ) := by
    have := D.cₑ_pos
    have := D.one_le_Cₑ
    positivity
  have hb (t : ℝ) (ht : t ∈ Ioo 0 T) := regularCoefficient_mem D ht
  obtain ⟨E, hE, hdE⟩ := volterra_entire hT ha hl hb ![1, 0]
  obtain ⟨F, hF, hdF⟩ := volterra_entire hT ha hl hb ![0, 1]
  let X : ℝ → ℂ → ℂ := fun t s => E t (s / 2) 0
  let Y : ℝ → ℂ → ℂ := fun t s => F t (s / 2) 0
  have hY0 (t : ℝ) (ht : t ∈ Icc 0 T) : Y t 0 = 0 := by
    have h := (hF 0).2 t ht
    simp at h
    simp [Y, h]
  let B : ℝ → ℂ → ℂ := fun t s => Complex.exp (s * t / 2) *
    (s * X t s + (2 * s / 3) * Y t s + (8 * (c : ℂ) / 3) * dslope (Y t) 0 s)
  have hdiff : ∀ t ∈ Icc 0 T, Differentiable ℂ (B t) := by
    intro t ht
    have hx : Differentiable ℂ (X t) :=
      ((differentiable_pi.1 (hdE t ht)) 0).comp (by fun_prop)
    have hy : Differentiable ℂ (Y t) :=
      ((differentiable_pi.1 (hdF t ht)) 0).comp (by fun_prop)
    have hdy : Differentiable ℂ (dslope (Y t) 0) :=
      differentiableOn_univ.mp
        ((Complex.differentiableOn_dslope (s := univ) (by simp)).2 hy.differentiableOn)
    dsimp only [B]
    fun_prop
  refine ⟨B, hdiff, ?_, ?_⟩
  · intro t ht s hs
    have htc : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
    have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    let z : ℂ := (s : ℂ) / 2
    let q : ℂ := 2 * (s : ℂ) / 3 + 8 * (c : ℂ) / (3 * (s : ℂ))
    have hv : (s : ℂ) • (![1, 0] : Fin 2 → ℂ) + q • ![0, 1] = regularInitial c s := by
      funext i
      fin_cases i
      · simp [regularInitial]
      · simp [regularInitial, q]
        ring
    have hW := volterra_linear_combination hT ha hl hb (hE z) (hF z) (s : ℂ) q
    rw [hv] at hW
    obtain ⟨V, _, huniq⟩ := volterra_existsUnique hT ha hl hb z (regularInitial c s)
    have heq := (huniq _ hW htc).trans
      (huniq _ (regular_volterra_on_closed_interval D hs) htc).symm
    have h := congrFun heq 0
    change (s : ℂ) * X t (s : ℂ) + q * Y t (s : ℂ) = _ at h
    simp only [regularVector, Matrix.cons_val_zero, regularPhiExtension,
      Function.update_of_ne ht.1.ne'] at h
    have hsl : dslope (Y t) 0 (s : ℂ) = Y t (s : ℂ) / (s : ℂ) := by
      rw [dslope_of_ne _ hs0]
      simp [slope_def_field, hY0 t htc]
    dsimp only [B]
    rw [hsl]
    unfold regularB
    push_cast
    rw [mul_right_comm (s : ℂ), mul_comm (s : ℂ), ← h]
    dsimp only [q]
    ring


  · intro t ht ε hε
    have htc : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
    obtain ⟨C, hC⟩ := volterra_growth ht.1 ha hl
      (fun r hr => hb r ⟨hr.1, hr.2.trans_le ht.2⟩) ε hε
    have hd : Differentiable ℂ (B t) := hdiff t htc
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hd.continuous.continuousOn
    let K : ℝ := (max C 0) * (1 + 2 / 3 + ‖8 * (c : ℂ) / 3‖) * (2 / ε)
    have hK : 0 ≤ K := by dsimp [K]; positivity
    refine ⟨max (max M 0) K, fun s hs => ?_⟩
    by_cases hsmall : ‖s‖ ≤ 1
    · have hMs := hM s (by simpa [Metric.mem_closedBall, dist_zero_right] using hsmall)
      have h1 : 1 ≤ Real.exp (ε * ‖s‖) :=
        (Real.one_le_exp_iff).2 (mul_nonneg hε.le (norm_nonneg _))
      exact hMs.trans ((le_max_left _ _).trans ((le_max_left _ _).trans
        (le_mul_of_one_le_right (le_trans (le_max_right _ _) (le_max_left _ _)) h1)))
    have hs1 : 1 ≤ ‖s‖ := (le_of_not_ge hsmall)
    have hs0 : s ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hs1)
    have restrict {v : Fin 2 → ℂ} {V : ℝ → Fin 2 → ℂ}
        (hV : IsVolterraSolution a T (s / 2) v V) :
        IsVolterraSolution a t (s / 2) v V :=
      ⟨hV.1.mono (Icc_subset_Icc_right ht.2),
        fun r hr => hV.2 r (Icc_subset_Icc_right ht.2 hr)⟩
    have hratio : dslope (Y t) 0 s = Y t s / s := by
      rw [dslope_of_ne _ hs0]
      simp [slope_def_field, hY0 t htc]
    have hcolumn (v : Fin 2 → ℂ) (V : ℝ → Fin 2 → ℂ) (hv : ‖v‖ ≤ 1)
        (hV : IsVolterraSolution a T (s / 2) v V) :
        ‖Complex.exp (s * (t : ℂ) / 2) * V t 0‖ ≤
          max C 0 * Real.exp (ε * ‖s‖ / 2) := by
      have H := (norm_le_pi_norm (f := V t) 0).trans (hC _ _ _ (restrict hV))
      have hnorm : ‖s / (2 : ℂ)‖ = ‖s‖ / 2 := by simp
      have hre : (s / (2 : ℂ)).re = s.re / 2 := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
      have hre' : (s * (t : ℂ) / 2).re = s.re * t / 2 := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rw [norm_mul, Complex.norm_exp, hre']
      calc
        _ ≤ Real.exp (s.re * t / 2) *
            (max C 0 * Real.exp (t * |(s / 2).re| + ε * ‖s / 2‖) * 1) := by
          gcongr
          exact H.trans (by
            gcongr
            exact le_max_left _ _)
        _ = _ := by
          rw [hnorm, hre, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs (by norm_num))]
          rw [mul_one, mul_left_comm, ← Real.exp_add]
          congr 2
          ring
    have hE' := hcolumn ![1, 0] (fun r => E r (s / 2))
      ((pi_norm_le_iff_of_nonneg zero_le_one).2 (by intro i; fin_cases i <;> simp)) (hE (s / 2))
    have hF' := hcolumn ![0, 1] (fun r => F r (s / 2))
      ((pi_norm_le_iff_of_nonneg zero_le_one).2 (by intro i; fin_cases i <;> simp)) (hF (s / 2))
    let e := Complex.exp (s * (t : ℂ) / 2)
    have heq : B t s = s * (e * X t s) + (2 * s / 3) * (e * Y t s) +
        (8 * (c : ℂ) / 3) * (e * Y t s / s) := by
      dsimp only [B, e]
      rw [hratio]
      ring
    change ‖e * Y t s‖ ≤ _ at hF'
    have hnorm : ‖(2 : ℂ) * s / 3‖ = 2 * ‖s‖ / 3 := by simp
    have H : ‖B t s‖ ≤ max C 0 * (1 + 2 / 3 + ‖8 * (c : ℂ) / 3‖) *
        ‖s‖ * Real.exp (ε * ‖s‖ / 2) := by
      rw [heq]
      apply (norm_add_le _ _).trans
      calc
        _ ≤ (‖s‖ * (max C 0 * Real.exp (ε * ‖s‖ / 2)) +
            (2 * ‖s‖ / 3) * (max C 0 * Real.exp (ε * ‖s‖ / 2))) +
            ‖8 * (c : ℂ) / 3‖ * ((max C 0 * Real.exp (ε * ‖s‖ / 2)) * ‖s‖) := by
          apply add_le_add
          · apply (norm_add_le _ _).trans
            rw [norm_mul s (e * X t s), norm_mul (2 * s / 3) (e * Y t s), hnorm]
            exact add_le_add (mul_le_mul_of_nonneg_left hE' (norm_nonneg _))
              (mul_le_mul_of_nonneg_left hF' (by positivity))
          · rw [norm_mul (8 * (c : ℂ) / 3) (e * Y t s / s), norm_div (e * Y t s) s]
            exact mul_le_mul_of_nonneg_left
              ((div_le_self (norm_nonneg _) hs1).trans
                (hF'.trans (le_mul_of_one_le_right (by positivity) hs1))) (norm_nonneg _)
        _ = _ := by ring
    have h_exp : ‖s‖ ≤ (2 / ε) * Real.exp (ε * ‖s‖ / 2) := by
      have hh := (Real.add_one_le_exp (ε * ‖s‖ / 2))
      rw [div_mul_eq_mul_div, le_div_iff₀ hε]
      linarith
    calc
      ‖B t s‖ ≤ max C 0 * (1 + 2 / 3 + ‖8 * (c : ℂ) / 3‖) *
          ((2 / ε) * Real.exp (ε * ‖s‖ / 2)) * Real.exp (ε * ‖s‖ / 2) := by
        exact H.trans (by gcongr)
      _ = K * Real.exp (ε * ‖s‖) := by
        dsimp [K]
        have h : Real.exp (ε * ‖s‖) = Real.exp (ε * ‖s‖ / 2) *
            Real.exp (ε * ‖s‖ / 2) := by rw [← Real.exp_add]; congr 1; ring
        rw [h]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private theorem norm_le_pow_of_halfPlane_bounds {B : ℂ → ℂ} (hd : Differentiable ℂ B)
    {n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hr : ∀ z, 0 ≤ z.re → ‖B z‖ ≤ C * (1 + ‖z‖) ^ n)
    (hl : ∀ ε > 0, ∃ K : ℝ, ∀ z, z.re ≤ 0 → ‖B z‖ ≤ K * Real.exp (ε * ‖z‖)) :
    ∀ z, ‖B z‖ ≤ (C * 2 ^ n) * (1 + ‖z‖) ^ n := by
  let F : ℂ → ℂ := fun z => B z / (1 - z) ^ n
  have hden (z : ℂ) (hz : z.re ≤ 0) : 1 ≤ ‖(1 : ℂ) - z‖ := by
    have h := Complex.re_le_norm (1 - z)
    simp only [Complex.sub_re, Complex.one_re] at h
    linarith
  have hd0 (z : ℂ) (hz : z.re ≤ 0) : (1 - z) ^ n ≠ 0 :=
    pow_ne_zero _ (norm_pos_iff.mp (zero_lt_one.trans_le (hden z hz)))
  have hnorm (z : ℂ) (hz : z.re ≤ 0) : 1 ≤ ‖1 - z‖ ^ n :=
    one_le_pow₀ (hden z hz)
  have haxis (z : ℂ) (hz : ((-1 : ℂ) * z).re = 0) : ‖F z‖ ≤ C * 2 ^ n := by
    have hre : z.re = 0 := by simpa using hz
    have hn : ‖z‖ ≤ ‖1 - z‖ := by
      have hsq : ‖z‖ ^ 2 ≤ ‖(1 : ℂ) - z‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp [Complex.normSq_apply, hre]
      nlinarith [norm_nonneg z, norm_nonneg ((1 : ℂ) - z)]
    have hsum : 1 + ‖z‖ ≤ 2 * ‖1 - z‖ := by linarith [hden z hre.le]
    dsimp only [F]
    rw [norm_div, norm_pow, div_le_iff₀ (zero_lt_one.trans_le (hnorm z hre.le))]
    calc
      ‖B z‖ ≤ C * (1 + ‖z‖) ^ n := hr z hre.ge
      _ ≤ C * (2 * ‖1 - z‖) ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum _) hC
      _ = C * 2 ^ n * ‖1 - z‖ ^ n := by rw [mul_pow, mul_assoc]
  have hleft : ∀ z, z.re ≤ 0 → ‖F z‖ ≤ C * 2 ^ n := by
    have hPL := norm_le_of_minimalType_halfPlane (h := F) (u := -1) (a := 0)
      (by simp) (fun z hz => ?_) (fun z hz => ?_) haxis (fun ε hε => ?_)
    · simpa using hPL
    · have hz' : z.re ≤ 0 := by
        change 0 < ((-1 : ℂ) * z).re at hz
        simpa using hz.le
      have H : DifferentiableAt ℂ (fun w : ℂ => 1 - w) z := by fun_prop
      exact (hd.differentiableAt.div (H.pow n) (hd0 z hz')).differentiableWithinAt
    · have hz' : z.re ≤ 0 := by simpa using hz
      have H : ContinuousAt (fun w : ℂ => 1 - w) z := by fun_prop
      exact (hd.continuous.continuousAt.div (H.pow n) (hd0 z hz')).continuousWithinAt
    · obtain ⟨K, hK⟩ := hl ε hε
      refine ⟨K, fun z hz => ?_⟩
      have hz' : z.re ≤ 0 := by simpa using hz
      dsimp only [F]
      rw [norm_div, norm_pow]
      exact (div_le_self (norm_nonneg _) (hnorm z hz')).trans (hK z hz')
  intro z
  by_cases hz : 0 ≤ z.re
  · exact (hr z hz).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hC (one_le_pow₀ (by norm_num))) (by positivity))
  · have hz' := le_of_not_ge hz
    have H := hleft z hz'
    dsimp only [F] at H
    rw [norm_div, norm_pow,
      div_le_iff₀ (zero_lt_one.trans_le (hnorm z hz'))] at H
    refine H.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ?_ _) (by positivity))
    simpa using norm_sub_le (1 : ℂ) z


/-! ## The Laplace representation on the right half-plane -/

private def rightHalfPlane : Set ℂ := {z | 0 < z.re}

private theorem isOpen_rightHalfPlane : IsOpen rightHalfPlane :=
  isOpen_lt continuous_const Complex.continuous_re

private theorem norm_exp_neg_mul_le_one {z : ℂ} (hz : 0 ≤ z.re) {x : ℝ}
    (hx : 0 ≤ x) : ‖Complex.exp (-z * (x : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simpa [Complex.mul_re] using neg_nonpos.mpr (mul_nonneg hz hx)

private noncomputable def laplaceKernel (f : ℝ → ℝ → ℝ) (k : ℕ)
    (t : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-z * (x : ℂ)) * ((x ^ k * f t x : ℝ) : ℂ)

private noncomputable def weightedLaplace (f : ℝ → ℝ → ℝ) (k : ℕ)
    (t : ℝ) (z : ℂ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), laplaceKernel f k t z x

private theorem weightedLaplace_zero (f : ℝ → ℝ → ℝ) (t : ℝ) (z : ℂ) :
    weightedLaplace f 0 t z = complexLaplace f t z := by
  simp [weightedLaplace, laplaceKernel, complexLaplace]

private theorem norm_laplaceKernel_le {T₀ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceContinuum T₀ f) {t : ℝ} (ht : t ∈ Ioo 0 T₀) {z : ℂ}
    (hz : 0 ≤ z.re) {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    ‖laplaceKernel f k t z x‖ ≤ x ^ k * f t x := by
  rw [laplaceKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (pow_nonneg hx _) (D.nonneg t ht x hx))]
  exact mul_le_of_le_one_left (mul_nonneg (pow_nonneg hx _) (D.nonneg t ht x hx))
    (norm_exp_neg_mul_le_one hz hx)

private theorem measurableOn_laplaceKernel {T₀ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceContinuum T₀ f) (k : ℕ) (z : ℂ) {t : ℝ} (ht : t ∈ Ioo 0 T₀) :
    AEStronglyMeasurable (laplaceKernel f k t z) (volume.restrict (Ioi 0)) := by
  have hft : ContinuousOn (f t) (Ioi 0) :=
    D.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun x hx => ⟨ht, hx.le⟩)
  have hkernel : ContinuousOn (laplaceKernel f k t z) (Ioi 0) := by
    unfold laplaceKernel
    exact (by fun_prop : Continuous (fun x : ℝ => Complex.exp (-z * (x : ℂ)))).continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn ((continuous_pow k).continuousOn.mul hft))
  exact hkernel.aestronglyMeasurable measurableSet_Ioi

private theorem integrable_laplaceKernel {T₀ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceContinuum T₀ f) {k : ℕ} (hk : k ≤ 3) {t : ℝ} (ht : t ∈ Ioo 0 T₀)
    {z : ℂ} (hz : 0 ≤ z.re) : IntegrableOn (laplaceKernel f k t z) (Ioi 0) := by
  apply (D.integrableOn_moment t ht k hk).mono' (measurableOn_laplaceKernel D k z ht)
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
  exact norm_laplaceKernel_le D ht hz hx.le k

private theorem hasDerivAt_weightedLaplace {T₀ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceContinuum T₀ f) {k : ℕ} (hk : k + 1 ≤ 3) {t : ℝ} (ht : t ∈ Ioo 0 T₀)
    {z : ℂ} (hz : z ∈ rightHalfPlane) :
    HasDerivAt (weightedLaplace f k t) (-weightedLaplace f (k + 1) t z) z := by
  have hzn := isOpen_rightHalfPlane.mem_nhds hz
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z x => laplaceKernel f k t z x)
    (F' := fun z x => -laplaceKernel f (k + 1) t z x)
    (bound := fun x => x ^ (k + 1) * f t x) hzn
    (Filter.Eventually.of_forall fun z => measurableOn_laplaceKernel D k z ht)
    (integrable_laplaceKernel D (by omega) ht (le_of_lt hz))
    ((measurableOn_laplaceKernel D (k + 1) z ht).neg)
    (by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx w hw
      rw [norm_neg]
      exact norm_laplaceKernel_le D ht (le_of_lt hw) hx.le _)
    (D.integrableOn_moment t ht _ hk) (by
      filter_upwards [] with x w _
      have h := (((hasDerivAt_id w).neg.mul_const (x : ℂ)).cexp.mul_const
        ((x ^ k * f t x : ℝ) : ℂ))
      have heq (v : ℂ) : laplaceKernel f k t v x =
          Complex.exp ((-id) v * (x : ℂ)) * ((x ^ k * f t x : ℝ) : ℂ) := by rfl
      simp only [heq]
      convert h using 1
      simp only [laplaceKernel, pow_succ, Complex.ofReal_mul, neg_mul, Pi.neg_apply, id_eq]
      push_cast
      ring)
  unfold weightedLaplace
  convert H.2 using 1
  simp only [integral_neg]

private theorem aestronglyMeasurable_weightedLaplace_time {T₀ T : ℝ}
    {f : ℝ → ℝ → ℝ} (D : EntranceContinuum T₀ f) (hT : T < T₀) (hT0 : 0 ≤ T)
    (k : ℕ) (z : ℂ) :
    AEStronglyMeasurable (fun t => weightedLaplace f k t z) (volume.restrict (uIoc 0 T)) := by
  let S : Set (ℝ × ℝ) := Ioo 0 T₀ ×ˢ Ici 0
  let g := S.piecewise (Function.uncurry f) (fun _ => 0)
  have hg : Measurable g :=
    D.continuousOn.measurable_piecewise continuousOn_const
      (measurableSet_Ioo.prod measurableSet_Ici)
  let K : ℝ → ℝ → ℂ := fun t x =>
    Complex.exp (-z * (x : ℂ)) * ((x ^ k * g (t, x) : ℝ) : ℂ)
  have hK : StronglyMeasurable (Function.uncurry K) := by
    apply Measurable.stronglyMeasurable
    change Measurable (fun p : ℝ × ℝ => Complex.exp (-z * (p.2 : ℂ)) *
      ((p.2 ^ k * g p : ℝ) : ℂ))
    exact (by fun_prop : Continuous (fun p : ℝ × ℝ => Complex.exp (-z * (p.2 : ℂ)))).measurable.mul
      (Complex.continuous_ofReal.measurable.comp ((measurable_snd.pow_const k).mul hg))
  have H := (hK.integral_prod_right' (ν := volume.restrict (Ioi 0))).aestronglyMeasurable
    (μ := volume.restrict (uIoc 0 T))
  apply H.congr
  rw [uIoc_of_le hT0]
  filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
  apply integral_congr_ae
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
  have hp : (t, x) ∈ S := ⟨⟨ht.1, ht.2.trans_lt hT⟩, hx.le⟩
  simp only [Function.uncurry, K, g, Set.piecewise_eq_of_mem _ _ _ hp, laplaceKernel]

private theorem complexTransform_ofReal' (f : ℝ → ℝ → ℝ) (t s : ℝ) :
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

private theorem intervalIntegrable_complexGap {T₀ cₑ Cₑ ρ T : ℝ}
    {f : ℝ → ℝ → ℝ} (D : EntranceLimitData T₀ cₑ Cₑ ρ f)
    (hT : T ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ)) (z : ℂ) (hz : 0 ≤ z.re) :
    IntervalIntegrable (fun t => z - complexTransform f t z) volume 0 T := by
  have hT' : T < T₀ := hT.2.trans_lt (correctedTime_lt D.T₀_pos D.cₑ_pos D.one_le_Cₑ)
  have hT0 : 0 ≤ T := hT.1.le
  rw [intervalIntegrable_iff]
  have hm : AEStronglyMeasurable (fun t => (mass f t : ℂ)) (volume.restrict (uIoc 0 T)) := by
    rw [uIoc_of_le hT0]
    apply (Complex.continuous_ofReal.comp_continuousOn
      ((D.continuousOn_moment 0 (by norm_num)).mono
        (fun t ht => ⟨ht.1, ht.2.trans_lt hT'⟩))).aestronglyMeasurable measurableSet_Ioc
  have he : (fun t => z - complexTransform f t z) =
      (fun t => (mass f t : ℂ) - weightedLaplace f 0 t z) := by
    funext t
    rw [weightedLaplace_zero, complexTransform]
    ring
  have hconst : IntervalIntegrable (fun _ => ‖z‖ * (3 / 2 : ℝ)) volume 0 T :=
    intervalIntegrable_const
  refine (intervalIntegrable_iff.mp hconst).mono' ?_ ?_
  · rw [he]
    exact hm.sub (aestronglyMeasurable_weightedLaplace_time D.toEntranceContinuum hT' hT0 0 z)
  · rw [uIoc_of_le hT0]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
    have ht' : t ∈ Ioo 0 T₀ := ⟨ht.1, ht.2.trans_lt hT'⟩
    have hb := (norm_z_sub_complexTransform_le D ht' hz).trans (min_le_right _ _)
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    linarith [le_abs_self (defect f t), abs_defect_le_half D ⟨ht.1, ht.2.trans hT.2⟩]

private theorem analyticOn_complexGapIntegral {T₀ cₑ Cₑ ρ : ℝ}
    {f : ℝ → ℝ → ℝ} (D : EntranceLimitData T₀ cₑ Cₑ ρ f)
    {t : ℝ} (ht : t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ)) :
    AnalyticOnNhd ℂ (fun z => ∫ u in (0 : ℝ)..t, z - complexTransform f u z)
      rightHalfPlane := by
  have ht' := ht.2.trans_lt (correctedTime_lt D.T₀_pos D.cₑ_pos D.one_le_Cₑ)
  have hm (z : ℂ) (hz : z ∈ rightHalfPlane) :=
    intervalIntegrable_complexGap D ht z hz.le
  apply DifferentiableOn.analyticOnNhd _ isOpen_rightHalfPlane
  intro z hz
  have H := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z u => z - complexTransform f u z)
    (F' := fun z u => weightedLaplace f 1 u z)
    (bound := fun _ => (3 / 2 : ℝ))
    (isOpen_rightHalfPlane.mem_nhds hz)
    (Filter.Eventually.mono (isOpen_rightHalfPlane.mem_nhds hz) fun w hw =>
      (intervalIntegrable_iff.mp (hm w hw)).aestronglyMeasurable)
    (hm z hz) (aestronglyMeasurable_weightedLaplace_time D.toEntranceContinuum ht' ht.1.le 1 z)
    (by
      refine Filter.Eventually.of_forall fun u hu w hw => ?_
      rw [uIoc_of_le ht.1.le] at hu
      have hu' : u ∈ Ioo 0 T₀ := ⟨hu.1, hu.2.trans_lt ht'⟩
      calc
        ‖weightedLaplace f 1 u w‖ ≤ ∫ x in Ioi (0 : ℝ), x ^ 1 * f u x := by
          apply norm_integral_le_of_norm_le (D.integrableOn_moment u hu' 1 (by norm_num))
          filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
          exact norm_laplaceKernel_le D.toEntranceContinuum hu' hw.le hx.le _
        _ = 1 + defect f u := by unfold defect moment; ring
        _ ≤ 3 / 2 := by
          have hh := le_abs_self (defect f u)
          linarith [abs_defect_le_half D ⟨hu.1, hu.2.trans ht.2⟩])
    (intervalIntegrable_const) (by
      refine Filter.Eventually.of_forall fun u hu w hw => ?_
      rw [uIoc_of_le ht.1.le] at hu
      have H := hasDerivAt_weightedLaplace D.toEntranceContinuum (k := 0) (by norm_num)
        (t := u) ⟨hu.1, hu.2.trans_lt ht'⟩ hw
      simp only [show weightedLaplace f 0 u = complexLaplace f u from funext (weightedLaplace_zero f u)] at H
      convert H.const_sub (mass f u : ℂ) using 1
      · funext x
        unfold complexTransform
        ring
      · simp)
  exact H.2.differentiableAt.differentiableWithinAt

private noncomputable def complexBFormula (f : ℝ → ℝ → ℝ) (t : ℝ) (z : ℂ) : ℂ :=
  (2 * complexTransform f t z / (z * correctedSecondMoment f t)) *
    Complex.exp ((∫ u in (0 : ℝ)..t, z - complexTransform f u z) / 2)

private theorem eq_complexBFormula {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f)
    {t : ℝ} (ht : t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ))
    {B : ℂ → ℂ} (hd : Differentiable ℂ B)
    (he : ∀ s : ℝ, 0 < s → B s = (regularB f s t : ℂ)) :
    EqOn B (complexBFormula f t) rightHalfPlane := by
  have ht' : t ∈ Ioo 0 T₀ :=
    ⟨ht.1, ht.2.trans_lt (correctedTime_lt D.T₀_pos D.cₑ_pos D.one_le_Cₑ)⟩
  have hK : (correctedSecondMoment f t : ℂ) ≠ 0 := by
    exact_mod_cast (correctedSecondMoment_pos D ht).ne'
  have hf : AnalyticOnNhd ℂ (complexBFormula f t) rightHalfPlane := by
    intro z hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact (lt_irrefl (0 : ℝ)) hz
    have hH : AnalyticAt ℂ (fun w => complexTransform f t w) z := by
      apply (DifferentiableOn.analyticOnNhd ?_ isOpen_rightHalfPlane) z hz
      intro w hw
      have Hw := hasDerivAt_weightedLaplace D.toEntranceContinuum (k := 0) (by norm_num) ht' hw
      simp only [show weightedLaplace f 0 t = complexLaplace f t from funext (weightedLaplace_zero f t)] at Hw
      exact ((Hw.sub_const _).add (hasDerivAt_id w)).differentiableAt.differentiableWithinAt
    have hI := analyticOn_complexGapIntegral D ht z hz
    unfold complexBFormula
    exact ((analyticAt_const.mul hH).div (analyticAt_id.mul analyticAt_const)
      (mul_ne_zero hz0 hK)).mul ((hI.div_const (c := 2)).cexp)
  have he' (s : ℝ) (hs : 0 < s) : B (s : ℂ) = complexBFormula f t s := by
    rw [he s hs, complexBFormula]
    have hi := intervalIntegrable_complexGap D ht (s : ℂ) (by simpa using hs.le)
    have hI : (∫ u in (0 : ℝ)..t, (s : ℂ) - complexTransform f u ↑s) =
        ((s * t - ∫ u in (0 : ℝ)..t, transform f u s : ℝ) : ℂ) := by
      simp only [complexTransform_ofReal', ← Complex.ofReal_sub]
      rw [intervalIntegral.integral_ofReal]
      congr 1
      have hi' : IntervalIntegrable (fun u => (↑s - complexTransform f u ↑s).re) volume 0 t :=
        ⟨Complex.reCLM.integrable_comp hi.1, Complex.reCLM.integrable_comp hi.2⟩
      have h : IntervalIntegrable (fun u => s - transform f u s) volume 0 t := by
        simpa only [Function.comp_def, Complex.sub_re, complexTransform_ofReal', Complex.ofReal_re,
          Complex.reCLM_apply] using hi'
      have hg : IntervalIntegrable (fun u => transform f u s) volume 0 t := by
        have H := (intervalIntegrable_const (c := s)).sub h
        simpa only [sub_sub_cancel] using H
      rw [intervalIntegral.integral_sub intervalIntegrable_const hg,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t s]
    rw [hI, complexTransform_ofReal']
    unfold regularB regularPhi regularGamma
    push_cast
    have hm : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    rw [show (↑s * ↑t - ↑(∫ u in (0 : ℝ)..t, transform f u s)) / (2 : ℂ) =
      ↑s * ↑t / 2 + -(1 / 2) * ↑(∫ u in (0 : ℝ)..t, transform f u s) by ring]
    rw [Complex.exp_add]
    field_simp
  have hd' : AnalyticOnNhd ℂ B rightHalfPlane := fun z _ => hd.analyticAt z
  apply AnalyticOnNhd.eqOn_of_preconnected_of_mem_closure hd' hf
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := (1 : ℂ)) (by simp [rightHalfPlane])
  apply closure_mono (s := Complex.ofReal '' (Ioi (1 : ℝ)))
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨?_, ?_⟩
    · exact he' s (zero_lt_one.trans hs)
    · simpa using ne_of_gt hs
  · apply image_closure_subset_closure_image Complex.continuous_ofReal
    exact mem_image_of_mem _ (by rw [closure_Ioi]; exact le_rfl)

private theorem min_inv_le_rational {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R) :
    min r⁻¹ R ≤ 2 * R / (1 + r * R) := by
  have hp : 0 < 1 + r * R := by positivity
  apply (le_div_iff₀ hp).2
  rcases le_total (r * R) 1 with h | h
  · have hmin := min_le_right r⁻¹ R
    exact (mul_le_mul_of_nonneg_right hmin hp.le).trans (by nlinarith [mul_le_mul_of_nonneg_left h hR])
  · have hmin := min_le_left r⁻¹ R
    apply (mul_le_mul_of_nonneg_right hmin hp.le).trans
    have hinv : r⁻¹ ≤ R := (inv_le_iff_one_le_mul₀ hr).2 (by rwa [mul_comm])
    calc
      r⁻¹ * (1 + r * R) = r⁻¹ + R := by rw [mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
      _ ≤ 2 * R := by linarith

private theorem exp_integral_complexGap_le {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f)
    {t : ℝ} (ht : t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ))
    {z : ℂ} (hz : 0 ≤ z.re) {n : ℕ} (hn : 2 * Cₑ ≤ (n : ℝ)) :
    ‖Complex.exp ((∫ u in (0 : ℝ)..t, z - complexTransform f u z) / 2)‖ ≤
      (1 + ‖z‖) ^ n := by
  let R := ‖z‖
  have hR : 0 ≤ R := norm_nonneg _
  have hC : 0 ≤ Cₑ := zero_le_one.trans D.one_le_Cₑ
  have ht' := ht.2.trans_lt (correctedTime_lt D.T₀_pos D.cₑ_pos D.one_le_Cₑ)
  have ht1 : t ≤ 1 := by
    have hh := ht.2.trans (min_le_right (T₀ / 2) (cₑ / (3 * Cₑ ^ 2)))
    have hden : 1 ≤ 3 * Cₑ ^ 2 := by nlinarith [D.one_le_Cₑ, sq_nonneg (Cₑ - 1)]
    exact hh.trans ((div_le_self D.cₑ_pos.le hden).trans D.cₑ_le_one)
  have hi := intervalIntegrable_complexGap D ht z hz
  let g : ℝ → ℝ := fun u => (z - complexTransform f u z).re
  have hg : IntervalIntegrable g volume 0 t := ⟨Complex.reCLM.integrable_comp hi.1, Complex.reCLM.integrable_comp hi.2⟩
  have hp (u : ℝ) (hu : 0 ≤ u) : 0 < 1 + u * R := by positivity
  let q : ℝ → ℝ := fun u => R / (1 + u * R)
  have hq : ContinuousOn q (Icc 0 t) :=
    continuousOn_const.div (by fun_prop) (fun u hu => (hp u hu.1).ne')
  have hqi : IntervalIntegrable q volume 0 t :=
    (by simpa only [uIcc_of_le ht.1.le] using hq : ContinuousOn q (uIcc 0 t)).intervalIntegrable
  have he : (∫ u in (0 : ℝ)..t, q u) = Real.log (1 + t * R) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ => Real.log (1 + u * R)) (fun u hu => ?_) hqi]
    · simp
    · rw [uIcc_of_le ht.1.le] at hu
      have H := ((hasDerivAt_id u).mul_const R).const_add 1
      convert H.log (hp u hu.1).ne' using 1
      dsimp only [q, id_eq]
      rw [one_mul]
      rfl
  have hmono : (∫ u in (0 : ℝ)..t, g u) ≤ 4 * Cₑ * Real.log (1 + t * R) := by
    rw [← he, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on_of_le_Ioo ht.1.le hg (hqi.const_mul _)
    intro u hu
    have hu' : u ∈ Ioo 0 T₀ := ⟨hu.1, hu.2.trans ht'⟩
    have h1 := (norm_z_sub_complexTransform_le D hu' hz).trans (min_le_left _ _)
    have h2 := (norm_z_sub_complexTransform_le D hu' hz).trans (min_le_right _ _)
    have hm := D.mass_le u hu'
    have hd := abs_defect_le_half D ⟨hu.1, hu.2.le.trans ht.2⟩
    have hrank : g u ≤ 2 * Cₑ * min u⁻¹ R := by
      rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 2 * Cₑ)]
      apply le_min
      · exact (Complex.re_le_norm _).trans (h1.trans (by rw [mul_assoc, ← div_eq_mul_inv]; linarith))
      · exact (Complex.re_le_norm _).trans (h2.trans
          (by
            rw [mul_comm R]
            apply mul_le_mul_of_nonneg_right _ hR
            linarith [le_abs_self (defect f u), D.one_le_Cₑ]))
    exact hrank.trans (by
      dsimp [q]
      have H := mul_le_mul_of_nonneg_left (min_inv_le_rational hu.1 hR)
        (by positivity : 0 ≤ 2 * Cₑ)
      convert H using 1
      ring)
  have harg : 1 + t * R ≤ 1 + R := by nlinarith [mul_le_mul_of_nonneg_right ht1 hR]
  have hlog : Real.log (1 + t * R) ≤ Real.log (1 + R) := Real.log_le_log (hp t ht.1.le) harg
  have hlog0 : 0 ≤ Real.log (1 + R) := Real.log_nonneg (by linarith)
  have hparts : (∫ u in (0 : ℝ)..t, z - complexTransform f u z).re =
      ∫ u in (0 : ℝ)..t, g u := (Complex.reCLM.intervalIntegral_comp_comm hi).symm
  rw [Complex.norm_exp, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    Complex.div_ofReal_re, hparts]
  have hexp : Real.exp ((n : ℝ) * Real.log (1 + R)) = (1 + R) ^ n := by
    rw [mul_comm, ← Real.rpow_def_of_pos (by positivity : 0 < 1 + R), Real.rpow_natCast]
  rw [← hexp]
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2 * Cₑ)
  have hh' := mul_le_mul_of_nonneg_right hn hlog0
  linarith

private theorem regularB_right_bound {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f)
    {t : ℝ} (ht : t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ))
    {B : ℂ → ℂ} (hd : Differentiable ℂ B)
    (he : ∀ s : ℝ, 0 < s → B s = (regularB f s t : ℂ))
    {n : ℕ} (hn : 2 * Cₑ ≤ (n : ℝ)) :
    ∀ z, 0 ≤ z.re → ‖B z‖ ≤ (5 / correctedSecondMoment f t) * (1 + ‖z‖) ^ n := by
  have hK := correctedSecondMoment_pos D ht
  have ht' : t ∈ Ioo 0 T₀ :=
    ⟨ht.1, ht.2.trans_lt (correctedTime_lt D.T₀_pos D.cₑ_pos D.one_le_Cₑ)⟩
  let S := {z : ℂ | ‖B z‖ ≤ (5 / correctedSecondMoment f t) * (1 + ‖z‖) ^ n}
  have hS : IsClosed S := isClosed_le hd.continuous.norm
    ((continuous_const.add continuous_norm).pow n |>.const_mul _)
  have hsub : rightHalfPlane ⊆ S := by
    intro z hz
    have hz' : 0 < z.re := hz
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz'
    have hH : ‖complexTransform f t z‖ ≤ (5 / 2) * ‖z‖ := by
      calc
        ‖complexTransform f t z‖ = ‖z - (z - complexTransform f t z)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖z‖ + ‖z - complexTransform f t z‖ := norm_sub_le _ _
        _ ≤ ‖z‖ + ‖z‖ * (1 + defect f t) :=
          add_le_add_right ((norm_z_sub_complexTransform_le D ht' hz'.le).trans (min_le_right _ _)) _
        _ ≤ _ := by
          have hh := abs_defect_le_half D ht
          nlinarith [mul_le_mul_of_nonneg_left ((le_abs_self _).trans hh) (norm_nonneg z)]
    have hN : ‖2 * complexTransform f t z / (z * correctedSecondMoment f t)‖ ≤
        5 / correctedSecondMoment f t := by
      rw [norm_div, norm_mul (2 : ℂ), norm_mul z, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hK, show ‖(2 : ℂ)‖ = 2 by norm_num]
      have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      calc
        _ ≤ 2 * ((5 / 2) * ‖z‖) / (‖z‖ * correctedSecondMoment f t) := by gcongr
        _ = _ := by field_simp
    change ‖B z‖ ≤ _
    rw [eq_complexBFormula D ht hd he hz, complexBFormula, norm_mul]
    exact mul_le_mul hN (exp_integral_complexGap_le D ht hz'.le hn)
      (norm_nonneg _) (by positivity)
  have hclosed := hS.closure_subset_iff.mpr hsub
  intro z hz
  apply hclosed
  simpa only [rightHalfPlane, Complex.closure_setOfPred_lt_re, mem_ofPred_eq] using hz

/-- A single degree bound, depending only on the entrance constants, works at every time. -/
public theorem regularB_polynomial_degree_bound (T₀ cₑ Cₑ : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ {f : ℝ → ℝ → ℝ} {c : ℝ},
      EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f →
      ∀ t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ),
        ∃ p : Polynomial ℂ, p.natDegree ≤ n ∧
          (∀ s : ℝ, 0 < s → p.eval (s : ℂ) = (regularB f s t : ℂ)) ∧
          ∀ z : ℂ, ‖p.eval z‖ ≤ (5 / correctedSecondMoment f t * 2 ^ n) * (1 + ‖z‖) ^ n := by
  obtain ⟨n, hn⟩ := exists_nat_ge (max (1 : ℝ) (2 * Cₑ))
  refine ⟨n, by exact_mod_cast (le_max_left (1 : ℝ) (2 * Cₑ)).trans hn, ?_⟩
  intro f c D t ht
  obtain ⟨B, hd, he, hl⟩ := regularB_entire D
  have hdiff := hd t ⟨ht.1.le, ht.2⟩
  have hright := regularB_right_bound D ht hdiff (he t ht) ((le_max_right _ _).trans hn)
  have hglobal := norm_le_pow_of_halfPlane_bounds hdiff
    (by have := correctedSecondMoment_pos D ht; positivity) hright (hl t ht)
  obtain ⟨p, hp, heval⟩ := exists_polynomial_of_norm_le_pow hdiff hglobal
  exact ⟨p, hp, (fun s hs => (heval s).symm.trans (he t ht s hs)),
    fun z => heval z ▸ hglobal z⟩

/-! ## Recovery and elimination of the time-dependent coefficients -/

open Polynomial Filter

private def samplePoint (i : ℕ) : ℝ := (i : ℝ) + 1

private theorem samplePoint_pos (i : ℕ) : 0 < samplePoint i := by
  unfold samplePoint
  positivity

private theorem samplePoint_injective : Function.Injective samplePoint := by
  intro i j hij
  have h : (i : ℝ) = (j : ℝ) := add_right_cancel hij
  exact_mod_cast h

private noncomputable def timeInterpolation (n : ℕ) (values : ℕ → ℝ) : Polynomial ℝ :=
  Lagrange.interpolate (Finset.range (n + 1)) samplePoint values

private theorem natDegree_timeInterpolation (n : ℕ) (v : ℕ → ℝ) :
    (timeInterpolation n v).natDegree ≤ n := by
  apply natDegree_le_of_degree_le
  simpa [timeInterpolation] using Lagrange.degree_interpolate_le v
    (s := Finset.range (n + 1)) samplePoint_injective.injOn

private theorem timeInterpolation_eq_of_eval_eq {n : ℕ} {p : Polynomial ℝ} {v : ℕ → ℝ}
    (hp : p.natDegree ≤ n) (hv : ∀ i, i ≤ n → p.eval (samplePoint i) = v i) :
    timeInterpolation n v = p := by
  symm
  unfold timeInterpolation
  apply Lagrange.eq_interpolate_of_eval_eq _ samplePoint_injective.injOn
  · rw [Finset.card_range]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp))
  · intro i hi
    exact hv i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

private theorem timeInterpolation_real_eval {n : ℕ} {p : Polynomial ℂ} {v : ℝ → ℝ}
    (hp : p.natDegree ≤ n) (hv : ∀ s : ℝ, 0 < s → p.eval (s : ℂ) = (v s : ℂ)) :
    ∀ s : ℝ, 0 < s → (timeInterpolation n (fun i => v (samplePoint i))).eval s = v s := by
  let q := timeInterpolation n (fun i => v (samplePoint i))
  have hq : q.natDegree ≤ n := natDegree_timeInterpolation n _
  have hinj : Function.Injective (fun i => (samplePoint i : ℂ)) :=
    Complex.ofReal_injective.comp samplePoint_injective
  have heq : q.map Complex.ofRealHom = p := by
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq (Finset.range (n + 1)) hinj.injOn
    · rw [Finset.card_range]
      exact degree_le_natDegree.trans_lt
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (natDegree_map_le.trans hq)))
    · rw [Finset.card_range]
      exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp))
    · intro i hi
      change (q.map Complex.ofRealHom).eval (Complex.ofRealHom (samplePoint i)) = _
      rw [eval_map, eval₂_at_apply, hv _ (samplePoint_pos i)]
      exact congrArg Complex.ofReal
        (Lagrange.eval_interpolate_at_node _ samplePoint_injective.injOn hi)
  intro s hs
  apply Complex.ofReal_injective
  calc
    ((q.eval s : ℝ) : ℂ) = (q.map Complex.ofRealHom).eval (s : ℂ) := by
      change Complex.ofRealHom (q.eval s) = (q.map Complex.ofRealHom).eval (Complex.ofRealHom s)
      rw [eval_map, eval₂_at_apply]
    _ = _ := by rw [heq, hv s hs]

private theorem timeInterpolation_linear_apply (n : ℕ) (v : ℕ → ℝ)
    (L : Polynomial ℝ →ₗ[ℝ] ℝ) :
    L (timeInterpolation n v) = ∑ i ∈ Finset.range (n + 1),
      v i * L (Lagrange.basis (Finset.range (n + 1)) samplePoint i) := by
  simp only [timeInterpolation, Lagrange.interpolate_apply, C_mul', map_sum, map_smul,
    smul_eq_mul]

private theorem hasDerivWithinAt_timeInterpolation (n : ℕ)
    (L : Polynomial ℝ →ₗ[ℝ] ℝ) {J : Set ℝ} {t : ℝ} {v : ℕ → ℝ → ℝ} {v' : ℕ → ℝ}
    (hv : ∀ i, HasDerivWithinAt (v i) (v' i) J t) :
    HasDerivWithinAt (fun u => L (timeInterpolation n (fun i => v i u)))
      (L (timeInterpolation n v')) J t := by
  simp only [timeInterpolation_linear_apply]
  exact HasDerivWithinAt.fun_sum (fun i _ => (hv i).mul_const _)

private theorem tendsto_timeInterpolation (n : ℕ) (L : Polynomial ℝ →ₗ[ℝ] ℝ)
    {v : ℕ → ℝ → ℝ} {v₀ : ℕ → ℝ}
    (hv : ∀ i, Tendsto (v i) (𝓝[>] 0) (𝓝 (v₀ i))) :
    Tendsto (fun t => L (timeInterpolation n (fun i => v i t)))
      (𝓝[>] 0) (𝓝 (L (timeInterpolation n v₀))) := by
  simp only [timeInterpolation_linear_apply]
  exact tendsto_finsetSum _ (fun i _ => (hv i).mul_const _)

private noncomputable def regularBDerivative (f : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ :=
  s * Real.exp (s * t / 2) *
    (regularPsi f s t / correctedXi f t + s / 2 * regularPhi f s t)

private noncomputable def regularBFlux (f : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ :=
  correctedXi f t * regularBDerivative f s t

private theorem hasDerivAt_regularB {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {s : ℝ} (hs : 0 < s)
    {t : ℝ} (ht : t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ)) :
    HasDerivAt (regularB f s) (regularBDerivative f s t) t := by
  have hE := ((hasDerivAt_id t).const_mul s).div_const 2 |>.exp
  convert (hE.const_mul s).mul (hasDerivAt_regularPhi_div D hs ht) using 1
  · funext u
    simp only [regularB, Pi.mul_apply, id_eq]
  · simp only [regularBDerivative, id_eq]
    ring

private theorem hasDerivWithinAt_regularBFlux {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {s : ℝ} (hs : 0 < s)
    {t a : ℝ} (ht : t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ))
    (ha : HasDerivAt (correctedXi f) a t) :
    HasDerivWithinAt (regularBFlux f s) (s * (regularBFlux f s t + a / 2 * regularB f s t))
      (Ioc 0 (correctedTime T₀ cₑ Cₑ)) t := by
  have hE := ((hasDerivAt_id t).const_mul s).div_const 2 |>.exp
  have hΨ := hasDerivAt_regularPsi D hs ht
  have hΦ := hasDerivAt_regularPhi_div D hs ht
  have h := (hE.const_mul s).mul (hΨ.add ((ha.mul hΦ).const_mul (s / 2)))
  have heq (u : ℝ) (hu : u ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ)) :
      regularBFlux f s u = s * Real.exp (s * u / 2) *
        (regularPsi f s u + correctedXi f u * regularPhi f s u * (s / 2)) := by
    unfold regularBFlux regularBDerivative
    field_simp [(correctedXi_pos D hu).ne']
  have h' : HasDerivWithinAt (regularBFlux f s) _
      (Ioc 0 (correctedTime T₀ cₑ Cₑ)) t :=
    h.hasDerivWithinAt.congr_of_mem (fun u hu => by
    rw [heq u hu]
    simp only [Pi.mul_apply, Pi.add_apply, id_eq]
    ring) ht
  convert h' using 1
  simp only [id_eq, heq t ht, regularB, Pi.mul_apply, Pi.add_apply]
  field_simp [(correctedXi_pos D ht).ne']
  ring

private theorem tendsto_regularB {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {s : ℝ} (hs : 0 < s) :
    Tendsto (regularB f s) (𝓝[>] 0) (𝓝 s) := by
  have hE : Tendsto (fun t : ℝ => Real.exp (s * t / 2)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (((by fun_prop : Continuous (fun t : ℝ => Real.exp (s * t / 2))).continuousAt
      (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
  unfold regularB
  simpa only [mul_one] using (hE.const_mul s).mul (tendsto_regularPhi D hs)

private theorem eq_of_eval_eq_on_positive {p q : Polynomial ℝ}
    (h : ∀ s : ℝ, 0 < s → p.eval s = q.eval s) : p = q :=
  Polynomial.eq_of_infinite_eval_eq p q ((Set.Ioi_infinite (0 : ℝ)).mono h)

private theorem regularB_leading_invariant {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {n : ℕ} (hn : 1 ≤ n)
    (hpoly : ∀ t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ),
      ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧
        ∀ s : ℝ, 0 < s → p.eval s = regularB f s t) :
    let P := fun t => timeInterpolation n (fun i => regularB f (samplePoint i) t)
    (∀ t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ), ∀ s : ℝ, 0 < s → (P t).eval s = regularB f s t) ∧
    (∃ L : ℝ, ∀ t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ),
      Real.sqrt (correctedXi f t) * (P t).coeff n = L) ∧
    Tendsto (fun t => (P t).coeff n) (𝓝[>] 0) (𝓝 ((X : Polynomial ℝ).coeff n)) := by
  let T := correctedTime T₀ cₑ Cₑ
  let J := Ioc 0 T
  let P := fun t => timeInterpolation n (fun i => regularB f (samplePoint i) t)
  let V := fun t => timeInterpolation n (fun i => regularBDerivative f (samplePoint i) t)
  let Q := fun t => timeInterpolation n (fun i => regularBFlux f (samplePoint i) t)
  have hP (t : ℝ) (ht : t ∈ J) (s : ℝ) (hs : 0 < s) : (P t).eval s = regularB f s t := by
    obtain ⟨p, hp, he⟩ := hpoly t ht
    have h := timeInterpolation_eq_of_eval_eq hp (fun i _ => he _ (samplePoint_pos i))
    exact congrArg (eval s) h |>.trans (he s hs)
  have hV (t : ℝ) (ht : t ∈ J) (s : ℝ) (hs : 0 < s) :
      (V t).eval s = regularBDerivative f s t := by
    have h := hasDerivWithinAt_timeInterpolation n (leval s) (J := J) (t := t)
      (fun i => (hasDerivAt_regularB D (samplePoint_pos i) ht).hasDerivWithinAt)
    have h' := h.congr_of_mem (fun u hu => (hP u hu s hs).symm) ht
    have hu := uniqueDiffOn_Ioc 0 T t ht
    exact (HasDerivWithinAt.derivWithin h' hu).symm.trans
      ((hasDerivAt_regularB D hs ht).hasDerivWithinAt.derivWithin hu)
  have hQ (t : ℝ) (ht : t ∈ J) : Q t = C (correctedXi f t) * V t := by
    dsimp only [Q, V, timeInterpolation]
    rw [C_mul', ← map_smul]
    rfl
  have hQe (t : ℝ) (ht : t ∈ J) (s : ℝ) (hs : 0 < s) :
      (Q t).eval s = regularBFlux f s t := by
    rw [hQ t ht, eval_mul, eval_C, hV t ht s hs, regularBFlux]
  have hlead (t : ℝ) (ht : t ∈ J) :
      HasDerivWithinAt (fun u => Real.sqrt (correctedXi f u) * (P u).coeff n) 0 J t := by
    have ha := hasDerivAt_correctedXi D ht
    let a := deriv (correctedXi f) t
    have ha' : HasDerivAt (correctedXi f) a t := by simpa only [a, ha.deriv] using ha
    let W := timeInterpolation n (fun i => samplePoint i *
      (regularBFlux f (samplePoint i) t + a / 2 * regularB f (samplePoint i) t))
    have hid : W = X * (Q t + C (a / 2) * P t) := by
      apply eq_of_eval_eq_on_positive
      intro s hs
      have H := hasDerivWithinAt_timeInterpolation n (leval s) (J := J) (t := t)
        (fun i => hasDerivWithinAt_regularBFlux D (samplePoint_pos i) ht ha')
      have H' := H.congr_of_mem (fun u hu => (hQe u hu s hs).symm) ht
      have hu := uniqueDiffOn_Ioc 0 T t ht
      have he := (HasDerivWithinAt.derivWithin H' hu).symm.trans
        ((hasDerivWithinAt_regularBFlux D hs ht ha').derivWithin hu)
      simpa only [leval_apply, W, eval_mul, eval_X, eval_add, eval_C, hQe t ht s hs, hP t ht s hs] using he
    have hcoef := congrArg (fun p : Polynomial ℝ => p.coeff (n + 1)) hid
    have hz : W.coeff (n + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (natDegree_timeInterpolation n _))
    change W.coeff (n + 1) = (X * (Q t + C (a / 2) * P t)).coeff (n + 1) at hcoef
    rw [hz, coeff_X_mul, coeff_add, hQ t ht, coeff_C_mul, coeff_C_mul] at hcoef
    have hb := hasDerivWithinAt_timeInterpolation n (lcoeff ℝ n) (J := J) (t := t)
      (fun i => (hasDerivAt_regularB D (samplePoint_pos i) ht).hasDerivWithinAt)
    have hξ := correctedXi_pos D ht
    have hsq := Real.sq_sqrt hξ.le
    have hpos := Real.sqrt_pos.2 hξ
    change HasDerivWithinAt (fun u => Real.sqrt (correctedXi f u) *
      (timeInterpolation n (fun i => regularB f (samplePoint i) u)).coeff n) 0 J t
    simp only [lcoeff_apply] at hb
    refine ((ha'.sqrt hξ.ne').hasDerivWithinAt.mul hb).congr_deriv ?_
    dsimp only [V, P] at hcoef ⊢
    field_simp [hpos.ne']
    nlinarith [congrArg (fun x : ℝ => x * (V t).coeff n) hsq]
  have hT := correctedTime_pos D.T₀_pos D.cₑ_pos D.one_le_Cₑ
  have hconst : ∃ L : ℝ, ∀ t ∈ J, Real.sqrt (correctedXi f t) * (P t).coeff n = L := by
    refine ⟨Real.sqrt (correctedXi f T) * (P T).coeff n, fun t ht => ?_⟩
    have H := (convex_Ioc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      hlead (fun _ _ => norm_zero.le) ⟨hT, le_rfl⟩ ht
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using H) (norm_nonneg _)))
  refine ⟨hP, hconst, ?_⟩
  have hlim := tendsto_timeInterpolation n (lcoeff ℝ n)
    (fun i => tendsto_regularB D (samplePoint_pos i))
  have he : timeInterpolation n samplePoint = (X : Polynomial ℝ) :=
    timeInterpolation_eq_of_eval_eq (by simpa using hn) (fun i _ => eval_X)
  simpa only [he, lcoeff_apply] using hlim

private theorem regularB_affine {T₀ cₑ Cₑ c : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f) :
    ∃ b₀ b₁ : ℝ → ℝ, ∃ L : ℝ, ∀ t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ),
      Real.sqrt (correctedXi f t) * b₁ t = L ∧
        ∀ s : ℝ, 0 < s → regularB f s t = b₀ t + b₁ t * s := by
  let J := Ioc 0 (correctedTime T₀ cₑ Cₑ)
  let A : ℕ → Prop := fun n => ∀ t ∈ J, ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧
    ∀ s : ℝ, 0 < s → p.eval s = regularB f s t
  obtain ⟨n, hn, hp⟩ := regularB_polynomial_degree_bound T₀ cₑ Cₑ
  have hA : A n := by
    intro t ht
    obtain ⟨p, hpn, he, _⟩ := hp D t ht
    exact ⟨_, natDegree_timeInterpolation n _, timeInterpolation_real_eval hpn he⟩
  have hdesc (k : ℕ) (hk : 1 ≤ k) (hA : A (k + 1)) : A k := by
    let P := fun t => timeInterpolation (k + 1) (fun i => regularB f (samplePoint i) t)
    obtain ⟨he, ⟨L, hL⟩, hlim⟩ := regularB_leading_invariant D (n := k + 1) (by omega) hA
    have hzero : (X : Polynomial ℝ).coeff (k + 1) = 0 := by
      rw [coeff_X, ite_eq_right (by omega)]
    rw [hzero] at hlim
    have hevent : ∀ᶠ t in 𝓝[>] 0, t ∈ J := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
          (correctedTime_pos D.T₀_pos D.cₑ_pos D.one_le_Cₑ))] with t ht hT
      exact ⟨ht, hT.le⟩
    let M := Real.sqrt (8 * Cₑ ^ 2 / cₑ)
    have hbound : ∀ᶠ t in 𝓝[>] 0, |L| ≤ M * |(P t).coeff (k + 1)| := by
      filter_upwards [hevent] with t ht
      rw [← hL t ht, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (correctedXi_mem D ht).2)
        (abs_nonneg _)
    have hlim' : Tendsto (fun t => M * |(P t).coeff (k + 1)|) (𝓝[>] 0) (𝓝 0) := by
      simpa using hlim.abs.const_mul M
    have hL0 : L = 0 := abs_eq_zero.mp (le_antisymm (ge_of_tendsto hlim' hbound) (abs_nonneg _))
    intro t ht
    have hcoeff : (P t).coeff (k + 1) = 0 :=
      (mul_eq_zero.mp ((hL t ht).trans hL0)).resolve_left
        ((Real.sqrt_pos.2 (correctedXi_pos D ht)).ne')
    refine ⟨P t, ?_, he t ht⟩
    have H := natDegree_le_pred (natDegree_timeInterpolation (k + 1) _) hcoeff
    simpa using H
  have lower (m : ℕ) (hm : 1 ≤ m) : A m → A 1 := by
    clear hp hA hn n
    induction m, hm using Nat.le_induction with
    | base => exact id
    | succ k hk ih => exact fun h => ih (hdesc k hk h)
  have haff := lower n hn hA
  let P := fun t => timeInterpolation 1 (fun i => regularB f (samplePoint i) t)
  obtain ⟨he, ⟨L, hL⟩, _⟩ := regularB_leading_invariant D le_rfl haff
  refine ⟨fun t => (P t).coeff 0, fun t => (P t).coeff 1, L, fun t ht => ⟨hL t ht, ?_⟩⟩
  intro s hs
  have hdeg : (P t).natDegree < 2 := Nat.lt_succ_of_le (natDegree_timeInterpolation 1 _)
  have h := (P t).as_sum_range_C_mul_X_pow' hdeg
  calc
    regularB f s t = (P t).eval s := (he t ht s hs).symm
    _ = _ := by
      conv_lhs => rw [h]
      simp [Finset.sum_range_succ]

/-! ## Identification of the affine coefficients at the origin -/

private theorem exp_neg_quadratic_bound {x : ℝ} (hx : 0 ≤ x) :
    |Real.exp (-x) - (1 - x + x ^ 2 / 2)| ≤ x ^ 3 / 6 := by
  rcases hx.eq_or_lt with h | hx
  · simp [← h]
  have hne : (0 : ℝ) ≠ -x := by linarith
  have hc : ContDiff ℝ ⊤ Real.exp := Real.contDiff_exp
  obtain ⟨y, hy, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := Real.exp) (n := 2) hne (hc.of_le (by simp)).contDiffOn
  have Hd (n : ℕ) : iteratedDeriv n Real.exp = Real.exp := by
    rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
  have Hw (n : ℕ) :
      iteratedDerivWithin n Real.exp (uIcc 0 (-x)) 0 = 1 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
      (hc.contDiffAt.of_le (by simp)) left_mem_uIcc, Hd, Real.exp_zero]
  have hT : taylorWithinEval Real.exp 2 (uIcc 0 (-x)) 0 (-x) = 1 - x + x ^ 2 / 2 := by
    norm_num [show (2 : ℕ) = (0 + 1) + 1 by decide, taylorWithinEval_succ, Hw, smul_eq_mul]
    ring
  rw [hT, Hd] at he
  rw [he, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_pow, sub_zero, abs_neg,
    abs_of_nonneg hx.le]
  have hy0 : y ≤ 0 := by
    rw [uIoo_comm, uIoo_of_le (neg_nonpos.mpr hx.le)] at hy
    exact hy.2.le
  norm_num
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity)
    (Real.exp_le_one_iff.mpr hy0)) (by norm_num)

private theorem transform_quadratic_remainder {T₀ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceContinuum T₀ f) {t : ℝ} (ht : t ∈ Ioo 0 T₀)
    {s : ℝ} (hs : 0 ≤ s) :
    |transform f t s - (-s * defect f t + s ^ 2 * secondMoment f t / 2)| ≤
      s ^ 3 * thirdMoment f t / 6 := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hi (k : ℕ) (hk : k ≤ 3) : Integrable (fun x => x ^ k * f t x) μ :=
    D.integrableOn_moment t ht k hk
  have hi0 : Integrable (f t) μ := by simpa using hi 0 (by norm_num)
  have hi1 : Integrable (fun x => x * f t x) μ := by simpa using hi 1 (by norm_num)
  have hiE : Integrable (fun x => Real.exp (-s * x) * f t x) μ := by
    have H := Complex.reCLM.integrable_comp (integrable_laplaceKernel D (k := 0) (by norm_num) ht
      (z := (s : ℂ)) (by simpa))
    simpa [laplaceKernel, Function.comp_def, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
      ← Complex.ofReal_exp] using H
  have hi2 := hi 2 (by norm_num)
  have hE : transform f t s - (-s * defect f t + s ^ 2 * secondMoment f t / 2) =
      ∫ x, (Real.exp (-s * x) - (1 - s * x + (s * x) ^ 2 / 2)) * f t x ∂μ := by
    rw [show (fun x : ℝ => (Real.exp (-s * x) - (1 - s * x + (s * x) ^ 2 / 2)) * f t x) =
        (fun x => ((Real.exp (-s * x) * f t x - f t x) + s * (x * f t x)) -
          (s ^ 2 / 2) * (x ^ 2 * f t x)) by funext x; ring]
    have hsub := integral_sub ((hiE.sub hi0).add (hi1.const_mul s))
      (hi2.const_mul (s ^ 2 / 2))
    have hadd := integral_add (hiE.sub hi0) (hi1.const_mul s)
    simp only [Pi.sub_apply, Pi.add_apply] at hsub hadd
    rw [hsub, hadd, integral_sub hiE hi0, integral_const_mul, integral_const_mul]
    simp only [transform, laplace, mass, defect, secondMoment, moment, pow_zero, pow_one, one_mul, μ]
    ring
  rw [hE, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x, (s ^ 3 / 6) * (x ^ 3 * f t x) ∂μ := by
      apply norm_integral_le_of_norm_le ((hi 3 le_rfl).const_mul _)
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
      have hf := D.nonneg t ht x hx.le
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hf]
      calc
        _ ≤ (s * x) ^ 3 / 6 * f t x := by
          apply mul_le_mul_of_nonneg_right _ hf
          simpa only [neg_mul] using exp_neg_quadratic_bound (mul_nonneg hs hx.le)
        _ = _ := by ring
    _ = _ := by rw [integral_const_mul]; change (s ^ 3 / 6) * thirdMoment f t = _; ring

private noncomputable def transformQuotient (f : ℝ → ℝ → ℝ) (t : ℝ) : ℝ → ℝ :=
  Function.update (fun s => transform f t s / s) 0 (-defect f t)

private theorem hasDerivWithinAt_transformQuotient {T₀ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceContinuum T₀ f) {t : ℝ} (ht : t ∈ Ioo 0 T₀) :
    HasDerivWithinAt (transformQuotient f t) (secondMoment f t / 2) (Ici 0) 0 := by
  have hset : Ici (0 : ℝ) \ {0} = Ioi 0 := by
    ext s
    simp [lt_iff_le_and_ne']
  rw [hasDerivWithinAt_iff_tendsto_slope, hset]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _) ?_
    (g := fun s => s * (thirdMoment f t / 6)) ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    rw [slope_def_field, sub_zero, transformQuotient, Function.update_self,
      Function.update_of_ne hs'.ne']
    have he : (transform f t s / s - -defect f t) / s - secondMoment f t / 2 =
        (transform f t s - (-s * defect f t + s ^ 2 * secondMoment f t / 2)) / s ^ 2 := by
      field_simp [hs'.ne']
      ring
    rw [Real.norm_eq_abs, he, abs_div, abs_of_nonneg (sq_nonneg s)]
    apply (div_le_iff₀ (sq_pos_of_ne_zero hs'.ne')).2
    convert transform_quadratic_remainder D ht hs'.le using 1
    ring
  · simpa using ((tendsto_id'.mpr nhdsWithin_le_nhds).mul_const (thirdMoment f t / 6) :
      Tendsto (fun s => s * (thirdMoment f t / 6)) (𝓝[>] (0 : ℝ)) (𝓝 (0 * _)))

private theorem hasDerivWithinAt_transformIntegral {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {t : ℝ}
    (ht : t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ)) :
    HasDerivWithinAt (fun s => ∫ u in (0 : ℝ)..t, transform f u s)
      (-defectPrimitive f t) (Ici 0) 0 := by
  have ht' := ht.2.trans_lt (correctedTime_lt D.T₀_pos D.cₑ_pos D.one_le_Cₑ)
  let μ := volume.restrict (Ioc 0 t)
  have hzero (u : ℝ) : transform f u 0 = 0 := by
    simp [transform, laplace, mass, moment]
  have hset : Ici (0 : ℝ) \ {0} = Ioi 0 := by
    ext s
    simp [lt_iff_le_and_ne']
  rw [hasDerivWithinAt_iff_tendsto_slope, hset]
  have hSlope : slope (fun s => ∫ u in (0 : ℝ)..t, transform f u s) 0 =
      (fun s => ∫ u, transform f u s / s ∂μ) := by
    funext s
    rw [slope_def_field]
    simp only [hzero, intervalIntegral.integral_zero, sub_zero]
    rw [intervalIntegral.integral_of_le ht.1.le, integral_div]
  rw [hSlope]
  have hμ : Integrable (fun _ : ℝ => Cₑ * (t ^ 2 + t)) μ := by
    have H : IntervalIntegrable (fun _ : ℝ => Cₑ * (t ^ 2 + t)) volume 0 t := intervalIntegrable_const
    exact H.1
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (l := 𝓝[>] (0 : ℝ)) (F := fun s u => transform f u s / s) (f := fun u => -defect f u)
    (fun _ => Cₑ * (t ^ 2 + t)) ?_ ?_ hμ ?_
  · have heq : (∫ u, -defect f u ∂μ) = -defectPrimitive f t := by
      unfold defectPrimitive entrancePrimitive
      rw [integral_neg, intervalIntegral.integral_of_le ht.1.le]
      congr 1
      apply integral_congr_ae
      filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Ioc] with u hu
      have hu' : u ∈ Ioo 0 T₀ := ⟨hu.1, hu.2.trans_lt ht'⟩
      symm
      apply extendFrom_eq
      · rw [closure_Ioi]
        exact hu.1.le
      · exact ((D.continuousOn_moment 1 (by norm_num)).sub continuousOn_const
          |>.continuousAt (isOpen_Ioo.mem_nhds hu')).continuousWithinAt
    simpa only [heq] using hlim
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    have H := intervalIntegrable_complexGap D ht (s : ℂ) (by simpa using hs'.le)
    have hgap : Integrable (fun u => s - transform f u s) μ := by
      simpa only [Function.comp_def, Complex.reCLM_apply, Complex.sub_re, complexTransform_ofReal',
        Complex.ofReal_re] using Complex.reCLM.integrable_comp H.1
    have hconst : IntervalIntegrable (fun _ : ℝ => s) volume 0 t := intervalIntegrable_const
    have hin : Integrable (fun u => transform f u s) μ := by
      have heq : (fun u => transform f u s) = (fun _ : ℝ => s) -
          (fun u => s - transform f u s) := by
        funext u
        exact (sub_sub_cancel s (transform f u s)).symm
      rw [heq]
      exact hconst.1.sub hgap
    simpa only [div_eq_mul_inv] using (hin.mul_const s⁻¹).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with s hs hs1
    filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Ioc] with u hu
    have hs' : 0 < s := hs
    have hu' : u ∈ Ioo 0 T₀ := ⟨hu.1, hu.2.trans_lt ht'⟩
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hs', div_le_iff₀ hs']
    refine (abs_transform_le D hs'.le hu').trans ?_
    have h1 : u ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hu.1.le hu.2 _
    have h2 : s * u ≤ t := (mul_le_of_le_one_left hu.1.le hs1.le).trans hu.2
    calc
      Cₑ * (s * u ^ 2 + s ^ 2 * u) = Cₑ * (u ^ 2 + s * u) * s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (zero_le_one.trans D.one_le_Cₑ)) hs'.le
  · filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Ioc] with u hu
    have H := (hasDerivWithinAt_transformQuotient D.toEntranceContinuum
      ⟨hu.1, hu.2.trans_lt ht'⟩).continuousWithinAt
    have H' := H.tendsto.mono_left (nhdsWithin_mono (0 : ℝ) Ioi_subset_Ici_self)
    rw [transformQuotient, Function.update_self] at H'
    apply H'.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    rw [Function.update_of_ne hs'.ne']

private theorem regularB_affine_coefficients {T₀ cₑ Cₑ ρ : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {t b₀ b₁ : ℝ}
    (ht : t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ))
    (hB : ∀ s : ℝ, 0 < s → regularB f s t = b₀ + b₁ * s) :
    b₀ = -2 * (defect f t / correctedSecondMoment f t) ∧
      b₁ = 1 - t * (defect f t / correctedSecondMoment f t) := by
  have ht' : t ∈ Ioo 0 T₀ :=
    ⟨ht.1, ht.2.trans_lt (correctedTime_lt D.T₀_pos D.cₑ_pos D.one_le_Cₑ)⟩
  let G : ℝ → ℝ := fun s => s * t / 2 - (∫ u in (0 : ℝ)..t, transform f u s) / 2
  let F : ℝ → ℝ := fun s =>
    (2 / correctedSecondMoment f t) * (transformQuotient f t s * Real.exp (G s))
  have hzero : (∫ u in (0 : ℝ)..t, transform f u 0) = 0 := by
    simp [transform, laplace, mass, moment]
  have hG0 : G 0 = 0 := by simp [G, hzero]
  have hQ0 : transformQuotient f t 0 = -defect f t := by simp [transformQuotient]
  have hG : HasDerivWithinAt G ((t + defectPrimitive f t) / 2) (Ici 0) 0 := by
    have H := (((hasDerivAt_id (0 : ℝ)).mul_const t).div_const 2).hasDerivWithinAt.sub
      ((hasDerivWithinAt_transformIntegral D ht).div_const 2)
    convert H using 1
    · rfl
    · ring
  have hF : HasDerivWithinAt F (1 - t * (defect f t / correctedSecondMoment f t)) (Ici 0) 0 := by
    have H := HasDerivWithinAt.const_mul (2 / correctedSecondMoment f t)
      ((hasDerivWithinAt_transformQuotient D.toEntranceContinuum ht').mul hG.exp)
    exact H.congr_deriv (by
      simp only [hG0, hQ0, Real.exp_zero, one_mul, mul_one]
      have hK := (correctedSecondMoment_pos D ht).ne'
      field_simp [hK]
      unfold correctedSecondMoment
      ring)
  have hpos (s : ℝ) (hs : 0 < s) : F s = b₀ + b₁ * s := by
    rw [← hB s hs]
    unfold F G transformQuotient regularB regularPhi regularGamma
    rw [Function.update_of_ne hs.ne', sub_eq_add_neg, Real.exp_add]
    have h : -((∫ u in (0 : ℝ)..t, transform f u s) / 2) =
        -(1 / 2 : ℝ) * (∫ u in (0 : ℝ)..t, transform f u s) := by ring
    rw [h]
    field_simp [hs.ne', (correctedSecondMoment_pos D ht).ne']
  let P := fun s : ℝ => b₀ + b₁ * s
  have hP : HasDerivWithinAt P b₁ (Ici 0) 0 := by
    simpa [P] using (((hasDerivAt_id (0 : ℝ)).const_mul b₁).const_add b₀).hasDerivWithinAt
  have hP0 : F 0 = P 0 := by
    have H := hF.continuousWithinAt.tendsto.mono_left (nhdsWithin_mono (0 : ℝ) Ioi_subset_Ici_self)
    have H' := hP.continuousWithinAt.tendsto.mono_left (nhdsWithin_mono (0 : ℝ) Ioi_subset_Ici_self)
    exact tendsto_nhds_unique (H.congr' (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hpos s hs)) H'
  have hF' := hF.congr_of_mem (f₁ := P) (fun s hs => by
    rcases hs.eq_or_lt with rfl | hs
    · exact hP0.symm
    · exact (hpos s hs).symm) (mem_Ici.mpr le_rfl)
  have hu : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 :=
    uniqueDiffOn_Ici (0 : ℝ) _ (mem_Ici.mpr le_rfl)
  have h1 := (hP.derivWithin hu).symm.trans (hF'.derivWithin hu)
  have h0 : b₀ = F 0 := by simpa only [P, mul_zero, add_zero] using hP0.symm
  refine ⟨h0.trans ?_, h1⟩
  simp only [F, hQ0, hG0, Real.exp_zero, mul_one]
  ring

/-- The ratio `Ω = d / K̃` in the affine regular solution. -/
@[expose] public noncomputable def entranceOmega (f : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  defect f t / correctedSecondMoment f t

/-- Polynomial rigidity (`lem:polynomial)), including the invariant on the closed positive-time
horizon. -/
public theorem regular_polynomial_rigidity {T₀ cₑ Cₑ c : ℝ} {f : ℝ → ℝ → ℝ}
    (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f) :
    ∃ L : ℝ, ∀ t ∈ Ioc 0 (correctedTime T₀ cₑ Cₑ),
      Real.sqrt (correctedXi f t) * (1 - t * entranceOmega f t) = L ∧
        ∀ s : ℝ, 0 < s →
          regularB f s t = s * (1 - t * entranceOmega f t) - 2 * entranceOmega f t ∧
          regularPhi f s t = Real.exp (-(s * t / 2)) *
            (1 - t * entranceOmega f t - 2 * entranceOmega f t / s) := by
  obtain ⟨b₀, b₁, L, h⟩ := regularB_affine D
  refine ⟨L, fun t ht => ?_⟩
  obtain ⟨hL, hB⟩ := h t ht
  obtain ⟨h₀, h₁⟩ := regularB_affine_coefficients D ht hB
  change b₀ t = -2 * entranceOmega f t at h₀
  change b₁ t = 1 - t * entranceOmega f t at h₁
  refine ⟨by rw [← h₁, hL], fun s hs => ?_⟩
  have hval : regularB f s t = s * (1 - t * entranceOmega f t) - 2 * entranceOmega f t := by
    rw [hB s hs, h₀, h₁]
    ring
  refine ⟨hval, ?_⟩
  unfold regularB at hval
  rw [Real.exp_neg]
  field_simp [hs.ne', (Real.exp_pos (s * t / 2)).ne']
  linarith
end DerridaRetaux.Entrance
