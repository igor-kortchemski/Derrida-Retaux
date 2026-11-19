module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Helpers for the Volterra system

General lemmas used by the proofs in
`DerridaRetaux/Analysis/Volterra.lean`, which imports this module.
-/

@[expose] public section

namespace DerridaRetaux.VolterraAux

open Set MeasureTheory Filter
open scoped Topology

section IntegralOperator

variable {E : Type*} [NormedAddCommGroup E]

/-- Extend from the closed time interval by clamping the argument to that interval. -/
noncomputable def extend {T : ℝ} (hT : 0 ≤ T) (f : C(Icc 0 T, E)) : ℝ → E :=
  f ∘ projIcc 0 T hT

theorem extend_at {T : ℝ} (hT : 0 ≤ T) (f : C(Icc 0 T, E)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    extend hT f t = f ⟨t, ht⟩ := by simp [extend, projIcc_of_mem, ht]

theorem continuous_extend {T : ℝ} (hT : 0 ≤ T) (f : C(Icc 0 T, E)) :
    Continuous (extend hT f) := f.continuous.comp continuous_projIcc

variable [NormedSpace ℂ E] [CompleteSpace E]

variable {T K : ℝ} {B : ℝ → E →L[ℂ] E}

omit [CompleteSpace E] in
theorem kernelIntegrable (hT : 0 ≤ T) (hK : 0 ≤ K) (hB : StronglyMeasurable B)
    (hbd : ∀ t ∈ Ioo 0 T, ‖B t‖ ≤ K) (f : C(Icc 0 T, E)) :
    IntervalIntegrable (fun s => B s (extend hT f s)) volume 0 T := by
  have hm : AEStronglyMeasurable (fun s => B s (extend hT f s)) volume := by
    have hev : Continuous (fun p : (E →L[ℂ] E) × E => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    exact hev.comp_aestronglyMeasurable₂ hB.aestronglyMeasurable
      (continuous_extend hT f).stronglyMeasurable.aestronglyMeasurable
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2
  refine volume.integrableOn_of_bounded (isCompact_Icc.measure_lt_top.ne) hm (M := K * ‖f‖) ?_
  rw [← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
  exact ae_of_all _ fun s hs => ((B s).le_opNorm _).trans
    (mul_le_mul (hbd s hs) (f.norm_coe_le_norm _) (norm_nonneg _) hK)

noncomputable def primitive (hT : 0 ≤ T) (hK : 0 ≤ K) (hB : StronglyMeasurable B)
    (hbd : ∀ t ∈ Ioo 0 T, ‖B t‖ ≤ K) (f : C(Icc 0 T, E)) : C(Icc 0 T, E) :=
  ⟨fun t => ∫ s in (0 : ℝ)..(t : ℝ), B s (extend hT f s),
    by
      have hc := intervalIntegral.continuousOn_primitive_interval'
        (kernelIntegrable hT hK hB hbd f) (left_mem_uIcc (a := (0 : ℝ)) (b := T))
      rw [uIcc_of_le hT] at hc
      exact hc.domRestrict⟩

/-- The Volterra integral operator with a bounded, strongly measurable kernel. -/
noncomputable def integralOp (hT : 0 ≤ T) (hK : 0 ≤ K) (hB : StronglyMeasurable B)
    (hbd : ∀ t ∈ Ioo 0 T, ‖B t‖ ≤ K) : C(Icc 0 T, E) →L[ℂ] C(Icc 0 T, E) :=
  LinearMap.mkContinuous
    { toFun := primitive hT hK hB hbd
      map_add' := fun f g => by
        ext t
        have hsub : uIcc 0 (t : ℝ) ⊆ uIcc 0 T := by
          rw [uIcc_of_le t.2.1, uIcc_of_le hT]
          exact Icc_subset_Icc_right t.2.2
        change (∫ s in (0 : ℝ)..(t : ℝ), B s (extend hT f s + extend hT g s)) = _
        simp only [map_add]
        exact intervalIntegral.integral_add
          ((kernelIntegrable hT hK hB hbd f).mono_set hsub)
          ((kernelIntegrable hT hK hB hbd g).mono_set hsub)
      map_smul' := fun c f => by
        ext t
        simp only [RingHom.id_apply]
        change (∫ s in (0 : ℝ)..(t : ℝ), B s (c • extend hT f s)) =
          c • ∫ s in (0 : ℝ)..(t : ℝ), B s (extend hT f s)
        simp only [map_smul, intervalIntegral.integral_smul] }
    (K * T) (fun f => by
      apply (ContinuousMap.norm_le _ (by positivity)).2
      intro t
      change ‖∫ s in (0 : ℝ)..(t : ℝ), B s (extend hT f s)‖ ≤ _
      refine (intervalIntegral.norm_integral_le_of_norm_le_const_ae (C := K * ‖f‖) ?_).trans ?_
      · rw [uIoc_of_le t.2.1]
        have hnull : ∀ᵐ s ∂volume, s ≠ T := by simp [ae_iff]
        filter_upwards [hnull] with s hst hs
        exact ((B s).le_opNorm _).trans (mul_le_mul
          (hbd s ⟨hs.1, lt_of_le_of_ne (hs.2.trans t.2.2) hst⟩)
          (f.norm_coe_le_norm _) (norm_nonneg _) hK)
      · rw [sub_zero, abs_of_nonneg t.2.1]
        calc
          _ ≤ (K * ‖f‖) * T := mul_le_mul_of_nonneg_left t.2.2 (by positivity)
          _ = _ := by ring)

variable (hT : 0 ≤ T) (hK : 0 ≤ K) (hB : StronglyMeasurable B)
    (hbd : ∀ t ∈ Ioo 0 T, ‖B t‖ ≤ K)

omit [CompleteSpace E] in
theorem integralOp_apply (f : C(Icc 0 T, E)) (t : Icc 0 T) :
    integralOp hT hK hB hbd f t = ∫ s in (0 : ℝ)..(t : ℝ), B s (extend hT f s) := rfl

omit [CompleteSpace E] in
private theorem integralOp_iterate_at (f : C(Icc 0 T, E)) (n : ℕ) (t : Icc 0 T) :
    ‖(integralOp hT hK hB hbd ^ n) f t‖ ≤ ‖f‖ * K ^ n * (t : ℝ) ^ n / n.factorial := by
  induction n generalizing t with
  | zero => simpa using f.norm_coe_le_norm t
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, integralOp_apply]
    let c : ℝ := ‖f‖ * K ^ (n + 1) / n.factorial
    have hm : IntervalIntegrable (fun s : ℝ => c * s ^ n) volume 0 t :=
      (continuous_const.mul (continuous_id.pow n)).intervalIntegrable _ _
    calc
      _ ≤ ∫ s in (0 : ℝ)..(t : ℝ), c * s ^ n := by
        apply intervalIntegral.norm_integral_le_of_norm_le t.2.1 _ hm
        have hnull : ∀ᵐ s ∂volume, s ≠ (t : ℝ) := by simp [ae_iff]
        filter_upwards [hnull] with s hst hs
        have ht : s < (t : ℝ) := lt_of_le_of_ne hs.2 hst
        have hsT : s ∈ Icc 0 T := ⟨hs.1.le, ht.le.trans t.2.2⟩
        rw [extend_at _ _ hsT]
        calc
          _ ≤ K * ‖(integralOp hT hK hB hbd ^ n) f ⟨s, hsT⟩‖ :=
            ((B s).le_opNorm _).trans (mul_le_mul_of_nonneg_right
              (hbd s ⟨hs.1, ht.trans_le t.2.2⟩) (norm_nonneg _))
          _ ≤ K * (‖f‖ * K ^ n * s ^ n / n.factorial) :=
            mul_le_mul_of_nonneg_left (ih ⟨s, hsT⟩) hK
          _ = c * s ^ n := by dsimp [c]; rw [pow_succ]; ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _),
          sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
        dsimp [c]
        rw [div_mul_div_comm, mul_comm (n.factorial : ℝ) (↑n + 1)]

omit [CompleteSpace E] in
theorem integralOp_iterate_bound (f : C(Icc 0 T, E)) (n : ℕ) :
    ‖(integralOp hT hK hB hbd ^ n) f‖ ≤ ‖f‖ * ((K * T) ^ n / n.factorial) := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  refine (integralOp_iterate_at hT hK hB hbd f n t).trans ?_
  rw [mul_pow, ← mul_div_assoc, ← mul_assoc]
  have ht₀ := t.2.1
  have htT := t.2.2
  gcongr


theorem differentiable_series {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (c : ℕ → F)
    (hs : ∀ r : ℝ, 0 ≤ r → Summable fun n => ‖c n‖ * r ^ n) :
    Differentiable ℂ (fun z : ℂ => ∑' n, z ^ n • c n) := by
  let p : FormalMultilinearSeries ℂ ℂ F := fun n =>
    ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (c n)
  have hr : p.radius = ⊤ := by
    apply ENNReal.eq_top_of_forall_nnreal_le
    intro r
    apply p.le_radius_of_summable_norm
    simpa only [p, ContinuousMultilinearMap.norm_mkPiRing] using hs r r.2
  have hp := (p.hasFPowerSeriesOnBall (by rw [hr]; simp)).differentiableOn
  simp only [hr, Metric.eball_top, differentiableOn_univ] at hp
  convert hp using 1
  funext z
  simp [FormalMultilinearSeries.sum, p, ContinuousMultilinearMap.mkPiRing_apply]

theorem power_majorant {F : Type*} [NormedAddCommGroup F] {c : ℕ → F} {A R : ℝ}
    (hc : ∀ n, ‖c n‖ ≤ A * (R ^ n / n.factorial))
    {r : ℝ} (hr : 0 ≤ r) : Summable fun n => ‖c n‖ * r ^ n := by
  refine ((Real.summable_pow_div_factorial (R * r)).mul_left A).of_nonneg_of_le
    (fun _ => by positivity) (fun n => ?_)
  calc
    _ ≤ (A * (R ^ n / n.factorial)) * r ^ n :=
      mul_le_mul_of_nonneg_right (hc n) (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- The Neumann series solves the integral equation for every parameter. The same
factorial estimate ensures uniqueness and convergence on every bounded parameter disk. -/
theorem series_solution_unique (v : C(Icc 0 T, E)) :
    ∃ u : ℂ → C(Icc 0 T, E), Differentiable ℂ u ∧
      ∀ z, u z = v + z • integralOp hT hK hB hbd (u z) ∧
        ∀ w : C(Icc 0 T, E), w = v + z • integralOp hT hK hB hbd w → w = u z := by
  let L := integralOp hT hK hB hbd
  let c : ℕ → C(Icc 0 T, E) := fun n => (L ^ n) v
  have hc (r : ℝ) (hr : 0 ≤ r) : Summable (fun n => ‖c n‖ * r ^ n) :=
    power_majorant (integralOp_iterate_bound hT hK hB hbd v) hr
  let u : ℂ → C(Icc 0 T, E) := fun z => ∑' n, z ^ n • c n
  have hu (z : ℂ) : u z = v + z • L (u z) := by
    have hs : Summable fun n => z ^ n • c n :=
      Summable.of_norm (by simpa only [norm_smul, norm_pow, mul_comm] using hc ‖z‖ (norm_nonneg z))
    have h0 : z ^ (0 : ℕ) • c 0 = v := by simp [c]
    calc
      u z = v + ∑' n, z ^ (n + 1) • c (n + 1) := by
        simpa only [u, h0] using hs.tsum_eq_zero_add
      _ = v + z • L (u z) := by
        rw [show L (u z) = ∑' n, L (z ^ n • c n) from L.map_tsum hs,
          ← (hs.mapL L).tsum_const_smul z]
        congr 1
        apply tsum_congr
        intro n
        simp only [c, pow_succ', mul_apply_eq_comp, map_smul, mul_smul]
  refine ⟨u, differentiable_series c hc, fun z => ⟨hu z, fun w hw => ?_⟩⟩
  · let d := w - u z
    have hd : d = z • L d := by
      change w - u z = _
      calc
        w - u z = (v + z • L w) - (v + z • L (u z)) :=
          congrArg₂ (· - ·) hw (hu z)
        _ = _ := by simp [d, smul_sub]
    have hn (n : ℕ) : d = z ^ n • (L ^ n) d := by
      induction n with
      | zero => simp
      | succ n ih =>
        calc
          d = z • L d := hd
          _ = z • L (z ^ n • (L ^ n) d) := congrArg (fun x => z • L x) ih
          _ = _ := by simp [pow_succ', map_smul, mul_smul]
    obtain ⟨n, hnlt⟩ := ((Real.summable_pow_div_factorial (‖z‖ * (K * T))).tendsto_atTop_zero.eventually
      (gt_mem_nhds zero_lt_one)).exists
    have h := calc
      ‖d‖ = ‖z‖ ^ n * ‖(L ^ n) d‖ := by
        conv_lhs => rw [hn n]
        rw [norm_smul, norm_pow]
      _ ≤ ‖z‖ ^ n * (‖d‖ * ((K * T) ^ n / n.factorial)) :=
        mul_le_mul_of_nonneg_left (integralOp_iterate_bound hT hK hB hbd d n) (by positivity)
      _ = ‖d‖ * ((‖z‖ * (K * T)) ^ n / n.factorial) := by rw [mul_pow]; ring
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    exact le_antisymm (le_of_not_gt fun hdpos =>
      (not_lt_of_ge h) (by simpa using mul_lt_mul_of_pos_left hnlt hdpos)) (norm_nonneg _)

end IntegralOperator


local notation "Vec" => Fin 2 → ℂ

noncomputable def offDiagonal (x y : ℂ) : Vec →L[ℂ] Vec :=
  x • ((ContinuousLinearMap.single ℂ (fun _ : Fin 2 => ℂ) 0).comp
    (ContinuousLinearMap.proj 1)) +
  y • ((ContinuousLinearMap.single ℂ (fun _ : Fin 2 => ℂ) 1).comp
    (ContinuousLinearMap.proj 0))

theorem offDiagonal_apply (x y : ℂ) (v : Vec) :
    offDiagonal x y v = ![x * v 1, y * v 0] := by
  ext i
  fin_cases i <;> simp [offDiagonal, smul_eq_mul]

theorem offDiagonal_norm_le (x y : ℂ) {K : ℝ} (hK : 0 ≤ K) (hx : ‖x‖ ≤ K) (hy : ‖y‖ ≤ K) :
    ‖offDiagonal x y‖ ≤ K := by
  apply ContinuousLinearMap.opNorm_le_bound _ hK
  intro v
  rw [offDiagonal_apply]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hK (norm_nonneg v))).2
  intro i
  fin_cases i
  · simpa [norm_mul] using mul_le_mul hx (norm_le_pi_norm v 1) (norm_nonneg _) hK
  · simpa [norm_mul] using mul_le_mul hy (norm_le_pi_norm v 0) (norm_nonneg _) hK

noncomputable def coefficient (a : ℝ → ℝ) (t : ℝ) : Vec →L[ℂ] Vec :=
  offDiagonal ((a t)⁻¹ : ℝ) (a t : ℂ)

theorem coefficient_measurable {a : ℝ → ℝ} (ha : Measurable a) :
    StronglyMeasurable (coefficient a) := by
  have h₁ : StronglyMeasurable (fun t => (((a t)⁻¹ : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.measurable.comp ha.inv).stronglyMeasurable
  have h₂ : StronglyMeasurable (fun t => (a t : ℂ)) :=
    (Complex.continuous_ofReal.measurable.comp ha).stronglyMeasurable
  exact (h₁.smul stronglyMeasurable_const).add (h₂.smul stronglyMeasurable_const)

theorem coefficient_bound {a : ℝ → ℝ} {T c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hbd : ∀ t ∈ Ioo 0 T, c₁ ≤ a t ∧ a t ≤ c₂) :
    ∀ t ∈ Ioo 0 T, ‖coefficient a t‖ ≤ max c₁⁻¹ c₂ := by
  intro t ht
  have hat : 0 < a t := hc₁.trans_le (hbd t ht).1
  change ‖offDiagonal (((a t)⁻¹ : ℝ) : ℂ) (a t : ℂ)‖ ≤ max c₁⁻¹ c₂
  have hK : 0 ≤ max c₁⁻¹ c₂ := (inv_nonneg.mpr hc₁.le).trans (le_max_left _ _)
  refine offDiagonal_norm_le _ _ hK ?_ ?_
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hat.le)]
    exact ((inv_le_inv₀ hat hc₁).2 (hbd t ht).1).trans (le_max_left _ _)
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hat.le]
    exact (hbd t ht).2.trans (le_max_right _ _)

theorem solution_family {a : ℝ → ℝ} {T c₁ c₂ : ℝ} (hT : 0 < T) (ha : Measurable a)
    (hc₁ : 0 < c₁) (hbd : ∀ t ∈ Ioo 0 T, c₁ ≤ a t ∧ a t ≤ c₂) (v : Vec) :
    ∃ U : ℝ → ℂ → Vec,
      (∀ z, ContinuousOn (fun t => U t z) (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, U t z =
          v - z • ∫ s in (0 : ℝ)..t, ![((a s)⁻¹ : ℝ) * U s z 1, (a s : ℂ) * U s z 0]) ∧
        ∀ W : ℝ → Vec, ContinuousOn W (Icc 0 T) →
          (∀ t ∈ Icc 0 T, W t =
            v - z • ∫ s in (0 : ℝ)..t, ![((a s)⁻¹ : ℝ) * W s 1, (a s : ℂ) * W s 0]) →
          EqOn W (fun t => U t z) (Icc 0 T)) ∧
      ∀ t ∈ Icc 0 T, Differentiable ℂ (U t) := by
  have hK : 0 ≤ max c₁⁻¹ c₂ := (inv_nonneg.mpr hc₁.le).trans (le_max_left _ _)
  let L := integralOp hT.le hK (coefficient_measurable ha) (coefficient_bound hc₁ hbd)
  let cv : C(Icc 0 T, Vec) := ContinuousMap.const _ v
  obtain ⟨u, huDiff, hu⟩ := series_solution_unique hT.le hK (coefficient_measurable ha)
    (coefficient_bound hc₁ hbd) cv
  have eqAt (f : C(Icc 0 T, Vec)) (t : Icc 0 T) (z : ℂ) :
      (cv + (-z) • L f) t = v - z • ∫ s in (0 : ℝ)..(t : ℝ),
        ![((a s)⁻¹ : ℝ) * extend hT.le f s 1, (a s : ℂ) * extend hT.le f s 0] := by
    simp only [cv, L, ContinuousMap.add_apply, ContinuousMap.const_apply, ContinuousMap.smul_apply,
      integralOp_apply, coefficient, offDiagonal_apply]
    rw [sub_eq_add_neg, neg_smul]
  refine ⟨fun t z => extend hT.le (u (-z)) t, fun z => ?_, fun t _ => ?_⟩
  · refine ⟨(continuous_extend hT.le (u (-z))).continuousOn, fun t ht => ?_, fun W hc hW => ?_⟩
    · dsimp only
      rw [extend_at _ _ ht]
      exact (congrArg (fun f : C(Icc 0 T, Vec) => f ⟨t, ht⟩) (hu (-z)).1).trans
        (eqAt (u (-z)) ⟨t, ht⟩ z)
    · let w : C(Icc 0 T, Vec) := ⟨fun t => W t, hc.domRestrict⟩
      have hw : w = cv + (-z) • L w := by
        apply ContinuousMap.ext
        intro t
        rw [eqAt]
        change W t = _
        rw [hW t t.2]
        congr 1
        apply congrArg (fun x : Vec => z • x)
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le t.2.1] at hs
        dsimp only
        rw [extend_at _ _ ⟨hs.1, hs.2.trans t.2.2⟩]
        rfl
      intro t ht
      change W t = extend hT.le (u (-z)) t
      rw [extend_at _ _ ht]
      exact congrArg (fun f : C(Icc 0 T, Vec) => f ⟨t, ht⟩) ((hu (-z)).2 w hw)
  · exact (ContinuousMap.evalCLM ℂ (projIcc 0 T hT.le t)).differentiable.comp
      (huDiff.comp differentiable_neg)


theorem bounded_coefficient_integrable {a : ℝ → ℝ} {T c₁ c₂ : ℝ} (hT : 0 ≤ T)
    (ha : Measurable a) (hc₁ : 0 < c₁)
    (hbd : ∀ t ∈ Ioo 0 T, c₁ ≤ a t ∧ a t ≤ c₂) :
    IntervalIntegrable a volume 0 T := by
  have hai : IntegrableOn a (Ioc 0 T) := by
    refine volume.integrableOn_of_bounded ((measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top).ne ha.aestronglyMeasurable
      (M := c₂) ?_
    rw [← restrict_Ioo_eq_restrict_Ioc, ae_restrict_iff' measurableSet_Ioo]
    exact ae_of_all _ fun t ht => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hc₁.le.trans (hbd t ht).1)]
      exact (hbd t ht).2
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2 hai

/-- A positive polynomial approximation in the interval integral norm. -/
theorem positive_polynomial_approx {a : ℝ → ℝ} {T c₁ c₂ δ : ℝ} (hT : 0 < T)
    (ha : Measurable a) (hc₁ : 0 < c₁)
    (hbd : ∀ t ∈ Ioo 0 T, c₁ ≤ a t ∧ a t ≤ c₂) (hδ : 0 < δ) :
    ∃ p : Polynomial ℝ, (∀ t ∈ Icc 0 T, c₁ / 2 ≤ p.eval t) ∧
      (∫ t in (0 : ℝ)..T, |a t - p.eval t|) ≤ δ := by
  have hcc : c₁ ≤ c₂ := by
    have h := hbd (T / 2) ⟨by linarith, by linarith⟩
    exact h.1.trans h.2
  have haInt := bounded_coefficient_integrable hT.le ha hc₁ hbd
  have hai := haInt.1
  obtain ⟨g, hg, _⟩ := hai.exists_boundedContinuous_integral_sub_le (ε := δ / 2) (by positivity)
  let f : ℝ → ℝ := fun t => max c₁ (min c₂ (g t))
  have hf : Continuous f := continuous_const.max (continuous_const.min g.continuous)
  let d := min (c₁ / 2) (δ / (2 * T))
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 T f hf.continuousOn d hd
  refine ⟨p, fun t ht => ?_, ?_⟩
  · have h := (abs_lt.mp (hp t ht)).1
    have hd₁ : d ≤ c₁ / 2 := min_le_left _ _
    have hf₁ : c₁ ≤ f t := le_max_left _ _
    linarith
  · have hgInt := g.continuous.intervalIntegrable (μ := volume) 0 T
    have hpInt := p.continuous.intervalIntegrable (μ := volume) 0 T
    have hNorm : (∫ t in (0 : ℝ)..T, |a t - g t|) ≤ δ / 2 := by
      simpa [intervalIntegral.integral_of_le hT.le, Real.norm_eq_abs, Pi.sub_apply] using hg
    calc
      _ ≤ ∫ t in (0 : ℝ)..T, (|a t - g t| + d) := by
        apply intervalIntegral.integral_mono_on_of_le_Ioo hT.le
          (haInt.sub hpInt).abs ((haInt.sub hgInt).abs.add (intervalIntegrable_const))
        intro t ht
        have h := hbd t ht
        have hclip : |a t - f t| ≤ |a t - g t| := by
          by_cases hgc : g t ≤ c₂
          · by_cases hcg : c₁ ≤ g t
            · simp [f, min_eq_right hgc, max_eq_right hcg]
            · have hgt : g t ≤ a t := (le_of_not_ge hcg).trans h.1
              rw [show f t = c₁ by simp [f, min_eq_right hgc, max_eq_left (le_of_not_ge hcg)]]
              rw [abs_of_nonneg (sub_nonneg.mpr h.1), abs_of_nonneg (sub_nonneg.mpr hgt)]
              linarith
          · have hgt : a t ≤ g t := h.2.trans (le_of_not_ge hgc)
            rw [show f t = c₂ by simp [f, min_eq_left (le_of_not_ge hgc), max_eq_right hcc]]
            rw [abs_of_nonpos (sub_nonpos.mpr h.2), abs_of_nonpos (sub_nonpos.mpr hgt)]
            linarith
        have hpoly : |f t - p.eval t| ≤ d := by
          rw [abs_sub_comm]
          exact (hp t ⟨ht.1.le, ht.2.le⟩).le
        exact (abs_sub_le (a t) (f t) (p.eval t)).trans (add_le_add hclip hpoly)
      _ = (∫ t in (0 : ℝ)..T, |a t - g t|) + T * d := by
        rw [intervalIntegral.integral_add (haInt.sub hgInt).abs intervalIntegrable_const,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      _ ≤ δ := by
        have hd₂ : d ≤ δ / (2 * T) := min_le_right _ _
        have hh : T * d ≤ δ / 2 := by
          have := (le_div_iff₀ (show 0 < 2 * T by positivity)).mp hd₂
          nlinarith
        linarith

/-- The integrating-factor estimate for absolutely continuous real functions. -/
theorem ac_gronwall {T : ℝ} (hT : 0 ≤ T) {y k : ℝ → ℝ}
    (hy : AbsolutelyContinuousOnInterval y 0 T) (hk : IntervalIntegrable k volume 0 T)
    (h : ∀ᵐ t ∂volume, t ∈ Icc 0 T → deriv y t ≤ k t * y t) :
    y T ≤ y 0 * Real.exp (∫ t in (0 : ℝ)..T, k t) := by
  let q : ℝ → ℝ := fun t => -(∫ s in (0 : ℝ)..t, k s)
  have hq : AbsolutelyContinuousOnInterval q 0 T :=
    (hk.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).neg
  obtain ⟨R, hR⟩ := hq.exists_bound
  have hExp : ContDiffOn ℝ 1 Real.exp (Icc (-R) R) := Real.contDiff_exp.contDiffOn
  obtain ⟨M, hM⟩ := hExp.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  have hw : AbsolutelyContinuousOnInterval (fun t => Real.exp (q t) * y t) 0 T :=
    (hM.comp_absolutelyContinuousOnInterval
      (fun t ht => abs_le.mp (by simpa only [Real.norm_eq_abs] using hR t ht)) hq).fun_mul hy
  have hi : (∫ t in (0 : ℝ)..T, deriv (fun s => Real.exp (q s) * y s) t) ≤
      ∫ _ in (0 : ℝ)..T, (0 : ℝ) := by
    apply intervalIntegral.integral_mono_ae_restrict hT hw.intervalIntegrable_deriv intervalIntegrable_const
    change ∀ᵐ t ∂volume.restrict (Icc 0 T), deriv (fun s => Real.exp (q s) * y s) t ≤ 0
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hk.ae_hasDerivAt_integral, hy.ae_differentiableAt, h] with t hkd hyd hle ht
    have htu : t ∈ uIcc 0 T := by rwa [uIcc_of_le hT]
    have hqd : HasDerivAt q (-k t) t := (hkd htu _ left_mem_uIcc).neg
    have hd : HasDerivAt (fun s => Real.exp (q s) * y s)
        (Real.exp (q t) * (-k t) * y t + Real.exp (q t) * deriv y t) t := by
      convert hqd.exp.mul (hyd htu).hasDerivAt using 1
    rw [hd.deriv]
    have hh := mul_le_mul_of_nonneg_left (hle ht) (Real.exp_pos (q t)).le
    linarith only [hh, show Real.exp (q t) * k t * y t =
      Real.exp (q t) * (k t * y t) by ring]
  rw [hw.integral_deriv_eq_sub, intervalIntegral.integral_zero] at hi
  have he : Real.exp (q T) * y T ≤ y 0 := by
    simpa [q] using sub_nonpos.mp hi
  dsimp only [q] at he
  rw [Real.exp_neg, mul_comm, ← div_eq_mul_inv] at he
  exact (div_le_iff₀ (Real.exp_pos _)).1 he


/-- The integral equation gives absolute continuity of real linear projections and the ODE
almost everywhere in the interior. -/
theorem solution_time_regular {a : ℝ → ℝ} {T c₁ c₂ : ℝ} (hT : 0 < T) (ha : Measurable a)
    (hc₁ : 0 < c₁) (hbd : ∀ t ∈ Ioo 0 T, c₁ ≤ a t ∧ a t ≤ c₂)
    (z : ℂ) (v : Vec) (V : ℝ → Vec) (hV : ContinuousOn V (Icc 0 T))
    (heq : ∀ t ∈ Icc 0 T, V t = v - z • ∫ s in (0 : ℝ)..t, coefficient a s (V s)) :
    (∀ P : Vec →L[ℝ] ℝ, AbsolutelyContinuousOnInterval (fun t => P (V t)) 0 T) ∧
      ∀ᵐ t ∂volume, t ∈ Ioo 0 T → HasDerivAt V ((-z) • coefficient a t (V t)) t := by
  let f : C(Icc 0 T, Vec) := ⟨fun t => V t, hV.domRestrict⟩
  let g : ℝ → Vec := fun t => (-z) • coefficient a t (extend hT.le f t)
  have hK : 0 ≤ max c₁⁻¹ c₂ := (inv_nonneg.mpr hc₁.le).trans (le_max_left _ _)
  have hf := kernelIntegrable hT.le hK (coefficient_measurable ha) (coefficient_bound hc₁ hbd) f
  have hg : IntervalIntegrable g volume 0 T := ⟨hf.1.smul (-z), hf.2.smul (-z)⟩
  have he : ∀ t ∈ Icc 0 T, V t = v + ∫ s in (0 : ℝ)..t, g s := by
    intro t ht
    rw [heq t ht, sub_eq_add_neg]
    change _ = v + ∫ s in (0 : ℝ)..t, (-z) • coefficient a s (extend hT.le f s)
    rw [intervalIntegral.integral_smul, neg_smul]
    congr 1
    apply congrArg (fun x : Vec => -(z • x))
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    dsimp only
    rw [extend_at _ _ ⟨hs.1, hs.2.trans ht.2⟩]
    rfl
  refine ⟨fun P => ?_, ?_⟩
  · have hP : IntervalIntegrable (fun t => P (g t)) volume 0 T :=
      ⟨P.integrable_comp hg.1, P.integrable_comp hg.2⟩
    have hp := hP.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => P v) 0 T :=
      (LipschitzWith.const (P v)).lipschitzOnWith.absolutelyContinuousOnInterval
    apply (hc.fun_add hp).congr
    intro t ht
    have hti : t ∈ Icc 0 T := by rwa [uIcc_of_le hT.le] at ht
    have hsub : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le hti.1, uIcc_of_le hT.le]
      exact Icc_subset_Icc_right hti.2
    simp only [he t hti, map_add]
    rw [P.intervalIntegral_comp_comm (hg.mono_set hsub)]
  · filter_upwards [hg.ae_hasDerivAt_integral] with t hgt ht
    have hti : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
    have htu : t ∈ uIcc 0 T := by rwa [uIcc_of_le hT.le]
    have hd : HasDerivAt (fun s => v + ∫ x in (0 : ℝ)..s, g x) (g t) t :=
      (hgt htu _ left_mem_uIcc).const_add v
    have hv := hd.congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact he s ⟨hs.1.le, hs.2.le⟩)
    have heqg : g t = (-z) • coefficient a t (V t) := by
      dsimp only [g]
      rw [extend_at _ _ hti]
      rfl
    exact heqg ▸ hv

theorem hasDerivAt_norm_sq {X : ℝ → ℂ} {x : ℝ} {d : ℂ} (hX : HasDerivAt X d x) :
    HasDerivAt (fun t => ‖X t‖ ^ 2) (2 * (d * star (X x)).re) x := by
  have hr : HasDerivAt (fun t => (X t).re) d.re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hX
  have hi : HasDerivAt (fun t => (X t).im) d.im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hX
  convert (hr.mul hr).add (hi.mul hi) using 1
  · funext t
    rw [Complex.sq_norm, Complex.normSq_apply]
    rfl
  · simp [Complex.mul_re]
    ring

theorem energy_rate (z X Y : ℂ) (d r s e D : ℝ)
    (he : 0 ≤ e) (hD : 0 ≤ D) (hd : d ≤ D) (hr : |r - 1| ≤ e) (hs : |s - 1| ≤ e) :
    2 * (((d : ℂ) * X - z * (r : ℂ) * Y) * star X).re +
      2 * ((-z * (s : ℂ) * X) * star Y).re ≤
    2 * (|z.re| + ‖z‖ * e + D) * (‖X‖ ^ 2 + ‖Y‖ ^ 2) := by
  let q := (z * (Y * star X)).re
  let p := (z * (X * star Y)).re
  let u := (Y * star X).re
  let m := ‖X‖ * ‖Y‖
  have hu : |u| ≤ m := by
    calc
      _ ≤ ‖Y * star X‖ := Complex.abs_re_le_norm _
      _ = _ := by simp only [m, norm_mul, Complex.star_def, Complex.norm_conj]; ring
  have hq : |q| ≤ ‖z‖ * m := by
    calc
      _ ≤ ‖z * (Y * star X)‖ := Complex.abs_re_le_norm _
      _ = _ := by simp only [m, norm_mul, Complex.star_def, Complex.norm_conj]; ring
  have hp : |p| ≤ ‖z‖ * m := by
    calc
      _ ≤ ‖z * (X * star Y)‖ := Complex.abs_re_le_norm _
      _ = _ := by simp only [m, norm_mul, Complex.star_def, Complex.norm_conj]
  have hbase : -2 * z.re * u ≤ 2 * |z.re| * m := by
    calc
      _ ≤ |-2 * z.re * u| := le_abs_self _
      _ = 2 * |z.re| * |u| := by simp [abs_mul]
      _ ≤ _ := by gcongr
  have herr (b k : ℝ) (hb : |b - 1| ≤ e) (hk : |k| ≤ ‖z‖ * m) :
      -(b - 1) * k ≤ e * (‖z‖ * m) := by
    calc
      _ ≤ |-(b - 1) * k| := le_abs_self _
      _ = |b - 1| * |k| := by rw [abs_mul, abs_neg]
      _ ≤ _ := mul_le_mul hb hk (abs_nonneg _) he
  have hdiag : d * ‖X‖ ^ 2 ≤ D * ‖X‖ ^ 2 := by gcongr
  have hm : 2 * m ≤ ‖X‖ ^ 2 + ‖Y‖ ^ 2 := by dsimp [m]; nlinarith [sq_nonneg (‖X‖ - ‖Y‖)]
  have hweighted : (|z.re| + ‖z‖ * e) * (2 * m) ≤
      (|z.re| + ‖z‖ * e) * (‖X‖ ^ 2 + ‖Y‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hm (by positivity)
  have hDpos : 0 ≤ D * ‖Y‖ ^ 2 := by positivity
  have hid : 2 * (((d : ℂ) * X - z * (r : ℂ) * Y) * star X).re +
      2 * ((-z * (s : ℂ) * X) * star Y).re =
      2 * (d * ‖X‖ ^ 2 - 2 * z.re * u - (r - 1) * q - (s - 1) * p) := by
    rw [Complex.sq_norm]
    simp [p, q, u, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im]
    ring
  rw [hid]
  nlinarith only [hbase, herr r q hr hq, herr s p hs hp, hdiag, hDpos, hweighted]


/-- An (L^1)-small perturbation of the swapping system after a positive polynomial
change of coordinates gives the sharp growth rate. The derivative of the change of
coordinates contributes a factor independent of the complex parameter. -/
theorem sharp_growth {a : ℝ → ℝ} {T c₁ c₂ : ℝ} (hT : 0 < T) (ha : Measurable a)
    (hc₁ : 0 < c₁) (hbd : ∀ t ∈ Ioo 0 T, c₁ ≤ a t ∧ a t ≤ c₂) :
    ∀ ε > 0, ∃ C : ℝ, ∀ (z : ℂ) (v : Vec) (V : ℝ → Vec),
      ContinuousOn V (Icc 0 T) →
      (∀ t ∈ Icc 0 T, V t = v - z • ∫ s in (0 : ℝ)..t, coefficient a s (V s)) →
      ‖V T‖ ≤ C * Real.exp (T * |z.re| + ε * ‖z‖) * ‖v‖ := by
  intro ε hε
  let m := c₁ / 2
  have hm : 0 < m := by dsimp [m]; positivity
  obtain ⟨p, hp, hdist⟩ :=
    positive_polynomial_approx hT ha hc₁ hbd (show 0 < m * ε by positivity)
  let b : ℝ → ℝ := p.eval
  have hbpos {t : ℝ} (ht : t ∈ Icc 0 T) : 0 < b t := hm.trans_le (hp t ht)
  have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hlast : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    p.derivative.continuous.continuousOn
  let D := max 0 R / m
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let A := max 1 m⁻¹
  have hA : 0 ≤ A := zero_le_one.trans (le_max_left _ _)
  let B := Real.sqrt (‖(b 0 : ℂ)‖ ^ 2 + 1)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  refine ⟨A * Real.exp (D * T) * B, fun z v V hV heq => ?_⟩
  obtain ⟨hac, hdV⟩ := solution_time_regular hT ha hc₁ hbd z v V hV heq
  let X : ℝ → ℂ := fun t => (b t : ℂ) * V t 0
  let Y : ℝ → ℂ := fun t => V t 1
  let E : ℝ → ℝ := fun t => ‖X t‖ ^ 2 + ‖Y t‖ ^ 2
  let error : ℝ → ℝ := fun t => |a t - b t| / m
  let k : ℝ → ℝ := fun t => 2 * ((|z.re| + D) + ‖z‖ * error t)
  let proj (i : Fin 2) : Vec →L[ℝ] ℂ := ContinuousLinearMap.proj i
  have hbAC : AbsolutelyContinuousOnInterval b 0 T := by
    have hbDiff : ContDiff ℝ 1 b := by simpa only [b, Polynomial.aeval_def,
      Algebra.algebraMap_self, Polynomial.eval₂_id] using p.contDiff_aeval (𝕜 := ℝ) 1
    exact hbDiff.contDiffOn.absolutelyContinuousOnInterval
  have hreX : AbsolutelyContinuousOnInterval (fun t => (X t).re) 0 T := by
    simpa [X, proj, Complex.mul_re] using hbAC.fun_mul (hac (Complex.reCLM.comp (proj 0)))
  have himX : AbsolutelyContinuousOnInterval (fun t => (X t).im) 0 T := by
    simpa [X, proj, Complex.mul_im] using hbAC.fun_mul (hac (Complex.imCLM.comp (proj 0)))
  have hreY : AbsolutelyContinuousOnInterval (fun t => (Y t).re) 0 T :=
    hac (Complex.reCLM.comp (proj 1))
  have himY : AbsolutelyContinuousOnInterval (fun t => (Y t).im) 0 T :=
    hac (Complex.imCLM.comp (proj 1))
  have hE : AbsolutelyContinuousOnInterval E 0 T := by
    simpa only [E, Complex.sq_norm, Complex.normSq_apply] using
      ((hreX.fun_mul hreX).fun_add (himX.fun_mul himX)).fun_add
        ((hreY.fun_mul hreY).fun_add (himY.fun_mul himY))
  have herrInt : IntervalIntegrable error volume 0 T :=
    ((bounded_coefficient_integrable hT.le ha hc₁ hbd).sub
      (p.continuous.intervalIntegrable 0 T)).abs.div_const m
  have hkInt : IntervalIntegrable k volume 0 T :=
    (intervalIntegrable_const.add (herrInt.const_mul ‖z‖)).const_mul 2
  have hEk : ∀ᵐ t ∂volume, t ∈ Icc 0 T → deriv E t ≤ k t * E t := by
    have hnull : ∀ᵐ t ∂volume, t ≠ (0 : ℝ) ∧ t ≠ T := by
      filter_upwards [show ∀ᵐ t ∂volume, t ≠ (0 : ℝ) by simp [ae_iff],
        show ∀ᵐ t ∂volume, t ≠ T by simp [ae_iff]] with t h₀ h₁
      exact ⟨h₀, h₁⟩
    filter_upwards [hdV, hnull] with t hd htne ht
    have ht' : t ∈ Ioo 0 T := ⟨lt_of_le_of_ne ht.1 (Ne.symm htne.1),
      lt_of_le_of_ne ht.2 htne.2⟩
    have hat : m ≤ a t := (by dsimp [m]; linarith : m ≤ c₁).trans (hbd t ht').1
    have hapos := hm.trans_le hat
    have hbp := hbpos ht
    let d := p.derivative.eval t / b t
    let r := b t / a t
    let s := a t / b t
    have hcoord := hasDerivAt_pi.mp (hd ht')
    have hd0 : HasDerivAt (fun x => V x 0) (-z * ((a t)⁻¹ : ℝ) * V t 1) t := by
      simpa [coefficient, offDiagonal_apply, smul_eq_mul, mul_assoc] using hcoord 0
    have hd1 : HasDerivAt Y (-z * (a t : ℂ) * V t 0) t := by
      simpa [Y, coefficient, offDiagonal_apply, smul_eq_mul, mul_assoc] using hcoord 1
    have hx : HasDerivAt X ((d : ℂ) * X t - z * (r : ℂ) * Y t) t := by
      convert (p.hasDerivAt t).ofReal_comp.mul hd0 using 1
      simp only [d, r, X, Y, Complex.ofReal_div, Complex.ofReal_inv]
      field_simp [Complex.ofReal_ne_zero.mpr hbp.ne', Complex.ofReal_ne_zero.mpr hapos.ne']
      ring
    have hy : HasDerivAt Y (-z * (s : ℂ) * X t) t := by
      convert hd1 using 1
      simp only [s, X, Complex.ofReal_div]
      field_simp [Complex.ofReal_ne_zero.mpr hbp.ne']
    have hder : HasDerivAt E
        (2 * (((d : ℂ) * X t - z * (r : ℂ) * Y t) * star (X t)).re +
          2 * ((-z * (s : ℂ) * X t) * star (Y t)).re) t :=
      (hasDerivAt_norm_sq hx).add (hasDerivAt_norm_sq hy)
    have hdD : d ≤ D := by
      calc
        _ ≤ |p.derivative.eval t| / b t := div_le_div_of_nonneg_right (le_abs_self _) hbp.le
        _ ≤ max 0 R / b t := div_le_div_of_nonneg_right
          ((Real.norm_eq_abs _ ▸ hR t ht).trans (le_max_right _ _)) hbp.le
        _ ≤ _ := div_le_div_of_nonneg_left (le_max_left _ _) hm (hp t ht)
    have hr : |r - 1| ≤ error t := by
      dsimp only [r, error]
      rw [div_sub_one hapos.ne', abs_div, abs_of_pos hapos, abs_sub_comm]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hm hat
    have hs : |s - 1| ≤ error t := by
      dsimp only [s, error]
      rw [div_sub_one hbp.ne', abs_div, abs_of_pos hbp]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hm (hp t ht)
    rw [hder.deriv]
    have hrate := energy_rate z (X t) (Y t) d r s (error t) D
      (by dsimp [error]; positivity) hD hdD hr hs
    convert hrate using 1
    dsimp [k, E]
    ring
  have hEbound := ac_gronwall hT.le hE hkInt hEk
  have herr : (∫ t in (0 : ℝ)..T, error t) ≤ ε := by
    dsimp only [error]
    rw [intervalIntegral.integral_div, div_le_iff₀ hm]
    simpa only [mul_comm] using hdist
  let L := T * |z.re| + ε * ‖z‖
  have hInt : (∫ t in (0 : ℝ)..T, k t) ≤ 2 * (D * T + L) := by
    dsimp only [k]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const (herrInt.const_mul ‖z‖),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, intervalIntegral.integral_const_mul]
    have hh := mul_le_mul_of_nonneg_left herr (norm_nonneg z)
    dsimp [L]
    nlinarith only [hh]
  have hv₀ : V 0 = v := by simpa using heq 0 hzero
  have hBsq : B ^ 2 = ‖(b 0 : ℂ)‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hE₀ : E 0 ≤ B ^ 2 * ‖v‖ ^ 2 := by
    rw [hBsq]
    dsimp only [E, X, Y]
    rw [hv₀, norm_mul, mul_pow, add_mul, one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v 0) 2) (by positivity))
      (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v 1) 2)
  have hETnonneg : 0 ≤ E T := by dsimp [E]; positivity
  have hVnorm : ‖V T‖ ≤ A * Real.sqrt (E T) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    fin_cases i
    · have hXle : ‖X T‖ ≤ Real.sqrt (E T) :=
        (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 (by
          rw [Real.sq_sqrt hETnonneg]
          exact le_add_of_nonneg_right (sq_nonneg _))
      have hInv : (b T)⁻¹ ≤ A :=
        ((inv_le_inv₀ (hbpos hlast) hm).2 (hp T hlast)).trans (le_max_right _ _)
      have hXeq : ‖X T‖ = b T * ‖V T 0‖ := by
        change ‖(b T : ℂ) * V T 0‖ = _
        rw [norm_mul, Complex.norm_of_nonneg (hbpos hlast).le]
      calc
        ‖V T 0‖ = (b T)⁻¹ * ‖X T‖ := by rw [hXeq, ← mul_assoc, inv_mul_cancel₀ (hbpos hlast).ne', one_mul]
        _ ≤ _ := mul_le_mul hInv hXle (norm_nonneg _) hA
    · have hYle : ‖Y T‖ ≤ Real.sqrt (E T) :=
        (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 (by
          rw [Real.sq_sqrt hETnonneg]
          exact le_add_of_nonneg_left (sq_nonneg _))
      calc
        ‖V T 1‖ ≤ Real.sqrt (E T) := hYle
        _ ≤ _ := by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (le_max_left 1 m⁻¹) (Real.sqrt_nonneg (E T))
  have hE₁ : E T ≤ (Real.exp (D * T) * B * Real.exp L * ‖v‖) ^ 2 := by
    calc
      _ ≤ E 0 * Real.exp (∫ t in (0 : ℝ)..T, k t) := hEbound
      _ ≤ (B ^ 2 * ‖v‖ ^ 2) * Real.exp (2 * (D * T + L)) :=
        mul_le_mul hE₀ (Real.exp_le_exp.mpr hInt) (Real.exp_pos _).le (by positivity)
      _ = _ := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_add]
        ring
  have hRoot : Real.sqrt (E T) ≤ Real.exp (D * T) * B * Real.exp L * ‖v‖ :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1 (by
      rwa [Real.sq_sqrt hETnonneg])
  exact hVnorm.trans (by
    dsimp only [L] at hRoot
    convert mul_le_mul_of_nonneg_left hRoot hA using 1
    ring)

end DerridaRetaux.VolterraAux
