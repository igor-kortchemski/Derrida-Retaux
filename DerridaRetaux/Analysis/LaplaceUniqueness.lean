module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Uniqueness of Laplace transforms

Finite measures concentrated on the nonnegative half-line are determined by their
Laplace transforms.  The proof maps them to measures on `[0, 1]`, uses equality
of all polynomial moments, and pulls the resulting equality back by `-log`.
-/

@[expose] public section

namespace DerridaRetaux

open Filter MeasureTheory Polynomial Set
open scoped Topology

private theorem ae_nonneg_of_measure_Iio_zero {μ : Measure ℝ} (hμ : μ (Iio 0) = 0) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  rw [ae_iff]
  have hset : {a : ℝ | ¬ 0 ≤ a} = Iio 0 := by
    ext x
    simp
  rw [hset]
  exact hμ

private theorem tendsto_integral_exp_one_div_add_one {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ (Iio 0) = 0) :
    Tendsto (fun n : ℕ => ∫ x, Real.exp (-((1 / (n + 1 : ℝ)) * x)) ∂μ) atTop
      (𝓝 (∫ _, (1 : ℝ) ∂μ)) := by
  have hnonneg : ∀ᵐ x ∂μ, 0 ≤ x := ae_nonneg_of_measure_Iio_zero hμ
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · intro n
    fun_prop
  · exact integrable_const 1
  · intro n
    filter_upwards [hnonneg] with x hx
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity) hx))
  · filter_upwards [] with x
    have hs : Tendsto (fun n : ℕ => (1 / (n + 1 : ℝ))) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have ht : Tendsto (fun n : ℕ => -((1 / (n + 1 : ℝ)) * x)) atTop (𝓝 0) := by
      simpa using (hs.mul_const x).neg
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp ht

private theorem integral_eq_of_forall_pow_integral_eq
    {μ ν : Measure (Icc (0 : ℝ) 1)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmom : ∀ n : ℕ, ∫ x, (x : ℝ) ^ n ∂μ = ∫ x, (x : ℝ) ^ n ∂ν)
    (f : C(Icc (0 : ℝ) 1, ℝ)) :
    ∫ x, f x ∂μ = ∫ x, f x ∂ν := by
  have hpow (n : ℕ) (ρ : Measure (Icc (0 : ℝ) 1)) [IsFiniteMeasure ρ] :
      Integrable (fun x : Icc (0 : ℝ) 1 => (x : ℝ) ^ n) ρ := by
    exact (BoundedContinuousFunction.mkOfCompact
      ⟨fun x : Icc (0 : ℝ) 1 => (x : ℝ) ^ n, by fun_prop⟩).integrable ρ
  have hpoly (p : ℝ[X]) : ∫ x, p.eval (x : ℝ) ∂μ = ∫ x, p.eval (x : ℝ) ∂ν := by
    simp_rw [Polynomial.eval_eq_sum, Polynomial.sum]
    rw [integral_finsetSum _ (fun i _ => (hpow i μ).const_mul (p.coeff i)),
      integral_finsetSum _ (fun i _ => (hpow i ν).const_mul (p.coeff i))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul, integral_const_mul, hmom i]
  choose p hp using fun n : ℕ =>
    exists_polynomial_near_continuousMap 0 1 f (1 / (n + 1 : ℝ)) (by positivity)
  have hpoint (n : ℕ) (x : Icc (0 : ℝ) 1) :
      ‖(p n).eval (x : ℝ) - f x‖ < 1 / (n + 1 : ℝ) := by
    calc
      ‖(p n).eval (x : ℝ) - f x‖ =
          ‖((p n).toContinuousMapOn (Icc 0 1) - f) x‖ := by rfl
      _ ≤ ‖(p n).toContinuousMapOn (Icc 0 1) - f‖ :=
        ContinuousMap.norm_coe_le_norm _ _
      _ < 1 / (n + 1 : ℝ) := hp n
  have hbound (n : ℕ) (x : Icc (0 : ℝ) 1) : ‖(p n).eval (x : ℝ)‖ ≤ ‖f‖ + 1 := by
    have heps : (1 / (n + 1 : ℝ)) ≤ 1 := by
      apply (div_le_one (by positivity)).mpr
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    calc
      ‖(p n).eval (x : ℝ)‖ = ‖((p n).eval (x : ℝ) - f x) + f x‖ := by rw [sub_add_cancel]
      _ ≤ ‖(p n).eval (x : ℝ) - f x‖ + ‖f x‖ := norm_add_le _ _
      _ ≤ 1 + ‖f‖ := add_le_add ((hpoint n x).le.trans heps) (f.norm_coe_le_norm x)
      _ = ‖f‖ + 1 := add_comm _ _
  have hlim (ρ : Measure (Icc (0 : ℝ) 1)) [IsFiniteMeasure ρ] :
      Tendsto (fun n => ∫ x, (p n).eval (x : ℝ) ∂ρ) atTop (𝓝 (∫ x, f x ∂ρ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖ + 1)
    · intro n
      fun_prop
    · exact integrable_const (‖f‖ + 1)
    · intro n
      exact Filter.Eventually.of_forall (hbound n)
    · filter_upwards [] with x
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun n => norm_nonneg _) (fun n => (hpoint n x).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
  have hμlim := hlim μ
  have hνlim := hlim ν
  have hseq : (fun n => ∫ x, (p n).eval (x : ℝ) ∂μ) =
      (fun n => ∫ x, (p n).eval (x : ℝ) ∂ν) := funext fun n => hpoly (p n)
  rw [hseq] at hμlim
  exact tendsto_nhds_unique hμlim hνlim

/-- The Laplace transform determines a finite Borel measure concentrated on `[0, ∞)`. -/
theorem finite_measure_laplace_unique (μ ν : Measure ℝ) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0)
    (hlap : ∀ s > 0, ∫ x, Real.exp (-(s * x)) ∂μ = ∫ x, Real.exp (-(s * x)) ∂ν) :
    μ = ν := by
  let e : ℝ → Icc (0 : ℝ) 1 := fun x =>
    ⟨min (Real.exp (-x)) 1, le_min (Real.exp_pos _).le zero_le_one, min_le_right _ _⟩
  have he : Measurable e := by
    apply Continuous.measurable
    apply Continuous.subtype_mk
    exact (Real.continuous_exp.comp continuous_neg).min continuous_const
  have he_val {x : ℝ} (hx : 0 ≤ x) : (e x : ℝ) = Real.exp (-x) := by
    exact min_eq_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))
  have hnonnegμ : ∀ᵐ x ∂μ, 0 ≤ x := ae_nonneg_of_measure_Iio_zero hμ
  have hnonnegν : ∀ᵐ x ∂ν, 0 ≤ x := ae_nonneg_of_measure_Iio_zero hν
  have hmass : ∫ _, (1 : ℝ) ∂μ = ∫ _, (1 : ℝ) ∂ν := by
    have hμlim := tendsto_integral_exp_one_div_add_one hμ
    have hνlim := tendsto_integral_exp_one_div_add_one hν
    have hseq : (fun n : ℕ => ∫ x, Real.exp (-((1 / (n + 1 : ℝ)) * x)) ∂μ) =
        (fun n : ℕ => ∫ x, Real.exp (-((1 / (n + 1 : ℝ)) * x)) ∂ν) := by
      funext n
      exact hlap _ (by positivity)
    rw [hseq] at hμlim
    exact tendsto_nhds_unique hμlim hνlim
  have hmom (n : ℕ) :
      ∫ y, (y : ℝ) ^ n ∂Measure.map e μ = ∫ y, (y : ℝ) ^ n ∂Measure.map e ν := by
    have hmap (ρ : Measure ℝ) (hnonneg : ∀ᵐ x ∂ρ, 0 ≤ x) :
        ∫ y, (y : ℝ) ^ n ∂Measure.map e ρ = ∫ x, Real.exp (-x) ^ n ∂ρ := by
      rw [integral_map he.aemeasurable (by fun_prop)]
      apply integral_congr_ae
      filter_upwards [hnonneg] with x hx
      rw [he_val hx]
    rw [hmap μ hnonnegμ, hmap ν hnonnegν]
    cases n with
    | zero => simpa using hmass
    | succ n =>
      have hpow (ρ : Measure ℝ) :
          (∫ x, Real.exp (-x) ^ (n + 1) ∂ρ) =
            ∫ x, Real.exp (-(((n + 1 : ℕ) : ℝ) * x)) ∂ρ := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [hpow μ, hpow ν]
      exact hlap _ (by positivity)
  have hmap : Measure.map e μ = Measure.map e ν := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    exact integral_eq_of_forall_pow_integral_eq hmom f.toContinuousMap
  let u : Icc (0 : ℝ) 1 → ℝ := fun y => -Real.log (y : ℝ)
  have hu : Measurable u := Real.measurable_log.comp measurable_subtype_coe |>.neg
  have hcompμ : u ∘ e =ᵐ[μ] id := by
    filter_upwards [hnonnegμ] with x hx
    simp [u, Function.comp_apply, he_val hx]
  have hcompν : u ∘ e =ᵐ[ν] id := by
    filter_upwards [hnonnegν] with x hx
    simp [u, Function.comp_apply, he_val hx]
  calc
    μ = Measure.map id μ := Measure.map_id.symm
    _ = Measure.map (u ∘ e) μ := (Measure.map_congr hcompμ).symm
    _ = Measure.map u (Measure.map e μ) := (Measure.map_map hu he).symm
    _ = Measure.map u (Measure.map e ν) := by rw [hmap]
    _ = Measure.map (u ∘ e) ν := Measure.map_map hu he
    _ = Measure.map id ν := Measure.map_congr hcompν
    _ = ν := Measure.map_id

/-- Equality of Laplace transforms identifies continuous nonnegative densities on `[0, ∞)`. -/
theorem density_eq_of_laplace_eq {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hf0 : ∀ x ∈ Ici (0 : ℝ), 0 ≤ f x) (hg0 : ∀ x ∈ Ici (0 : ℝ), 0 ≤ g x)
    (hfint : IntegrableOn f (Ioi 0)) (hgint : IntegrableOn g (Ioi 0))
    (hlap : ∀ s > 0, ∫ x in Ioi 0, Real.exp (-(s * x)) * f x =
      ∫ x in Ioi 0, Real.exp (-(s * x)) * g x) :
    ∀ x ≥ 0, f x = g x := by
  let F : ℝ → ℝ := fun x => f (max x 0)
  let G : ℝ → ℝ := fun x => g (max x 0)
  have hFcont : Continuous F := by
    exact hf.comp_continuous (continuous_id.max continuous_const) (fun x => le_max_right _ _)
  have hGcont : Continuous G := by
    exact hg.comp_continuous (continuous_id.max continuous_const) (fun x => le_max_right _ _)
  have hF0 (x : ℝ) : 0 ≤ F x := hf0 _ (le_max_right _ _)
  have hG0 (x : ℝ) : 0 ≤ G x := hg0 _ (le_max_right _ _)
  have hFeq : EqOn F f (Ioi 0) := fun x hx => by simp [F, max_eq_left hx.le]
  have hGeq : EqOn G g (Ioi 0) := fun x hx => by simp [G, max_eq_left hx.le]
  have hFint : IntegrableOn F (Ioi 0) := hfint.congr_fun hFeq.symm measurableSet_Ioi
  have hGint : IntegrableOn G (Ioi 0) := hgint.congr_fun hGeq.symm measurableSet_Ioi
  let base : Measure ℝ := volume.restrict (Ioi 0)
  let μ : Measure ℝ := base.withDensity (fun x => ENNReal.ofReal (F x))
  let ν : Measure ℝ := base.withDensity (fun x => ENNReal.ofReal (G x))
  have hFmeas : AEMeasurable (fun x => ENNReal.ofReal (F x)) base :=
    hFcont.measurable.ennreal_ofReal.aemeasurable
  have hGmeas : AEMeasurable (fun x => ENNReal.ofReal (G x)) base :=
    hGcont.measurable.ennreal_ofReal.aemeasurable
  have hFfinite : (∫⁻ x, ENNReal.ofReal (F x) ∂base) ≠ ⊤ := by
    apply (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable
      hFcont.aestronglyMeasurable.restrict _).mpr hFint
    exact ae_of_all _ (fun x => hF0 x)
  have hGfinite : (∫⁻ x, ENNReal.ofReal (G x) ∂base) ≠ ⊤ := by
    apply (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable
      hGcont.aestronglyMeasurable.restrict _).mpr hGint
    exact ae_of_all _ (fun x => hG0 x)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_withDensity hFfinite
  let _ : IsFiniteMeasure ν := isFiniteMeasure_withDensity hGfinite
  have hμzero : μ (Iio 0) = 0 := by
    apply (withDensity_absolutelyContinuous base _)
    simp only [base, Measure.restrict_apply measurableSet_Iio]
    rw [inter_comm, Ioi_inter_Iio, Ioo_self, measure_empty]
  have hνzero : ν (Iio 0) = 0 := by
    apply (withDensity_absolutelyContinuous base _)
    simp only [base, Measure.restrict_apply measurableSet_Iio]
    rw [inter_comm, Ioi_inter_Iio, Ioo_self, measure_empty]
  have hμlap : ∀ s > 0, ∫ x, Real.exp (-(s * x)) ∂μ = ∫ x, Real.exp (-(s * x)) ∂ν := by
    intro s hs
    rw [integral_withDensity_eq_integral_toReal_smul hFcont.measurable.ennreal_ofReal,
      integral_withDensity_eq_integral_toReal_smul hGcont.measurable.ennreal_ofReal]
    · rw [show (fun x => (ENNReal.ofReal (F x)).toReal • Real.exp (-(s * x))) =
          (fun x => Real.exp (-(s * x)) * F x) by
            funext x; simp [ENNReal.toReal_ofReal (hF0 x), mul_comm]]
      rw [show (fun x => (ENNReal.ofReal (G x)).toReal • Real.exp (-(s * x))) =
          (fun x => Real.exp (-(s * x)) * G x) by
            funext x; simp [ENNReal.toReal_ofReal (hG0 x), mul_comm]]
      rw [show (∫ x, Real.exp (-(s * x)) * F x ∂base) =
          ∫ x in Ioi 0, Real.exp (-(s * x)) * f x from
        integral_congr_ae (ae_restrict_iff' measurableSet_Ioi |>.mpr
          (ae_of_all _ fun x hx => by dsimp only; rw [hFeq hx]))]
      rw [show (∫ x, Real.exp (-(s * x)) * G x ∂base) =
          ∫ x in Ioi 0, Real.exp (-(s * x)) * g x from
        integral_congr_ae (ae_restrict_iff' measurableSet_Ioi |>.mpr
          (ae_of_all _ fun x hx => by dsimp only; rw [hGeq hx]))]
      exact hlap s hs
    · exact ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
    · exact ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  have hμν : μ = ν := finite_measure_laplace_unique μ ν hμzero hνzero hμlap
  have hFGenn : (fun x => ENNReal.ofReal (F x)) =ᵐ[base] (fun x => ENNReal.ofReal (G x)) :=
    (withDensity_eq_iff_of_sigmaFinite hFmeas hGmeas).mp hμν
  have hFGae : F =ᵐ[volume.restrict (Ioi 0)] G := by
    filter_upwards [hFGenn] with x hx
    have heq := congrArg ENNReal.toReal hx
    simpa [ENNReal.toReal_ofReal (hF0 x), ENNReal.toReal_ofReal (hG0 x)] using heq
  have hFG : EqOn F G (Ici 0) := by
    refine Measure.eqOn_of_ae_eq (μ := volume) (s := Ici 0) ?_
      hFcont.continuousOn hGcont.continuousOn ?_
    · rw [← restrict_Ioi_eq_restrict_Ici]
      exact hFGae
    · simp [closure_Ioi]
  intro x hx
  have heq := hFG hx
  simpa [F, G, max_eq_left hx] using heq

end DerridaRetaux
