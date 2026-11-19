module

public import Mathlib.Analysis.Complex.PhragmenLindelof

/-!
# Minimal exponential type on a half-plane (`lem:analytic-bounds`(ii))

Source: `lem:analytic-bounds`(ii) of the manuscript (§4.2). Task A04 of the roadmap.

If `h` is holomorphic on an open half-plane, continuous on its closure, bounded by `C` on the
boundary line, and of minimal exponential type (`|h(z)| ≤ C_ε e^{ε|z|}` for every `ε > 0`),
then `|h| ≤ C` on the closed half-plane. A half-plane is `{z | a < Re(u z)}` with `|u| = 1`.
-/

@[expose] public section

namespace DerridaRetaux

/-- `lem:analytic-bounds`(ii): Phragmén–Lindelöf for functions of minimal exponential type on
the half-plane `{z | a < Re(u z)}`, `|u| = 1`. -/
theorem norm_le_of_minimalType_halfPlane {h : ℂ → ℂ} {u : ℂ} (hu : ‖u‖ = 1) {a C : ℝ}
    (hd : DifferentiableOn ℂ h {z | a < (u * z).re})
    (hc : ContinuousOn h {z | a ≤ (u * z).re})
    (hb : ∀ z, (u * z).re = a → ‖h z‖ ≤ C)
    (hg : ∀ ε > 0, ∃ Cε : ℝ, ∀ z, a ≤ (u * z).re → ‖h z‖ ≤ Cε * Real.exp (ε * ‖z‖)) :
    ∀ z, a ≤ (u * z).re → ‖h z‖ ≤ C := by
  have hu0 : u ≠ 0 := by
    intro h
    simp [h] at hu
  have hnorm_inv : ‖u⁻¹‖ = 1 := by
    rw [norm_inv, hu, inv_one]
  let F : ℂ → ℂ := fun w => h (u⁻¹ * (w + (a : ℂ)))
  let G : ℝ → ℂ → ℂ := fun ε w => Complex.exp (-(ε : ℂ) * w) * F w
  have hre (w : ℂ) : (u * (u⁻¹ * (w + (a : ℂ)))).re = w.re + a := by
    simp [hu0]
  have hdF : DiffContOnCl ℂ F {w | 0 < w.re} := by
    refine ⟨?_, ?_⟩
    · refine hd.comp (by fun_prop) ?_
      intro w hw
      change 0 < w.re at hw
      change a < (u * (u⁻¹ * (w + (a : ℂ)))).re
      rw [hre]
      linarith
    · rw [Complex.closure_setOfPred_lt_re]
      refine hc.comp (by fun_prop) ?_
      intro w hw
      change 0 ≤ w.re at hw
      change a ≤ (u * (u⁻¹ * (w + (a : ℂ)))).re
      rw [hre]
      linarith
  have hbF (w : ℂ) (hw : w.re = 0) : ‖F w‖ ≤ C := by
    apply hb
    rw [hre, hw]
    ring
  have hGnorm (ε : ℝ) (w : ℂ) :
      ‖G ε w‖ = Real.exp (-ε * w.re) * ‖F w‖ := by
    simp [G, Complex.norm_exp]
  have hbound (w : ℂ) (hw : 0 ≤ w.re) (ε : ℝ) (hε : 0 < ε) :
      ‖F w‖ ≤ C * Real.exp (ε * w.re) := by
    obtain ⟨Cε, hCε⟩ := hg (ε / 2) (half_pos hε)
    have hF_bound (v : ℂ) (hv : 0 ≤ v.re) :
        ‖F v‖ ≤ Cε * Real.exp ((ε / 2) * ‖u⁻¹ * (v + (a : ℂ))‖) := by
      apply hCε
      rw [hre]
      linarith
    have hCε0 : 0 ≤ Cε := by
      have h := (norm_nonneg (F 0)).trans (hF_bound 0 le_rfl)
      have he := Real.exp_pos ((ε / 2) * ‖u⁻¹ * ((0 : ℂ) + (a : ℂ))‖)
      apply le_of_mul_le_mul_right (a0 := he)
      simpa using h
    have harg (v : ℂ) : ‖u⁻¹ * (v + (a : ℂ))‖ ≤ ‖v‖ + |a| := by
      calc
        ‖u⁻¹ * (v + (a : ℂ))‖ ≤ ‖u⁻¹‖ * ‖v + (a : ℂ)‖ := norm_mul_le _ _
        _ = ‖v + (a : ℂ)‖ := by rw [hnorm_inv, one_mul]
        _ ≤ ‖v‖ + ‖(a : ℂ)‖ := norm_add_le _ _
        _ = ‖v‖ + |a| := by simp
    have hG_bound (v : ℂ) (hv : 0 ≤ v.re) :
        ‖G ε v‖ ≤ Cε * Real.exp (-ε * v.re + (ε / 2) * (‖v‖ + |a|)) := by
      calc
        ‖G ε v‖ = Real.exp (-ε * v.re) * ‖F v‖ := hGnorm ε v
        _ ≤ Real.exp (-ε * v.re) *
            (Cε * Real.exp ((ε / 2) * ‖u⁻¹ * (v + (a : ℂ))‖)) :=
          mul_le_mul_of_nonneg_left (hF_bound v hv) (Real.exp_pos _).le
        _ = Cε * Real.exp (-ε * v.re + (ε / 2) * ‖u⁻¹ * (v + (a : ℂ))‖) := by
          rw [Real.exp_add]
          ring
        _ ≤ Cε * Real.exp (-ε * v.re + (ε / 2) * (‖v‖ + |a|)) := by
          gcongr
          exact harg v
    have he : Differentiable ℂ (fun v : ℂ => Complex.exp (-(ε : ℂ) * v)) :=
      (differentiable_id.const_mul (-(ε : ℂ))).cexp
    have hdG : DiffContOnCl ℂ (G ε) {v | 0 < v.re} := by
      exact ⟨he.differentiableOn.mul hdF.1, he.continuous.continuousOn.mul hdF.2⟩
    have hexp : ∃ c < (2 : ℝ), ∃ B,
        G ε =O[Bornology.cobounded ℂ ⊓ Filter.principal {v | 0 < v.re}]
          fun v => Real.exp (B * ‖v‖ ^ c) := by
      refine ⟨1, by norm_num, 2 * ε, ?_⟩
      refine Asymptotics.IsBigO.of_bound (Cε * Real.exp ((ε / 2) * |a|)) ?_
      refine Filter.eventually_inf_principal.2 (Filter.Eventually.of_forall fun v hv => ?_)
      simp only [Real.norm_eq_abs, Real.abs_exp, Real.rpow_one]
      change 0 < v.re at hv
      calc
        ‖G ε v‖ ≤ Cε * Real.exp (-ε * v.re + (ε / 2) * (‖v‖ + |a|)) :=
          hG_bound v hv.le
        _ ≤ Cε * Real.exp (2 * ε * ‖v‖ + (ε / 2) * |a|) := by
          apply mul_le_mul_of_nonneg_left _ hCε0
          apply Real.exp_le_exp.mpr
          have hre_le : -v.re ≤ ‖v‖ := (neg_le_abs v.re).trans (Complex.abs_re_le_norm v)
          nlinarith [mul_nonneg hε.le (norm_nonneg v),
            mul_le_mul_of_nonneg_left hre_le hε.le]
        _ = (Cε * Real.exp ((ε / 2) * |a|)) * Real.exp (2 * ε * ‖v‖) := by
          rw [Real.exp_add]
          ring
    have hreal : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop fun x : ℝ => ‖G ε x‖ := by
      refine Filter.isBoundedUnder_of_eventually_le (a := Cε * Real.exp ((ε / 2) * |a|)) ?_
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
      calc
        ‖G ε (x : ℂ)‖ ≤ Cε *
            Real.exp (-ε * (x : ℂ).re + (ε / 2) * (‖(x : ℂ)‖ + |a|)) :=
          hG_bound (x : ℂ) (by simpa)
        _ ≤ Cε * Real.exp ((ε / 2) * |a|) := by
          apply mul_le_mul_of_nonneg_left _ hCε0
          apply Real.exp_le_exp.mpr
          simp only [Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx]
          nlinarith [mul_nonneg hε.le hx]
    have himag : ∀ x : ℝ, ‖G ε (x * Complex.I)‖ ≤ C := by
      intro x
      rw [hGnorm]
      simpa using hbF ((x : ℂ) * Complex.I) (by simp)
    have hPL := PhragmenLindelof.right_half_plane_of_bounded_on_real hdG hexp hreal himag hw
    calc
      ‖F w‖ = Real.exp (ε * w.re) * ‖G ε w‖ := by
        rw [hGnorm, ← mul_assoc, ← Real.exp_add]
        simp
      _ ≤ Real.exp (ε * w.re) * C :=
        mul_le_mul_of_nonneg_left hPL (Real.exp_pos _).le
      _ = C * Real.exp (ε * w.re) := mul_comm _ _
  intro z hz
  let w : ℂ := u * z - (a : ℂ)
  have hw : 0 ≤ w.re := by
    simp only [w, Complex.sub_re, Complex.ofReal_re]
    linarith
  have hFz : F w = h z := by
    simp [F, w, hu0]
  have ht : Filter.Tendsto (fun ε : ℝ => C * Real.exp (ε * w.re))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds C) := by
    refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have h := hbound w hw ε hε
  rwa [hFz] at h

end DerridaRetaux
