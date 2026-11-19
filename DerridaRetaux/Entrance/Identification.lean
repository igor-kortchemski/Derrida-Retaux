module

public import DerridaRetaux.Entrance.Polynomial
public import DerridaRetaux.Entrance.Regular
public import DerridaRetaux.Entrance.Corrected
public import DerridaRetaux.Analysis.SignedSine

/-! # Identification of the entrance moments and Laplace transform -/

open Set Filter MeasureTheory
open scoped Topology Interval

namespace DerridaRetaux.Entrance

variable {T₀ cₑ Cₑ c ρ : ℝ} {f : ℝ → ℝ → ℝ}

local notation "T" => correctedTime T₀ cₑ Cₑ
local notation "J" => Ioc (0 : ℝ) T
local notation "K" => correctedSecondMoment f
local notation "P" => correctedThirdMoment f
local notation "ξ" => correctedXi f
local notation "Ω" => entranceOmega f

private theorem horizon_pos (D : EntranceLimitData T₀ cₑ Cₑ ρ f) : 0 < T :=
  correctedTime_pos D.T₀_pos D.cₑ_pos D.one_le_Cₑ

private theorem mem_entrance (D : EntranceLimitData T₀ cₑ Cₑ ρ f) {t : ℝ} (ht : t ∈ J) :
    t ∈ Ioo 0 T₀ :=
  ⟨ht.1, ht.2.trans_lt (correctedTime_lt D.T₀_pos D.cₑ_pos D.one_le_Cₑ)⟩

private theorem eventually_horizon {b : ℝ} (hb : 0 < b) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 b := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds hb)] with t ht htb
  exact ⟨ht, htb⟩

private theorem tendsto_entrance_time :
    Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id'.mpr nhdsWithin_le_nhds

/-- The affine coefficient satisfies the corrected defect equation. -/
public theorem hasDerivAt_entranceOmega (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f)
    {t : ℝ} (ht : t ∈ J) :
    HasDerivAt Ω (2 * c / (3 * ξ t)) t := by
  have hk := (correctedSecondMoment_pos D ht).ne'
  have hp := (correctedThirdMoment_pos D ht).ne'
  have h := (hasDerivAt_defect D (mem_entrance D ht)).div
    (hasDerivAt_correctedSecondMoment D (mem_entrance D ht)) hk
  change HasDerivAt Ω _ t at h
  convert h using 1
  rw [defect_eq_two_c_div_three_mul_correctedThirdMoment D ht, correctedXi]
  field_simp
  ring

/-- The affine coefficient tends to zero at the entrance. -/
public theorem tendsto_entranceOmega (D : EntranceLimitData T₀ cₑ Cₑ ρ f) :
    Tendsto Ω (𝓝[>] 0) (𝓝 0) := by
  have hlin : Tendsto (fun t : ℝ => (2 * Cₑ / cₑ) * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_entrance_time.const_mul (2 * Cₑ / cₑ)
  refine squeeze_zero_norm' ?_ hlin
  · filter_upwards [eventually_horizon (horizon_pos D)] with t ht
    rw [Real.norm_eq_abs, entranceOmega, abs_div, abs_of_pos (correctedSecondMoment_pos D ht)]
    calc
      _ ≤ (Cₑ * t ^ 2) / K t :=
        div_le_div_of_nonneg_right (D.abs_defect_le t (mem_entrance D ht))
          (correctedSecondMoment_pos D ht).le
      _ ≤ (Cₑ * t ^ 2) / (cₑ / 2 * t) :=
        div_le_div_of_nonneg_left (by have := D.one_le_Cₑ; positivity) (mul_pos (half_pos D.cₑ_pos) ht.1)
          (correctedSecondMoment_mem D ht).1
      _ = _ := by field_simp [D.cₑ_pos.ne', ht.1.ne']

private theorem tendsto_affine (D : EntranceLimitData T₀ cₑ Cₑ ρ f) :
    Tendsto (fun t => 1 - t * Ω t) (𝓝[>] 0) (𝓝 1) := by
  simpa using (tendsto_entrance_time.mul (tendsto_entranceOmega D)).const_sub 1

private theorem affine_invariant (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f) :
    ∃ a : ℝ, 0 < a ∧ Tendsto ξ (𝓝[>] 0) (𝓝 a) ∧
      ∀ t ∈ J, 0 < 1 - t * Ω t ∧ ξ t * (1 - t * Ω t) ^ 2 = a := by
  obtain ⟨L, hL⟩ := regular_polynomial_rigidity D
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < 1 - t * Ω t :=
    (tendsto_affine D).eventually (Ioi_mem_nhds zero_lt_one)
  have hpos : 0 < L := by
    obtain ⟨t, ht, hA⟩ := ((eventually_horizon (horizon_pos D)).and hnear).exists
    rw [← (hL t ht).1]
    exact mul_pos (Real.sqrt_pos.2 (correctedXi_pos D ht)) hA
  have h (t : ℝ) (ht : t ∈ J) :
      0 < 1 - t * Ω t ∧ ξ t * (1 - t * Ω t) ^ 2 = L ^ 2 := by
    have hroot := Real.sqrt_pos.2 (correctedXi_pos D ht)
    have hm : 0 < Real.sqrt (ξ t) * (1 - t * Ω t) := by rw [(hL t ht).1]; exact hpos
    refine ⟨pos_of_mul_pos_right hm hroot.le, ?_⟩
    rw [← (hL t ht).1, mul_pow, Real.sq_sqrt (correctedXi_pos D ht).le]
  refine ⟨L ^ 2, by positivity, ?_, h⟩
  have hlim := tendsto_const_nhds (x := L ^ 2) |>.div ((tendsto_affine D).pow 2)
    (show (1 : ℝ) ^ 2 ≠ 0 by norm_num)
  simp only [one_pow, div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_horizon (horizon_pos D)] with t ht
  exact (div_eq_iff (pow_ne_zero 2 (h t ht).1.ne')).2 (h t ht).2.symm

private theorem flux_at_one (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f)
    {t : ℝ} (ht : t ∈ J) :
    regularPsi f 1 t = Real.exp (-(t / 2)) *
      (-(ξ t * (1 - t * Ω t)) / 2 - 2 * c * t / 3 - 4 * c / 3) := by
  obtain ⟨L, hL⟩ := regular_polynomial_rigidity D
  have hEq : EqOn (regularPhi f 1)
      (fun u => Real.exp (-(u / 2)) * (1 - u * Ω u - 2 * Ω u)) J := by
    intro u hu
    simpa using ((hL u hu).2 1 zero_lt_one).2
  have hΩ := hasDerivAt_entranceOmega D ht
  have hi : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id t
  have he := ((hi.div_const 2).neg).exp
  have hA := (((hasDerivAt_const t (1 : ℝ)).sub (hi.mul hΩ)).sub (hΩ.const_mul 2))
  have hF := (he.mul hA).hasDerivWithinAt (s := J)
  have hu := uniqueDiffOn_Ioc (0 : ℝ) T t ht
  have hde := (hasDerivAt_regularPhi D zero_lt_one ht).hasDerivWithinAt.derivWithin hu
  have hde' := (hF.congr_of_mem (fun x hx => hEq hx) ht).derivWithin hu
  rw [regularPsi_eq D zero_lt_one ht, ← hde, hde']
  simp only [Pi.neg_apply, Pi.sub_apply, Pi.mul_apply]
  field_simp [(correctedXi_pos D ht).ne']
  ring

private theorem identified_invariant (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f) :
    Tendsto ξ (𝓝[>] 0) (𝓝 (2 / 3)) ∧
      ∀ t ∈ J, 0 < 1 - t * Ω t ∧ ξ t * (1 - t * Ω t) ^ 2 = 2 / 3 := by
  obtain ⟨a, _, ha, hInv⟩ := affine_invariant D
  have he := Real.continuous_exp.continuousAt.tendsto.comp
    ((tendsto_entrance_time.div_const 2).neg)
  have h₁ := (((ha.mul (tendsto_affine D)).neg.div_const 2).sub
    ((tendsto_entrance_time.const_mul (2 * c)).div_const 3)).sub_const (4 * c / 3)
  have hf : Tendsto (regularPsi f 1) (𝓝[>] 0) (𝓝 (-a / 2 - 4 * c / 3)) := by
    have h := he.mul h₁
    simp only [neg_zero, zero_div, Real.exp_zero, mul_zero, mul_one, sub_zero, one_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_horizon (horizon_pos D)] with t ht
    exact (flux_at_one D ht).symm
  have h := tendsto_nhds_unique hf (tendsto_regularPsi D zero_lt_one)
  norm_num at h
  have ha' : a = 2 / 3 := by linarith
  simpa only [ha'] using And.intro ha hInv

/-- The corrected moment ratio has entrance value `2/3`. -/
public theorem tendsto_correctedXi (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f) :
    Tendsto ξ (𝓝[>] 0) (𝓝 (2 / 3)) :=
  (identified_invariant D).1


/-- The Riccati variable at positive time. -/
@[expose] public noncomputable def entranceTheta (f : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  entranceOmega f t / (1 - t * entranceOmega f t)

local notation "Θ" => entranceTheta f
local notation "u" => signedSine c
local notation "v" => signedCos c

/-- The Riccati variable has zero entrance value. -/
public theorem tendsto_entranceTheta (D : EntranceLimitData T₀ cₑ Cₑ ρ f) :
    Tendsto Θ (𝓝[>] 0) (𝓝 0) := by
  change Tendsto (Ω / fun t => 1 - t * Ω t) (𝓝[>] 0) (𝓝 0)
  simpa only [zero_div] using
    (tendsto_entranceOmega D).div (tendsto_affine D) one_ne_zero

/-- The Riccati equation holds through the right endpoint of the common horizon. -/
public theorem hasDerivAt_entranceTheta (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f)
    {t : ℝ} (ht : t ∈ J) : HasDerivAt Θ (c + Θ t ^ 2) t := by
  obtain ⟨hA, hInv⟩ := (identified_invariant D).2 t ht
  have hΩ : HasDerivAt Ω (c * (1 - t * Ω t) ^ 2) t := by
    convert hasDerivAt_entranceOmega D ht using 1
    apply (eq_div_iff (mul_ne_zero (by norm_num) (correctedXi_pos D ht).ne')).2
    linear_combination (3 * c) * hInv
  have h := hΩ.div ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).mul hΩ)) hA.ne'
  change HasDerivAt Θ _ t at h
  convert h using 1
  simp only [entranceTheta, Pi.sub_apply, Pi.mul_apply, id_eq]
  apply (eq_div_iff (pow_ne_zero 2 hA.ne')).2
  rw [add_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hA.ne')]
  ring

private theorem eq_of_derivWithin_of_tendsto {b a : ℝ} (hb : 0 < b)
    {F G g : ℝ → ℝ} (hF : ∀ t ∈ Ioc 0 b, HasDerivWithinAt F (g t) (Ioc 0 b) t)
    (hG : ∀ t ∈ Ioc 0 b, HasDerivWithinAt G (g t) (Ioc 0 b) t)
    (hF₀ : Tendsto F (𝓝[>] 0) (𝓝 a)) (hG₀ : Tendsto G (𝓝[>] 0) (𝓝 a))
    {t : ℝ} (ht : t ∈ Ioc 0 b) : F t = G t := by
  have hconst (r : ℝ) (hr : r ∈ Ioc 0 b) : F r - G r = F t - G t := by
    apply (convex_Ioc 0 b).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := F - G)
    · exact fun x hx => ((hF x hx).sub (hG x hx)).differentiableWithinAt
    · intro x hx
      have hd := ((hF x hx).sub (hG x hx)).hasFDerivWithinAt
      simpa using hd.fderivWithin (uniqueDiffOn_Ioc 0 b x hx)
    · exact hr
    · exact ht
  have hlim : Tendsto (fun r => F r - G r) (𝓝[>] 0) (𝓝 (F t - G t)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_horizon hb] with r hr
    exact (hconst r hr).symm
  exact sub_eq_zero.mp (by simpa using tendsto_nhds_unique hlim (hF₀.sub hG₀))

private theorem continuousOn_theta_update (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f) :
    ContinuousOn (Function.update Θ 0 0) (Icc 0 T) := by
  rw [continuousOn_update_iff, Icc_sdiff_left]
  exact ⟨fun t ht => (hasDerivAt_entranceTheta D ht).continuousAt.continuousWithinAt,
    fun _ => (tendsto_entranceTheta D).mono_left (nhdsWithin_mono _ Ioc_subset_Ioi_self)⟩

/-- With value zero at the entrance, the Riccati variable satisfies its integral equation. -/
public theorem entranceTheta_integral (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ r in 0..t, c + (Function.update Θ 0 0 r) ^ 2) = Function.update Θ 0 0 t := by
  rcases ht.1.eq_or_lt with h | h
  · subst t
    simp
  have hd (r : ℝ) (hr : r ∈ Ioo 0 t) :
      HasDerivAt Θ (c + (Function.update Θ 0 0 r) ^ 2) r := by
    rw [Function.update_of_ne hr.1.ne']
    exact hasDerivAt_entranceTheta D ⟨hr.1, hr.2.le.trans ht.2⟩
  have hc := continuousOn_const (c := c) |>.add ((continuousOn_theta_update D).pow 2)
  have hi : IntervalIntegrable (fun r => c + (Function.update Θ 0 0 r) ^ 2) volume 0 t :=
    (hc.mono (fun _ (hr : _ ∈ Icc (0 : ℝ) t) => ⟨hr.1, hr.2.trans ht.2⟩)).intervalIntegrable_of_Icc h.le
  simpa [Function.update_of_ne h.ne'] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto h hd hi (tendsto_entranceTheta D)
      ((hasDerivAt_entranceTheta D ⟨h, ht.2⟩).continuousAt.continuousWithinAt)

private theorem theta_mul_cos (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f)
    {t : ℝ} (ht : t ∈ J) : Θ t * v t = c * u t := by
  -- Extend the coefficient continuously by clamping time to the common horizon.
  let q : ℝ → ℝ := fun r => Function.update Θ 0 0 (max 0 (min T r))
  have hT := horizon_pos D
  have hq : Continuous q :=
    (continuousOn_theta_update D).comp_continuous (continuous_const.max
      (continuous_const.min continuous_id)) (fun r => ⟨le_max_left _ _,
        max_le hT.le (min_le_left _ _)⟩)
  have hq_eq (r : ℝ) (hr : r ∈ J) : q r = Θ r := by
    simp [q, min_eq_right hr.2, max_eq_right hr.1.le, Function.update_of_ne hr.1.ne']
  let A (r : ℝ) := Real.exp (-(∫ x in 0..r, q x))
  let E (r : ℝ) := Θ r * v r - c * u r
  have hA (r : ℝ) : HasDerivAt A (-q r * A r) r := by
    simpa [A, mul_comm] using (intervalIntegral.integral_hasDerivAt_right
      (hq.intervalIntegrable 0 r) (hq.stronglyMeasurableAtFilter _ _) hq.continuousAt).neg.exp
  have hE (r : ℝ) (hr : r ∈ J) : HasDerivAt E (Θ r * E r) r := by
    convert ((hasDerivAt_entranceTheta D hr).mul (hasDerivAt_signedCos c r)).sub
      ((hasDerivAt_signedSine c r).const_mul c) using 1
    dsimp [E]
    ring
  have hd (r : ℝ) (hr : r ∈ J) : HasDerivAt (fun x => A x * E x) 0 r := by
    convert (hA r).mul (hE r hr) using 1
    rw [hq_eq r hr]
    ring
  have hu₀ := (hasDerivAt_signedSine c 0).continuousAt.continuousWithinAt (s := Ioi 0)
  have hv₀ := (hasDerivAt_signedCos c 0).continuousAt.continuousWithinAt (s := Ioi 0)
  have hE₀ : Tendsto E (𝓝[>] 0) (𝓝 0) := by
    simpa [E, signedSine_zero_at_zero, signedCos_zero_at_zero] using
      ((tendsto_entranceTheta D).mul hv₀).sub (hu₀.const_mul c)
  have h₀ : Tendsto (fun r => A r * E r) (𝓝[>] 0) (𝓝 0) := by
    have hA₀ : Tendsto A (𝓝[>] 0) (𝓝 (A 0)) := (hA 0).continuousAt.continuousWithinAt
    simpa only [mul_zero] using hA₀.mul hE₀
  have h : A t * E t = 0 :=
    eq_of_derivWithin_of_tendsto hT (fun r hr => (hd r hr).hasDerivWithinAt)
      (fun r _ => (hasDerivAt_const r (0 : ℝ)).hasDerivWithinAt) h₀ tendsto_const_nhds ht
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (Real.exp_pos _).ne')

/-- For positive curvature, the common horizon lies strictly before the first cosine zero. -/
public theorem correctedTime_lt_half_pole (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f)
    (hc : 0 < c) : T < Real.pi / (2 * Real.sqrt c) := by
  let r := Real.pi / (2 * Real.sqrt c)
  have hs := Real.sqrt_pos.2 hc
  have hr : 0 < r := div_pos Real.pi_pos (mul_pos two_pos hs)
  by_contra! hT
  have hangle : Real.sqrt c * r = Real.pi / 2 := by
    dsimp [r]
    field_simp
  have he := theta_mul_cos D (t := r) ⟨hr, hT⟩
  rw [signedCos_of_pos hc, signedSine_of_pos hc, hangle, Real.cos_pi_div_two,
    Real.sin_pi_div_two, mul_zero] at he
  exact (mul_pos hc (one_div_pos.mpr hs)).ne' he.symm

/-- The common horizon is admissible for the moments of the identified profile. -/
public theorem entrance_momentAdmissible (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f)
    {t : ℝ} (ht : t ∈ J) : MomentAdmissible c t := by
  refine ⟨ht.1, ?_⟩
  by_cases hc : 0 < c
  · right
    have h := (lt_div_iff₀ (mul_pos two_pos (Real.sqrt_pos.2 hc))).1
      (ht.2.trans_lt (correctedTime_lt_half_pole D hc))
    convert h using 1
    ring
  · exact Or.inl (le_of_not_gt hc)

/-- The signed cosine stays strictly positive, including at zero and at the horizon. -/
public theorem entrance_signedCos_pos (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f)
    {t : ℝ} (ht : t ∈ Icc 0 T) : 0 < v t := by
  rcases ht.1.eq_or_lt with h | h
  · subst t
    simp [signedCos_zero_at_zero]
  · exact signedCos_pos_of_momentAdmissible (entrance_momentAdmissible D ⟨h, ht.2⟩)

/-- Identification of the Riccati solution by the signed sine and cosine. -/
public theorem entranceTheta_eq (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f)
    {t : ℝ} (ht : t ∈ J) : Θ t = c * u t / v t :=
  (eq_div_iff (entrance_signedCos_pos D ⟨ht.1.le, ht.2⟩).ne').2 (theta_mul_cos D ht)


local notation "Dₛ" => (fun t : ℝ => v t + c * t * u t)

private theorem affine_mul_denominator (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f)
    {t : ℝ} (ht : t ∈ J) : (1 - t * Ω t) * Dₛ t = v t := by
  have he := theta_mul_cos D ht
  change Ω t / (1 - t * Ω t) * v t = c * u t at he
  rw [div_mul_eq_mul_div] at he
  have hm := (div_eq_iff ((identified_invariant D).2 t ht).1.ne').1 he
  dsimp
  linear_combination -t * hm

private theorem profile_denominator_pos (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f)
    {t : ℝ} (ht : t ∈ J) : 0 < Dₛ t := by
  have h := entrance_signedCos_pos D ⟨ht.1.le, ht.2⟩
  rw [← affine_mul_denominator D ht] at h
  exact pos_of_mul_pos_right h ((identified_invariant D).2 t ht).1.le

private theorem correctedXi_eq (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f)
    {t : ℝ} (ht : t ∈ J) : ξ t = (2 / 3) * Dₛ t ^ 2 / v t ^ 2 := by
  have hv := (entrance_signedCos_pos D ⟨ht.1.le, ht.2⟩).ne'
  have hd := (profile_denominator_pos D ht).ne'
  have ha := (eq_div_iff hd).2 (affine_mul_denominator D ht)
  have h := (identified_invariant D).2 t ht |>.2
  rw [ha] at h
  field_simp at h ⊢
  linear_combination h

private theorem hasDerivAt_sine_div_cos (c t : ℝ) (hv : signedCos c t ≠ 0) :
    HasDerivAt (fun r => signedSine c r / signedCos c r) (1 / signedCos c t ^ 2) t := by
  convert (hasDerivAt_signedSine c t).div (hasDerivAt_signedCos c t) hv using 1
  rw [show signedCos c t * signedCos c t - signedSine c t * (-c * signedSine c t) =
      signedCos c t ^ 2 + c * signedSine c t ^ 2 by ring,
    signedCos_sq_add_mul_signedSine_sq]

private theorem third_div_second_eq (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f)
    {t : ℝ} (ht : t ∈ J) : P t / K t = (3 / 2) * (u t / Dₛ t) := by
  -- On the horizon this quotient is also K̃/ξ.
  let F (r : ℝ) := P r / K r
  let G (r : ℝ) := (3 / 2) * (u r / Dₛ r)
  have hF (r : ℝ) (hr : r ∈ J) : HasDerivAt F (1 / ξ r) r := by
    have hk := (correctedSecondMoment_pos D hr).ne'
    convert (hasDerivAt_correctedThirdMoment D (mem_entrance D hr)).div
      (hasDerivAt_correctedSecondMoment D (mem_entrance D hr)) hk using 1
    rw [correctedXi, one_div_div]
    ring
  have hG (r : ℝ) (hr : r ∈ J) : HasDerivAt G (1 / ξ r) r := by
    have hv := (entrance_signedCos_pos D ⟨hr.1.le, hr.2⟩).ne'
    have hd : HasDerivAt Dₛ (c * r * v r) r := by
      convert (hasDerivAt_signedCos c r).add
        (((hasDerivAt_id r).const_mul c).mul (hasDerivAt_signedSine c r)) using 1
      · rfl
      · simp only [id_eq]
        ring
    have hD := (profile_denominator_pos D hr).ne'
    convert ((hasDerivAt_signedSine c r).div hd hD).const_mul (3 / 2) using 1
    rw [correctedXi_eq D hr, one_div_div]
    dsimp only
    field_simp
    ring
  have hF₀ : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hlin : Tendsto (fun r : ℝ => (4 * Cₑ / cₑ) * r) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_entrance_time.const_mul (4 * Cₑ / cₑ)
    refine squeeze_zero_norm' ?_ hlin
    · filter_upwards [eventually_horizon (horizon_pos D)] with r hr
      rw [Real.norm_eq_abs, abs_of_pos
        (div_pos (correctedThirdMoment_pos D hr) (correctedSecondMoment_pos D hr))]
      calc
        _ ≤ (2 * Cₑ * r ^ 2) / K r :=
          div_le_div_of_nonneg_right (correctedThirdMoment_mem D hr).2
            (correctedSecondMoment_pos D hr).le
        _ ≤ (2 * Cₑ * r ^ 2) / (cₑ / 2 * r) :=
          div_le_div_of_nonneg_left (by have := D.one_le_Cₑ; positivity) (mul_pos (half_pos D.cₑ_pos) hr.1)
            (correctedSecondMoment_mem D hr).1
        _ = _ := by
          field_simp [D.cₑ_pos.ne', hr.1.ne']
          ring
  have hG₀ : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have hu := (hasDerivAt_signedSine c 0).continuousAt
    have hv := (hasDerivAt_signedCos c 0).continuousAt
    have hd : ContinuousAt Dₛ 0 := hv.add ((continuousAt_id.const_mul c).mul hu)
    have hd₀ : Dₛ 0 ≠ 0 := by simp [signedCos_zero_at_zero]
    have hlim : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) :=
      ((hu.div hd hd₀).const_mul (3 / 2)).continuousWithinAt
    simpa [G, signedSine_zero_at_zero] using hlim
  exact eq_of_derivWithin_of_tendsto (horizon_pos D)
    (fun r hr => (hF r hr).hasDerivWithinAt) (fun r hr => (hG r hr).hasDerivWithinAt)
    hF₀ hG₀ ht

/-- The two corrected moments and the defect are explicit on the common horizon. -/
public theorem identified_corrected_moments (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f)
    {t : ℝ} (ht : t ∈ J) :
    K t = u t * Dₛ t / v t ^ 2 ∧
      P t = 3 * u t ^ 2 / (2 * v t ^ 2) ∧
      defect f t = c * u t ^ 2 / v t ^ 2 := by
  have hv := (entrance_signedCos_pos D ⟨ht.1.le, ht.2⟩).ne'
  have hd := (profile_denominator_pos D ht).ne'
  have hk := (correctedSecondMoment_pos D ht).ne'
  have hp := (correctedThirdMoment_pos D ht).ne'
  have hQ := third_div_second_eq D ht
  have hK : K t = u t * Dₛ t / v t ^ 2 := by
    calc
      K t = ξ t * (P t / K t) := by rw [correctedXi]; field_simp
      _ = _ := by rw [correctedXi_eq D ht, hQ]; field_simp
  have hP : P t = 3 * u t ^ 2 / (2 * v t ^ 2) := by
    rw [← div_mul_cancel₀ (P t) hk, hQ, hK]
    generalize Dₛ t = a at hd ⊢
    field_simp
  refine ⟨hK, hP, ?_⟩
  rw [defect_eq_two_c_div_three_mul_correctedThirdMoment D ht, hP]
  ring

/-- The mass of the entrance density is `2/(u v)` on the common horizon. -/
public theorem identified_entrance_mass (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f)
    {t : ℝ} (ht : t ∈ J) : mass f t = 2 / (u t * v t) := by
  have hv := (entrance_signedCos_pos D ⟨ht.1.le, ht.2⟩).ne'
  have hu := (signedSine_pos_of_momentAdmissible (entrance_momentAdmissible D ht)).ne'
  have h := ((hasDerivAt_sine_div_cos c t hv).pow 2).const_mul (3 / 2)
  have hd := h.hasDerivWithinAt (s := J) |>.congr_of_mem (f₁ := P) (fun r hr => by
    rw [(identified_corrected_moments D hr).2.1]
    simp only [Pi.pow_apply, div_pow]
    ring) ht
  have huniq := uniqueDiffOn_Ioc (0 : ℝ) T t ht
  have hm := (hasDerivAt_correctedThirdMoment D (mem_entrance D ht)).hasDerivWithinAt.derivWithin huniq
  rw [hd.derivWithin huniq, (identified_corrected_moments D ht).2.1] at hm
  have hP : 3 * u t ^ 2 / (2 * v t ^ 2) ≠ 0 := by positivity
  calc
    mass f t = (3 * (u t / v t) * (1 / v t ^ 2)) / (3 * u t ^ 2 / (2 * v t ^ 2)) := by
      apply (eq_div_iff hP).2
      norm_num at hm
      linear_combination -hm
    _ = _ := by field_simp [hu, hv]

private theorem regularPhi_identified (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f)
    {s t : ℝ} (hs : 0 < s) (ht : t ∈ J) :
    regularPhi f s t = Real.exp (-(s * t / 2)) * ((s * v t - 2 * c * u t) / (s * Dₛ t)) := by
  obtain ⟨L, hL⟩ := regular_polynomial_rigidity D
  have hd := (profile_denominator_pos D ht).ne'
  have hA := (eq_div_iff hd).2 (affine_mul_denominator D ht)
  have hΩ : Ω t = c * u t / Dₛ t := by
    have he := theta_mul_cos D ht
    unfold entranceTheta at he
    rw [hA] at he
    exact (eq_div_iff hd).2 (by
      rwa [div_div_eq_mul_div, div_mul_cancel₀ _ (entrance_signedCos_pos D ⟨ht.1.le, ht.2⟩).ne']
        at he)
  rw [((hL t ht).2 s hs).2, hA, hΩ]
  field_simp [hs.ne']

private theorem correctedSecondMoment_mul_regularPhi
    (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f) {s t : ℝ} (hs : 0 < s) (ht : t ∈ J) :
    K t * regularPhi f s t =
      Real.exp (-(s * t / 2)) * u t * (s * v t - 2 * c * u t) / (s * v t ^ 2) := by
  have hv := (entrance_signedCos_pos D ⟨ht.1.le, ht.2⟩).ne'
  have hd := (profile_denominator_pos D ht).ne'
  rw [(identified_corrected_moments D ht).1, regularPhi_identified D hs ht]
  generalize Dₛ t = a at hd ⊢
  field_simp [hs.ne', hv]

private theorem regularGamma_identified (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f)
    {s t : ℝ} (hs : 0 < s) (ht : t ∈ J) :
    regularGamma f s t = Real.exp (-(s * t / 2)) * (1 + s / 2 * (u t / v t)) := by
  let G (r : ℝ) := Real.exp (-(s * r / 2)) * (1 + s / 2 * (u r / v r))
  have hD (r : ℝ) (hr : r ∈ J) :
      HasDerivAt G (-s ^ 2 * K r * regularPhi f s r / 4) r := by
    have hv := (entrance_signedCos_pos D ⟨hr.1.le, hr.2⟩).ne'
    have he := (((hasDerivAt_id r).const_mul s).div_const 2).neg.exp
    have hA := (hasDerivAt_const r (1 : ℝ)).add
      ((hasDerivAt_sine_div_cos c r hv).const_mul (s / 2))
    have h := he.mul hA
    change HasDerivAt G _ r at h
    convert h using 1
    simp only [Pi.neg_apply, Pi.add_apply, id_eq]
    have hInv := signedCos_sq_add_mul_signedSine_sq c r
    have hrecip : 1 / v r ^ 2 = 1 + c * (u r / v r) ^ 2 := by
      field_simp
      linear_combination -hInv
    rw [hrecip, mul_assoc (-s ^ 2) (K r), correctedSecondMoment_mul_regularPhi D hs hr]
    field_simp [hs.ne']
    ring
  have hG₀ : Tendsto G (𝓝[>] 0) (𝓝 1) := by
    have hu := (hasDerivAt_signedSine c 0).continuousAt
    have hv := (hasDerivAt_signedCos c 0).continuousAt
    have he : ContinuousAt (fun r : ℝ => Real.exp (-(s * r / 2))) 0 := by fun_prop
    have h₁ : ContinuousAt (fun _ : ℝ => (1 : ℝ)) 0 := continuousAt_const
    have hA := h₁.add ((hu.div hv (by simp [signedCos_zero_at_zero])).const_mul (s / 2))
    have hG : ContinuousAt G 0 := he.mul hA
    have hlim : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) := hG.continuousWithinAt
    simpa [G, signedCos_zero_at_zero, signedSine_zero_at_zero] using hlim
  exact eq_of_derivWithin_of_tendsto (horizon_pos D)
    (fun r hr => (hasDerivAt_regularGamma_flux D hs hr).hasDerivWithinAt)
    (fun r hr => (hD r hr).hasDerivWithinAt) (tendsto_regularGamma D hs) hG₀ ht

/-- The Laplace transform of the entrance density is explicit for each positive parameter. -/
public theorem identified_entrance_laplace (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f)
    {t : ℝ} (ht : t ∈ J) {s : ℝ} (hs : 0 < s) :
    laplace f t s = 4 / (u t * (s * u t + 2 * v t)) := by
  have hv := entrance_signedCos_pos D ⟨ht.1.le, ht.2⟩
  have hu := signedSine_pos_of_momentAdmissible (entrance_momentAdmissible D ht)
  have hsum : 0 < s * u t + 2 * v t := by positivity
  have hE := (Real.exp_pos (-(s * t / 2))).ne'
  have hΓ : regularGamma f s t ≠ 0 := Real.exp_ne_zero _
  have hK := (correctedSecondMoment_pos D ht).ne'
  have hH : transform f t s = s ^ 2 * K t * regularPhi f s t / (2 * regularGamma f s t) := by
    rw [regularPhi]
    field_simp [hs.ne']
  have hG : regularGamma f s t =
      Real.exp (-(s * t / 2)) * (s * u t + 2 * v t) / (2 * v t) := by
    rw [regularGamma_identified D hs ht]
    field_simp [hv.ne']
    ring
  have hH' : transform f t s = s * u t * (s * v t - 2 * c * u t) /
      (v t * (s * u t + 2 * v t)) := by
    rw [hH, mul_assoc (s ^ 2) (K t), correctedSecondMoment_mul_regularPhi D hs ht, hG]
    field_simp [hv.ne', hs.ne', hsum.ne']
  have hInv := signedCos_sq_add_mul_signedSine_sq c t
  calc
    laplace f t s = transform f t s + mass f t - s := by unfold transform; ring
    _ = _ := by
      rw [hH', identified_entrance_mass D ht]
      field_simp [hu.ne', hv.ne', hsum.ne']
      linear_combination -2 * s * u t * hInv

/-- The exponential profile has the same closed-form Laplace transform. -/
public theorem profile_laplace_eq {t s : ℝ} (ht : MomentAdmissible c t) (hs : 0 < s) :
    laplace (profile c) t s = 4 / (u t * (s * u t + 2 * v t)) := by
  have hu := signedSine_pos_of_momentAdmissible ht
  have hv := signedCos_pos_of_momentAdmissible ht
  have hsum : 0 < s * u t + 2 * v t := by positivity
  let a := s + 2 * (v t / u t)
  have ha : 0 < a := by dsimp [a]; positivity
  have hi := integral_pow_mul_exp_neg_mul ha 0
  simp only [pow_zero, one_mul, zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, mul_one] at hi
  unfold laplace
  simp_rw [profile_eq, show ∀ x : ℝ,
    Real.exp (-s * x) * (4 / u t ^ 2 * Real.exp (-2 * (v t / u t) * x)) =
      4 / u t ^ 2 * Real.exp (-a * x) by
    intro x
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    dsimp [a]
    ring]
  have hrate : a = (s * u t + 2 * v t) / u t := by
    dsimp [a]
    field_simp [hu.ne']
  rw [integral_const_mul, hi, hrate]
  field_simp [hu.ne', hsum.ne']

/-- Equality of the positive-parameter Laplace integrals on the common horizon. -/
public theorem entrance_laplace_eq_profile (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f) :
    ∀ t ∈ J, ∀ s > 0,
      (∫ x in Ioi (0 : ℝ), Real.exp (-s * x) * f t x) =
        ∫ x in Ioi (0 : ℝ), Real.exp (-s * x) * profile c t x := by
  intro t ht s hs
  exact (identified_entrance_laplace D ht hs).trans
    (profile_laplace_eq (entrance_momentAdmissible D ht) hs).symm

/-- Both densities satisfy the fixed-time hypotheses for Laplace uniqueness. -/
public theorem entrance_laplace_density_facts
    (D : EntranceLimitData T₀ cₑ Cₑ (2 * c / 3) f) {t : ℝ} (ht : t ∈ J) :
    (ContinuousOn (f t) (Ici 0) ∧ (∀ x ∈ Ici 0, 0 ≤ f t x) ∧ IntegrableOn (f t) (Ici 0)) ∧
      (ContinuousOn (profile c t) (Ici 0) ∧ (∀ x ∈ Ici 0, 0 ≤ profile c t x) ∧
        IntegrableOn (profile c t) (Ici 0)) := by
  have ht₀ := mem_entrance D ht
  have ha := entrance_momentAdmissible D ht
  refine ⟨⟨?_, fun x hx => D.nonneg t ht₀ x hx, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact D.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨ht₀, hx⟩)
  · exact (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      (by simpa using D.integrableOn_moment t ht₀ 0 (by decide))
  · rw [show profile c t = _ from funext (profile_eq c t)]
    fun_prop
  · exact fun x _ => (profile_pos_of_admissible (admissible_of_momentAdmissible ha) x).le
  · exact (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      (by simpa using integrableOn_pow_mul_profile_of_momentAdmissible ha 0)

end DerridaRetaux.Entrance
