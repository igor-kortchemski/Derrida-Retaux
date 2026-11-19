module

public import DerridaRetaux.Window.ShortLimit
public import DerridaRetaux.FreeEnergy.Geometric
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Continuation of the signed entrance profile -/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped ENNReal

namespace DerridaRetaux

noncomputable section

private theorem admissible_of_le {c t u : ℝ} (h : Admissible c u)
    (ht : 0 < t) (htu : t ≤ u) : Admissible c t :=
  ⟨ht, h.2.imp id (fun hu => (mul_le_mul_of_nonneg_left htu (Real.sqrt_nonneg _)).trans_lt hu)⟩

private theorem signedSine_add_time (c t s : ℝ) :
    signedSine c (t + s) =
      signedSine c t * signedCos c s + signedCos c t * signedSine c s := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · simp only [signedSine_of_neg hc, signedCos_of_neg hc, mul_add, Real.sinh_add]
    ring
  · simp [signedSine_zero, signedCos_zero]
  · simp only [signedSine_of_pos hc, signedCos_of_pos hc, mul_add, Real.sin_add]
    ring

private theorem signedCos_add_time (c t s : ℝ) :
    signedCos c (t + s) =
      signedCos c t * signedCos c s - c * signedSine c t * signedSine c s := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hs : 0 < Real.sqrt (-c) := Real.sqrt_pos.2 (neg_pos.2 hc)
    simp only [signedSine_of_neg hc, signedCos_of_neg hc, mul_add, Real.cosh_add]
    field_simp
    rw [Real.sq_sqrt (neg_nonneg.mpr hc.le)]
    ring
  · simp [signedCos_zero]
  · have hs : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
    simp only [signedSine_of_pos hc, signedCos_of_pos hc, mul_add, Real.cos_add]
    field_simp
    rw [Real.sq_sqrt hc.le]
    ring

private theorem sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem signedSine_rescale (c s : ℝ) :
    signedSine (4 * c) (s / 2) = signedSine c s / 2 := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hs : Real.sqrt (-(4 * c)) = 2 * Real.sqrt (-c) := by
      rw [show -(4 * c) = 4 * (-c) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      rw [sqrt_four]
    rw [signedSine_of_neg (by linarith : 4 * c < 0), signedSine_of_neg hc, hs,
      show 2 * Real.sqrt (-c) * (s / 2) = Real.sqrt (-c) * s by ring]
    ring
  · simp [signedSine_zero]
  · have hs : Real.sqrt (4 * c) = 2 * Real.sqrt c := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      rw [sqrt_four]
    rw [signedSine_of_pos (by linarith : 0 < 4 * c), signedSine_of_pos hc, hs,
      show 2 * Real.sqrt c * (s / 2) = Real.sqrt c * s by ring]
    ring

private theorem signedCos_rescale (c s : ℝ) :
    signedCos (4 * c) (s / 2) = signedCos c s := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [signedCos_of_neg (by linarith : 4 * c < 0), signedCos_of_neg hc,
      show -(4 * c) = 4 * (-c) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    congr 1
    rw [sqrt_four]
    ring
  · simp [signedCos_zero]
  · rw [signedCos_of_pos (by linarith : 0 < 4 * c), signedCos_of_pos hc,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    congr 1
    rw [sqrt_four]
    ring

/-- Restarting the geometric parameter flow at a signed profile shifts its time origin. -/
theorem geometric_restart_reference {c r s : ℝ} (hr : Admissible c r)
    (hs : Admissible c (r + s)) :
    let a := 4 / signedSine c r ^ 2
    let b := -2 * (signedCos c r / signedSine c r)
    geometricV a b s = signedSine c (r + s) / signedSine c r ∧
    geometricA a b s = 4 / signedSine c (r + s) ^ 2 ∧
    geometricB a b s = -2 * (signedCos c (r + s) / signedSine c (r + s)) := by
  let u := signedSine c r
  let v := signedCos c r
  let a := 4 / u ^ 2
  let b := -2 * (v / u)
  have hu : 0 < u := signedSine_pos_of_admissible hr
  have hw := signedSine_pos_of_admissible hs
  have hab : a - b ^ 2 = 4 * c := by
    dsimp [a, b]
    field_simp
    have hinv : v ^ 2 + c * u ^ 2 = 1 := signedCos_sq_add_mul_signedSine_sq c r
    linear_combination -4 * hinv
  have hV : geometricV a b s = signedSine c (r + s) / u := by
    rw [geometricV, hab, signedSine_rescale, signedCos_rescale, signedSine_add_time]
    dsimp only [b, u, v]
    field_simp [show signedSine c r ≠ 0 from hu.ne']
    ring
  have hV' : geometricVPrime a b s = signedCos c (r + s) / u := by
    rw [geometricVPrime, hab, signedSine_rescale, signedCos_rescale, signedCos_add_time]
    dsimp [b, u, v]
    field_simp [show signedSine c r ≠ 0 from hu.ne']
    ring
  change geometricV a b s = _ ∧ geometricA a b s = _ ∧ geometricB a b s = _
  refine ⟨hV, ?_, ?_⟩
  · rw [geometricA, hV]
    dsimp [a]
    field_simp
  · rw [geometricB, hV, hV']
    field_simp

private theorem tendsto_profile_eval {ι : Type*} {l : Filter ι} {C T X : ι → ℝ}
    {c t x : ℝ} (hC : Tendsto C l (𝓝 c)) (hT : Tendsto T l (𝓝 t))
    (hX : Tendsto X l (𝓝 x)) (ht : Admissible c t) :
    Tendsto (fun i => profile (C i) (T i) (X i)) l (𝓝 (profile c t x)) := by
  have hu := continuous_signedSine.continuousAt.tendsto.comp (hC.prodMk_nhds hT)
  have hv := continuous_signedCos.continuousAt.tendsto.comp (hC.prodMk_nhds hT)
  have hne := (signedSine_pos_of_admissible ht).ne'
  simp only [profile_eq]
  exact (tendsto_const_nhds.div (hu.pow 2) (pow_ne_zero _ hne)).mul
    (Real.continuous_exp.continuousAt.tendsto.comp
      ((tendsto_const_nhds.mul (hv.div hu hne)).mul hX))

private theorem continuous_geometricV :
    Continuous (fun q : ℝ × ℝ × ℝ => geometricV q.1 q.2.1 q.2.2) := by
  let f : ℝ × ℝ × ℝ → ℝ × ℝ := fun q => (q.1 - q.2.1 ^ 2, q.2.2 / 2)
  have hf : Continuous f := (continuous_fst.sub (continuous_fst.comp continuous_snd |>.pow 2)).prodMk
    ((continuous_snd.comp continuous_snd).div_const 2)
  exact (continuous_signedCos.comp hf).sub
    ((continuous_fst.comp continuous_snd).mul (continuous_signedSine.comp hf))

private theorem continuousAt_geometric_profile {a b s x : ℝ} (hv : geometricV a b s ≠ 0) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ =>
      geometricA q.1 q.2.1 q.2.2.1 * Real.exp (geometricB q.1 q.2.1 q.2.2.1 * q.2.2.2))
      (a, b, s, x) := by
  let f : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => (q.1, q.2.1, q.2.2.1)
  have hf : Continuous f := by fun_prop
  have hV := (continuous_geometricV.comp hf).continuousAt (x := (a, b, s, x))
  let g : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ := fun q => (q.1 - q.2.1 ^ 2, q.2.2.1 / 2)
  have hg : Continuous g := by fun_prop
  have hP : Continuous (fun q : ℝ × ℝ × ℝ × ℝ => geometricVPrime q.1 q.2.1 q.2.2.1) :=
    (continuous_neg.comp ((continuous_fst.comp hg).div_const 2) |>.mul
      (continuous_signedSine.comp hg)).sub
        (((continuous_fst.comp continuous_snd).div_const 2).mul (continuous_signedCos.comp hg))
  exact (continuous_fst.continuousAt.div (hV.pow 2) (pow_ne_zero _ hv)).mul
    (Real.continuous_exp.continuousAt.comp
      (((continuousAt_const.mul hP.continuousAt).div hV hv).mul
        (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt))

private theorem geometricV_pos_perturbation {a b T : ℝ}
    (h : ∀ s ∈ Icc 0 T, 0 < geometricV a b s) :
    ∀ᶠ a' in 𝓝 a, ∀ s ∈ Icc 0 T, 0 < geometricV a' b s := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro s hs
  have hc : Continuous (fun q : ℝ × ℝ => geometricV q.1 b q.2) :=
    continuous_geometricV.comp (show Continuous (fun q : ℝ × ℝ => (q.1, b, q.2)) by fun_prop)
  exact hc.continuousAt.tendsto.eventually (lt_mem_nhds (h s hs))

private theorem parameter_eventually_mem {ι : Type*} {l : Filter ι}
    {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    {N ℓ : ι → ℝ} {lam : ℝ} (hN : Tendsto N l atTop) (hℓ : Tendsto ℓ l (𝓝 lam)) :
    ∀ᶠ i in l, criticalParameter m Y + ℓ i / N i ^ 2 ∈ Icc (0 : ℝ) 1 := by
  have hz := (tendsto_inv_atTop_zero.comp hN).pow 2
  have hp := (hℓ.mul hz).const_add (criticalParameter m Y)
  simp only [Function.comp_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero] at hp
  exact (hp.eventually (Ioo_mem_nhds (criticalParameter_pos h) h.criticalParameter_lt_one)).mono
    fun i hi => Ioo_subset_Icc_self (by simpa only [mem_Ioo, div_eq_mul_inv, inv_pow] using hi)

private theorem realPGF_eq_zero_add_tilted {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    ((m : ℝ) - 1) * realPGF (law m Y p n) m =
      ((m : ℝ) - 1) * prob m Y p n 0 + tiltedMoment m Y p n 0 := by
  rw [realPGF_law, pgf, (summable_pgf h hp.1 hp.2 (Nat.cast_nonneg _) le_rfl n).tsum_eq_zero_add]
  simp only [pow_zero, one_mul, mul_add, tiltedMoment, ← tsum_mul_left, coeff]
  congr 1
  congr 1
  funext k
  ring

private theorem windowLatticeMoment_eq {m : ℕ} {Y : PMF ℕ} {N ℓ t : ℝ}
    (hN : N ≠ 0) (j : ℕ) :
    windowLatticeMoment m Y N ℓ j t =
      N ^ ((1 : ℤ) - j) * tiltedMoment m Y
        (criticalParameter m Y + ℓ / N ^ 2) ⌊N * t⌋₊ j := by
  rw [windowLatticeMoment, tiltedMoment, zpow_sub₀ hN, zpow_one, zpow_natCast]
  simp only [div_eq_mul_inv]
  rw [← tsum_mul_left, ← tsum_mul_left]
  congr 1
  funext k
  ring

/-- The restart coefficients converge on every bounded range of right endpoints.
The same short-window input bounds the tilted PGF at the restart. -/
theorem entrance_restart_profile {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) {N ℓ : ι → ℝ} {lam Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hN : Tendsto N l atTop) (hℓ : Tendsto ℓ l (𝓝 lam))
    (hBound : ∀ᶠ i in l, |ℓ i| ≤ Λ)
    {r : ℝ} (hr : 0 < r) (hrT : r ≤ shortLimitTime h hΛ) :
    let c := kappa m Y ^ 2 * lam
    let p := fun i => criticalParameter m Y + ℓ i / N i ^ 2
    let μ := fun i => law m Y (p i) ⌊N i * r⌋₊
    (∀ L ≥ 0, ∀ ε > 0, ∀ᶠ i in l, ∀ k : ℕ, 1 ≤ k → (k : ℝ) / N i ≤ L →
      |N i ^ 2 * tiltedCoeff m (μ i) k - profile c r ((k : ℝ) / N i)| < ε) ∧
    (∀ᶠ i in l, Summable (pmfMeanTerm (μ i)) ∧
      extPGF (μ i) (ENNReal.ofReal m) ≠ ∞ ∧ realPGF (μ i) m ≤ 2) := by
  let p := fun i => criticalParameter m Y + ℓ i / N i ^ 2
  let n := fun i => ⌊N i * r⌋₊
  let μ := fun i => law m Y (p i) (n i)
  obtain ⟨_, _, _, _, hShort⟩ := short_signed_local_limit h hΛ
  obtain ⟨hS, hLat⟩ := hShort N ℓ lam hN hℓ hBound
  refine ⟨?_, ?_⟩
  · intro L hL ε hε
    filter_upwards [hLat r r L hr le_rfl hrT hL ε hε,
      hN.eventually (eventually_gt_atTop (0 : ℝ))] with i hi hNi
    intro k hk hkL
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hj : (j : ℝ) / N i ≤ L :=
      (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hNi.le).trans hkL
    simpa only [tiltedCoeff, posMass, Nat.succ_ne_zero, ite_false, coeff, prob,
      Nat.succ_eq_add_one] using (hi r ⟨le_rfl, le_rfl⟩ j hj).2
  · have hm : (1 : ℝ) < m := by exact_mod_cast (show 1 < m from h.two_le)
    have hβ : 0 < (m : ℝ) - 1 := sub_pos.mpr hm
    have hM := (hS.2 r r hr le_rfl hrT 0 (by omega)).2.tendsto_at
      (show r ∈ Icc r r from ⟨le_rfl, le_rfl⟩)
    have hM0 : Tendsto (fun i => tiltedMoment m Y (p i) (n i) 0) l (𝓝 0) := by
      have hz := hM.mul (tendsto_inv_atTop_zero.comp hN)
      rw [mul_zero] at hz
      refine hz.congr' ?_
      filter_upwards [hN.eventually (eventually_gt_atTop (0 : ℝ))] with i hi
      rw [windowLatticeMoment_eq (ne_of_gt hi), show ((1 : ℤ) - (0 : ℕ)) = 1 by norm_num,
        zpow_one]
      change N i * tiltedMoment m Y (p i) (n i) 0 * (N i)⁻¹ = _
      field_simp
    filter_upwards [parameter_eventually_mem h hN hℓ, hM0.eventually (gt_mem_nhds hβ)]
      with i hi hMi
    have hfin := (summable_realPGF_iff (μ i) (Nat.cast_nonneg m)).mp
      (summable_pgf h hi.1 hi.2 (Nat.cast_nonneg m) le_rfl (n i))
    refine ⟨summable_mean h hi.1 hi.2 (n i), hfin, ?_⟩
    have heq := realPGF_eq_zero_add_tilted h hi (n i)
    have hprob : prob m Y (p i) (n i) 0 ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one (μ i) 0)
    change ((m : ℝ) - 1) * realPGF (μ i) m =
      ((m : ℝ) - 1) * prob m Y (p i) (n i) 0 + tiltedMoment m Y (p i) (n i) 0 at heq
    change realPGF (μ i) m ≤ 2
    apply le_of_mul_le_mul_left _ hβ
    linarith only [heq, hMi, mul_le_mul_of_nonneg_left hprob hβ.le]

/-- The tilted PGF at the restart has logarithm `o(N)`. -/
theorem entrance_restart_log_pgf {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) {N ℓ : ι → ℝ} {lam Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hN : Tendsto N l atTop) (hℓ : Tendsto ℓ l (𝓝 lam))
    (hBound : ∀ᶠ i in l, |ℓ i| ≤ Λ)
    {r : ℝ} (hr : 0 < r) (hrT : r ≤ shortLimitTime h hΛ) :
    Tendsto (fun i => Real.log (g m Y (criticalParameter m Y + ℓ i / N i ^ 2) ⌊N i * r⌋₊) /
      N i) l (𝓝 0) := by
  have hUpper := (entrance_restart_profile h hΛ hN hℓ hBound hr hrT).2
  have hLim := (tendsto_inv_atTop_zero.comp hN).const_mul (Real.log 2)
  rw [mul_zero] at hLim
  apply squeeze_zero' ?_ ?_ hLim
  · filter_upwards [parameter_eventually_mem h hN hℓ,
      hN.eventually (eventually_ge_atTop (0 : ℝ))] with i hp hi
    exact div_nonneg (Real.log_nonneg (one_le_g h hp.1 hp.2 _)) hi
  · filter_upwards [parameter_eventually_mem h hN hℓ,
      hN.eventually (eventually_ge_atTop (0 : ℝ)), hUpper] with i hp hi hUi
    change _ ≤ Real.log 2 * (N i)⁻¹
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (Real.log_le_log (zero_lt_one.trans_le (one_le_g h hp.1 hp.2 _))
      hUi.2.2) hi

private theorem truncatedLaw_apply_of_pos (μ : PMF ℕ) (u : ℝ) {k : ℕ} (hk : k ≠ 0) :
    truncatedLaw μ u k = if (k : ℝ) ≤ u then μ k else 0 := by
  rw [truncatedLaw, PMF.map_apply, tsum_eq_single k]
  · by_cases h : (k : ℝ) ≤ u <;> simp [truncateToZero, h, hk]
  · intro j hj
    by_cases h : (j : ℝ) ≤ u <;> simp [truncateToZero, h, hk, Ne.symm hj]

private theorem restart_truncated_envelopes {ι : Type*} {l : Filter ι}
    {m : ℕ} {N : ι → ℝ} {μ : ι → PMF ℕ} {c r L δ : ℝ}
    (hN : Tendsto N l atTop) (_hL : 0 ≤ L) (hδ : 0 < δ)
    (hApprox : ∀ ε > 0, ∀ᶠ i in l, ∀ k : ℕ, 1 ≤ k → (k : ℝ) / N i ≤ L →
      |N i ^ 2 * tiltedCoeff m (μ i) k - profile c r ((k : ℝ) / N i)| < ε) :
    let a := 4 / signedSine c r ^ 2
    let b := -2 * (signedCos c r / signedSine c r)
    ∀ᶠ i in l,
      (∀ k : ℕ, 1 ≤ k → N i ^ 2 * tiltedCoeff m (truncatedLaw (μ i) (L * N i)) k ≤
        (a + δ) * Real.exp (b * (k / N i))) ∧
      (∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ L * N i →
        (a - δ) * Real.exp (b * (k / N i)) ≤
          N i ^ 2 * tiltedCoeff m (truncatedLaw (μ i) (L * N i)) k) := by
  dsimp only
  let a := 4 / signedSine c r ^ 2
  let b := -2 * (signedCos c r / signedSine c r)
  filter_upwards [hN.eventually (eventually_gt_atTop (0 : ℝ)),
    hApprox (δ * Real.exp (-|b| * L)) (by positivity)] with i hi hAp
  have hLocal (k : ℕ) (hk : 1 ≤ k) (hkL : (k : ℝ) ≤ L * N i) :
      |N i ^ 2 * tiltedCoeff m (truncatedLaw (μ i) (L * N i)) k -
          a * Real.exp (b * (k / N i))| ≤ δ * Real.exp (b * (k / N i)) := by
    have hk' : k ≠ 0 := by omega
    have hx : (k : ℝ) / N i ≤ L := (div_le_iff₀ hi).2 hkL
    have he := hAp k hk hx
    have he' : |N i ^ 2 * tiltedCoeff m (truncatedLaw (μ i) (L * N i)) k -
        a * Real.exp (b * (k / N i))| < δ * Real.exp (-|b| * L) := by
      rw [show tiltedCoeff m (truncatedLaw (μ i) (L * N i)) k =
        tiltedCoeff m (μ i) k by simp [tiltedCoeff, posMass, hk', truncatedLaw_apply_of_pos _ _ hk', hkL]]
      simpa only [profile_eq, a, b] using he
    refine he'.le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hδ.le)
    have hx0 : 0 ≤ (k : ℝ) / N i := by positivity
    calc
      -|b| * L ≤ -|b| * ((k : ℝ) / N i) :=
        mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr (abs_nonneg b))
      _ ≤ b * ((k : ℝ) / N i) := mul_le_mul_of_nonneg_right (neg_abs_le b) hx0
  constructor
  · intro k hk
    change _ ≤ (a + δ) * _
    by_cases hkL : (k : ℝ) ≤ L * N i
    · have h := (abs_le.mp (hLocal k hk hkL)).2
      rw [add_mul]
      linarith
    · have hk' : k ≠ 0 := by omega
      simp only [tiltedCoeff, posMass, hk', ite_false, truncatedLaw_apply_of_pos _ _ hk', hkL,
        ENNReal.toReal_zero, mul_zero]
      exact mul_nonneg (add_nonneg (by dsimp [a]; positivity) hδ.le) (Real.exp_nonneg _)
  · intro k hk hkL
    change (a - δ) * _ ≤ _
    have h := (abs_le.mp (hLocal k hk hkL)).1
    rw [sub_mul]
    linarith

private def geometricProfile (a b s x : ℝ) : ℝ :=
  geometricA a b s * Real.exp (geometricB a b s * x)

private theorem geometric_restart_profile_eq {c r s : ℝ}
    (hr : Admissible c r) (hs : Admissible c (r + s)) (x : ℝ) :
    geometricProfile (4 / signedSine c r ^ 2) (-2 * (signedCos c r / signedSine c r)) s x =
      profile c (r + s) x := by
  have h := geometric_restart_reference hr hs
  dsimp only at h
  rw [geometricProfile, h.2.1, h.2.2, profile_eq]

/-- The cone limit for a truncated restart, along moving generations and lattice sites. -/
theorem squeeze_restarted_cone {ι : Type*} {l : Filter ι}
    {m : ℕ} (hm : 2 ≤ m) {N : ι → ℝ} {μ : ι → PMF ℕ}
    {n k : ι → ℕ} {c r T L s x : ℝ}
    (hN : Tendsto N l atTop) (hr : Admissible c r) (hT : Admissible c (r + T))
    (hs : s ∈ Icc 0 T) (hL : 0 ≤ L)
    (hn : Tendsto (fun i => (n i : ℝ) / N i) l (𝓝 s))
    (hk : Tendsto (fun i => (k i : ℝ) / N i) l (𝓝 x))
    (hCone : ∀ᶠ i in l, (n i : ℝ) / N i ≤ T ∧ 1 ≤ k i ∧ (k i : ℝ) + n i ≤ L * N i)
    (hApprox : ∀ ε > 0, ∀ᶠ i in l, ∀ j : ℕ, 1 ≤ j → (j : ℝ) / N i ≤ L →
      |N i ^ 2 * tiltedCoeff m (μ i) j - profile c r ((j : ℝ) / N i)| < ε) :
    Tendsto (fun i => N i ^ 2 * iteratedCoeff m (truncatedLaw (μ i) (L * N i)) (n i) (k i))
      l (𝓝 (profile c (r + s) x)) := by
  let a := 4 / signedSine c r ^ 2
  let b := -2 * (signedCos c r / signedSine c r)
  have ha : 0 < a := div_pos (by norm_num) (sq_pos_of_pos (signedSine_pos_of_admissible hr))
  have ht (u : ℝ) (hu : u ∈ Icc 0 T) : Admissible c (r + u) :=
    admissible_of_le hT (by linarith [hr.1, hu.1]) (by linarith [hu.2])
  have hv (u : ℝ) (hu : u ∈ Icc 0 T) : 0 < geometricV a b u := by
    have h := (geometric_restart_reference hr (ht u hu)).1
    change geometricV a b u = _ at h
    rw [h]
    exact div_pos (signedSine_pos_of_admissible (ht u hu)) (signedSine_pos_of_admissible hr)
  have href : geometricProfile a b s x = profile c (r + s) x :=
    geometric_restart_profile_eq hr (ht s hs) x
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont : ContinuousAt (fun a' => geometricProfile a' b s x) a := by
    have hG := continuousAt_geometric_profile (a := a) (b := b) (s := s) (x := x) (hv s hs).ne'
    have hA := (show Continuous (fun a' : ℝ => (a', b, s, x)) by fun_prop).continuousAt (x := a)
    exact hG.tendsto.comp hA.tendsto
  obtain ⟨η, hη, hNear⟩ := Metric.eventually_nhds_iff.mp
    ((geometricV_pos_perturbation hv).and (hcont.tendsto.eventually
      (Metric.ball_mem_nhds (geometricProfile a b s x) (show 0 < ε / 3 by positivity))))
  let δ := min a η / 2
  have hδ : 0 < δ := half_pos (lt_min ha hη)
  have hδa : δ < a := (half_lt_self (lt_min ha hη)).trans_le (min_le_left _ _)
  have hδη : δ < η := (half_lt_self (lt_min ha hη)).trans_le (min_le_right _ _)
  have hMinus := hNear (y := a - δ) (by
    rw [Real.dist_eq, show a - δ - a = -δ by ring, abs_neg, abs_of_pos hδ]
    exact hδη)
  have hPlus := hNear (y := a + δ) (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
    exact hδη)
  obtain ⟨R₀, Ql, Qu, _, _, _, _, _, _, _, _, _, hBarrier⟩ :=
    geometric_cone_sandwich hm (sub_pos.mpr hδa) (add_pos ha hδ) hL (hs.1.trans hs.2)
      hMinus.1 hPlus.1
  have hValue (a' : ℝ) (hV : geometricV a' b s ≠ 0) :
      Tendsto (fun i => geometricProfile a' b ((n i : ℝ) / N i) ((k i : ℝ) / N i))
        l (𝓝 (geometricProfile a' b s x)) :=
    (continuousAt_geometric_profile (x := x) hV).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (hn.prodMk_nhds hk)))
  have hLow : Tendsto (fun i => geometricProfile (a - δ) b ((n i : ℝ) / N i)
      ((k i : ℝ) / N i) - Ql / N i) l (𝓝 (geometricProfile (a - δ) b s x)) := by
    have h := (hValue (a - δ) (hMinus.1 _ hs).ne').sub
      ((tendsto_inv_atTop_zero.comp hN).const_mul Ql)
    simpa only [Function.comp_apply, mul_zero, sub_zero, div_eq_mul_inv] using h
  have hHigh : Tendsto (fun i => geometricProfile (a + δ) b ((n i : ℝ) / N i)
      ((k i : ℝ) / N i) + Qu / N i) l (𝓝 (geometricProfile (a + δ) b s x)) := by
    have h := (hValue (a + δ) (hPlus.1 _ hs).ne').add
      ((tendsto_inv_atTop_zero.comp hN).const_mul Qu)
    simpa only [Function.comp_apply, mul_zero, add_zero, div_eq_mul_inv] using h
  filter_upwards [hN.eventually (eventually_ge_atTop R₀), hCone,
    restart_truncated_envelopes hN hL hδ hApprox,
    hLow.eventually (Metric.ball_mem_nhds _ (show 0 < ε / 3 by positivity)),
    hHigh.eventually (Metric.ball_mem_nhds _ (show 0 < ε / 3 by positivity))]
      with i hi hci hEnv hLo hHi
  obtain ⟨hLower, hUpper⟩ :=
    (hBarrier _ hi _ hEnv.1 hEnv.2 _ hci.1).2.2.2.1 _ hci.2.1 hci.2.2
  change geometricProfile (a - δ) b _ _ - Ql / N i ≤ _ at hLower
  change _ ≤ geometricProfile (a + δ) b _ _ + Qu / N i at hUpper
  rw [Real.dist_eq, abs_lt] at hLo hHi
  have hmClose := hMinus.2
  have hpClose := hPlus.2
  rw [Real.dist_eq, abs_lt] at hmClose hpClose
  rw [Real.dist_eq, abs_lt, ← href]
  exact ⟨by linarith [hLo.1, hmClose.1], by linarith [hHi.2, hpClose.2]⟩

private theorem atom_sub_le_pmfTV (μ ν : PMF ℕ) (k : ℕ) :
    |(μ k).toReal - (ν k).toReal| ≤ pmfTV μ ν := by
  have hb : BddAbove (Set.range fun s : Set ℕ => |μ.toMeasure.real s - ν.toMeasure.real s|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact abs_sub_le_iff.mpr
      ⟨by linarith [measureReal_le_one (μ := μ.toMeasure) (s := s),
          measureReal_nonneg (μ := ν.toMeasure) (s := s)],
        by linarith [measureReal_le_one (μ := ν.toMeasure) (s := s),
          measureReal_nonneg (μ := μ.toMeasure) (s := s)]⟩
  have h := le_csSup hb (mem_range_self ({k} : Set ℕ))
  unfold pmfTV
  simpa only [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)] using h

private theorem truncationRemainder_le_realPGF {m : ℕ} (hm : 2 ≤ m) {μ : PMF ℕ}
    (hμ : Summable (pmfMeanTerm μ)) (hfin : extPGF μ (ENNReal.ofReal m) ≠ ∞)
    {v : ℝ} (hv : 2 ≤ v) :
    truncationRemainder μ v ≤ v * (m : ℝ) ^ (-v) * realPGF μ m := by
  have h := ENNReal.toReal_mono (by finiteness : ENNReal.ofReal (v * (m : ℝ) ^ (-v)) *
    extPGF μ (ENNReal.ofReal m) ≠ ∞) (extTruncationRemainder_le hm μ hv)
  rw [extTruncationRemainder_toReal hμ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),
    extPGF_toReal μ (Nat.cast_nonneg _) hfin] at h
  exact h

private theorem restart_truncation_error {ι : Type*} {l : Filter ι}
    {m : ℕ} (hm : 2 ≤ m) {N : ι → ℝ} {μ : ι → PMF ℕ} {n k : ι → ℕ}
    {L d : ℝ} (hL : 0 < L) (hd : 0 < d) (hN : Tendsto N l atTop)
    (hμ : ∀ᶠ i in l, Summable (pmfMeanTerm (μ i)) ∧
      extPGF (μ i) (ENNReal.ofReal m) ≠ ∞ ∧ realPGF (μ i) m ≤ 2)
    (hGap : ∀ᶠ i in l, (k i : ℝ) + n i ≤ (L - d) * N i) :
    Tendsto (fun i => N i ^ 2 * (m : ℝ) ^ k i *
      ((m : ℝ) ^ n i * truncationRemainder (μ i) (L * N i))) l (𝓝 0) := by
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m from hm)
  have hm0 : (0 : ℝ) < m := zero_lt_one.trans hm1
  have hLim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3
    (d * Real.log m) (mul_pos hd (Real.log_pos hm1))).comp hN).const_mul (2 * L)
  rw [mul_zero] at hLim
  refine squeeze_zero' ?_ ?_ hLim
  · exact Eventually.of_forall fun i => mul_nonneg (by positivity)
      (mul_nonneg (by positivity) (truncationRemainder_nonneg _ _))
  · filter_upwards [hN.eventually (eventually_ge_atTop (2 / L)), hμ, hGap] with i hi hiμ hiGap
    have hcut : 2 ≤ L * N i := by linarith [(div_le_iff₀ hL).mp hi]
    have hNi : 0 < N i := (div_pos zero_lt_two hL).trans_le hi
    have htail := truncationRemainder_le_realPGF hm hiμ.1 hiμ.2.1 hcut
    have hBound : truncationRemainder (μ i) (L * N i) ≤
        L * N i * (m : ℝ) ^ (-(L * N i)) * 2 :=
      htail.trans (mul_le_mul_of_nonneg_left hiμ.2.2 (by positivity))
    change _ ≤ 2 * L * (N i ^ (3 : ℝ) *
      Real.exp (-(d * Real.log m) * N i))
    calc
      _ ≤ N i ^ 2 * (m : ℝ) ^ k i *
          ((m : ℝ) ^ n i * (L * N i * (m : ℝ) ^ (-(L * N i)) * 2)) := by gcongr
      _ = 2 * L * N i ^ 3 * (m : ℝ) ^ ((k i : ℝ) + n i - L * N i) := by
        rw [sub_eq_add_neg, Real.rpow_add hm0, Real.rpow_add hm0, Real.rpow_natCast,
          Real.rpow_natCast]
        ring
      _ ≤ 2 * L * N i ^ 3 * (m : ℝ) ^ (-d * N i) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hm1.le (by linarith [hiGap])
      _ = _ := by
        rw [Real.rpow_def_of_pos hm0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, show Real.log (m : ℝ) * (-d * N i) =
            -(d * Real.log m) * N i by ring]
        ring

private theorem tendsto_of_small_difference {ι : Type*} {l : Filter ι}
    {f g e : ι → ℝ} {a : ℝ} (hg : Tendsto g l (𝓝 a)) (he : Tendsto e l (𝓝 0))
    (h : ∀ᶠ i in l, |f i - g i| ≤ e i) : Tendsto f l (𝓝 a) := by
  have hlo : ∀ᶠ i in l, g i - e i ≤ f i :=
    h.mono fun i hi => by linarith [(abs_le.mp hi).1]
  have hhi : ∀ᶠ i in l, f i ≤ g i + e i :=
    h.mono fun i hi => by linarith [(abs_le.mp hi).2]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using hg.sub he)
      (by simpa only [add_zero] using hg.add he) hlo hhi

/-- The coefficient limit survives removing the truncation under a strict cone margin. -/
theorem remove_truncation_in_coefficients {ι : Type*} {l : Filter ι}
    {m : ℕ} (hm : 2 ≤ m) {N : ι → ℝ} {μ : ι → PMF ℕ} {n k : ι → ℕ}
    {L d a : ℝ} (hL : 0 < L) (hd : 0 < d) (hN : Tendsto N l atTop)
    (hμ : ∀ᶠ i in l, Summable (pmfMeanTerm (μ i)) ∧
      extPGF (μ i) (ENNReal.ofReal m) ≠ ∞ ∧ realPGF (μ i) m ≤ 2)
    (hGap : ∀ᶠ i in l, (k i : ℝ) + n i ≤ (L - d) * N i)
    (hk : ∀ᶠ i in l, 1 ≤ k i)
    (hLimit : Tendsto (fun i => N i ^ 2 *
      iteratedCoeff m (truncatedLaw (μ i) (L * N i)) (n i) (k i)) l (𝓝 a)) :
    Tendsto (fun i => N i ^ 2 * iteratedCoeff m (μ i) (n i) (k i)) l (𝓝 a) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have he := (restart_truncation_error hm hL hd hN hμ hGap).const_mul ((m : ℝ) - 1)
  rw [mul_zero] at he
  apply tendsto_of_small_difference hLimit he
  filter_upwards [hμ, hk] with i hi hki
  let μ' := iteratedLaw m (μ i) (n i)
  let ν' := iteratedLaw m (truncatedLaw (μ i) (L * N i)) (n i)
  have hTV := (atom_sub_le_pmfTV μ' ν' (k i)).trans
    (pmfTV_truncatedLaw_iterated_le hm hi.1 (L * N i) (n i))
  have hk0 : k i ≠ 0 := by omega
  simp only [iteratedCoeff, tiltedCoeff, posMass, hk0, ite_false]
  change |N i ^ 2 * (((m : ℝ) - 1) * (m : ℝ) ^ k i * (μ' (k i)).toReal) -
    N i ^ 2 * (((m : ℝ) - 1) * (m : ℝ) ^ k i * (ν' (k i)).toReal)| ≤ _
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_mul]
  rw [abs_of_nonneg (sq_nonneg (N i)), abs_of_nonneg (sub_nonneg.mpr hm1),
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg m) _)]
  calc
    _ ≤ N i ^ 2 * (((m : ℝ) - 1) * (m : ℝ) ^ k i *
        ((m : ℝ) ^ n i * truncationRemainder (μ i) (L * N i))) := by gcongr
    _ = _ := by ring

private theorem tendsto_floor_mul_div {ι : Type*} {l : Filter ι} {N T : ι → ℝ} {t : ℝ}
    (hN : Tendsto N l atTop) (hT : Tendsto T l (𝓝 t)) (h0 : ∀ᶠ i in l, 0 ≤ T i) :
    Tendsto (fun i => (⌊N i * T i⌋₊ : ℝ) / N i) l (𝓝 t) := by
  apply tendsto_of_small_difference hT (tendsto_inv_atTop_zero.comp hN)
  filter_upwards [hN.eventually (eventually_gt_atTop (0 : ℝ)), h0] with i hi hTi
  have he : (⌊N i * T i⌋₊ : ℝ) / N i - T i =
      ((⌊N i * T i⌋₊ : ℝ) - N i * T i) / N i := by
    field_simp
  change _ ≤ (N i)⁻¹
  rw [he, abs_div, abs_of_pos hi, ← one_div]
  exact div_le_div_of_nonneg_right (Nat.abs_floor_sub_le (mul_nonneg hi.le hTi)) hi.le

private theorem tendsto_site_div {ι : Type*} {l : Filter ι} {N X : ι → ℝ} {x : ℝ}
    (hN : Tendsto N l atTop) (hX : Tendsto X l (𝓝 x)) (h0 : ∀ᶠ i in l, 0 ≤ X i) :
    Tendsto (fun i => ((1 + ⌊N i * X i⌋₊ : ℕ) : ℝ) / N i) l (𝓝 x) := by
  simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one, add_div, one_div, zero_add] using
    (tendsto_inv_atTop_zero.comp hN).add (tendsto_floor_mul_div hN hX h0)

private theorem restart_horizon {ι : Type*} {l : Filter ι} [l.NeBot]
    {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) {ℓ : ι → ℝ} {lam t : ℝ}
    (hℓ : Tendsto ℓ l (𝓝 lam)) (ht : Admissible (kappa m Y ^ 2 * lam) t) :
    ∃ (Λ : ℝ) (hΛ : 0 ≤ Λ) (r T : ℝ),
      (∀ᶠ i in l, |ℓ i| ≤ Λ) ∧ 0 < r ∧ r ≤ shortLimitTime h hΛ ∧ r < t ∧
      t - r < T ∧ Admissible (kappa m Y ^ 2 * lam) (r + T) := by
  let c := kappa m Y ^ 2 * lam
  let Λ := |lam| + 1
  have hΛ : 0 ≤ Λ := by dsimp [Λ]; positivity
  have hBound : ∀ᶠ i in l, |ℓ i| ≤ Λ :=
    hℓ.abs.eventually (ge_mem_nhds (lt_add_one _))
  obtain ⟨_, hShort, _, _, _⟩ := short_signed_local_limit.{0} h hΛ
  let r := min (shortLimitTime h hΛ) t / 2
  have hr : 0 < r := half_pos (lt_min hShort ht.1)
  have hrt : r < t := (half_lt_self (lt_min hShort ht.1)).trans_le (min_le_right _ _)
  have hrT : r ≤ shortLimitTime h hΛ :=
    ((half_lt_self (lt_min hShort ht.1)).trans_le (min_le_left _ _)).le
  have ho : IsOpen {u : ℝ | Admissible c u} :=
    isOpen_admissible.preimage (show Continuous (fun u : ℝ => (c, u)) by fun_prop)
  obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp ho t ht
  refine ⟨Λ, hΛ, r, t + ε / 2 - r, hBound, hr, hrT, hrt, by linarith, ?_⟩
  apply hBall
  rw [Metric.mem_ball, Real.dist_eq, show r + (t + ε / 2 - r) - t = ε / 2 by ring,
    abs_of_pos (half_pos hε)]
  exact half_lt_self hε

private theorem restart_elapsed {ι : Type*} {l : Filter ι}
    {N T : ι → ℝ} {t r : ℝ} (hN : Tendsto N l atTop) (hT : Tendsto T l (𝓝 t))
    (hr : 0 < r) (hrt : r < t) :
    let n₀ := fun i => ⌊N i * r⌋₊
    let n := fun i => ⌊N i * T i⌋₊ - n₀ i
    (∀ᶠ i in l, n i + n₀ i = ⌊N i * T i⌋₊) ∧
      Tendsto (fun i => (n i : ℝ) / N i) l (𝓝 (t - r)) := by
  have hLe : ∀ᶠ i in l, ⌊N i * r⌋₊ ≤ ⌊N i * T i⌋₊ := by
    filter_upwards [hN.eventually (eventually_ge_atTop (0 : ℝ)),
      hT.eventually (le_mem_nhds hrt)] with i hi hTi
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left hTi hi)
  refine ⟨hLe.mono fun i hi => Nat.sub_add_cancel hi, ?_⟩
  have h₁ := tendsto_floor_mul_div hN hT (hT.eventually (le_mem_nhds (hr.trans hrt)))
  have h₂ := tendsto_floor_mul_div hN (t := r) tendsto_const_nhds
    (Eventually.of_forall fun _ => hr.le)
  refine (h₁.sub h₂).congr' ?_
  filter_upwards [hLe] with i hi
  rw [Nat.cast_sub hi, sub_div]

/-- Signed coefficient convergence with moving time, mass, parameter and real scale. -/
theorem signed_local_limit_moving {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [l.NeBot] {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    {N ℓ T X : ι → ℝ} {lam t x : ℝ}
    (hN : Tendsto N l atTop) (hℓ : Tendsto ℓ l (𝓝 lam))
    (hT : Tendsto T l (𝓝 t)) (hX : Tendsto X l (𝓝 x))
    (ht : Admissible (kappa m Y ^ 2 * lam) t) (hx : 0 ≤ x)
    (hX0 : ∀ᶠ i in l, 0 ≤ X i) :
    Tendsto (fun i => N i ^ 2 * coeff m Y (criticalParameter m Y + ℓ i / N i ^ 2)
      ⌊N i * T i⌋₊ (1 + ⌊N i * X i⌋₊)) l (𝓝 (profile (kappa m Y ^ 2 * lam) t x)) := by
  obtain ⟨Λ, hΛ, r, H, hBound, hr, hrShort, hrt, htH, hH⟩ := restart_horizon h hℓ ht
  let c := kappa m Y ^ 2 * lam
  let p := fun i => criticalParameter m Y + ℓ i / N i ^ 2
  let n₀ := fun i => ⌊N i * r⌋₊
  let n := fun i => ⌊N i * T i⌋₊ - n₀ i
  let k := fun i => 1 + ⌊N i * X i⌋₊
  let μ := fun i => law m Y (p i) (n₀ i)
  let L := H + x + 2
  have hL : 0 < L := by dsimp [L]; linarith
  obtain ⟨hGeneration, hn⟩ := restart_elapsed hN hT hr hrt
  have hk := tendsto_site_div hN hX hX0
  have hGap : ∀ᶠ i in l, (k i : ℝ) + n i ≤ (L - 1) * N i := by
    have hStrict : x + (t - r) < L - 1 := by dsimp [L]; linarith
    filter_upwards [hN.eventually (eventually_gt_atTop (0 : ℝ)),
      (hk.add hn).eventually (ge_mem_nhds hStrict)] with i hi hki
    exact (div_le_iff₀ hi).mp (by simpa only [add_div] using hki)
  have hCone : ∀ᶠ i in l, (n i : ℝ) / N i ≤ H ∧ 1 ≤ k i ∧ (k i : ℝ) + n i ≤ L * N i := by
    filter_upwards [hn.eventually (ge_mem_nhds htH), hGap,
      hN.eventually (eventually_ge_atTop (0 : ℝ))] with i hni hki hi
    exact ⟨hni, by dsimp [k]; omega, hki.trans (mul_le_mul_of_nonneg_right (by linarith) hi)⟩
  obtain ⟨hApprox, hμ⟩ := entrance_restart_profile h hΛ hN hℓ hBound hr hrShort
  have hrAdm : Admissible c r := admissible_of_le ht hr hrt.le
  have hLim := squeeze_restarted_cone h.two_le hN hrAdm hH
    (show t - r ∈ Icc 0 H from ⟨sub_nonneg.mpr hrt.le, htH.le⟩)
    hL.le hn hk hCone (hApprox L hL.le)
  rw [show r + (t - r) = t by ring] at hLim
  refine (remove_truncation_in_coefficients h.two_le hL zero_lt_one hN hμ hGap
    (hCone.mono fun _ hi => hi.2.1) hLim).congr' ?_
  filter_upwards [hGeneration] with i hi
  have hk0 : k i ≠ 0 := by dsimp [k]; omega
  have hRestart : iteratedLaw m (μ i) (n i) = law m Y (p i) ⌊N i * T i⌋₊ := by
    unfold iteratedLaw μ law
    rw [← Function.iterate_add_apply, hi]
  change N i ^ 2 * iteratedCoeff m (μ i) (n i) (k i) =
    N i ^ 2 * coeff m Y (p i) ⌊N i * T i⌋₊ (k i)
  simp only [iteratedCoeff, tiltedCoeff, posMass, hk0, ite_false, hRestart, coeff, prob]

private theorem locallyUniformlyOn_of_moving {ι α : Type*} [TopologicalSpace α]
    {l : Filter ι} {D : Set α} {F : ι → α → ℝ} {P : α → ℝ}
    (h : ∀ z ∈ D,
      Tendsto (fun q : ι × α => F q.1 q.2) (l ×ˢ 𝓝[D] z) (𝓝 (P z)))
    (hP : ContinuousOn P D) : TendstoLocallyUniformlyOn F P l D := by
  rw [tendstoLocallyUniformlyOn_iff_filter]
  intro z hz
  apply Metric.tendstoUniformlyOnFilter_iff.mpr
  have hDiff := ((hP z hz).tendsto.comp (tendsto_snd (f := l))).sub (h z hz)
  have hAbs := hDiff.abs
  simp only [sub_self, abs_zero] at hAbs
  intro ε hε
  simpa only [Real.dist_eq, Function.comp_apply] using hAbs.eventually (gt_mem_nhds hε)

private theorem continuousOn_signed_profile {α : Type*} [TopologicalSpace α]
    {D : Set α} {C T X : α → ℝ} (hC : Continuous C) (hT : Continuous T) (hX : Continuous X)
    (hAdm : ∀ z ∈ D, Admissible (C z) (T z)) :
    ContinuousOn (fun z => profile (C z) (T z) (X z)) D :=
  fun z hz => tendsto_profile_eval (hC.continuousWithinAt) (hT.continuousWithinAt)
    (hX.continuousWithinAt) (hAdm z hz)

/-- The compact-parameter assertion of Theorem 1.1(i). -/
theorem signed_local_limit_uniform_proof {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (K : Set (ℝ × ℝ × ℝ)) (hK : IsCompact K)
    (hKadm : ∀ q ∈ K, Admissible (kappa m Y ^ 2 * q.1) q.2.1 ∧ 0 ≤ q.2.2) :
    TendstoUniformlyOn
      (fun (N : ℝ) (q : ℝ × ℝ × ℝ) =>
        N ^ 2 * coeff m Y (criticalParameter m Y + q.1 / N ^ 2) ⌊N * q.2.1⌋₊ (1 + ⌊N * q.2.2⌋₊))
      (fun q => profile (kappa m Y ^ 2 * q.1) q.2.1 q.2.2) atTop K := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
  apply locallyUniformlyOn_of_moving
  · intro q hq
    let l : Filter (ℝ × (ℝ × ℝ × ℝ)) := atTop ×ˢ 𝓝[K] q
    have : NeBot (𝓝[K] q) := nhdsWithin_neBot_of_mem hq
    have hq' : Tendsto Prod.snd l (𝓝 q) := tendsto_snd.mono_right nhdsWithin_le_nhds
    have hq₁ := continuous_fst.continuousAt.tendsto.comp hq'
    have hq₂ := (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hq'
    have hq₃ := (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hq'
    exact signed_local_limit_moving h (l := l) tendsto_fst hq₁ hq₂ hq₃
      (hKadm q hq).1 (hKadm q hq).2
      (tendsto_snd.eventually (self_mem_nhdsWithin (s := K)) |>.mono fun z hz => (hKadm z.2 hz).2)
  · exact continuousOn_signed_profile (by fun_prop) (by fun_prop) (by fun_prop)
      (fun z hz => (hKadm z hz).1)

/-- The locally uniform coefficient assertion of Theorem 1.1(i). -/
theorem signed_local_limit_sequence_proof {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (lam : ℝ → ℝ) (l : ℝ) (hlam : Tendsto lam atTop (𝓝 l)) :
    TendstoLocallyUniformlyOn
      (fun (N : ℝ) (q : ℝ × ℝ) =>
        N ^ 2 * coeff m Y (criticalParameter m Y + lam N / N ^ 2) ⌊N * q.1⌋₊ (1 + ⌊N * q.2⌋₊))
      (fun q => profile (kappa m Y ^ 2 * l) q.1 q.2) atTop
      {q | Admissible (kappa m Y ^ 2 * l) q.1 ∧ 0 ≤ q.2} := by
  let D := {q : ℝ × ℝ | Admissible (kappa m Y ^ 2 * l) q.1 ∧ 0 ≤ q.2}
  change TendstoLocallyUniformlyOn _ _ _ D
  apply locallyUniformlyOn_of_moving
  · intro q hq
    let f : Filter (ℝ × (ℝ × ℝ)) := atTop ×ˢ 𝓝[D] q
    have : NeBot (𝓝[D] q) := nhdsWithin_neBot_of_mem hq
    have hq' : Tendsto Prod.snd f (𝓝 q) := tendsto_snd.mono_right nhdsWithin_le_nhds
    have hq₁ := continuous_fst.continuousAt.tendsto.comp hq'
    have hq₂ := continuous_snd.continuousAt.tendsto.comp hq'
    exact signed_local_limit_moving h (l := f) tendsto_fst (hlam.comp tendsto_fst) hq₁ hq₂
      hq.1 hq.2
      (tendsto_snd.eventually (self_mem_nhdsWithin (s := D)) |>.mono fun z hz =>
        (show Admissible (kappa m Y ^ 2 * l) z.2.1 ∧ 0 ≤ z.2.2 from hz).2)
  · exact continuousOn_signed_profile continuous_const continuous_fst continuous_snd
      (fun z hz => hz.1)

/-- The tilted moments diverge on the closed second half of the positive window. -/
theorem signed_tilted_moments_diverge_proof {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (lam : ℝ → ℝ) (l : ℝ) (hlam : Tendsto lam atTop (𝓝 l)) (hc : 0 < kappa m Y ^ 2 * l)
    (j : ℕ) (hj : j ≤ 3) (t : ℝ)
    (ht₁ : Real.pi ≤ 2 * (Real.sqrt (kappa m Y ^ 2 * l) * t))
    (ht₂ : Real.sqrt (kappa m Y ^ 2 * l) * t < Real.pi) :
    Tendsto
      (fun (N : ℝ) =>
        N ^ ((1 : ℤ) - j) * tiltedMoment m Y (criticalParameter m Y + lam N / N ^ 2) ⌊N * t⌋₊ j)
      atTop atTop := by
  let c := kappa m Y ^ 2 * l
  have ht : Admissible c t := by
    refine ⟨?_, Or.inr ht₂⟩
    by_contra! hneg
    have hnon := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg c) hneg
    change Real.pi ≤ 2 * (Real.sqrt c * t) at ht₁
    linarith [Real.pi_pos]
  have hu := signedSine_pos_of_admissible ht
  have hcos := signedCos_nonpos_of_pos_of_pi_le hc (by linarith only [ht₁]) ht₂
  let A := 4 / signedSine c t ^ 2
  have hA : 0 < A := div_pos (by norm_num) (sq_pos_of_pos hu)
  have hProfile (x : ℝ) (hx : 0 ≤ x) : A ≤ profile c t x := by
    rw [profile_eq]
    conv_lhs => rw [← mul_one A]
    exact mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr
      (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0)
        (div_nonpos_of_nonpos_of_nonneg hcos hu.le)) hx)) hA.le
  rw [tendsto_atTop]
  intro B
  let L := max B 0 / (A / 2) + 2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hB : B ≤ (L - 1) * (A / 2) := by
    have he : L * (A / 2) = max B 0 + 2 * (A / 2) := by
      dsimp [L]
      rw [add_mul, div_mul_cancel₀ _ (half_pos hA).ne']
    nlinarith [le_max_left B 0]
  let K := {t} ×ˢ Icc 0 (1 + L)
  have hK : IsCompact K := isCompact_singleton.prod isCompact_Icc
  have hSub : K ⊆ {q : ℝ × ℝ | Admissible c q.1 ∧ 0 ≤ q.2} := by
    intro q hq
    exact ⟨(mem_singleton_iff.mp hq.1).symm ▸ ht, hq.2.1⟩
  have hUniform := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    ((signed_local_limit_sequence_proof h lam l hlam).mono hSub)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hUniform (A / 2) (half_pos hA),
    eventually_ge_atTop (1 : ℝ), parameter_eventually_mem h tendsto_id hlam]
    with N hApprox hN hp
  let p := criticalParameter m Y + lam N / N ^ 2
  let n := ⌊N * t⌋₊
  let S := Finset.Ico ⌊N⌋₊ (⌊N⌋₊ + ⌊N * L⌋₊)
  have hNi : 0 < N := zero_lt_one.trans_le hN
  have hCard : S.card = ⌊N * L⌋₊ := by simp [S]
  have hTerm (k : ℕ) (hk : k ∈ S) :
      A / 2 / N ≤ N ^ ((1 : ℤ) - j) * (↑(k + 1) : ℝ) ^ j * coeff m Y p n (k + 1) := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hk
    have hkL : (k : ℝ) ≤ (1 + L) * N := by
      have hcast : (k : ℝ) ≤ (⌊N⌋₊ : ℝ) + ⌊N * L⌋₊ := by
        exact_mod_cast hhi.le
      linarith only [hcast, Nat.floor_le hNi.le, Nat.floor_le (mul_nonneg hNi.le hL)]
    have hk₀ : (k : ℝ) / N ∈ Icc 0 (1 + L) :=
      ⟨by positivity, (div_le_iff₀ hNi).mpr hkL⟩
    have hfloor : ⌊N * ((k : ℝ) / N)⌋₊ = k := by
      rw [show N * ((k : ℝ) / N) = k by field_simp, Nat.floor_natCast]
    have hAp := hApprox (t, (k : ℝ) / N) ⟨rfl, hk₀⟩
    rw [Real.dist_eq, abs_lt] at hAp
    simp only [hfloor] at hAp
    have hw : A / 2 ≤ N ^ 2 * coeff m Y p n (k + 1) := by
      have hh := hAp.2
      change profile c t ((k : ℝ) / N) - N ^ 2 * coeff m Y p n (1 + k) < A / 2 at hh
      rw [Nat.add_comm 1 k] at hh
      linarith [hProfile ((k : ℝ) / N) hk₀.1]
    have hk1 : 1 ≤ (↑(k + 1) : ℝ) / N := by
      apply (le_div_iff₀ hNi).mpr
      rw [one_mul]
      exact (Nat.lt_floor_add_one N).le.trans (by exact_mod_cast Nat.succ_le_succ hlo)
    calc
      A / 2 / N ≤ ((↑(k + 1) : ℝ) / N) ^ j *
          (N ^ 2 * coeff m Y p n (k + 1)) / N := by
        apply div_le_div_of_nonneg_right _ hNi.le
        exact hw.trans (le_mul_of_one_le_left ((by positivity : 0 ≤ A / 2).trans hw)
          (one_le_pow₀ hk1))
      _ = _ := by
        rw [zpow_sub₀ hNi.ne', zpow_one, zpow_natCast, div_pow]
        field_simp
  have hSum := (summable_tiltedMoment h hp.1 hp.2 hj n).mul_left (N ^ ((1 : ℤ) - j))
  have htotal := hSum.sum_le_tsum S (fun k _ => by
    have hm : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by have := h.two_le; omega)
    simp only [coeff]
    exact mul_nonneg (zpow_nonneg hNi.le _) (mul_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hm) (by positivity)) (prob_nonneg ..))))
  rw [tsum_mul_left] at htotal
  have hLower := Finset.sum_le_sum (fun k hk => hTerm k hk)
  simp only [Finset.sum_const, nsmul_eq_mul, hCard] at hLower
  have hCount : (L - 1) * N ≤ (⌊N * L⌋₊ : ℝ) := by
    linarith only [Nat.lt_floor_add_one (N * L), hN]
  have hCount' : (L - 1) * (A / 2) ≤ (⌊N * L⌋₊ : ℝ) * (A / 2 / N) := by
    calc
      _ = ((L - 1) * N) * (A / 2 / N) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hCount (by positivity)
  exact hB.trans (hCount'.trans (hLower.trans (by
    simpa only [id_eq, ← mul_assoc, tiltedMoment] using htotal)))

private theorem truncated_scaled_mass_bound {ι : Type*} {l : Filter ι}
    {m : ℕ} (hm : 2 ≤ m) {N : ι → ℝ} {μ : ι → PMF ℕ} {n : ι → ℕ}
    {c r H L : ℝ} (hN : Tendsto N l atTop) (hr : Admissible c r)
    (hH : Admissible c (r + H)) (hH0 : 0 ≤ H) (hL : 0 ≤ L)
    (hn : ∀ᶠ i in l, (n i : ℝ) / N i ≤ H)
    (hApprox : ∀ ε > 0, ∀ᶠ i in l, ∀ j : ℕ, 1 ≤ j → (j : ℝ) / N i ≤ L →
      |N i ^ 2 * tiltedCoeff m (μ i) j - profile c r ((j : ℝ) / N i)| < ε) :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 < q ∧ q < 1 ∧
      ∀ᶠ i in l, ∀ k : ℕ,
        N i ^ 2 * ((iteratedLaw m (truncatedLaw (μ i) (L * N i)) (n i)) (k + 1)).toReal ≤
          C * q ^ (k + 1) := by
  let a := 4 / signedSine c r ^ 2
  let b := -2 * (signedCos c r / signedSine c r)
  have ha : 0 < a := div_pos (by norm_num) (sq_pos_of_pos (signedSine_pos_of_admissible hr))
  have hv (s : ℝ) (hs : s ∈ Icc 0 H) : 0 < geometricV a b s := by
    have ht : Admissible c (r + s) :=
      admissible_of_le hH (by linarith [hr.1, hs.1]) (by linarith [hs.2])
    have he := (geometric_restart_reference hr ht).1
    change geometricV a b s = _ at he
    rw [he]
    exact div_pos (signedSine_pos_of_admissible ht) (signedSine_pos_of_admissible hr)
  obtain ⟨η, hη, hδ⟩ := Metric.eventually_nhds_iff.mp (geometricV_pos_perturbation hv)
  let δ := η / 2
  have hδ₀ : 0 < δ := half_pos hη
  have hv' := hδ (y := a + δ) (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ₀]
    exact half_lt_self hη)
  obtain ⟨D, R₀, hD, _, _, hParams⟩ :=
    upper_parameters_bounded (add_pos ha hδ₀) hH0 hv'
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m from hm)
  have hm0 : (0 : ℝ) < m := zero_lt_one.trans hm1
  have hβ : 0 < (m : ℝ) - 1 := sub_pos.mpr hm1
  let q := Real.exp (-(Real.log m / 2))
  refine ⟨D / ((m : ℝ) - 1), q, by positivity, Real.exp_pos _,
    Real.exp_lt_one_iff.mpr (by linarith [Real.log_pos hm1]), ?_⟩
  filter_upwards [hN.eventually (eventually_ge_atTop R₀),
    hN.eventually (eventually_ge_atTop (max 1 (D / (Real.log m / 2)))),
    hn, restart_truncated_envelopes hN hL hδ₀ hApprox] with i hi hiB hni hEnv
  let ν := truncatedLaw (μ i) (L * N i)
  have hi1 : 1 ≤ N i := (le_max_left _ _).trans hiB
  have hi0 : 0 < N i := zero_lt_one.trans_le hi1
  have hInit (k : ℕ) : N i ^ 2 * tiltedCoeff m ν k ≤ (a + δ) * Real.exp (b * (k / N i)) := by
    cases k with
    | zero => simp [tiltedCoeff_zero, (add_pos ha hδ₀).le]
    | succ k => exact hEnv.1 _ (by omega)
  obtain ⟨hAmp, hSlope⟩ := hParams _ hi _ hni
  intro k
  let j := k + 1
  let ν' := iteratedLaw m ν (n i)
  have hUpper := upper_parameters_propagate hm ν hi0 (add_pos ha hδ₀) hInit (n i) j
  have hSlope' : (upperParams (N i) (a + δ, b) (n i)).2 / N i ≤ Real.log m / 2 := by
    apply (div_le_iff₀ hi0).2
    have hlog : 0 < Real.log m / 2 := half_pos (Real.log_pos hm1)
    have hDB := (div_le_iff₀ hlog).1 ((le_max_right _ _).trans hiB)
    linarith [(le_abs_self _).trans hSlope]
  have hExpo : Real.exp ((upperParams (N i) (a + δ, b) (n i)).2 * (j / N i)) ≤
      Real.exp ((Real.log m / 2) * j) := by
    apply Real.exp_le_exp.mpr
    rw [show (upperParams (N i) (a + δ, b) (n i)).2 * (j / N i) =
      (upperParams (N i) (a + δ, b) (n i)).2 / N i * j by ring]
    exact mul_le_mul_of_nonneg_right hSlope' (Nat.cast_nonneg j)
  have hCoeff : N i ^ 2 * (((m : ℝ) - 1) * (m : ℝ) ^ j * (ν' j).toReal) ≤
      D * Real.exp ((Real.log m / 2) * j) := by
    simpa only [iteratedCoeff, tiltedCoeff, posMass, Nat.succ_ne_zero, ite_false, j, ν'] using
      hUpper.trans (mul_le_mul ((le_abs_self _).trans hAmp) hExpo (Real.exp_nonneg _) hD)
  have hq : (m : ℝ) ^ j * q ^ j = Real.exp ((Real.log m / 2) * j) := by
    dsimp [q]
    rw [← Real.exp_nat_mul, ← Real.exp_log hm0, ← Real.exp_nat_mul, ← Real.exp_add, Real.log_exp]
    congr 1
    ring
  change N i ^ 2 * (ν' j).toReal ≤ D / ((m : ℝ) - 1) * q ^ j
  apply le_of_mul_le_mul_left _ (mul_pos hβ (pow_pos hm0 j))
  calc
    _ = N i ^ 2 * (((m : ℝ) - 1) * (m : ℝ) ^ j * (ν' j).toReal) := by ring
    _ ≤ _ := hCoeff
    _ = _ := by
      rw [← hq]
      field_simp

private theorem ordinary_geometric_sums {m : ℕ} (hm : 2 ≤ m) :
    (∑' k : ℕ, ((m : ℝ)⁻¹) ^ (k + 1)) = 1 / ((m : ℝ) - 1) ∧
      (∑' k : ℕ, (↑(k + 1) : ℝ) * ((m : ℝ)⁻¹) ^ (k + 1)) = m / ((m : ℝ) - 1) ^ 2 := by
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m from hm)
  have hm0 : (0 : ℝ) < m := zero_lt_one.trans hm1
  let q := (m : ℝ)⁻¹
  have hq0 : 0 < q := inv_pos.mpr hm0
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ hm1
  have hnorm : ‖q‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_pos hq0] using hq1
  constructor
  · have he := (summable_geometric_of_lt_one hq0.le hq1).tsum_eq_zero_add
    rw [tsum_geometric_of_lt_one hq0.le hq1, pow_zero] at he
    change (∑' k : ℕ, q ^ (k + 1)) = _
    rw [show (∑' k : ℕ, q ^ (k + 1)) = (1 - q)⁻¹ - 1 by linarith]
    dsimp [q]
    field_simp
    ring
  · have he := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.tsum_eq_zero_add
    rw [tsum_coe_mul_geometric_of_norm_lt_one hnorm] at he
    simp only [Nat.cast_zero, zero_mul, zero_add] at he
    change (∑' k : ℕ, (↑(k + 1) : ℝ) * q ^ (k + 1)) = _
    rw [← he]
    dsimp [q]
    field_simp

/-- Ordinary observable limits with moving time, parameter and real scale. -/
theorem signed_ordinary_limits_moving {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [l.NeBot] {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    {N ℓ T : ι → ℝ} {lam t : ℝ}
    (hN : Tendsto N l atTop) (hℓ : Tendsto ℓ l (𝓝 lam)) (hT : Tendsto T l (𝓝 t))
    (ht : Admissible (kappa m Y ^ 2 * lam) t) :
    let p := fun i => criticalParameter m Y + ℓ i / N i ^ 2
    let u := signedSine (kappa m Y ^ 2 * lam) t
    Tendsto (fun i => N i ^ 2 * survival m Y (p i) ⌊N i * T i⌋₊) l
      (𝓝 (4 / (((m : ℝ) - 1) ^ 2 * u ^ 2))) ∧
    Tendsto (fun i => N i ^ 2 * mean m Y (p i) ⌊N i * T i⌋₊) l
      (𝓝 (4 * m / (((m : ℝ) - 1) ^ 3 * u ^ 2))) := by
  obtain ⟨Λ, hΛ, r, H, hBound, hr, hrShort, hrt, htH, hH⟩ := restart_horizon h hℓ ht
  let c := kappa m Y ^ 2 * lam
  let p := fun i => criticalParameter m Y + ℓ i / N i ^ 2
  let n₀ := fun i => ⌊N i * r⌋₊
  let n := fun i => ⌊N i * T i⌋₊ - n₀ i
  let μ := fun i => law m Y (p i) (n₀ i)
  let L := H + 2
  let ν := fun i => iteratedLaw m (truncatedLaw (μ i) (L * N i)) (n i)
  let β := (m : ℝ) - 1
  let A := 4 / signedSine c t ^ 2
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m from h.two_le)
  have hm0 : (0 : ℝ) < m := zero_lt_one.trans hm1
  have hβ : 0 < β := sub_pos.mpr hm1
  have hL : 0 < L := by dsimp [L]; linarith
  have hH0 : 0 ≤ H := by linarith
  have hrAdm : Admissible c r := admissible_of_le ht hr hrt.le
  obtain ⟨hGeneration, hn⟩ := restart_elapsed hN hT hr hrt
  change Tendsto (fun i => (n i : ℝ) / N i) l (𝓝 (t - r)) at hn
  have hnH := hn.eventually (ge_mem_nhds htH)
  obtain ⟨hApprox, hμ⟩ := entrance_restart_profile h hΛ hN hℓ hBound hr hrShort
  obtain ⟨C, q, _, hq, hq1, hMajor⟩ :=
    truncated_scaled_mass_bound h.two_le hN hrAdm hH hH0 hL.le hnH (hApprox L hL.le)
  have hMass (k : ℕ) : Tendsto (fun i => N i ^ 2 * (ν i (k + 1)).toReal) l
      (𝓝 ((A / β) * ((m : ℝ)⁻¹) ^ (k + 1))) := by
    have hk : Tendsto (fun i => ((↑(k + 1) : ℝ) / N i)) l (𝓝 0) := by
      simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero.comp hN).const_mul (↑(k + 1) : ℝ)
    have hCone : ∀ᶠ i in l, (n i : ℝ) / N i ≤ H ∧ 1 ≤ k + 1 ∧
        (↑(k + 1) : ℝ) + n i ≤ L * N i := by
      filter_upwards [hN.eventually (eventually_gt_atTop (0 : ℝ)), hnH,
        (hk.add hn).eventually (ge_mem_nhds (show 0 + (t - r) < L by dsimp [L]; linarith))]
        with i hi hni hki
      exact ⟨hni, by omega, (div_le_iff₀ hi).mp (by simpa only [add_div] using hki)⟩
    have hLim := squeeze_restarted_cone h.two_le hN hrAdm hH
      (show t - r ∈ Icc 0 H from ⟨sub_nonneg.mpr hrt.le, htH.le⟩)
      hL.le hn hk hCone (hApprox L hL.le)
    rw [show r + (t - r) = t by ring, profile_eq, mul_zero, Real.exp_zero, mul_one] at hLim
    convert hLim.div_const (β * (m : ℝ) ^ (k + 1)) using 1
    · funext i
      simp only [iteratedCoeff, tiltedCoeff, posMass, Nat.succ_ne_zero, ite_false, β, ν, μ, p, n₀]
      field_simp
    · rw [inv_pow]
      congr 1
      dsimp [A]
      field_simp
  have hs : Tendsto (fun i => N i ^ 2 * (1 - (ν i 0).toReal)) l
      (𝓝 ((A / β) * (1 / β))) := by
    have hsum := tendsto_tsum_of_dominated_convergence
      (((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hq.le hq1)).mul_left C)
      hMass (hMajor.mono fun i hi k => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hi k)
    simpa only [tsum_mul_left, tsum_mass_succ, (ordinary_geometric_sums h.two_le).1] using hsum
  have hmean : Tendsto (fun i => N i ^ 2 * pmfMean (ν i)) l
      (𝓝 ((A / β) * (m / β ^ 2))) := by
    have hnorm : ‖q‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_pos hq] using hq1
    have hsumm : Summable (fun k : ℕ => C * ((↑(k + 1) : ℝ) * q ^ (k + 1))) :=
      (((summable_nat_add_iff 1).mpr
        (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable)).mul_left C
    have hsum := tendsto_tsum_of_dominated_convergence hsumm
      (fun k => (hMass k).const_mul (↑(k + 1) : ℝ))
      (hMajor.mono fun i hi k => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hb := mul_le_mul_of_nonneg_left (hi k) (Nat.cast_nonneg (α := ℝ) (k + 1))
        convert hb using 1; ring)
    have hef : (fun i => ∑' k : ℕ, (↑(k + 1) : ℝ) * (N i ^ 2 * (ν i (k + 1)).toReal)) =ᶠ[l]
        (fun i => N i ^ 2 * pmfMean (ν i)) := by
      filter_upwards [hMajor, hN.eventually (eventually_gt_atTop (0 : ℝ))] with i hi hiN
      have hs : Summable (fun k : ℕ => (↑(k + 1) : ℝ) * (ν i (k + 1)).toReal) := by
        refine (hsumm.div_const (N i ^ 2)).of_nonneg_of_le (fun k => by positivity) ?_
        intro k
        apply (le_div_iff₀ (sq_pos_of_pos hiN)).2
        calc
          _ = (↑(k + 1) : ℝ) * (N i ^ 2 * (ν i (k + 1)).toReal) := by ring
          _ ≤ _ := by
            have hb := mul_le_mul_of_nonneg_left (hi k) (Nat.cast_nonneg (α := ℝ) (k + 1))
            convert hb using 1; ring
      have hs' : Summable (pmfMeanTerm (ν i)) := (summable_nat_add_iff 1).mp hs
      rw [pmfMean, hs'.tsum_eq_zero_add]
      simp only [pmfMeanTerm, Nat.cast_zero, zero_mul, zero_add, ← tsum_mul_left]
      congr 1
      funext k
      ring
    have hel : (∑' k : ℕ, (↑(k + 1) : ℝ) * ((A / β) * ((m : ℝ)⁻¹) ^ (k + 1))) =
        A / β * (m / β ^ 2) := by
      rw [← (ordinary_geometric_sums h.two_le).2, ← tsum_mul_left]
      congr 1
      funext k
      ring
    rw [hel] at hsum
    exact hsum.congr' hef
  have hGap : ∀ᶠ i in l, ((0 : ℕ) : ℝ) + n i ≤ (L - 1) * N i := by
    filter_upwards [hN.eventually (eventually_gt_atTop (0 : ℝ)), hnH] with i hi hni
    simpa only [Nat.cast_zero, zero_add] using
      (div_le_iff₀ hi).mp (hni.trans (show H ≤ L - 1 by dsimp [L]; linarith))
  have he := restart_truncation_error h.two_le hL zero_lt_one hN hμ hGap
  simp only [pow_zero, mul_one] at he
  have hRestart : ∀ᶠ i in l, iteratedLaw m (μ i) (n i) = law m Y (p i) ⌊N i * T i⌋₊ := by
    filter_upwards [hGeneration] with i hi
    unfold iteratedLaw μ law
    rw [← Function.iterate_add_apply, hi]
  constructor
  · rw [show 4 / (β ^ 2 * signedSine c t ^ 2) = A / β * (1 / β) by dsimp [A]; field_simp]
    apply tendsto_of_small_difference hs he
    filter_upwards [hμ, hRestart] with i hi hRi
    have hTV := (atom_sub_le_pmfTV (iteratedLaw m (μ i) (n i)) (ν i) 0).trans
      (pmfTV_truncatedLaw_iterated_le h.two_le hi.1 (L * N i) (n i))
    rw [hRi] at hTV
    rw [← mul_sub, show survival m Y (p i) ⌊N i * T i⌋₊ - (1 - (ν i 0).toReal) =
      -((law m Y (p i) ⌊N i * T i⌋₊ 0).toReal - (ν i 0).toReal) by
      simp only [survival, prob]; ring, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left hTV (sq_nonneg _)
  · rw [show 4 * m / (β ^ 3 * signedSine c t ^ 2) = A / β * (m / β ^ 2) by dsimp [A]; field_simp]
    apply tendsto_of_small_difference hmean he
    filter_upwards [hμ, hRestart] with i hi hRi
    have hErr := truncationRemainder_iterated_bound h.two_le hi.1 (L * N i) (n i)
    change 0 ≤ pmfMean (iteratedLaw m (μ i) (n i)) - pmfMean (ν i) ∧
      pmfMean (iteratedLaw m (μ i) (n i)) - pmfMean (ν i) ≤
        (m : ℝ) ^ n i * truncationRemainder (μ i) (L * N i) at hErr
    rw [hRi] at hErr
    rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
    change N i ^ 2 * |pmfMean (law m Y (p i) ⌊N i * T i⌋₊) - pmfMean (ν i)| ≤ _
    rw [abs_of_nonneg hErr.1]
    exact mul_le_mul_of_nonneg_left hErr.2 (sq_nonneg _)

private theorem continuousOn_window_power {c : ℝ} {m : ℕ} {b : ℝ} (j : ℕ)
    (hm : 2 ≤ m) :
    ContinuousOn (fun t => b / (((m : ℝ) - 1) ^ j * signedSine c t ^ 2))
      {t | Admissible c t} := by
  have hu : Continuous (signedSine c) :=
    continuous_signedSine.comp (show Continuous (fun t : ℝ => (c, t)) by fun_prop)
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m from hm)
  apply continuousOn_const.div (continuousOn_const.mul (hu.continuousOn.pow 2))
  intro t ht
  exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hm1.ne'))
    (pow_ne_zero _ (signedSine_pos_of_admissible ht).ne')

/-- The locally uniform survival assertion of Theorem 1.1(i). -/
theorem signed_survival_limit_proof {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (lam : ℝ → ℝ) (l : ℝ) (hlam : Tendsto lam atTop (𝓝 l)) :
    TendstoLocallyUniformlyOn
      (fun (N : ℝ) (t : ℝ) =>
        N ^ 2 * survival m Y (criticalParameter m Y + lam N / N ^ 2) ⌊N * t⌋₊)
      (fun t => 4 / (((m : ℝ) - 1) ^ 2 * signedSine (kappa m Y ^ 2 * l) t ^ 2)) atTop
      {t | Admissible (kappa m Y ^ 2 * l) t} := by
  apply locallyUniformlyOn_of_moving
  · intro t ht
    have : NeBot (𝓝[{u | Admissible (kappa m Y ^ 2 * l) u}] t) := nhdsWithin_neBot_of_mem ht
    exact (signed_ordinary_limits_moving h tendsto_fst (hlam.comp tendsto_fst)
      (tendsto_snd.mono_right nhdsWithin_le_nhds) ht).1
  · exact continuousOn_window_power 2 h.two_le

/-- The locally uniform mean assertion of Theorem 1.1(i). -/
theorem signed_mean_limit_proof {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (lam : ℝ → ℝ) (l : ℝ) (hlam : Tendsto lam atTop (𝓝 l)) :
    TendstoLocallyUniformlyOn
      (fun (N : ℝ) (t : ℝ) =>
        N ^ 2 * mean m Y (criticalParameter m Y + lam N / N ^ 2) ⌊N * t⌋₊)
      (fun t => 4 * m / (((m : ℝ) - 1) ^ 3 * signedSine (kappa m Y ^ 2 * l) t ^ 2)) atTop
      {t | Admissible (kappa m Y ^ 2 * l) t} := by
  apply locallyUniformlyOn_of_moving
  · intro t ht
    have : NeBot (𝓝[{u | Admissible (kappa m Y ^ 2 * l) u}] t) := nhdsWithin_neBot_of_mem ht
    exact (signed_ordinary_limits_moving h tendsto_fst (hlam.comp tendsto_fst)
      (tendsto_snd.mono_right nhdsWithin_le_nhds) ht).2
  · exact continuousOn_window_power 3 h.two_le

private abbrev MomentVector := ℝ × ℝ × ℝ × ℝ

private def momentState (m : ℕ) (Y : PMF ℕ) (p N : ℝ) (n : ℕ) : MomentVector :=
  (((m : ℝ) - 1) * N * (g m Y p n - 1), d m Y p n, K m Y p n / N, P m Y p n / N ^ 2)

private def momentReference (c t : ℝ) : MomentVector :=
  let u := signedSine c t
  let v := signedCos c t
  (2 / (u * v), 1 / v ^ 2 - 1, u / v ^ 3, 3 * u ^ 2 / (2 * v ^ 4))

private def momentDrift (A : ℝ) (y : MomentVector) : MomentVector :=
  let (S, D, H, J) := y
  (S ^ 2 / 2 - A, S * D, S * H + D ^ 2 - 1, S * J + 3 * D * H)

private theorem moment_reference_hasDerivAt {c t : ℝ} (ht : MomentAdmissible c t) :
    HasDerivAt (momentReference c)
      (momentDrift (4 / signedSine c t ^ 2) (momentReference c t)) t := by
  let u := signedSine c t
  let v := signedCos c t
  have hu : u ≠ 0 := (signedSine_pos_of_momentAdmissible ht).ne'
  have hv : v ≠ 0 := (signedCos_pos_of_momentAdmissible ht).ne'
  have hI : v ^ 2 + c * u ^ 2 = 1 := signedCos_sq_add_mul_signedSine_sq c t
  have hU : HasDerivAt (signedSine c) v t := hasDerivAt_signedSine c t
  have hV : HasDerivAt (signedCos c) (-c * u) t := hasDerivAt_signedCos c t
  have hS := (hasDerivAt_const t (2 : ℝ)).div (hU.mul hV) (mul_ne_zero hu hv)
  have hD := ((hasDerivAt_const t (1 : ℝ)).div (hV.pow 2) (pow_ne_zero _ hv)).sub_const 1
  have hH := hU.div (hV.pow 3) (pow_ne_zero _ hv)
  have hJ := ((hU.pow 2).const_mul 3).div ((hV.pow 4).const_mul 2) (mul_ne_zero (by norm_num) (pow_ne_zero _ hv))
  change HasDerivAt (fun s => (2 / (signedSine c s * signedCos c s),
      1 / signedCos c s ^ 2 - 1, signedSine c s / signedCos c s ^ 3,
      3 * signedSine c s ^ 2 / (2 * signedCos c s ^ 4))) _ t
  convert hS.prodMk (hD.prodMk (hH.prodMk hJ)) using 1
  simp only [momentReference, momentDrift]
  apply Prod.ext
  · change (2 / (u * v)) ^ 2 / 2 - 4 / u ^ 2 =
      (0 * (u * v) - 2 * (v * v + u * (-c * u))) / (u * v) ^ 2
    field_simp [hu, hv]
    nlinarith only [hI]
  · apply Prod.ext
    · change (2 / (u * v)) * (1 / v ^ 2 - 1) =
        (0 * v ^ 2 - 1 * (2 * v ^ (2 - 1 : ℕ) * (-c * u))) / (v ^ 2) ^ 2
      norm_num
      field_simp [hu, hv]
      linear_combination -hI
    · apply Prod.ext
      · change 2 / (u * v) * (u / v ^ 3) + (1 / v ^ 2 - 1) ^ 2 - 1 =
          (v * v ^ 3 - u * (3 * v ^ (3 - 1 : ℕ) * (-c * u))) / (v ^ 3) ^ 2
        norm_num
        field_simp [hu, hv]
        linear_combination -3 * hI
      · change 2 / (u * v) * (3 * u ^ 2 / (2 * v ^ 4)) +
            3 * (1 / v ^ 2 - 1) * (u / v ^ 3) =
          (3 * (2 * u ^ (2 - 1 : ℕ) * v) * (2 * v ^ 4) -
            3 * u ^ 2 * (2 * (4 * v ^ (4 - 1 : ℕ) * (-c * u)))) / (2 * v ^ 4) ^ 2
        norm_num
        field_simp [hu, hv]
        linear_combination -4 * hI

private theorem tiltedMoment_pos_eq {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (n j : ℕ) (hj : j ≤ 3) (hj0 : j ≠ 0) :
    tiltedMoment m Y p n j =
      ((m : ℝ) - 1) * (∑' k : ℕ, (k : ℝ) ^ j * (m : ℝ) ^ k * prob m Y p n k) := by
  rw [(summable_tilted_law_of_le_three hh hp.1 hp.2 hj n).tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_pow hj0, zero_mul, zero_add, tiltedMoment, ← tsum_mul_left, coeff]
  apply tsum_congr
  intro k
  ring

/-- Exact conversion between the project lattice moments and the recursion coordinates. -/
theorem tilted_moment_coordinates {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    let β := (m : ℝ) - 1
    let gₙ := g m Y p n
    let M := tiltedMoment m Y p n
    M 0 = β * (gₙ - 1) + β * survival m Y p n ∧
    M 1 = gₙ + d m Y p n ∧
    M 2 = K m Y p n + M 1 / β ∧
    M 3 = P m Y p n - (β - 1) * K m Y p n / β + M 1 / β ^ 2 := by
  let β := (m : ℝ) - 1
  let W (j : ℕ) := ∑' k : ℕ, (k : ℝ) ^ j * (m : ℝ) ^ k * prob m Y p n k
  have hβ : β ≠ 0 := by
    dsimp [β]
    exact sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast (show 1 < m from hh.two_le)))
  have hf (j : ℕ) (hj : j ≤ 3) := summable_tilted_law_of_le_three hh hp.1 hp.2 hj n
  have h1 := tiltedMoment_pos_eq hh hp n 1 (by omega) (by omega)
  have h2 := tiltedMoment_pos_eq hh hp n 2 (by omega) (by omega)
  have h3 := tiltedMoment_pos_eq hh hp n 3 (by omega) (by omega)
  change tiltedMoment m Y p n 1 = β * W 1 at h1
  change tiltedMoment m Y p n 2 = β * W 2 at h2
  change tiltedMoment m Y p n 3 = β * W 3 at h3
  have hK : K m Y p n = β * W 2 - W 1 := by
    rw [K, ← (((hf 2 (by omega)).hasSum.mul_left β).sub (hf 1 (by omega)).hasSum).tsum_eq]
    apply tsum_congr
    intro k
    dsimp [β]
    ring
  have hP : P m Y p n = β * W 3 + (β - 1) * W 2 - W 1 := by
    rw [P, ← ((((hf 3 (by omega)).hasSum.mul_left β).add
      ((hf 2 (by omega)).hasSum.mul_left (β - 1))).sub (hf 1 (by omega)).hasSum).tsum_eq]
    apply tsum_congr
    intro k
    dsimp [β]
    ring
  have h0 := realPGF_eq_zero_add_tilted hh hp n
  have hD : d m Y p n = β * W 1 - g m Y p n := by simp only [d, W, pow_one, β]
  change β * g m Y p n = β * prob m Y p n 0 + tiltedMoment m Y p n 0 at h0
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · change tiltedMoment m Y p n 0 = β * (g m Y p n - 1) + β * (1 - prob m Y p n 0)
    linear_combination -h0
  · linarith
  · change tiltedMoment m Y p n 2 = K m Y p n + tiltedMoment m Y p n 1 / β
    rw [h1, h2, hK]
    field_simp
    ring
  · change tiltedMoment m Y p n 3 = P m Y p n - (β - 1) * K m Y p n / β +
      tiltedMoment m Y p n 1 / β ^ 2
    rw [h1, h3, hK, hP]
    field_simp
    ring

private def powerSlope (m : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range m, x ^ k

private def powerCurvature (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, powerSlope k x

private theorem powerSlope_mul (m : ℕ) (x : ℝ) :
    (x - 1) * powerSlope m x = x ^ m - 1 :=
  mul_geom_sum x m

private theorem powerCurvature_mul (m : ℕ) (x : ℝ) :
    (x - 1) * powerCurvature m x = powerSlope m x - m := by
  unfold powerCurvature
  rw [Finset.mul_sum]
  simp_rw [powerSlope_mul]
  rw [Finset.sum_sub_distrib]
  simp [powerSlope]

private theorem power_curvature_expansion (m : ℕ) (x : ℝ) :
    x ^ m = 1 + m * (x - 1) + (x - 1) ^ 2 * powerCurvature m x := by
  calc
    x ^ m = 1 + (x - 1) * powerSlope m x := by linarith only [powerSlope_mul m x]
    _ = _ := by
      rw [sq, mul_assoc, powerCurvature_mul]
      ring

@[simp] private theorem powerSlope_one (m : ℕ) : powerSlope m 1 = m := by simp [powerSlope]

private theorem powerCurvature_one (m : ℕ) : powerCurvature m 1 = m * (m - 1 : ℝ) / 2 := by
  induction m with
  | zero => simp [powerCurvature]
  | succ m ih =>
    rw [powerCurvature, Finset.sum_range_succ]
    change powerCurvature m 1 + powerSlope m 1 = _
    rw [ih, powerSlope_one, Nat.cast_succ]
    ring

private theorem continuous_powerSlope (m : ℕ) : Continuous (powerSlope m) :=
  continuous_finsetSum _ fun k _ => continuous_id.pow k

private theorem continuous_powerCurvature (m : ℕ) : Continuous (powerCurvature m) :=
  continuous_finsetSum _ fun k _ => continuous_powerSlope k

private def momentDiscreteDrift (m : ℕ) (ε Q : ℝ) (y : MomentVector) : MomentVector :=
  let β := (m : ℝ) - 1
  let (S, D, H, J) := y
  let G := 1 + ε * S / β
  let Z := 1 - ε ^ 2 * Q
  let linear := S / β * powerSlope (m - 1) G
  (S ^ 2 / (β * m) * powerCurvature m G - β ^ 2 / m * Q * powerSlope m Z,
    linear * D,
    linear * H + G ^ (m - 2) * D ^ 2 - Z ^ m,
    linear * J + 3 * G ^ (m - 2) * D * H +
      ε * ((m : ℝ) - 2) / β * G ^ (m - 3) * D ^ 2 * (G + D))

private theorem continuous_momentDiscreteDrift (m : ℕ) :
    Continuous (fun q : ℝ × ℝ × MomentVector => momentDiscreteDrift m q.1 q.2.1 q.2.2) := by
  let G : ℝ × ℝ × MomentVector → ℝ := fun q => 1 + q.1 * q.2.2.1 / ((m : ℝ) - 1)
  let Z : ℝ × ℝ × MomentVector → ℝ := fun q => 1 - q.1 ^ 2 * q.2.1
  have hG : Continuous G := by fun_prop
  have hZ : Continuous Z := by fun_prop
  have hC := (continuous_powerCurvature m).comp hG
  have hS := (continuous_powerSlope (m - 1)).comp hG
  have hQ := (continuous_powerSlope m).comp hZ
  change Continuous (fun q : ℝ × ℝ × MomentVector =>
    (q.2.2.1 ^ 2 / (((m : ℝ) - 1) * m) * (powerCurvature m ∘ G) q -
      ((m : ℝ) - 1) ^ 2 / m * q.2.1 * (powerSlope m ∘ Z) q,
      (q.2.2.1 / ((m : ℝ) - 1) * (powerSlope (m - 1) ∘ G) q) * q.2.2.2.1,
      (q.2.2.1 / ((m : ℝ) - 1) * (powerSlope (m - 1) ∘ G) q) * q.2.2.2.2.1 +
        G q ^ (m - 2) * q.2.2.2.1 ^ 2 - Z q ^ m,
      (q.2.2.1 / ((m : ℝ) - 1) * (powerSlope (m - 1) ∘ G) q) * q.2.2.2.2.2 +
        3 * G q ^ (m - 2) * q.2.2.2.1 * q.2.2.2.2.1 +
        q.1 * ((m : ℝ) - 2) / ((m : ℝ) - 1) * G q ^ (m - 3) *
          q.2.2.2.1 ^ 2 * (G q + q.2.2.2.1)))
  fun_prop

private theorem momentDiscreteDrift_zero {m : ℕ} (hm : 2 ≤ m) (Q : ℝ) (y : MomentVector) :
    momentDiscreteDrift m 0 Q y = momentDrift (((m : ℝ) - 1) ^ 2 * Q) y := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hm1 : (m : ℝ) ≠ 1 := by exact_mod_cast (show m ≠ 1 by omega)
  rcases y with ⟨S, D, H, J⟩
  simp only [momentDiscreteDrift, momentDrift, zero_mul, zero_div, add_zero, zero_pow
    (by omega : (2 : ℕ) ≠ 0), sub_zero, powerSlope_one, powerCurvature_one, one_pow, one_mul]
  rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
  apply Prod.ext
  · dsimp only
    field_simp
  · have he : S / ((m : ℝ) - 1) * ((m : ℝ) - 1) = S :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr hm1)
    simp only [he, mul_one]

private theorem momentState_succ {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p N : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hN : N ≠ 0) (n : ℕ) :
    momentState m Y p N (n + 1) = momentState m Y p N n +
      N⁻¹ • momentDiscreteDrift m N⁻¹ (N ^ 2 * survival m Y p n) (momentState m Y p N n) := by
  let β := (m : ℝ) - 1
  let G := g m Y p n
  let Z := prob m Y p n 0
  let D := d m Y p n
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by have := hh.two_le; omega)
  have hβ : β ≠ 0 := by
    dsimp [β]
    exact sub_ne_zero.mpr (by exact_mod_cast (show m ≠ 1 by have := hh.two_le; omega))
  have hpG := pgf_law_recurrence (m := m) (Y := Y) (p := p) n (z := (m : ℝ))
    (by exact_mod_cast (show 0 < m by have := hh.two_le; omega))
    ((summable_realPGF_iff _ (Nat.cast_nonneg m)).mp
      (summable_pgf hh hp.1 hp.2 (Nat.cast_nonneg m) le_rfl n))
  rw [← realPGF_law, ← realPGF_law] at hpG
  change (m : ℝ) * g m Y p (n + 1) = G ^ m + β * Z ^ m at hpG
  have hG' : g m Y p (n + 1) = G +
      ((G - 1) ^ 2 * powerCurvature m G + β * (Z - 1) * powerSlope m Z) / m := by
    have he : (g m Y p (n + 1) - G) * m =
        (G - 1) ^ 2 * powerCurvature m G + β * (Z - 1) * powerSlope m Z := by
      rw [mul_assoc, powerSlope_mul]
      dsimp [β] at hpG ⊢
      linear_combination hpG + power_curvature_expansion m G
    have he' := (eq_div_iff hm0).2 he
    linarith only [he']
  have hP' : P m Y p (n + 1) = G ^ (m - 1) * P m Y p n +
      3 * G ^ (m - 2) * D * K m Y p n +
      (((m : ℝ) - 2) / β) * G ^ (m - 3) * D ^ 2 * (G + D) := by
    by_cases hm : m = 2
    · subst m
      simpa [G, D, β] using P_succ_two hh hp.1 hp.2 n
    · exact P_succ_of_three_le hh (by have := hh.two_le; omega) hp.1 hp.2 n
  have hG0 : 1 + N⁻¹ * (β * N * (G - 1)) / β = G := by field_simp; ring
  have hZ0 : 1 - N⁻¹ ^ 2 * (N ^ 2 * survival m Y p n) = Z := by
    simp only [survival]
    field_simp
    ring
  have hLinear : β * N * (G - 1) / β * powerSlope (m - 1) G =
      N * (G ^ (m - 1) - 1) := by
    rw [show β * N * (G - 1) / β = N * (G - 1) by field_simp]
    rw [mul_assoc, powerSlope_mul]
  simp only [momentState, momentDiscreteDrift, Prod.add_def, Prod.smul_def, smul_eq_mul]
  change (_, _, _, _) = (_ + N⁻¹ * (_ - _), _, _, _)
  dsimp [β, G] at hG0 hLinear
  rw [hG0, hZ0, hLinear, hG', d_succ hh hp.1 hp.2, K_succ hh hp.1 hp.2, hP']
  apply Prod.ext
  · dsimp only
    change _ = β * N * (G - 1) + N⁻¹ *
      ((β * N * (G - 1)) ^ 2 / (β * m) * powerCurvature m G -
        β ^ 2 / m * (N ^ 2 * (1 - Z)) * powerSlope m Z)
    field_simp
    ring
  · apply Prod.ext
    · dsimp only
      field_simp
      ring
    · apply Prod.ext
      · dsimp only
        field_simp
        ring
      · dsimp [G, D, β]
        field_simp [show (m : ℝ) - 1 ≠ 0 from hβ]
        ring

/-- Stopped Euler convergence when the initial error and the normalized defects vanish. -/
private theorem tendsto_stopped_euler_endpoint {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι}
    {τ ε : ι → ℝ} {n : ι → ℕ} {y : ι → ℕ → E}
    {a b K : ℝ} {z : ℝ → E} {F : ℝ → E → E}
    (hab : a ≤ b) (hK : 0 ≤ K) (hε : Tendsto ε l (𝓝 0))
    (hMesh : ∀ᶠ i in l, 0 < ε i ∧ a ≤ τ i ∧ τ i + (n i : ℝ) * ε i ≤ b)
    (hDeriv : ∀ t ∈ Icc a b, HasDerivWithinAt z (F t (z t)) (Icc a b) t)
    (hCont : ContinuousOn (fun t => F t (z t)) (Icc a b))
    (hLip : ∀ t ∈ Icc a b, ∀ x, ‖x - z t‖ ≤ 1 →
      ‖F t x - F t (z t)‖ ≤ K * ‖x - z t‖)
    (hInit : Tendsto (fun i => ‖y i 0 - z (τ i)‖) l (𝓝 0))
    (hStep : ∀ η > 0, ∀ᶠ i in l, ∀ j < n i, ‖y i j - z (τ i + j * ε i)‖ ≤ 1 →
      ‖y i (j + 1) - y i j - ε i • F (τ i + j * ε i) (y i j)‖ ≤ ε i * η) :
    Tendsto (fun i => ‖y i (n i) - z (τ i + n i * ε i)‖) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let B := b - a
  let C := Real.exp (K * B)
  let η := min δ 1 / (4 * (C * (B + 1)))
  have hB : 0 ≤ B := sub_nonneg.mpr hab
  have hC : 0 < C := Real.exp_pos _
  have hη : 0 < η := div_pos (lt_min hδ zero_lt_one) (by positivity)
  have hSmall : C * (η + B * (η + η)) < min δ 1 := by
    dsimp [η]
    have he : 0 < 4 * (C * (B + 1)) := by positivity
    field_simp [he.ne']
    nlinarith [mul_pos hC (lt_min hδ zero_lt_one),
      mul_nonneg hB (mul_nonneg hC.le (le_of_lt (lt_min hδ zero_lt_one)))]
  obtain ⟨σ, hσ, hMod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hCont) η hη
  filter_upwards [hMesh, hε.eventually (ge_mem_nhds (half_pos hσ)),
    hInit.eventually (ge_mem_nhds hη), hStep η hη] with i hMi hσi h0i hStepi
  obtain ⟨hεi, hτi, hEnd⟩ := hMi
  let t := fun j : ℕ => τ i + (j : ℝ) * ε i
  have ht (j : ℕ) (hj : j ≤ n i) : t j ∈ Icc a b := by
    refine ⟨hτi.trans (le_add_of_nonneg_right (by positivity)), ?_⟩
    exact (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hεi.le) _).trans hEnd
  have hZ (j : ℕ) (hj : j < n i) :
      ‖z (t (j + 1)) - z (t j) - ε i • F (t j) (z (t j))‖ ≤ ε i * η := by
    have he : t (j + 1) = t j + ε i := by dsimp [t]; push_cast; ring
    rw [he]
    exact reference_step_defect hDeriv (fun s hs s' hs' hss' => by
      rw [← dist_eq_norm]
      exact (hMod s hs s' hs' (by rw [Real.dist_eq]; exact hss'.trans_lt (half_lt_self hσ))).le)
      hεi.le hσi (ht j hj.le).1 (he ▸ (ht (j + 1) hj).2)
  have hLen : (n i : ℝ) * ε i ≤ B := by dsimp [B]; linarith
  have hBound : Real.exp (K * (n i * ε i)) * (η + n i * ε i * (η + η)) ≤
      C * (η + B * (η + η)) := by
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hLen hK))
      (by linarith only [mul_le_mul_of_nonneg_right hLen (add_nonneg hη.le hη.le)])
      (by positivity) hC.le
  have hStop := stopped_euler hεi hK hη.le hη.le
    (fun j hj => by simpa only [t, Nat.cast_succ] using hZ j hj)
    (fun j hj x hx => hLip (t j) (ht j hj.le) x hx)
    hStepi (by simpa using h0i)
    (hBound.trans_lt (hSmall.trans_le (min_le_right _ _))) (n i) le_rfl
  simpa only [Real.dist_eq, sub_zero, abs_norm] using
    hStop.trans_lt (hBound.trans_lt (hSmall.trans_le (min_le_left _ _)))

private theorem moment_drift_compact_control {m : ℕ} (hm : 2 ≤ m) {c a b : ℝ}
    (hI : ∀ t ∈ Icc a b, MomentAdmissible c t) :
    ∃ R K : ℝ, 0 ≤ K ∧
      (∀ t ∈ Icc a b, ∀ y, ‖y - momentReference c t‖ ≤ 1 → y ∈ Metric.closedBall 0 R) ∧
      (∀ t ∈ Icc a b, ∀ y, ‖y - momentReference c t‖ ≤ 1 →
        ‖momentDrift (4 / signedSine c t ^ 2) y -
          momentDrift (4 / signedSine c t ^ 2) (momentReference c t)‖ ≤
          K * ‖y - momentReference c t‖) ∧
      ∀ η > 0, ∃ δ > 0, ∀ (ε e t : ℝ) (y : MomentVector),
        |ε| < δ → |e| < δ → t ∈ Icc a b → y ∈ Metric.closedBall 0 R →
        ‖momentDiscreteDrift m ε (4 / (((m : ℝ) - 1) ^ 2 * signedSine c t ^ 2) + e) y -
          momentDrift (4 / signedSine c t ^ 2) y‖ < η := by
  let β := (m : ℝ) - 1
  let Q := fun t => 4 / (β ^ 2 * signedSine c t ^ 2)
  have hβ : β ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show m ≠ 1 by omega))
  have hZ : ContinuousOn (momentReference c) (Icc a b) := fun t ht =>
    (moment_reference_hasDerivAt (hI t ht)).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hZ
  let R := max B 0 + 1
  have hBall (t : ℝ) (ht : t ∈ Icc a b) (y : MomentVector)
      (hy : ‖y - momentReference c t‖ ≤ 1) : y ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖y‖ = ‖(y - momentReference c t) + momentReference c t‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - momentReference c t‖ + ‖momentReference c t‖ := norm_add_le _ _
      _ ≤ R := by linarith [hB t ht, le_max_left B 0]
  have hSmooth : ContDiff ℝ 1 (momentDrift 0) := by
    change ContDiff ℝ 1 (fun y : MomentVector =>
      (y.1 ^ 2 / 2 - 0, y.1 * y.2.1, y.1 * y.2.2.1 + y.2.1 ^ 2 - 1,
        y.1 * y.2.2.2 + 3 * y.2.1 * y.2.2.1))
    fun_prop
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : MomentVector) R).exists_bound_of_continuousOn
    (hSmooth.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨R, max K 0, le_max_right _ _, hBall, ?_, ?_⟩
  · intro t ht y hy
    have he : momentDrift (4 / signedSine c t ^ 2) y -
        momentDrift (4 / signedSine c t ^ 2) (momentReference c t) =
        momentDrift 0 y - momentDrift 0 (momentReference c t) := by
      rcases y with ⟨S, D, H, J⟩
      simp only [momentDrift, Prod.sub_def, sub_zero]
      congr 1
      ring
    rw [he]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hSmooth.differentiable one_ne_zero x)
      (fun x hx => (hK x hx).trans (le_max_left _ _)) (convex_closedBall _ _)
      (hBall t ht _ (by simp)) (hBall t ht _ hy)
  · intro η hη
    have hComp : IsCompact (Icc a b ×ˢ Metric.closedBall (0 : MomentVector) R) :=
      isCompact_Icc.prod (isCompact_closedBall _ _)
    let f : (ℝ × ℝ) × (ℝ × MomentVector) → MomentVector := fun w =>
      momentDiscreteDrift m w.1.1 (Q w.2.1 + w.1.2) w.2.2 -
        momentDiscreteDrift m 0 (Q w.2.1) w.2.2
    have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), ∀ w ∈ Icc a b ×ˢ Metric.closedBall 0 R,
        ‖f (p, w)‖ < η := by
      apply hComp.eventually_forall_of_forall_eventually
      intro w hw
      have hQ : ContinuousAt Q w.1 := by
        apply continuousAt_const.div
        · have hu : Continuous (signedSine c) :=
            continuous_signedSine.comp (show Continuous (fun t : ℝ => (c, t)) by fun_prop)
          exact continuousAt_const.mul (hu.continuousAt.pow 2)
        · exact mul_ne_zero (pow_ne_zero _ hβ)
            (pow_ne_zero _ (signedSine_pos_of_momentAdmissible (hI w.1 hw.1)).ne')
      have hQ' : ContinuousAt (fun p : (ℝ × ℝ) × (ℝ × MomentVector) => Q p.2.1) ((0, 0), w) :=
        hQ.tendsto.comp ((show Continuous (fun p : (ℝ × ℝ) × (ℝ × MomentVector) => p.2.1)
          by fun_prop).continuousAt.tendsto)
      let w₀ : (ℝ × ℝ) × (ℝ × MomentVector) := ((0, 0), w)
      let A : ((ℝ × ℝ) × (ℝ × MomentVector)) → ℝ × ℝ × MomentVector :=
        fun p => (p.1.1, Q p.2.1 + p.1.2, p.2.2)
      let B : ((ℝ × ℝ) × (ℝ × MomentVector)) → ℝ × ℝ × MomentVector :=
        fun p => (0, Q p.2.1, p.2.2)
      have hY : ContinuousAt (fun p : (ℝ × ℝ) × (ℝ × MomentVector) => p.2.2) w₀ :=
        (continuous_snd.comp continuous_snd).continuousAt
      have hA : ContinuousAt A w₀ :=
        (continuous_fst.comp continuous_fst).continuousAt.prodMk
          ((hQ'.add (continuous_snd.comp continuous_fst).continuousAt).prodMk hY)
      have hB : ContinuousAt B w₀ := continuousAt_const.prodMk (hQ'.prodMk hY)
      have hF₁ := (continuous_momentDiscreteDrift m).continuousAt.tendsto.comp hA.tendsto
      have hF₂ := (continuous_momentDiscreteDrift m).continuousAt.tendsto.comp hB.tendsto
      have hf : ContinuousAt f ((0, 0), w) := hF₁.sub hF₂
      have h0 : f ((0, 0), w) = 0 := by simp [f]
      have hF := hf.norm.tendsto
      rw [h0, norm_zero] at hF
      exact hF.eventually (gt_mem_nhds hη)
    obtain ⟨δ, hδ, hClose⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨δ, hδ, ?_⟩
    intro ε e t y hε he ht hy
    have h := hClose (y := (ε, e)) (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      exact max_lt hε he) (t, y) ⟨ht, hy⟩
    have heq : β ^ 2 * Q t = 4 / signedSine c t ^ 2 := by
      dsimp [Q]
      field_simp
    change ‖momentDiscreteDrift m ε (Q t + e) y - momentDiscreteDrift m 0 (Q t) y‖ < η at h
    rw [momentDiscreteDrift_zero hm, show ((m : ℝ) - 1) ^ 2 * Q t = _ from heq] at h
    exact h

private def latticeVector (m : ℕ) (Y : PMF ℕ) (N ℓ t : ℝ) : MomentVector :=
  (windowLatticeMoment m Y N ℓ 0 t, windowLatticeMoment m Y N ℓ 1 t,
   windowLatticeMoment m Y N ℓ 2 t, windowLatticeMoment m Y N ℓ 3 t)

private def latticeReference (c t : ℝ) : MomentVector :=
  let (S, D, H, J) := momentReference c t
  (S, D + 1, H, J)

private theorem latticeReference_eq {c t : ℝ} (ht : MomentAdmissible c t) :
    latticeReference c t =
      (∫ x in Ioi (0 : ℝ), x ^ (0 : ℕ) * profile c t x,
       ∫ x in Ioi (0 : ℝ), x ^ (1 : ℕ) * profile c t x,
       ∫ x in Ioi (0 : ℝ), x ^ (2 : ℕ) * profile c t x,
       ∫ x in Ioi (0 : ℝ), x ^ (3 : ℕ) * profile c t x) := by
  have hu := (signedSine_pos_of_momentAdmissible ht).ne'
  have hv := (signedCos_pos_of_momentAdmissible ht).ne'
  simp only [latticeReference, momentReference, integral_pow_mul_profile_of_momentAdmissible ht]
  apply Prod.ext
  · norm_num
    field_simp
    ring
  · apply Prod.ext
    · norm_num
      field_simp
      ring
    · apply Prod.ext <;> norm_num <;> field_simp <;> ring

private def latticeFromState (m : ℕ) (ε Q : ℝ) (y : MomentVector) : MomentVector :=
  let β := (m : ℝ) - 1
  let (S, D, H, J) := y
  let W1 := 1 + ε * S / β + D
  (S + β * ε * Q, W1, H + ε * W1 / β,
    J - (β - 1) * ε * H / β + ε ^ 2 * W1 / β ^ 2)

private def stateFromLattice (m : ℕ) (ε Q : ℝ) (w : MomentVector) : MomentVector :=
  let β := (m : ℝ) - 1
  let (W0, W1, W2, W3) := w
  let S := W0 - β * ε * Q
  let H := W2 - ε * W1 / β
  (S, W1 - (1 + ε * S / β), H,
    W3 + (β - 1) * ε * H / β - ε ^ 2 * W1 / β ^ 2)

private theorem continuous_latticeFromState (m : ℕ) :
    Continuous (fun p : ℝ × ℝ × MomentVector => latticeFromState m p.1 p.2.1 p.2.2) := by
  unfold latticeFromState
  dsimp only
  fun_prop

private theorem continuous_stateFromLattice (m : ℕ) :
    Continuous (fun p : ℝ × ℝ × MomentVector => stateFromLattice m p.1 p.2.1 p.2.2) := by
  unfold stateFromLattice
  dsimp only
  fun_prop

private theorem state_lattice_inverse (m : ℕ) (ε Q : ℝ) (y : MomentVector) :
    stateFromLattice m ε Q (latticeFromState m ε Q y) = y := by
  rcases y with ⟨S, D, H, J⟩
  simp [stateFromLattice, latticeFromState]
  ring

private theorem stateFromLattice_zero (m : ℕ) (Q c t : ℝ) :
    stateFromLattice m 0 Q (latticeReference c t) = momentReference c t := by
  simp [stateFromLattice, latticeReference, momentReference]

private theorem latticeFromState_zero (m : ℕ) (Q c t : ℝ) :
    latticeFromState m 0 Q (momentReference c t) = latticeReference c t := by
  simp [latticeFromState, latticeReference, momentReference, add_comm]

private theorem lattice_vector_state {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {N ℓ t : ℝ} (hN : N ≠ 0) (hp : criticalParameter m Y + ℓ / N ^ 2 ∈ Icc (0 : ℝ) 1) :
    let p := criticalParameter m Y + ℓ / N ^ 2
    let n := ⌊N * t⌋₊
    latticeVector m Y N ℓ t =
      latticeFromState m N⁻¹ (N ^ 2 * survival m Y p n) (momentState m Y p N n) := by
  let p := criticalParameter m Y + ℓ / N ^ 2
  let n := ⌊N * t⌋₊
  let β := (m : ℝ) - 1
  have hβ : β ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show m ≠ 1 by have := hh.two_le; omega))
  have hS : 1 + N⁻¹ * (β * N * (g m Y p n - 1)) / β = g m Y p n := by
    field_simp
    ring
  obtain ⟨h0, h1, h2, h3⟩ := tilted_moment_coordinates hh hp n
  change tiltedMoment m Y p n 0 = β * (g m Y p n - 1) + β * survival m Y p n at h0
  change tiltedMoment m Y p n 1 = g m Y p n + d m Y p n at h1
  change tiltedMoment m Y p n 2 = K m Y p n + tiltedMoment m Y p n 1 / β at h2
  change tiltedMoment m Y p n 3 = P m Y p n - (β - 1) * K m Y p n / β +
    tiltedMoment m Y p n 1 / β ^ 2 at h3
  unfold latticeVector
  simp only [windowLatticeMoment_eq hN, momentState, latticeFromState]
  norm_num
  dsimp [p, n, β] at hS h0 h1 h2 h3
  rw [hS, h0, h1, h2, h3, h1]
  exact ⟨by field_simp, rfl, by field_simp, by
    field_simp [show (m : ℝ) - 1 ≠ 0 from hβ]⟩

private theorem short_lattice_vector_limit {ι : Type*} {l : Filter ι}
    {m : ℕ} {Y : PMF ℕ} {N ℓ : ι → ℝ} {lam T r : ℝ}
    (hh : ShortLimitOn l m Y N ℓ lam T) (hr : 0 < r) (hrT : r ≤ T)
    (hAdm : MomentAdmissible (kappa m Y ^ 2 * lam) r) :
    Tendsto (fun i => latticeVector m Y (N i) (ℓ i) r) l
      (𝓝 (latticeReference (kappa m Y ^ 2 * lam) r)) := by
  have h (j : ℕ) (hj : j ≤ 3) :=
    (hh.2 r r hr le_rfl hrT j hj).2.tendsto_at (show r ∈ Icc r r from ⟨le_rfl, le_rfl⟩)
  rw [latticeReference_eq hAdm]
  exact (h 0 (by omega)).prodMk_nhds ((h 1 (by omega)).prodMk_nhds
    ((h 2 (by omega)).prodMk_nhds (h 3 le_rfl)))

private theorem signed_survival_uniform_interval {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [l.NeBot] {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {N ℓ : ι → ℝ} {lam a b : ℝ} (hN : Tendsto N l atTop) (hℓ : Tendsto ℓ l (𝓝 lam))
    (hI : ∀ t ∈ Icc a b, Admissible (kappa m Y ^ 2 * lam) t) :
    TendstoUniformlyOn
      (fun i t => N i ^ 2 * survival m Y (criticalParameter m Y + ℓ i / N i ^ 2) ⌊N i * t⌋₊)
      (fun t => 4 / (((m : ℝ) - 1) ^ 2 * signedSine (kappa m Y ^ 2 * lam) t ^ 2))
      l (Icc a b) := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
  apply locallyUniformlyOn_of_moving
  · intro t ht
    have : NeBot (𝓝[Icc a b] t) := nhdsWithin_neBot_of_mem ht
    exact (signed_ordinary_limits_moving hh (hN.comp tendsto_fst) (hℓ.comp tendsto_fst)
      (tendsto_snd.mono_right nhdsWithin_le_nhds) (hI t ht)).1
  · exact (continuousOn_window_power 2 hh.two_le).mono hI

private theorem momentAdmissible_of_le {c a b : ℝ} (hb : MomentAdmissible c b)
    (ha : 0 < a) (hab : a ≤ b) : MomentAdmissible c a :=
  ⟨ha, hb.2.imp id (fun h =>
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hab (Real.sqrt_nonneg c)) zero_le_two).trans_lt h)⟩

private theorem moment_state_limit_moving {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [l.NeBot] {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {N ℓ T : ι → ℝ} {lam t : ℝ} (hN : Tendsto N l atTop) (hℓ : Tendsto ℓ l (𝓝 lam))
    (hT : Tendsto T l (𝓝 t)) (ht : MomentAdmissible (kappa m Y ^ 2 * lam) t) :
    Tendsto
      (fun i => momentState m Y (criticalParameter m Y + ℓ i / N i ^ 2) (N i) ⌊N i * T i⌋₊)
      l (𝓝 (momentReference (kappa m Y ^ 2 * lam) t)) := by
  let c := kappa m Y ^ 2 * lam
  obtain ⟨Λ, hΛ, r, _, hBound, hr, hrShort, hrt, _, _⟩ :=
    restart_horizon hh hℓ (admissible_of_momentAdmissible ht)
  obtain ⟨_, _, _, _, hShort⟩ := short_signed_local_limit hh hΛ
  obtain ⟨hShortOn, _⟩ := hShort N ℓ lam hN hℓ hBound
  let a := r / 2
  have ha : 0 < a := half_pos hr
  have har : a < r := half_lt_self hr
  have hOpen : IsOpen {s : ℝ | MomentAdmissible c s} :=
    isOpen_momentAdmissible.preimage (show Continuous (fun s : ℝ => (c, s)) by fun_prop)
  obtain ⟨σ, hσ, hBall⟩ := Metric.isOpen_iff.mp hOpen t ht
  let b := t + σ / 2
  have htb : t < b := by dsimp [b]; linarith
  have hb : MomentAdmissible c b := by
    apply hBall
    rw [Metric.mem_ball, Real.dist_eq, show b - t = σ / 2 by dsimp [b]; ring,
      abs_of_pos (half_pos hσ)]
    exact half_lt_self hσ
  have hI (s : ℝ) (hs : s ∈ Icc a b) : MomentAdmissible c s :=
    momentAdmissible_of_le hb (ha.trans_le hs.1) hs.2
  let ε := fun i => (N i)⁻¹
  let p := fun i => criticalParameter m Y + ℓ i / N i ^ 2
  let n₀ := fun i => ⌊N i * r⌋₊
  let n := fun i => ⌊N i * T i⌋₊ - n₀ i
  let τ := fun i => (n₀ i : ℝ) / N i
  let y := fun i j => momentState m Y (p i) (N i) (n₀ i + j)
  let z := momentReference c
  let F := fun s => momentDrift (4 / signedSine c s ^ 2)
  let Q := fun s => 4 / (((m : ℝ) - 1) ^ 2 * signedSine c s ^ 2)
  have hε : Tendsto ε l (𝓝 0) := tendsto_inv_atTop_zero.comp hN
  have hτ : Tendsto τ l (𝓝 r) :=
    tendsto_floor_mul_div hN tendsto_const_nhds (Eventually.of_forall fun _ => hr.le)
  have htEnd : Tendsto (fun i => (⌊N i * T i⌋₊ : ℝ) / N i) l (𝓝 t) :=
    tendsto_floor_mul_div hN hT (hT.eventually (le_mem_nhds ht.1))
  obtain ⟨hGeneration, _⟩ := restart_elapsed hN hT hr hrt
  have hEnd : (fun i => τ i + (n i : ℝ) * ε i) =ᶠ[l]
      (fun i => (⌊N i * T i⌋₊ : ℝ) / N i) := by
    filter_upwards [hGeneration] with i hi
    change n i + n₀ i = _ at hi
    dsimp [τ, ε]
    rw [← div_eq_mul_inv, ← add_div, ← Nat.cast_add, Nat.add_comm, hi]
  have hMesh : ∀ᶠ i in l, 0 < ε i ∧ a ≤ τ i ∧ τ i + (n i : ℝ) * ε i ≤ b := by
    filter_upwards [hN.eventually (eventually_gt_atTop (0 : ℝ)), hτ.eventually (le_mem_nhds har),
      htEnd.eventually (ge_mem_nhds htb), hEnd] with i hi hri hei he
    exact ⟨inv_pos.mpr hi, hri, he.trans_le hei⟩
  have hInit : Tendsto (fun i => y i 0) l (𝓝 (z r)) := by
    let q := fun i => N i ^ 2 * survival m Y (p i) (n₀ i)
    have hq : Tendsto q l (𝓝 (Q r)) :=
      (signed_ordinary_limits_moving hh hN hℓ tendsto_const_nhds
        (admissible_of_momentAdmissible (momentAdmissible_of_le ht hr hrt.le))).1
    have hW := short_lattice_vector_limit hShortOn hr hrShort (momentAdmissible_of_le ht hr hrt.le)
    have hLim := (continuous_stateFromLattice m).continuousAt.tendsto.comp
      (hε.prodMk_nhds (hq.prodMk_nhds hW))
    change Tendsto (fun i => stateFromLattice m (ε i) (q i)
      (latticeVector m Y (N i) (ℓ i) r)) l (𝓝 (stateFromLattice m 0 (Q r) (latticeReference c r))) at hLim
    rw [stateFromLattice_zero] at hLim
    refine hLim.congr' ?_
    filter_upwards [hN.eventually (eventually_gt_atTop (0 : ℝ)), parameter_eventually_mem hh hN hℓ]
      with i hi hpi
    have he := lattice_vector_state hh hi.ne' (t := r) hpi
    change latticeVector m Y (N i) (ℓ i) r =
      latticeFromState m (ε i) (q i) (momentState m Y (p i) (N i) (n₀ i)) at he
    rw [he, state_lattice_inverse]
    simp [y]
  have hzInit : Tendsto (fun i => z (τ i)) l (𝓝 (z r)) :=
    (moment_reference_hasDerivAt (momentAdmissible_of_le ht hr hrt.le)).continuousAt.tendsto.comp hτ
  have hInit' : Tendsto (fun i => ‖y i 0 - z (τ i)‖) l (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hInit.sub hzInit).norm
  obtain ⟨R, K, hK, hTube, hLip, hDrift⟩ := moment_drift_compact_control hh.two_le hI
  have hF : Continuous (fun q : ℝ × MomentVector => momentDrift q.1 q.2) := by
    unfold momentDrift
    dsimp only
    fun_prop
  have hCont : ContinuousOn (fun s => F s (z s)) (Icc a b) := by
    have hA : ContinuousOn (fun s => 4 / signedSine c s ^ 2) (Icc a b) := by
      have hu : Continuous (signedSine c) := continuous_signedSine.comp
        (show Continuous (fun s : ℝ => (c, s)) by fun_prop)
      exact continuousOn_const.div (hu.continuousOn.pow 2) (fun s hs =>
        pow_ne_zero _ (signedSine_pos_of_momentAdmissible (hI s hs)).ne')
    have hz : ContinuousOn z (Icc a b) := fun s hs =>
      (moment_reference_hasDerivAt (hI s hs)).continuousAt.continuousWithinAt
    exact hF.comp_continuousOn (hA.prodMk hz)
  have hStep (η : ℝ) (hη : 0 < η) :
      ∀ᶠ i in l, ∀ j < n i, ‖y i j - z (τ i + (j : ℝ) * ε i)‖ ≤ 1 →
        ‖y i (j + 1) - y i j - ε i • F (τ i + (j : ℝ) * ε i) (y i j)‖ ≤ ε i * η := by
    obtain ⟨δ, hδ, hδDrift⟩ := hDrift η hη
    have hQ := Metric.tendstoUniformlyOn_iff.mp
      (signed_survival_uniform_interval hh hN hℓ (fun s hs => admissible_of_momentAdmissible (hI s hs)))
      δ hδ
    filter_upwards [hMesh, hN.eventually (eventually_gt_atTop (0 : ℝ)), parameter_eventually_mem hh hN hℓ,
      hε.abs.eventually (gt_mem_nhds (by simpa only [abs_zero] using hδ)), hQ] with i hi hNi hpi hεi hQi
    intro j hj hjTube
    let s := τ i + (j : ℝ) * ε i
    have hs : s ∈ Icc a b := by
      refine ⟨hi.2.1.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hi.1.le)), ?_⟩
      exact (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) hi.1.le) _).trans hi.2.2
    have hGrid : ⌊N i * s⌋₊ = n₀ i + j := by
      have he : N i * s = ((n₀ i + j : ℕ) : ℝ) := by
        simp only [s, τ, ε, Nat.cast_add]
        field_simp
      rw [he, Nat.floor_natCast]
    let q := N i ^ 2 * survival m Y (p i) (n₀ i + j)
    have hErr : |q - Q s| < δ := by
      have he := hQi s hs
      rw [dist_comm, Real.dist_eq, hGrid] at he
      exact he
    have hUse := hδDrift (ε i) (q - Q s) s (y i j) hεi hErr hs
      (hTube s hs _ hjTube)
    change ‖momentDiscreteDrift m (ε i) (Q s + (q - Q s)) (y i j) -
      F s (y i j)‖ < η at hUse
    rw [show Q s + (q - Q s) = q by ring] at hUse
    have hRec := momentState_succ hh hpi hNi.ne' (n₀ i + j)
    change y i (j + 1) = y i j + ε i • momentDiscreteDrift m (ε i) q (y i j) at hRec
    rw [hRec, add_sub_cancel_left, ← smul_sub, norm_smul_of_nonneg hi.1.le]
    exact mul_le_mul_of_nonneg_left hUse.le hi.1.le
  have hDiff := tendsto_stopped_euler_endpoint (a := a) (b := b) (by linarith)
    hK hε hMesh (fun s hs => (moment_reference_hasDerivAt (hI s hs)).hasDerivWithinAt)
    hCont hLip hInit' hStep
  have hzEnd : Tendsto (fun i => z (τ i + (n i : ℝ) * ε i)) l (𝓝 (z t)) :=
    (moment_reference_hasDerivAt ht).continuousAt.tendsto.comp (htEnd.congr' hEnd.symm)
  have hd : Tendsto (fun i => y i (n i) - z (τ i + (n i : ℝ) * ε i)) l (𝓝 0) := by
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hDiff
  have hLim := hd.add hzEnd
  simp only [sub_add_cancel, zero_add] at hLim
  refine hLim.congr' ?_
  filter_upwards [hGeneration] with i hi
  change n i + n₀ i = _ at hi
  simp only [y, Nat.add_comm (n₀ i), hi, p]

private theorem signed_tilted_moments_moving {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [l.NeBot] {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    {N ℓ T : ι → ℝ} {lam t : ℝ} (hN : Tendsto N l atTop) (hℓ : Tendsto ℓ l (𝓝 lam))
    (hT : Tendsto T l (𝓝 t)) (ht : MomentAdmissible (kappa m Y ^ 2 * lam) t)
    (j : ℕ) (hj : j ≤ 3) :
    Tendsto (fun i => N i ^ ((1 : ℤ) - j) * tiltedMoment m Y
      (criticalParameter m Y + ℓ i / N i ^ 2) ⌊N i * T i⌋₊ j)
      l (𝓝 (∫ x in Ioi (0 : ℝ), x ^ j * profile (kappa m Y ^ 2 * lam) t x)) := by
  have hLim := moment_state_limit_moving h hN hℓ hT ht
  have hQ := (signed_ordinary_limits_moving h hN hℓ hT (admissible_of_momentAdmissible ht)).1
  have hV := (continuous_latticeFromState m).continuousAt.tendsto.comp
    ((tendsto_inv_atTop_zero.comp hN).prodMk_nhds (hQ.prodMk_nhds hLim))
  rw [latticeFromState_zero] at hV
  have hV' : Tendsto (fun i => latticeVector m Y (N i) (ℓ i) (T i)) l
      (𝓝 (latticeReference (kappa m Y ^ 2 * lam) t)) := by
    refine hV.congr' ?_
    filter_upwards [hN.eventually (eventually_gt_atTop (0 : ℝ)), parameter_eventually_mem h hN hℓ]
      with i hNi hpi
    exact (lattice_vector_state h hNi.ne' (t := T i) hpi).symm
  rw [latticeReference_eq ht] at hV'
  have hbit : Tendsto (fun i => windowLatticeMoment m Y (N i) (ℓ i) j (T i)) l
      (𝓝 (∫ x in Ioi (0 : ℝ), x ^ j * profile (kappa m Y ^ 2 * lam) t x)) := by
    interval_cases j
    · exact continuous_fst.continuousAt.tendsto.comp hV'
    · exact (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hV'
    · exact (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hV'
    · exact (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hV'
  refine hbit.congr' ?_
  filter_upwards [hN.eventually (eventually_gt_atTop (0 : ℝ))] with i hi
  exact windowLatticeMoment_eq hi.ne' j

/-- The locally uniform finite tilted-moment assertion of Theorem 1.1(ii). -/
theorem signed_tilted_moments_proof {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (lam : ℝ → ℝ) (l : ℝ) (hlam : Tendsto lam atTop (𝓝 l)) (j : ℕ) (hj : j ≤ 3) :
    TendstoLocallyUniformlyOn
      (fun (N : ℝ) (t : ℝ) =>
        N ^ ((1 : ℤ) - j) * tiltedMoment m Y (criticalParameter m Y + lam N / N ^ 2) ⌊N * t⌋₊ j)
      (fun t => ∫ x in Set.Ioi (0 : ℝ), x ^ j * profile (kappa m Y ^ 2 * l) t x) atTop
      {t | MomentAdmissible (kappa m Y ^ 2 * l) t} := by
  let c := kappa m Y ^ 2 * l
  let D := {t | MomentAdmissible c t}
  change TendstoLocallyUniformlyOn _ _ _ D
  apply locallyUniformlyOn_of_moving
  · intro t ht
    have : NeBot (𝓝[D] t) := nhdsWithin_neBot_of_mem ht
    exact signed_tilted_moments_moving h tendsto_fst (hlam.comp tendsto_fst)
      (tendsto_snd.mono_right nhdsWithin_le_nhds) ht j hj
  · have hu : Continuous (signedSine c) :=
      continuous_signedSine.comp (show Continuous (fun s : ℝ => (c, s)) by fun_prop)
    have hv : Continuous (signedCos c) :=
      continuous_signedCos.comp (show Continuous (fun s : ℝ => (c, s)) by fun_prop)
    apply ContinuousOn.congr (f := fun s => 4 / signedSine c s ^ 2 * (Nat.factorial j : ℝ) *
      (signedSine c s / (2 * signedCos c s)) ^ (j + 1))
    · exact ((continuousOn_const.div (hu.continuousOn.pow 2) (fun s hs =>
        pow_ne_zero _ (signedSine_pos_of_momentAdmissible hs).ne')).mul continuousOn_const).mul
        ((hu.continuousOn.div (hv.const_mul 2).continuousOn (fun s hs =>
          mul_ne_zero (by norm_num) (signedCos_pos_of_momentAdmissible hs).ne')).pow _)
    · exact fun s hs => integral_pow_mul_profile_of_momentAdmissible hs j


end

end DerridaRetaux
