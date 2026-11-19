module

public import DerridaRetaux.Window.ShortLimit
public import DerridaRetaux.FreeEnergy.Geometric
public import DerridaRetaux.Imported.SeedFamily
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! # Transfer from a geometric profile to positive free energy -/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace DerridaRetaux

private lemma atom_le_of_scaled_coeff_le {m : ℕ} (hm : 2 ≤ m)
    {R : ℝ} (hR : 0 < R) {μ ν : PMF ℕ} {k : ℕ} (hk : k ≠ 0)
    (h : R ^ 2 * tiltedCoeff m μ k ≤ R ^ 2 * tiltedCoeff m ν k) : μ k ≤ ν k := by
  have hm0 : 0 < (m : ℝ) := by linarith [SeedFamily.two_le_real hm]
  rw [tiltedCoeff_of_ne_zero _ _ hk, tiltedCoeff_of_ne_zero _ _ hk,
    ← mul_assoc, ← mul_assoc] at h
  exact (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    ((mul_le_mul_iff_right₀ (mul_pos (sq_pos_of_pos hR)
      (mul_pos (SeedFamily.beta_pos hm) (pow_pos hm0 _)))).mp
        (by simpa only [mul_assoc] using h))

private lemma summable_truncated_geometric_mean (m : ℕ) (R a b L : ℝ) :
    Summable (pmfMeanTerm (truncatedGeometricLaw m R a b L)) := by
  apply summable_of_ne_finset_zero (s := Finset.range (⌊L * R⌋₊ + 1))
  intro k hk
  have hk' : ⌊L * R⌋₊ < k := by simpa [Finset.mem_range] using hk
  have hk0 : k ≠ 0 := by omega
  have hcut : ¬ (k : ℝ) ≤ L * R := fun h => (not_le_of_gt hk') (Nat.le_floor h)
  simp [pmfMeanTerm, truncatedGeometricLaw_apply_pos m R a b L hk0, hcut]

/-- The cutoff-four seed used for the real-scale iteration. -/
def transferSeed (m : ℕ) (R : ℝ) : PMF ℕ := truncatedGeometricLaw m R 1 1 4

private lemma seed_mean (m : ℕ) (R : ℝ) : Summable (pmfMeanTerm (transferSeed m R)) :=
  summable_truncated_geometric_mean m R 1 1 4

private lemma geometricV_seed (s : ℝ) : geometricV 1 1 s = 1 - s / 2 := by
  norm_num [geometricV, signedCos_zero, signedSine_zero]

private lemma geometric_seed_at_exit :
    geometricA 1 1 (3 / 2) = 16 ∧ geometricB 1 1 (3 / 2) = 4 := by
  norm_num [geometricA, geometricB, geometricV_seed, geometricVPrime,
    signedCos_zero, signedSine_zero]

private lemma floor_time_le {R t : ℝ} (hR : 0 < R) (ht : 0 ≤ t) :
    (⌊t * R⌋₊ : ℝ) / R ≤ t :=
  (div_le_iff₀ hR).mpr (Nat.floor_le (mul_nonneg ht hR.le))

private lemma floor_amplitude_slope {a b t : ℝ} (ht : 0 ≤ t)
    (hv : geometricV a b t ≠ 0) :
    Tendsto (fun R : ℝ => geometricA a b ((⌊t * R⌋₊ : ℝ) / R)) atTop
      (𝓝 (geometricA a b t)) ∧
    Tendsto (fun R : ℝ => geometricB a b ((⌊t * R⌋₊ : ℝ) / R)) atTop
      (𝓝 (geometricB a b t)) := by
  have hf := tendsto_nat_floor_mul_div_atTop (R := ℝ) ht
  exact ⟨(hasDerivAt_geometricA hv).continuousAt.tendsto.comp hf,
    (hasDerivAt_geometricB hv).continuousAt.tendsto.comp hf⟩

private lemma seed_atom_comparison {m : ℕ} (hm : 2 ≤ m)
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r) {ν : PMF ℕ}
    (hvalid : GeometricLawValid m (r * R) 1 1)
    {A B E : ℝ} (hA : 2 / r ^ 2 ≤ A) (hB : 1 / r ≤ B) (hE : E ≤ 1 / r ^ 2)
    (hlower : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ 4 * (r * R) →
      A * Real.exp (B * (k / R)) - E ≤ R ^ 2 * tiltedCoeff m ν k) :
    ∀ k : ℕ, k ≠ 0 → transferSeed m (r * R) k ≤ ν k := by
  intro k hk
  by_cases hcut : (k : ℝ) ≤ 4 * (r * R)
  · have hk1 : 1 ≤ k := by omega
    apply atom_le_of_scaled_coeff_le hm hR hk
    have heq : (k : ℝ) / (r * R) = (1 / r) * (k / R) := by
      field_simp
    have hs : R ^ 2 * tiltedCoeff m (transferSeed m (r * R)) k =
        Real.exp ((1 / r) * (k / R)) / r ^ 2 := by
      have h := truncatedGeometricLaw_scaled_coeff hvalid 4 hk1
      rw [ite_eq_left hcut, one_mul, one_mul, heq, mul_pow] at h
      change r ^ 2 * R ^ 2 * tiltedCoeff m (transferSeed m (r * R)) k = _ at h
      apply (eq_div_iff (pow_ne_zero 2 hr.ne')).mpr
      linarith only [h, show R ^ 2 * tiltedCoeff m (transferSeed m (r * R)) k * r ^ 2 =
        r ^ 2 * R ^ 2 * tiltedCoeff m (transferSeed m (r * R)) k by ring]
    rw [hs]
    have hx : 0 ≤ (k : ℝ) / R := by positivity
    have hexp : Real.exp ((1 / r) * (k / R)) ≤ Real.exp (B * (k / R)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hB hx)
    have hexp1 : 1 ≤ Real.exp ((1 / r) * (k / R)) := Real.one_le_exp (by positivity)
    have hAn : 0 ≤ A := le_trans (by positivity : 0 ≤ 2 / r ^ 2) hA
    have hprod := mul_le_mul hA hexp (Real.exp_nonneg _) hAn
    have hgap := mul_le_mul_of_nonneg_left hexp1 (by positivity : 0 ≤ 1 / r ^ 2)
    apply le_trans _ (hlower k hk1 hcut)
    rw [show 2 / r ^ 2 * Real.exp ((1 / r) * (k / R)) =
      2 * (Real.exp ((1 / r) * (k / R)) / r ^ 2) by ring] at hprod
    rw [show 1 / r ^ 2 * Real.exp ((1 / r) * (k / R)) =
      Real.exp ((1 / r) * (k / R)) / r ^ 2 by ring] at hgap
    linarith
  · rw [transferSeed, truncatedGeometricLaw_apply_pos _ _ _ _ _ hk, ite_eq_right hcut]
    exact bot_le

/-- After `⌊3R/2⌋` generations the seed dominates the seed at scale `R/2`. -/
theorem seed_dominates_half_scale {m : ℕ} (hm : 2 ≤ m) :
    ∀ᶠ R : ℝ in atTop, ∀ k : ℕ, k ≠ 0 →
      transferSeed m (R / 2) k ≤ iteratedLaw m (transferSeed m R) ⌊(3 / 2 : ℝ) * R⌋₊ k := by
  obtain ⟨R0, Q, _, _, _, hR0, hQ, _, _, _, htraj⟩ :=
    geometric_trajectories hm (a := 1) (b := 1) (L := 4) (t := 3 / 2)
      (by norm_num) (by norm_num) (by norm_num) (fun s hs => by
        rw [geometricV_seed]
        linarith [hs.2])
  obtain ⟨Rv, _, hvalid⟩ := geometric_law_large_real_scale hm (a := 1) (by norm_num) 1
  have hf := floor_amplitude_slope (a := 1) (b := 1) (t := 3 / 2) (by norm_num)
    (by norm_num [geometricV_seed])
  rw [geometric_seed_at_exit.1, geometric_seed_at_exit.2] at hf
  filter_upwards [eventually_ge_atTop R0, eventually_ge_atTop (2 * Rv),
    eventually_ge_atTop Q, hf.1.eventually_const_lt (show (8 : ℝ) < 16 by norm_num),
    hf.2.eventually_const_lt (show (2 : ℝ) < 4 by norm_num)] with R hR hRv hRQ hA hB
  have hRp : 0 < R := hR0.trans_le hR
  have htime := floor_time_le hRp (show (0 : ℝ) ≤ 3 / 2 by norm_num)
  have h := ((htraj R hR).2 _ (Or.inr rfl) _ htime).2.2.2.1
  have hcut : GeometricLawValid m ((1 / 2 : ℝ) * R) 1 1 :=
    hvalid _ (by linarith)
  have hE : Q / R ≤ 1 := (div_le_iff₀ hRp).mpr (by simpa using hRQ)
  rw [show R / 2 = (1 / 2 : ℝ) * R by ring]
  refine seed_atom_comparison hm hRp (r := 1 / 2) (by norm_num) hcut
    (by norm_num; exact hA.le) (by norm_num; exact hB.le)
    (by norm_num; linarith) ?_
  intro k hk hkcut
  have hcone : (k : ℝ) + (⌊(3 / 2 : ℝ) * R⌋₊ : ℝ) ≤ 4 * R := by
    linarith [Nat.floor_le (show 0 ≤ (3 / 2 : ℝ) * R by positivity)]
  exact (abs_le.mp (h k hk hcone)).1 |> fun hl => by
    simp only [transferSeed, iteratedCoeff] at hl ⊢
    linarith only [hl]

private lemma terminal_seed_coeff {m : ℕ} (hm : 2 ≤ m)
    {S : ℝ} (hS : 0 < S) (hv : SeedFamily.mass m S ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) (hcut : (k : ℝ) ≤ 2 * S) :
    tiltedCoeff m (SeedFamily.pmf hm S) k = Real.exp (k / S) / S ^ 2 := by
  have hk0 : k ≠ 0 := by omega
  have hkS : k ≤ SeedFamily.cutoff S := Nat.le_floor hcut
  rw [tiltedCoeff_of_ne_zero _ _ hk0, SeedFamily.pmf_toReal_apply hm hS hv,
    SeedFamily.weight, ite_eq_right hk0, mul_assoc,
    mul_comm ((m : ℝ) ^ k),
    SeedFamily.positiveWeight_tilted_eq hm hS ⟨hk, hkS⟩]
  field_simp [(SeedFamily.beta_pos hm).ne', hS.ne']

private lemma seed_terminal_domination {m : ℕ} (hm : 2 ≤ m)
    {R S : ℝ} (hR : 0 < R) (hRS : R ≤ S) (hSR : 2 * S ≤ 4 * R)
    (hv : GeometricLawValid m R 1 1) (hS : SeedFamily.mass m S ≤ 1) :
    ∀ k : ℕ, k ≠ 0 → SeedFamily.pmf hm S k ≤ transferSeed m R k := by
  intro k hk
  have hk1 : 1 ≤ k := by omega
  have hSp := hR.trans_le hRS
  by_cases hcut : (k : ℝ) ≤ 2 * S
  · apply atom_le_of_scaled_coeff_le hm hR hk
    have h := truncatedGeometricLaw_scaled_coeff hv 4 hk1
    rw [ite_eq_left (hcut.trans hSR), one_mul, one_mul] at h
    rw [transferSeed, h, terminal_seed_coeff hm hSp hS hk1 hcut]
    have hdiv : (k : ℝ) / S ≤ (k : ℝ) / R := by
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg k) hR hRS
    have hsq : R ^ 2 ≤ S ^ 2 := by gcongr
    calc
      _ = R ^ 2 / S ^ 2 * Real.exp (k / S) := by ring
      _ ≤ 1 * Real.exp (k / R) :=
        mul_le_mul ((div_le_one (sq_pos_of_pos hSp)).mpr hsq)
          (Real.exp_le_exp.mpr hdiv) (Real.exp_nonneg _) zero_le_one
      _ = _ := one_mul _
  · have hkcut : ¬ k ≤ SeedFamily.cutoff S := fun h =>
      hcut ((Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity)))
    have hz : (SeedFamily.pmf hm S k).toReal = 0 := by
      rw [SeedFamily.pmf_toReal_apply hm hSp hS, SeedFamily.weight, ite_eq_right hk,
        SeedFamily.positiveWeight, ite_eq_right (fun h => hkcut h.2)]
    rw [(ENNReal.toReal_eq_zero_iff _).mp hz |>.resolve_right (PMF.apply_ne_top _ _)]
    exact bot_le

/-- The integer restart costs of the successive halvings sum to at most `3R`. -/
theorem seed_exit_energy {m : ℕ} (hm : 2 ≤ m) :
    ∃ R0 F : ℝ, 0 < R0 ∧ 0 < F ∧
      ∀ R ≥ R0, F * (m : ℝ) ^ (-3 * R) ≤ freeEnergy m (transferSeed m R) := by
  obtain ⟨Rv, _, hvalid⟩ := geometric_law_large_real_scale hm (a := 1) (by norm_num) 1
  obtain ⟨Rh, hhalf⟩ := eventually_atTop.mp (seed_dominates_half_scale hm)
  obtain ⟨Rs, hs⟩ := eventually_atTop.mp (SeedFamily.eventually_free_energy_pos hm)
  let R0 := max 1 (max Rv (max Rh Rs))
  have hR0 : 0 < R0 := zero_lt_one.trans_le (le_max_left _ _)
  have hR0v : Rv ≤ R0 := (le_max_left _ _).trans (le_max_right _ _)
  have hR0h : Rh ≤ R0 := (le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hR0s : Rs ≤ R0 := (le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hS : R0 ≤ 2 * R0 := by linarith
  obtain ⟨hSp, hSv, _, F, hF, _, _, _, hFp, _⟩ := hs _ (hR0s.trans hS)
  have hSsum : Summable (pmfMeanTerm (SeedFamily.pmf hm (2 * R0))) := by
    apply (SeedFamily.summable_first_moment hm hSp hSv).of_nonneg_of_le
    · intro k
      unfold pmfMeanTerm
      positivity
    · intro k
      unfold pmfMeanTerm
      have hm1 : (1 : ℝ) ≤ m := by linarith [SeedFamily.two_le_real hm]
      have hp := one_le_pow₀ (n := k) hm1
      calc
        _ = (k : ℝ) * 1 * (SeedFamily.pmf hm (2 * R0) k).toReal := by ring
        _ ≤ _ := by gcongr
  have hFeq := tendsto_nhds_unique hF (freeEnergy_tendsto hm _ hSsum)
  refine ⟨R0, F, hR0, hFp, ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by linarith [SeedFamily.two_le_real hm]
  have hm0 : (0 : ℝ) < m := zero_lt_one.trans_le hm1
  have claim (d : ℕ) : ∀ R ≥ R0, R < (2 : ℝ) ^ d * R0 →
      F * (m : ℝ) ^ (-3 * R) ≤ freeEnergy m (transferSeed m R) := by
    induction d with
    | zero =>
      intro R hR hbound
      simp at hbound
      exact (not_lt_of_ge hR hbound).elim
    | succ d ih =>
      intro R hR hbound
      have hRp := hR0.trans_le hR
      by_cases hterminal : R < 2 * R0
      · have hatom := seed_terminal_domination hm hRp hterminal.le
          (by linarith) (hvalid _ (hR0v.trans hR)) hSv
        have hle := freeEnergy_mono_of_pmfCdf hm (pmfCdf_le_of_positive_atom_le hatom)
          hSsum (seed_mean m R)
        rw [← hFeq] at hle
        exact (mul_le_of_le_one_right hFp.le
          (Real.rpow_le_one_of_one_le_of_nonpos hm1 (by linarith))).trans hle
      · have hhalfR : R0 ≤ R / 2 := by linarith [le_of_not_gt hterminal]
        have hd : R / 2 < (2 : ℝ) ^ d * R0 := by rw [pow_succ] at hbound; linarith
        have hrec := ih _ hhalfR hd
        let n := ⌊(3 / 2 : ℝ) * R⌋₊
        have hcdf := pmfCdf_le_of_positive_atom_le (hhalf R (hR0h.trans hR))
        have hle := freeEnergy_mono_of_pmfCdf hm hcdf (seed_mean m (R / 2))
          (summable_iterated_pmfMean (by omega) _ (seed_mean m R) n)
        rw [freeEnergy_restart hm _ (seed_mean m R) n]
        have htime : (n : ℝ) ≤ 3 / 2 * R := Nat.floor_le (by positivity)
        calc
          _ ≤ F * (m : ℝ) ^ (-3 * (R / 2) - n) := by
            gcongr
            linarith
          _ = (F * (m : ℝ) ^ (-3 * (R / 2))) / (m : ℝ) ^ n := by
            rw [Real.rpow_sub hm0, Real.rpow_natCast, mul_div_assoc]
          _ ≤ _ := div_le_div_of_nonneg_right (hrec.trans hle) (by positivity)
  intro R hR
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt (R / R0) (show (1 : ℝ) < 2 by norm_num)
  exact claim d R hR ((div_lt_iff₀ hR0).mp hd)

/-- The first forward pole when the initial invariant `a - b²` is positive. -/
def transferPole (a b : ℝ) : ℝ :=
  2 / Real.sqrt (a - b ^ 2) * (Real.pi / 2 - Real.arctan (b / Real.sqrt (a - b ^ 2)))

private lemma transferPole_pos {a b : ℝ} (h : b ^ 2 < a) :
    0 < transferPole a b :=
  mul_pos (div_pos (by norm_num) (Real.sqrt_pos_of_pos (sub_pos.mpr h)))
    (sub_pos.mpr (Real.arctan_lt_pi_div_two _))

private lemma transferPole_continuous_amplitude {a b : ℝ} (h : b ^ 2 < a) :
    ContinuousAt (fun x => transferPole x b) a := by
  have hd : ContinuousAt (fun x : ℝ => Real.sqrt (x - b ^ 2)) a := by fun_prop
  have hdn : Real.sqrt (a - b ^ 2) ≠ 0 := (Real.sqrt_pos_of_pos (sub_pos.mpr h)).ne'
  exact (continuousAt_const.div hd hdn).mul
    (continuousAt_const.sub (Real.continuous_arctan.continuousAt.comp
      (continuousAt_const.div hd hdn)))

private lemma geometric_pole_coordinates {a b : ℝ} (h : b ^ 2 < a) (s : ℝ) :
    let d := Real.sqrt (a - b ^ 2)
    let θ := Real.arctan (b / d)
    geometricV a b s = Real.cos (θ + d * (s / 2)) / Real.cos θ ∧
    -2 * geometricVPrime a b s = d * Real.sin (θ + d * (s / 2)) / Real.cos θ := by
  dsimp only
  let d := Real.sqrt (a - b ^ 2)
  have hd : 0 < d := Real.sqrt_pos_of_pos (sub_pos.mpr h)
  have hd2 : d ^ 2 = a - b ^ 2 := Real.sq_sqrt (sub_nonneg.mpr h.le)
  simp only [geometricV, geometricVPrime,
    signedCos_of_pos (sub_pos.mpr h), signedSine_of_pos (sub_pos.mpr h)]
  change Real.cos (d * (s / 2)) - b * (Real.sin (d * (s / 2)) / d) =
      Real.cos (Real.arctan (b / d) + d * (s / 2)) / Real.cos (Real.arctan (b / d)) ∧
    -2 * (-( (a - b ^ 2) / 2) * (Real.sin (d * (s / 2)) / d) -
      b / 2 * Real.cos (d * (s / 2))) =
      d * Real.sin (Real.arctan (b / d) + d * (s / 2)) / Real.cos (Real.arctan (b / d))
  rw [← hd2, Real.cos_add, Real.sin_add, Real.sin_arctan, Real.cos_arctan]
  have hs : Real.sqrt (1 + (b / d) ^ 2) ≠ 0 := by positivity
  constructor <;> field_simp
  all_goals ring

private lemma geometricV_pos_before_pole {a b s : ℝ} (h : b ^ 2 < a)
    (hs : 0 ≤ s) (ht : s < transferPole a b) : 0 < geometricV a b s := by
  rw [(geometric_pole_coordinates h s).1]
  let d := Real.sqrt (a - b ^ 2)
  let θ := Real.arctan (b / d)
  have hd : 0 < d := Real.sqrt_pos_of_pos (sub_pos.mpr h)
  have hθ := Real.arctan_mem_Ioo (b / d)
  have hprod := mul_lt_mul_of_pos_left ht hd
  have heq : d * transferPole a b = 2 * (Real.pi / 2 - θ) := by
    unfold transferPole
    change d * (2 / d * (Real.pi / 2 - θ)) = _
    field_simp
  rw [heq] at hprod
  change 0 < Real.cos (θ + d * (s / 2)) / Real.cos θ
  exact div_pos (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [hθ.1, mul_nonneg hd.le hs], by linarith⟩) (Real.cos_arctan_pos _)

private lemma geometricB_at_pole_distance {a b : ℝ} (h : b ^ 2 < a) (ε : ℝ) :
    let d := Real.sqrt (a - b ^ 2)
    geometricB a b (transferPole a b - ε) =
      d * Real.cos (d * ε / 2) / Real.sin (d * ε / 2) := by
  let d := Real.sqrt (a - b ^ 2)
  let θ := Real.arctan (b / d)
  have hd : 0 < d := Real.sqrt_pos_of_pos (sub_pos.mpr h)
  have harg : θ + d * ((transferPole a b - ε) / 2) = Real.pi / 2 - d * ε / 2 := by
    unfold transferPole
    change θ + d * ((2 / d * (Real.pi / 2 - θ) - ε) / 2) = _
    field_simp
    ring
  obtain ⟨hV, hV'⟩ := geometric_pole_coordinates h (transferPole a b - ε)
  change geometricV a b _ = Real.cos (θ + d * ((transferPole a b - ε) / 2)) / Real.cos θ at hV
  change -2 * geometricVPrime a b _ =
    d * Real.sin (θ + d * ((transferPole a b - ε) / 2)) / Real.cos θ at hV'
  rw [harg, Real.cos_pi_div_two_sub] at hV
  rw [harg, Real.sin_pi_div_two_sub] at hV'
  rw [geometricB, hV, hV', div_div_div_cancel_right₀ (Real.cos_arctan_pos _).ne']

private lemma geometricA_eq_invariant {a b t : ℝ} (hv : geometricV a b t ≠ 0) :
    geometricA a b t = a - b ^ 2 + geometricB a b t ^ 2 := by
  unfold geometricA geometricB
  field_simp
  nlinarith only [geometricV_invariant a b t]

/-- The rescaled slope and amplitude have limits two and four at the pole. -/
theorem geometric_pole_asymptotics {a b : ℝ} (h : b ^ 2 < a) :
    Tendsto (fun ε => ε * geometricB a b (transferPole a b - ε)) (𝓝[>] 0) (𝓝 2) ∧
    Tendsto (fun ε => ε ^ 2 * geometricA a b (transferPole a b - ε)) (𝓝[>] 0) (𝓝 4) := by
  let d := Real.sqrt (a - b ^ 2)
  let x : ℝ → ℝ := fun ε => d * ε / 2
  have hd : 0 < d := Real.sqrt_pos_of_pos (sub_pos.mpr h)
  have hx : Tendsto x (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt x 0 := by fun_prop
    simpa only [show x 0 = 0 by simp [x]] using hc.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hx0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), x ε ≠ 0 := hε.mono fun ε hε' =>
    ne_of_gt (by dsimp [x]; positivity)
  have hx' : Tendsto x (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hx, hx0⟩
  have hsin := Real.tendsto_sin_div_nhdsNE_zero.comp hx'
  have hcos : Tendsto (fun ε => Real.cos (x ε)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [Real.cos_zero, Function.comp_def] using Real.continuous_cos.continuousAt.tendsto.comp hx
  have hratio : Tendsto (fun ε => 2 * Real.cos (x ε) / (Real.sin (x ε) / x ε))
      (𝓝[>] 0) (𝓝 2) := by
    convert (hcos.const_mul 2).div hsin one_ne_zero using 1
    · funext ε
      rfl
    · norm_num
  have hB : Tendsto (fun ε => ε * geometricB a b (transferPole a b - ε)) (𝓝[>] 0) (𝓝 2) := by
    apply hratio.congr'
    filter_upwards [hx0] with ε hε'
    rw [geometricB_at_pole_distance h]
    change 2 * Real.cos (x ε) / (Real.sin (x ε) / x ε) =
      ε * (d * Real.cos (x ε) / Real.sin (x ε))
    rw [div_div_eq_mul_div, ← mul_div_assoc]
    dsimp [x]
    ring
  refine ⟨hB, ?_⟩
  have hz : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim : Tendsto (fun ε => ε ^ 2 * (a - b ^ 2) +
      (ε * geometricB a b (transferPole a b - ε)) ^ 2) (𝓝[>] 0) (𝓝 4) := by
    convert ((hz.pow 2).mul_const (a - b ^ 2)).add (hB.pow 2) using 1
    norm_num
  apply hlim.congr'
  filter_upwards [hε, hz.eventually_lt_const (transferPole_pos h)] with ε hp hlt
  rw [geometricA_eq_invariant (geometricV_pos_before_pole h (by linarith) (by linarith)).ne']
  ring

/-- Local uniform convergence of the rescaled positive atoms on each bounded mass range. -/
def GeometricProfileLimit (m : ℕ) (μ : ℝ → PMF ℕ) (a b : ℝ) : Prop :=
  ∀ L > 0, ∀ η > 0, ∀ᶠ R : ℝ in atTop, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ L * R →
    |R ^ 2 * tiltedCoeff m (μ R) k - a * Real.exp (b * (k / R))| < η

private lemma profile_barriers {m : ℕ} {μ : ℝ → PMF ℕ} {a b : ℝ}
    (hprof : GeometricProfileLimit m μ a b) {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ L * R →
      (a - δ) * Real.exp (b * (k / R)) ≤ R ^ 2 * tiltedCoeff m (μ R) k ∧
      R ^ 2 * tiltedCoeff m (μ R) k ≤ (a + δ) * Real.exp (b * (k / R)) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hprof L hL _ (mul_pos hδ (Real.exp_pos (-(|b| * L))))] with R hR hRprof
  intro k hk hcut
  have hx : 0 ≤ (k : ℝ) / R := by positivity
  have hxL := (div_le_iff₀ hR).mpr hcut
  have he : -( |b| * L) ≤ b * (k / R) := by
    calc
      _ ≤ -|b| * (k / R) := by
        rw [neg_mul, neg_le_neg_iff]
        gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (neg_abs_le b) hx
  have hgap := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hδ.le
  obtain ⟨hl, hu⟩ := abs_lt.mp (hRprof k hk hcut)
  constructor <;> linarith only [hgap, hl, hu,
    show (a - δ) * Real.exp (b * (k / R)) =
      a * Real.exp (b * (k / R)) - δ * Real.exp (b * (k / R)) by ring,
    show (a + δ) * Real.exp (b * (k / R)) =
      a * Real.exp (b * (k / R)) + δ * Real.exp (b * (k / R)) by ring]

private lemma near_pole_seed_domination {m : ℕ} (hm : 2 ≤ m) {a b t r L : ℝ}
    (ha : b ^ 2 < a) (ht : 0 ≤ t) (htp : t < transferPole a b) (hr : 0 < r)
    (hL : t + 4 * r ≤ L) (hA : 2 / r ^ 2 < geometricA a b t)
    (hB : 1 / r < geometricB a b t) :
    ∀ᶠ R : ℝ in atTop, GeometricLawValid m R a b ∧ ∀ k : ℕ, k ≠ 0 →
      transferSeed m (r * R) k ≤
        iteratedLaw m (truncatedGeometricLaw m R a b L) ⌊t * R⌋₊ k := by
  have ha0 : 0 < a := (sq_nonneg b).trans_lt ha
  have hL0 : 0 ≤ L := by linarith
  have hv (s : ℝ) (hs : s ∈ Icc 0 t) : 0 < geometricV a b s :=
    geometricV_pos_before_pole ha hs.1 (hs.2.trans_lt htp)
  obtain ⟨R0, Q, _, _, _, hR0, hQ, _, _, _, htraj⟩ :=
    geometric_trajectories hm ha0 hL0 ht hv
  obtain ⟨Rv, _, hvalid⟩ := geometric_law_large_real_scale hm (a := 1) (by norm_num) 1
  have hf := floor_amplitude_slope ht (hv t ⟨ht, le_rfl⟩).ne'
  filter_upwards [eventually_ge_atTop R0, eventually_ge_atTop (Rv / r),
    eventually_ge_atTop (Q * r ^ 2), hf.1.eventually_const_lt hA,
    hf.2.eventually_const_lt hB] with R hR hRv hRQ hAf hBf
  have hRp := hR0.trans_le hR
  have hrR : GeometricLawValid m (r * R) 1 1 :=
    hvalid _ (by rw [mul_comm]; exact (div_le_iff₀ hr).mp hRv)
  have hObs := (htraj R hR).2 _ (Or.inr rfl) _ (floor_time_le hRp ht)
  refine ⟨(htraj R hR).1, seed_atom_comparison hm hRp hr hrR (E := Q / R) hAf.le hBf.le ?_ ?_⟩
  · exact (div_le_iff₀ hRp).mpr (by
      rw [one_div_mul_eq_div]
      exact (le_div_iff₀ (sq_pos_of_pos hr)).mpr hRQ)
  · intro k hk hkcut
    have hcone : (k : ℝ) + (⌊t * R⌋₊ : ℝ) ≤ L * R := by
      calc
        _ ≤ 4 * (r * R) + t * R := add_le_add hkcut (Nat.floor_le (by positivity))
        _ = (t + 4 * r) * R := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hL hRp.le
    have hl := (abs_le.mp (hObs.2.2.2.1 k hk hcone)).1
    simp only [iteratedCoeff] at hl
    linarith only [hl]

private lemma transfer_energy_lower {m : ℕ} (hm : 2 ≤ m) {μ : ℝ → PMF ℕ} {a b : ℝ}
    (hab : b ^ 2 < a) (hprof : GeometricProfileLimit m μ a b)
    (hμ : ∀ᶠ R in atTop, Summable (pmfMeanTerm (μ R))) {u : ℝ}
    (hu : transferPole a b < u) :
    ∃ F v : ℝ, 0 < F ∧ v < u ∧
      ∀ᶠ R : ℝ in atTop, F * (m : ℝ) ^ (-v * R) ≤ freeEnergy m (μ R) := by
  have hz : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have hleft : Tendsto (fun δ : ℝ => a - δ) (𝓝[>] 0) (𝓝 a) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := a)).sub hz
  obtain ⟨δ, hδ, had, hTu⟩ := (hpos.and
    ((hleft.eventually_const_lt hab).and
      (((transferPole_continuous_amplitude hab).tendsto.comp hleft).eventually_lt_const hu))).exists
  let T := transferPole (a - δ) b
  have hT : 0 < T := transferPole_pos had
  have hT' : T < u := hTu
  have hlim := geometric_pole_asymptotics had
  have hsmall : 0 < min T ((u - T) / 2) := lt_min hT (by linarith)
  obtain ⟨r, hr, hrt, hAr, hBr⟩ := (hpos.and
    ((hz.eventually_lt_const hsmall).and
      ((hlim.2.eventually_const_lt (by norm_num : (2 : ℝ) < 4)).and
       (hlim.1.eventually_const_lt (by norm_num : (1 : ℝ) < 2))))).exists
  have hrp : 0 < r := hr
  let t := T - r
  let L := t + 4 * r + 1
  have ht : 0 ≤ t := by dsimp [t]; linarith [(lt_min_iff.mp hrt).1]
  have htp : t < T := by dsimp [t]; linarith
  have hL : 0 < L := by dsimp [L]; linarith
  have hAv : 2 / r ^ 2 < geometricA (a - δ) b t :=
    (div_lt_iff₀ (sq_pos_of_pos hrp)).mpr (by rw [mul_comm]; exact hAr)
  have hBv : 1 / r < geometricB (a - δ) b t :=
    (div_lt_iff₀ hrp).mpr (by rw [mul_comm]; exact hBr)
  obtain ⟨R0, F, hR0, hFp, hexit⟩ := seed_exit_energy hm
  have hs := near_pole_seed_domination hm had ht htp hrp
    (show t + 4 * r ≤ L by dsimp [L]; linarith) hAv hBv
  refine ⟨F, t + 3 * r, hFp, by dsimp [t]; linarith [(lt_min_iff.mp hrt).2], ?_⟩
  filter_upwards [hs, profile_barriers hprof hL hδ, hμ,
    eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (R0 / r)] with R hseed hbar hsum hR hR0r
  let ν := truncatedGeometricLaw m R (a - δ) b L
  let n := ⌊t * R⌋₊
  have hν := summable_truncated_geometric_mean m R (a - δ) b L
  have hνatom (k : ℕ) (hk : k ≠ 0) : ν k ≤ μ R k := by
    by_cases hcut : (k : ℝ) ≤ L * R
    · apply atom_le_of_scaled_coeff_le hm hR hk
      have hk1 : 1 ≤ k := by omega
      change R ^ 2 * tiltedCoeff m (truncatedGeometricLaw m R (a - δ) b L) k ≤ _
      rw [truncatedGeometricLaw_scaled_coeff hseed.1 L hk1, ite_eq_left hcut]
      exact (hbar k hk1 hcut).1
    · simp [ν, truncatedGeometricLaw_apply_pos _ _ _ _ _ hk, hcut]
  have hμν := freeEnergy_mono_of_pmfCdf hm (pmfCdf_le_of_positive_atom_le hνatom) hν hsum
  have hνseed := freeEnergy_mono_of_pmfCdf hm (pmfCdf_le_of_positive_atom_le hseed.2)
    (seed_mean m (r * R)) (summable_iterated_pmfMean (by omega) ν hν n)
  have hcost : (n : ℝ) ≤ t * R := Nat.floor_le (by positivity)
  have hm1 : (1 : ℝ) ≤ m := by linarith [SeedFamily.two_le_real hm]
  calc
    _ ≤ F * (m : ℝ) ^ (-3 * (r * R) - n) := by
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 ?_) hFp.le
      linarith only [hcost, show -(t + 3 * r) * R = -3 * (r * R) - t * R by ring]
    _ = (F * (m : ℝ) ^ (-3 * (r * R))) / (m : ℝ) ^ n := by
      rw [Real.rpow_sub (zero_lt_one.trans_le hm1), Real.rpow_natCast, mul_div_assoc]
    _ ≤ freeEnergy m ν := by
      rw [freeEnergy_restart hm ν hν n]
      exact div_le_div_of_nonneg_right
        ((hexit _ (by rw [mul_comm]; exact (div_le_iff₀ hrp).mp hR0r)).trans hνseed)
        (by positivity)
    _ ≤ _ := hμν

private lemma mean_summable_of_pgf_finite {m : ℕ} (hm : 2 ≤ m) {μ : PMF ℕ}
    (hfin : extPGF μ (ENNReal.ofReal m) ≠ ∞) : Summable (pmfMeanTerm μ) := by
  apply (summable_realPGF μ (Nat.cast_nonneg m) hfin).of_nonneg_of_le
  · intro k
    unfold pmfMeanTerm
    positivity
  · intro k
    have hk : k ≤ m ^ k := k.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hm k)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) ENNReal.toReal_nonneg

private lemma truncated_atom (μ : PMF ℕ) (u : ℝ) {k : ℕ} (hk : k ≠ 0) :
    truncatedLaw μ u k = if (k : ℝ) ≤ u then μ k else 0 := by
  classical
  rw [truncatedLaw, PMF.map_apply, tsum_eq_single k]
  · simp [truncateToZero, apply_ite (fun j : ℕ => k = j), hk]
  · intro j hj
    simp [truncateToZero, apply_ite (fun i : ℕ => k = i), Ne.symm hj, hk]

private lemma transfer_energy_upper {m : ℕ} (hm : 2 ≤ m) {μ : ℝ → PMF ℕ} {a b : ℝ}
    (hab : b ^ 2 < a) (hprof : GeometricProfileLimit m μ a b)
    (hfin : ∀ᶠ R in atTop, extPGF (μ R) (ENNReal.ofReal m) ≠ ∞)
    (hg : Tendsto (fun R => Real.log (realPGF (μ R) m) / R) atTop (𝓝 0))
    {v : ℝ} (hv : 0 < v) (hvp : v < transferPole a b) :
    ∀ᶠ R : ℝ in atTop, freeEnergy m (μ R) ≤ 2 * (m : ℝ) ^ (-v * R) := by
  let t := (v + transferPole a b) / 2
  have hvt : v < t := by dsimp [t]; linarith
  have ht : 0 < t := hv.trans hvt
  have htp : t < transferPole a b := by dsimp [t]; linarith
  let L := t + 1
  have hL : 0 < L := by dsimp [L]; linarith
  have hvL : v < L := by dsimp [L]; linarith
  have hz : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have hright : Tendsto (fun δ : ℝ => a + δ) (𝓝[>] 0) (𝓝 a) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := a)).add hz
  obtain ⟨δ, hδ, had, htδ⟩ := (hpos.and ((hright.eventually_const_lt hab).and
    (((transferPole_continuous_amplitude hab).tendsto.comp hright).eventually_const_lt htp))).exists
  obtain ⟨R0, _, _, _, _, C, hR0, _, _, _, _, hC, hObs⟩ :=
    upper_parameters_and_means hm ((sq_nonneg b).trans_lt had) hL.le ht.le
      (fun s hs => geometricV_pos_before_pole had hs.1 (hs.2.trans_lt htδ))
  have hm1 : (1 : ℝ) < m := by linarith [SeedFamily.two_le_real hm]
  have hm0 : (0 : ℝ) < m := zero_lt_one.trans hm1
  have hlog := Real.log_pos hm1
  have hCpos : 0 < C + 1 := by linarith
  have hn := tendsto_nat_floor_mul_div_atTop (R := ℝ) ht.le
  have hconst : Tendsto (fun R : ℝ => Real.log (C + 1) / R) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul (Real.log (C + 1))
  have hE1 : Tendsto (fun R : ℝ => Real.log (C + 1) / R -
      ((⌊t * R⌋₊ : ℝ) / R) * Real.log m) atTop (𝓝 (-t * Real.log m)) := by
    simpa only [zero_sub, neg_mul] using hconst.sub (hn.mul_const (Real.log m))
  have hlR : Tendsto (fun R : ℝ => Real.log R / R) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hlL : Tendsto (fun R : ℝ => Real.log (L * R) / R) atTop (𝓝 0) := by
    have hc : Tendsto (fun R : ℝ => Real.log L / R) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul (Real.log L)
    have hsum := hc.add hlR
    rw [add_zero] at hsum
    apply hsum.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hRp
    rw [Real.log_mul hL.ne' hRp.ne', add_div]
  have hE2 : Tendsto (fun R : ℝ => Real.log (L * R) / R - L * Real.log m +
      Real.log (realPGF (μ R) m) / R) atTop (𝓝 (-L * Real.log m)) := by
    simpa only [zero_sub, add_zero, neg_mul] using (hlL.sub_const (L * Real.log m)).add hg
  have hLlarge : ∀ᶠ R : ℝ in atTop, 2 ≤ L * R := by
    filter_upwards [eventually_ge_atTop (2 / L)] with R hR
    rw [mul_comm]
    exact (div_le_iff₀ hL).mp hR
  filter_upwards [eventually_ge_atTop R0, eventually_ge_atTop (1 : ℝ), hLlarge, hfin,
    profile_barriers hprof hL hδ,
    hE1.eventually_lt_const (by nlinarith only [mul_pos (sub_pos.mpr hvt) hlog] :
      -t * Real.log m < -v * Real.log m),
    hE2.eventually_lt_const (by nlinarith only [mul_pos (sub_pos.mpr hvL) hlog] :
      -L * Real.log m < -v * Real.log m)] with R hR hR1 hLR hfinR hbar hExp1 hExp2
  have hRp : 0 < R := zero_lt_one.trans_le hR1
  let ν := truncatedLaw (μ R) (L * R)
  let n := ⌊t * R⌋₊
  have hupper (k : ℕ) (hk : 1 ≤ k) :
      R ^ 2 * tiltedCoeff m ν k ≤ (a + δ) * Real.exp (b * (k / R)) := by
    have hk0 : k ≠ 0 := by omega
    by_cases hcut : (k : ℝ) ≤ L * R
    · simpa only [ν, tiltedCoeff_of_ne_zero _ _ hk0, truncated_atom _ _ hk0,
        ite_eq_left hcut] using (hbar k hk hcut).2
    · simp only [ν, tiltedCoeff_of_ne_zero _ _ hk0, truncated_atom _ _ hk0,
        ite_eq_right hcut, ENNReal.toReal_zero, mul_zero]
      exact mul_nonneg ((sq_nonneg b).trans had.le) (Real.exp_nonneg _)
  have hMean := (hObs R hR ν hupper n (floor_time_le hRp ht.le)).2.2.2.2.2.2.2
  have hμsum := mean_summable_of_pgf_finite hm hfinR
  have hνsum := summable_pmfMean_truncatedLaw hμsum (L * R)
  have hF := freeEnergy_le_mean_div hm ν hνsum n
  have hbase : freeEnergy m ν ≤ (m : ℝ) ^ (-v * R) := by
    have hcr : C / R ^ 2 ≤ C + 1 := by
      have hrsq : 1 ≤ R ^ 2 := one_le_pow₀ hR1
      exact (div_le_self hC hrsq).trans (by linarith)
    have he := mul_lt_mul_of_pos_right hExp1 hRp
    have he' : Real.log (C + 1) - (n : ℝ) * Real.log m ≤ (-v * R) * Real.log m := by
      rw [sub_mul, div_mul_cancel₀ _ hRp.ne',
        show (n : ℝ) / R * Real.log m * R = (n : ℝ) * Real.log m by field_simp] at he
      linarith only [he, show -v * Real.log m * R = (-v * R) * Real.log m by ring]
    calc
      _ ≤ (C + 1) / (m : ℝ) ^ n := hF.trans
        (div_le_div_of_nonneg_right (hMean.trans hcr) (by positivity))
      _ = Real.exp (Real.log (C + 1) - (n : ℝ) * Real.log m) := by
        rw [Real.exp_sub, Real.exp_log hCpos, Real.exp_nat_mul, Real.exp_log hm0]
      _ ≤ _ := by
        rw [Real.rpow_def_of_pos hm0, mul_comm (Real.log m)]
        exact Real.exp_le_exp.mpr he'
  have hG := one_le_realPGF (μ R) hm1.le (summable_realPGF _ hm0.le hfinR)
  have htail : truncationRemainder (μ R) (L * R) ≤ (m : ℝ) ^ (-v * R) := by
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinR)
      (extTruncationRemainder_le hm (μ R) hLR)
    rw [extTruncationRemainder_toReal hμsum, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), extPGF_toReal _ hm0.le hfinR] at hreal
    have he := mul_lt_mul_of_pos_right hExp2 hRp
    have he' : Real.log (L * R) - L * R * Real.log m + Real.log (realPGF (μ R) m) ≤
        (-v * R) * Real.log m := by
      rw [add_mul, sub_mul, div_mul_cancel₀ _ hRp.ne', div_mul_cancel₀ _ hRp.ne'] at he
      linarith only [he, show L * Real.log m * R = L * R * Real.log m by ring,
        show -v * Real.log m * R = (-v * R) * Real.log m by ring]
    have hGpos := zero_lt_one.trans_le hG
    refine hreal.trans ((Real.log_le_log_iff
      (mul_pos (mul_pos (mul_pos hL hRp) (Real.rpow_pos_of_pos hm0 _)) hGpos)
      (Real.rpow_pos_of_pos hm0 _)).mp ?_)
    rw [Real.log_mul (by positivity) hGpos.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hm0, Real.log_rpow hm0]
    simpa only [neg_mul, sub_eq_add_neg] using he'
  have hcomp := (freeEnergy_truncatedLaw_bounds hm hμsum (L * R)).2
  change freeEnergy m (μ R) - freeEnergy m ν ≤ truncationRemainder (μ R) (L * R) at hcomp
  linarith only [hcomp, hbase, htail]

/-- Lemma 5.3. The free energy is eventually positive and its normalized negative
logarithm converges to the pole of the limiting geometric profile. -/
theorem geometric_profile_transfer {m : ℕ} (hm : 2 ≤ m)
    {μ : ℝ → PMF ℕ} {a b : ℝ} (hab : b ^ 2 < a)
    (hprof : GeometricProfileLimit m μ a b)
    (hfin : ∀ᶠ R in atTop, extPGF (μ R) (ENNReal.ofReal m) ≠ ∞)
    (hg : Tendsto (fun R => Real.log (realPGF (μ R) m) / R) atTop (𝓝 0)) :
    (∀ᶠ R in atTop, 0 < freeEnergy m (μ R)) ∧
    Tendsto (fun R => -Real.log (freeEnergy m (μ R)) / (R * Real.log m))
      atTop (𝓝 (transferPole a b)) := by
  have hm1 : (1 : ℝ) < m := by linarith [SeedFamily.two_le_real hm]
  have hm0 : (0 : ℝ) < m := zero_lt_one.trans hm1
  have hlog := Real.log_pos hm1
  have hμ := hfin.mono fun R hR => mean_summable_of_pgf_finite hm hR
  obtain ⟨F, v, hF, _, hlower⟩ :=
    transfer_energy_lower hm hab hprof hμ (lt_add_one (transferPole a b))
  have hpos : ∀ᶠ R in atTop, 0 < freeEnergy m (μ R) :=
    hlower.mono fun R hR => (mul_pos hF (Real.rpow_pos_of_pos hm0 _)).trans_le hR
  have hcorr (c : ℝ) : Tendsto (fun R : ℝ => c / (R * Real.log m)) atTop (𝓝 0) := by
    have hc := tendsto_inv_atTop_zero.const_mul (c / Real.log m)
    simp only [mul_zero] at hc
    exact hc.congr (fun R => by simp only [div_eq_mul_inv, mul_inv_rev]; ring)
  refine ⟨hpos, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro u hu
    have hT := transferPole_pos hab
    obtain ⟨w, huw, hwT⟩ := exists_between (max_lt hu hT)
    have hw := (le_max_right u 0).trans_lt huw
    have huw' := (le_max_left u 0).trans_lt huw
    have hupper := transfer_energy_upper hm hab hprof hfin hg hw hwT
    filter_upwards [hpos, hupper, eventually_gt_atTop (0 : ℝ),
      (hcorr (Real.log 2)).eventually_lt_const (sub_pos.mpr huw')] with R hP hU hR hC
    have hD := mul_pos hR hlog
    have hle := Real.log_le_log hP hU
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hm0 _).ne',
      Real.log_rpow hm0] at hle
    apply (lt_div_iff₀ hD).mpr
    have hh := (div_lt_iff₀ hD).mp hC
    linarith only [hle, hh, show (-w * R) * Real.log m = -w * (R * Real.log m) by ring,
      show (w - u) * (R * Real.log m) = w * (R * Real.log m) - u * (R * Real.log m) by ring]
  · intro u hu
    obtain ⟨c, w, hc, hwu, hbound⟩ := transfer_energy_lower hm hab hprof hμ hu
    filter_upwards [hpos, hbound, eventually_gt_atTop (0 : ℝ),
      (hcorr (-Real.log c)).eventually_lt_const (sub_pos.mpr hwu)] with R hP hB hR hC
    have hD := mul_pos hR hlog
    have hle := Real.log_le_log (mul_pos hc (Real.rpow_pos_of_pos hm0 _)) hB
    rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos hm0 _).ne', Real.log_rpow hm0] at hle
    apply (div_lt_iff₀ hD).mpr
    have hh := (div_lt_iff₀ hD).mp hC
    linarith only [hle, hh, show (-w * R) * Real.log m = -w * (R * Real.log m) by ring,
      show (u - w) * (R * Real.log m) = u * (R * Real.log m) - w * (R * Real.log m) by ring]

private lemma short_profile_remaining_pole {κ t : ℝ} (hκ : 0 < κ)
    (ht : MomentAdmissible (κ ^ 2) t) :
    let a := 4 / signedSine (κ ^ 2) t ^ 2
    let b := -2 * (signedCos (κ ^ 2) t / signedSine (κ ^ 2) t)
    b ^ 2 < a ∧ transferPole a b = Real.pi / κ - t := by
  dsimp only
  let z := signedSine (κ ^ 2) t
  let w := signedCos (κ ^ 2) t
  let a := 4 / z ^ 2
  let b := -2 * (w / z)
  have hκ2 : 0 < κ ^ 2 := sq_pos_of_pos hκ
  have hz : 0 < z := signedSine_pos_of_momentAdmissible ht
  have hI : w ^ 2 + κ ^ 2 * z ^ 2 = 1 := signedCos_sq_add_mul_signedSine_sq _ _
  have hD : a - b ^ 2 = 4 * κ ^ 2 := by
    dsimp [a, b]
    field_simp
    linear_combination -4 * hI
  have hx := ht.2.resolve_left hκ2.not_ge
  rw [Real.sqrt_sq hκ.le] at hx
  have harg : κ * t - Real.pi / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [mul_pos hκ ht.1], by linarith [Real.pi_pos]⟩
  have hsqrt : Real.sqrt (a - b ^ 2) = 2 * κ := by
    rw [hD, show 4 * κ ^ 2 = (2 * κ) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have htan : b / (2 * κ) = Real.tan (κ * t - Real.pi / 2) := by
    dsimp [b, w, z]
    rw [signedCos_of_pos hκ2, signedSine_of_pos hκ2, Real.sqrt_sq hκ.le,
      Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub,
      Real.sin_pi_div_two, Real.cos_pi_div_two]
    field_simp
    ring
  change b ^ 2 < a ∧ transferPole a b = _
  refine ⟨sub_pos.mp (hD.symm ▸ (by positivity : 0 < 4 * κ ^ 2)), ?_⟩
  unfold transferPole
  rw [hsqrt, htan, Real.arctan_tan harg.1 harg.2]
  field_simp
  ring

private def supercriticalParameter (pc R : ℝ) : ℝ := pc + 1 / R ^ 2

private lemma supercriticalParameter_tendsto (pc : ℝ) :
    Tendsto (supercriticalParameter pc) atTop (𝓝 pc) := by
  change Tendsto (fun R : ℝ => pc + 1 / R ^ 2) atTop (𝓝 pc)
  simpa only [one_div, inv_pow, zero_pow (by decide : (2 : ℕ) ≠ 0),
    add_zero] using (tendsto_inv_atTop_zero.pow 2).const_add pc

private theorem supercritical_at_scale {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y) :
    Tendsto (fun R : ℝ => -Real.log (freeEnergy m
      (initLaw Y (supercriticalParameter (criticalParameter m Y) R))) / (R * Real.log m))
      atTop (𝓝 (Real.pi / kappa m Y)) := by
  let pc := criticalParameter m Y
  let κ := kappa m Y
  let p := supercriticalParameter pc
  have hk : 0 < κ := kappa_pos hh
  have hL : (0 : ℝ) ≤ 1 := zero_le_one
  obtain ⟨_, hT, _, _, hWhole⟩ := short_signed_local_limit hh hL
  have hAdm := short_limit_momentAdmissible hh hL 1 (by norm_num)
  simp only [mul_one] at hAdm
  obtain ⟨η, _, _, C, hη, _, _, hC, hMatching⟩ := window_basic_matching hh
  let t := min (shortLimitTime hh hL) (Real.sqrt η / 2)
  have hηsqrt := Real.sqrt_pos_of_pos hη
  have ht : 0 < t := lt_min hT (half_pos hηsqrt)
  have htT : t ≤ shortLimitTime hh hL := min_le_left _ _
  have htη : t ≤ Real.sqrt η / 2 := min_le_right _ _
  have htAdm : MomentAdmissible (κ ^ 2) t :=
    ⟨ht, hAdm.2.imp_right fun h =>
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left htT (Real.sqrt_nonneg _)) (by norm_num)).trans_lt h⟩
  let n : ℝ → ℕ := fun R => ⌊R * t⌋₊
  let μ : ℝ → PMF ℕ := fun R => law m Y (p R) (n R)
  let a := 4 / signedSine (κ ^ 2) t ^ 2
  let b := -2 * (signedCos (κ ^ 2) t / signedSine (κ ^ 2) t)
  have hp : ∀ᶠ R in atTop, p R ∈ Icc (0 : ℝ) 1 :=
    ((supercriticalParameter_tendsto pc).eventually
      (Ioo_mem_nhds (criticalParameter_pos hh) hh.criticalParameter_lt_one)).mono
      fun _ h => Ioo_subset_Icc_self h
  have hprof : GeometricProfileLimit m μ a b := by
    have hlocal := (hWhole (l := (atTop : Filter ℝ)) (fun R : ℝ => R) (fun _ => 1) 1
      tendsto_id tendsto_const_nhds (Eventually.of_forall fun _ => by norm_num)).2
    intro L hL' ε hε
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hlocal t t L ht le_rfl htT hL'.le ε hε] with R hR hlocalR
    intro k hk hkL
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hj : (j : ℝ) / R ≤ L := (div_le_iff₀ hR).2
      ((Nat.cast_le.mpr (Nat.le_succ j)).trans hkL)
    have hlocalJ := (hlocalR t ⟨le_rfl, le_rfl⟩ j hj).2
    simpa only [p, supercriticalParameter, n, μ, a, b, mul_one, profile, deriv_signedSine,
      tiltedCoeff_of_ne_zero _ _ (Nat.succ_ne_zero j), coeff, prob, Nat.succ_eq_add_one] using hlocalJ
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hfin : ∀ᶠ R in atTop, extPGF (μ R) (ENNReal.ofReal m) ≠ ∞ :=
    hp.mono fun R hR => (summable_realPGF_iff (μ R) hm0).mp
      (summable_pgf hh hR.1 hR.2 hm0 le_rfl (n R))
  have hg : Tendsto (fun R => Real.log (realPGF (μ R) m) / R) atTop (𝓝 0) := by
    have hlim : Tendsto (fun R : ℝ => C / R) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul C
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    · filter_upwards [hp, eventually_gt_atTop (0 : ℝ)] with R hP hR
      exact div_nonneg (Real.log_nonneg (one_le_g hh hP.1 hP.2 _)) hR.le
    · filter_upwards [hp, eventually_ge_atTop (2 / Real.sqrt η)] with R hP hR
      have hR0 : 0 < R := (div_pos (by norm_num) hηsqrt).trans_le hR
      have htime : (n R : ℝ) ≤ R * t := Nat.floor_le (by positivity)
      have hinv : 1 / R ≤ Real.sqrt η / 2 := by
        apply (div_le_iff₀ hR0).2
        have h := (div_le_iff₀ hηsqrt).mp hR
        linarith only [h, show Real.sqrt η / 2 * R = R * Real.sqrt η / 2 by ring]
      have hscale : ((n R : ℝ) + 1) / R ≤ Real.sqrt η := by
        rw [add_div]
        have h := (div_le_iff₀ hR0).2 (by simpa only [mul_comm] using htime)
        linarith only [h, hinv, htη]
      have hwin : |p R - pc| * ((n R : ℝ) + 1) ^ 2 ≤ η := by
        have eq : p R - pc = 1 / R ^ 2 := by simp [p, supercriticalParameter]
        rw [eq, abs_of_nonneg (by positivity)]
        calc
          _ = (((n R : ℝ) + 1) / R) ^ 2 := by ring
          _ ≤ Real.sqrt η ^ 2 := by gcongr
          _ = η := Real.sq_sqrt hη.le
      have hgb := (hMatching (p R) (n R) hP hwin).2.2.2.2.2.2
      have hG := one_le_g hh hP.1 hP.2 (n R)
      apply div_le_div_of_nonneg_right _ hR0.le
      change Real.log (g m Y (p R) (n R)) ≤ C
      exact (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hG)).trans
        (hgb.trans (div_le_self (zero_le_one.trans hC)
          (le_add_of_nonneg_left (Nat.cast_nonneg (n R)))))
  obtain ⟨hab, hPole⟩ := short_profile_remaining_pole hk htAdm
  have htransfer := geometric_profile_transfer hh.two_le hab hprof hfin hg
  have hn : Tendsto (fun R : ℝ => (n R : ℝ) / R) atTop (𝓝 t) := by
    simpa only [n, mul_comm] using tendsto_nat_floor_mul_div_atTop (R := ℝ) ht.le
  have hsum := hn.add htransfer.2
  rw [show transferPole a b = Real.pi / κ - t from hPole, add_sub_cancel] at hsum
  apply hsum.congr'
  filter_upwards [hp, htransfer.1, eventually_gt_atTop (0 : ℝ)] with R hP hE hR
  have hinit : Summable (pmfMeanTerm (initLaw Y (p R))) := summable_mean hh hP.1 hP.2 0
  have hm : (1 : ℝ) < m := by linarith [SeedFamily.two_le_real hh.two_le]
  have hmpos := zero_lt_one.trans hm
  have hrestart : freeEnergy m (initLaw Y (p R)) =
      freeEnergy m (μ R) / (m : ℝ) ^ n R :=
    freeEnergy_restart hh.two_le _ hinit (n R)
  change (n R : ℝ) / R + -Real.log (freeEnergy m (μ R)) / (R * Real.log m) =
    -Real.log (freeEnergy m (initLaw Y (p R))) / (R * Real.log m)
  rw [hrestart, Real.log_div hE.ne' (pow_ne_zero _ hmpos.ne'), Real.log_pow]
  field_simp [hR.ne', (Real.log_pos hm).ne']
  ring

/-- The supercritical free-energy constant, with the exact type of the frozen
`free_energy_constant` in `Main/Energy.lean`. -/
theorem free_energy_constant_proof {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    ∃ F : ℝ → ℝ,
      (∀ p : ℝ, 0 ≤ p → p ≤ 1 →
        Tendsto (fun n : ℕ => mean m Y p n / (m : ℝ) ^ n) atTop (𝓝 (F p))) ∧
      Tendsto (fun p => Real.sqrt (p - criticalParameter m Y) * Real.log (F p))
        (𝓝[>] criticalParameter m Y) (𝓝 (-(Real.pi * Real.log m / kappa m Y))) := by
  let F : ℝ → ℝ := fun p => freeEnergy m (initLaw Y p)
  refine ⟨F, ?_, ?_⟩
  · intro p hp₀ hp₁
    exact freeEnergy_tendsto h.two_le _ (summable_mean h hp₀ hp₁ 0)
  · let pc := criticalParameter m Y
    let N : ℝ → ℝ := fun p => (Real.sqrt (p - pc))⁻¹
    have hside : ∀ᶠ p in 𝓝[>] pc, pc < p := self_mem_nhdsWithin
    have hshift : Tendsto (fun p => p - pc) (𝓝[>] pc) (𝓝 0) := by
      have hs : Tendsto (fun p : ℝ => p) (𝓝[>] pc) (𝓝 pc) := nhdsWithin_le_nhds
      simpa only [sub_self] using hs.sub_const pc
    have hs : Tendsto (fun p => Real.sqrt (p - pc)) (𝓝[>] pc) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, hside.mono fun p hp => Real.sqrt_pos_of_pos (sub_pos.mpr hp)⟩
      simpa only [Real.sqrt_zero, Function.comp_def] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hshift
    have hN : Tendsto N (𝓝[>] pc) atTop := tendsto_inv_nhdsGT_zero.comp hs
    have hm : (1 : ℝ) < m := by linarith [SeedFamily.two_le_real h.two_le]
    have hlog := (Real.log_pos hm).ne'
    have hlim := ((supercritical_at_scale h).comp hN).const_mul (-Real.log m)
    rw [show -Real.log (m : ℝ) * (Real.pi / kappa m Y) =
      -(Real.pi * Real.log m / kappa m Y) by ring] at hlim
    apply hlim.congr'
    filter_upwards [hside] with p hp
    have hx : 0 < p - pc := sub_pos.mpr hp
    have hroot := Real.sqrt_pos_of_pos hx
    have hpar : supercriticalParameter pc (N p) = p := by
      simp only [supercriticalParameter, N, inv_pow, one_div, inv_inv, Real.sq_sqrt hx.le]
      ring
    change -Real.log m * (-Real.log (F (supercriticalParameter pc (N p))) /
      (N p * Real.log m)) = Real.sqrt (p - pc) * Real.log (F p)
    rw [hpar]
    dsimp only [N]
    field_simp [hroot.ne', hlog]


end DerridaRetaux
