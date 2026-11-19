module

public import DerridaRetaux.Genealogy.TreeKernel
public import DerridaRetaux.Genealogy.CellSystem
public import DerridaRetaux.Genealogy.LocalLimitInterface

/-!
# Division estimates for the iid child kernel

The row index is distinct from the real scaling parameter. The kernel conditions independent
children on the mass obtained by applying one recursion step to their sum. The estimates
cover the division bounds and Riemann sums of `lem:tree-bounds` and `lem:tree-riemann`,
and the finite-product limit of `lem:tree-survival`.
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped BigOperators Topology

namespace DerridaRetaux.Genealogy

open DerridaRetaux

variable {m : ℕ} {h : ℝ} {f : ℝ → ℝ → ℝ}

abbrev remainingHeight (h N : ℝ) (j : ℕ) : ℕ := ⌊N * h⌋₊ - j - 1

/-- The uniform estimates use this grid, including the upper mass endpoint. -/
def DivisionGrid (N T R : ℝ) (j k : ℕ) : Prop :=
  j < ⌊N * T⌋₊ ∧ 1 ≤ k ∧ (k : ℝ) ≤ R * N

abbrev scaledCoeff (F : LocalLimitFamily m h f) (q n k : ℕ) : ℝ :=
  F.scale q ^ 2 * recursionCoeff m (F.init q) n k

abbrev divisionTheta (F : LocalLimitFamily m h f) (q j i k : ℕ) : ℝ :=
  let n := remainingHeight h (F.scale q) j
  recursionZero m (F.init q) n ^ (m - 2) * scaledCoeff F q n i *
    scaledCoeff F q n (k + 1 - i) / (2 * scaledCoeff F q (n + 1) k)

/-- The time arguments in the coefficient LLT stay away from zero, with a uniform floor error. -/
theorem remaining_height_compactness {N T : ℝ} {j : ℕ}
    (hT : T < h) (hT0 : 0 ≤ T) (hN : 0 < N) (hlarge : 4 ≤ (h - T) * N)
    (hj : j < ⌊N * T⌋₊) :
    let n := remainingHeight h N j
    (h - T) / 2 * N ≤ (n : ℝ) ∧ n + 1 ≤ ⌊N * h⌋₊ ∧
    (j : ℝ) / N ≤ T ∧
    |(n : ℝ) / N - (h - j / N)| ≤ 2 / N ∧
    |((n : ℝ) + 1) / N - (h - j / N)| ≤ 2 / N := by
  dsimp [remainingHeight]
  let H := ⌊N * h⌋₊
  have hh : 0 ≤ h := hT0.trans hT.le
  have hHle : (H : ℝ) ≤ N * h := Nat.floor_le (mul_nonneg hN.le hh)
  have hHlt : N * h < (H : ℝ) + 1 := Nat.lt_floor_add_one _
  have hjle : (j : ℝ) ≤ N * T := le_trans (by exact_mod_cast hj.le)
    (Nat.floor_le (mul_nonneg hN.le hT0))
  have hgap : (j : ℝ) + 1 ≤ H := by nlinarith
  have hgap' : j + 1 ≤ H := by exact_mod_cast hgap
  have hn : H - j - 1 + (j + 1) = H := by omega
  have hn' : (↑(H - j - 1) : ℝ) + (j + 1) = H := by exact_mod_cast hn
  refine ⟨by nlinarith, by omega, (div_le_iff₀ hN).2 (by linarith), ?_, ?_⟩
  · rw [abs_le]
    have heq : ((↑(H - j - 1) : ℝ) / N - (h - j / N)) * N =
        (↑(H - j - 1) : ℝ) - (h * N - j) := by field_simp
    refine ⟨le_of_mul_le_mul_right ?_ hN, (le_div_iff₀ hN).mpr ?_⟩
    · rw [heq]
      calc
        -(2 / N) * N = -2 := by field_simp
        _ ≤ (↑(H - j - 1) : ℝ) - (h * N - j) := by linarith
    · rw [heq]
      linarith
  · rw [abs_le]
    have heq : ((↑(H - j - 1) + 1 : ℝ) / N - (h - j / N)) * N =
        (↑(H - j - 1) + 1 : ℝ) - (h * N - j) := by field_simp
    refine ⟨le_of_mul_le_mul_right ?_ hN, (le_div_iff₀ hN).mpr ?_⟩
    · rw [heq]
      calc
        -(2 / N) * N = -2 := by field_simp
        _ ≤ (↑(H - j - 1) + 1 : ℝ) - (h * N - j) := by linarith
    · rw [heq]
      linarith

private theorem profile_bounds (F : LocalLimitFamily m h f) {η R : ℝ}
    (hη : 0 < η) (hηh : η ≤ h) (hR : 0 ≤ R) :
    ∃ a A : ℝ, 0 < a ∧ a ≤ A ∧
      ∀ p ∈ Icc η h ×ˢ Icc 0 R, a ≤ f p.1 p.2 ∧ f p.1 p.2 ≤ A := by
  let K := Icc η h ×ˢ Icc 0 R
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hne : K.Nonempty := ⟨(η, 0), ⟨⟨le_rfl, hηh⟩, ⟨le_rfl, hR⟩⟩⟩
  have hc : ContinuousOn (Function.uncurry f) K := F.profile_continuousOn.mono
    fun _ hp => ⟨⟨hη.trans_le hp.1.1, hp.1.2⟩, hp.2.1⟩
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne hc
  obtain ⟨u, hu, hmax⟩ := hK.exists_isMaxOn hne hc
  exact ⟨f p.1 p.2, f u.1 u.2, F.profile_pos _ ⟨hη.trans_le hp.1.1, hp.1.2⟩ _ hp.2.1,
    hmin hu, fun _ hx => ⟨hmin hx, hmax hx⟩⟩

private theorem scale_eventually_ge (F : LocalLimitFamily m h f) (a : ℝ) :
    ∀ᶠ q in atTop, a ≤ F.scale q :=
  F.tendsto_scale.eventually (eventually_ge_atTop a)

/-- Bilateral bounds on the scaled coefficients and a uniform positive zero mass. The
separate uniform zero-mass convergence is the field `LocalLimitFamily.zero_tendsto`. -/
theorem scaled_coefficients_bilateral_bounds (F : LocalLimitFamily m h f) {η R : ℝ}
    (hη : 0 < η) (hηh : η ≤ h) (hR : 0 ≤ R) :
    ∃ a A : ℝ, 0 < a ∧ a ≤ A ∧ ∀ᶠ q in atTop, ∀ n : ℕ,
      η * F.scale q ≤ n → n ≤ ⌊F.scale q * h⌋₊ →
      (1 / 2 ≤ recursionZero m (F.init q) n ∧ recursionZero m (F.init q) n ≤ 1) ∧
      ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ R * F.scale q →
        a ≤ scaledCoeff F q n k ∧ scaledCoeff F q n k ≤ A := by
  obtain ⟨a, A, ha, haA, hb⟩ := profile_bounds F hη hηh hR
  refine ⟨a / 2, A + a / 2, by positivity, by linarith, ?_⟩
  filter_upwards [scale_eventually_ge F 1, F.coeff_tendsto η hη R (a / 2) (by positivity),
    F.zero_tendsto η hη (1 / 2) (by norm_num)] with q hN hc hz n hn hnH
  have hNp : 0 < F.scale q := by linarith
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hz' := (abs_le.mp (hz n hn hnH)).1
    linarith
  · exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using
      (PMF.coe_le_one (recursionLaw m (F.init q) n) 0))
  · intro k hk hkR
    have hx : ((n : ℝ) / F.scale q, (k : ℝ) / F.scale q) ∈ Icc η h ×ˢ Icc 0 R :=
      ⟨⟨(le_div_iff₀ hNp).mpr hn, (div_le_iff₀ hNp).mpr
        ((by exact_mod_cast hnH : (n : ℝ) ≤ (⌊F.scale q * h⌋₊ : ℕ)).trans
          (by simpa [mul_comm] using Nat.floor_le (mul_nonneg hNp.le F.h_pos.le)))⟩,
        ⟨by positivity, (div_le_iff₀ hNp).mpr hkR⟩⟩
    obtain ⟨hl, hu⟩ := hb _ hx
    obtain ⟨he₁, he₂⟩ := abs_le.mp (hc n k hn hnH hk hkR)
    exact ⟨by linarith, by linarith⟩

private theorem division_geometry (F : LocalLimitFamily m h f) {T : ℝ} (hT : T < h)
    (hT0 : 0 ≤ T) :
    ∀ᶠ q in atTop, 1 ≤ F.scale q ∧ ∀ j < ⌊F.scale q * T⌋₊,
      let N := F.scale q
      let n := remainingHeight h N j
      (h - T) / 2 * N ≤ (n : ℝ) ∧ n + 1 ≤ ⌊N * h⌋₊ ∧
      (j : ℝ) / N ≤ T ∧
      |(n : ℝ) / N - (h - j / N)| ≤ 2 / N ∧
      |((n : ℝ) + 1) / N - (h - j / N)| ≤ 2 / N := by
  filter_upwards [scale_eventually_ge F 1, scale_eventually_ge F (4 / (h - T))] with q hN hN'
  exact ⟨hN, fun j hj => remaining_height_compactness hT hT0 (by linarith)
    (by simpa [mul_comm] using (div_le_iff₀ (sub_pos.mpr hT)).mp hN') hj⟩

private theorem scaled_coeff_close (F : LocalLimitFamily m h f) {η R ε : ℝ}
    (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ q in atTop, ∀ (n k : ℕ) (p : ℝ × ℝ),
      η * F.scale q ≤ n → n ≤ ⌊F.scale q * h⌋₊ →
      1 ≤ k → (k : ℝ) ≤ R * F.scale q → p ∈ Icc η h ×ˢ Icc 0 R →
      dist ((n : ℝ) / F.scale q, (k : ℝ) / F.scale q) p ≤ 2 / F.scale q →
      |scaledCoeff F q n k - f p.1 p.2| ≤ ε := by
  let K := Icc η h ×ˢ Icc 0 R
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hc : ContinuousOn (Function.uncurry f) K := F.profile_continuousOn.mono
    fun _ hp => ⟨⟨hη.trans_le hp.1.1, hp.1.2⟩, hp.2.1⟩
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hK.uniformContinuousOn_of_continuous hc) (ε / 2) (by positivity)
  filter_upwards [scale_eventually_ge F 1, scale_eventually_ge F (2 / δ),
    F.coeff_tendsto η hη R (ε / 2) (by positivity)] with q hN hNδ hLL n k p hn hnH hk hkR hp hd
  have hNp : 0 < F.scale q := by linarith
  have hx : ((n : ℝ) / F.scale q, (k : ℝ) / F.scale q) ∈ K :=
    ⟨⟨(le_div_iff₀ hNp).mpr hn, (div_le_iff₀ hNp).mpr
      ((by exact_mod_cast hnH : (n : ℝ) ≤ (⌊F.scale q * h⌋₊ : ℕ)).trans
        (by simpa [mul_comm] using Nat.floor_le (mul_nonneg hNp.le F.h_pos.le)))⟩,
      ⟨by positivity, (div_le_iff₀ hNp).mpr hkR⟩⟩
  have hd' : 2 / F.scale q ≤ δ := by
    apply (div_le_iff₀ hNp).mpr
    simpa [mul_comm] using (div_le_iff₀ hδ).mp hNδ
  have hm := hmod _ hx p hp (hd.trans hd')
  change |f ((n : ℝ) / F.scale q) ((k : ℝ) / F.scale q) - f p.1 p.2| ≤ ε / 2 at hm
  have he : |scaledCoeff F q n k - f ((n : ℝ) / F.scale q) ((k : ℝ) / F.scale q)| ≤ ε / 2 :=
    hLL n k hn hnH hk hkR
  calc
    |scaledCoeff F q n k - f p.1 p.2| ≤
        |scaledCoeff F q n k - f ((n : ℝ) / F.scale q) ((k : ℝ) / F.scale q)| +
          |f ((n : ℝ) / F.scale q) ((k : ℝ) / F.scale q) - f p.1 p.2| := abs_sub_le ..
    _ ≤ ε := by linarith [he, hm]

private theorem theta_uniform_close (F : LocalLimitFamily m h f) {T R ε : ℝ}
    (hT : T < h) (hT0 : 0 ≤ T) (hR : 0 ≤ R) (hε : 0 < ε) :
    ∀ᶠ q in atTop, ∀ j k, DivisionGrid (F.scale q) T R j k → ∀ i, 1 ≤ i → i ≤ k →
      |divisionTheta F q j i k -
        TransferProfile.theta h f (j / F.scale q) (i / F.scale q) (k / F.scale q)| ≤ ε := by
  let η := (h - T) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  have hηh : η ≤ h := by dsimp [η]; linarith [F.h_pos]
  obtain ⟨a, A, ha, _, hprof⟩ := profile_bounds F hη hηh hR
  obtain ⟨b, B, hb, _, hcoeff⟩ := scaled_coefficients_bilateral_bounds F hη hηh hR
  let l := min a b
  let u := max A B
  have hl : 0 < l := lt_min ha hb
  let K := Icc (0 : ℝ) 1 ×ˢ Icc l u ×ˢ Icc l u ×ˢ Icc l u
  have hK : IsCompact K := isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  let θ : ℝ × ℝ × ℝ × ℝ → ℝ := fun p => p.1 ^ (m - 2) * p.2.1 * p.2.2.1 / (2 * p.2.2.2)
  have hc : ContinuousOn θ K := by
    unfold θ
    fun_prop (disch := exact fun p hp => ne_of_gt (mul_pos (by norm_num) (hl.trans_le hp.2.2.2.1)))
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hK.uniformContinuousOn_of_continuous hc) ε hε
  filter_upwards [division_geometry F hT hT0, hcoeff, scaled_coeff_close F hη hδ,
    F.zero_tendsto η hη δ hδ] with q hg hbnd hclose hz j k hjk i hi hik
  let N := F.scale q
  let n := remainingHeight h N j
  have hN : 0 < N := by dsimp [N]; linarith [hg.1]
  obtain ⟨hn, hnH, hjT, ht, ht'⟩ := hg.2 j hjk.1
  change η * N ≤ (n : ℝ) at hn
  have hn' : η * N ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hnH' : n ≤ ⌊N * h⌋₊ := (Nat.le_succ n).trans hnH
  have htime : h - j / N ∈ Icc η h := ⟨by dsimp [η]; linarith,
    sub_le_self _ (by positivity)⟩
  have hmass (v : ℕ) (hv : v ≤ k) : (v : ℝ) / N ∈ Icc 0 R :=
    ⟨by positivity, (div_le_iff₀ hN).2 ((by exact_mod_cast hv : (v : ℝ) ≤ k).trans hjk.2.2)⟩
  have hmass₂ : (k : ℝ) / N - i / N ∈ Icc 0 R := by
    rw [← sub_div, ← Nat.cast_sub hik]
    exact hmass _ (Nat.sub_le ..)
  have hki : k + 1 - i ≤ k := by omega
  have hkid : |((k + 1 - i : ℕ) : ℝ) / N - ((k : ℝ) / N - i / N)| ≤ 2 / N := by
    rw [Nat.cast_sub (by omega : i ≤ k + 1), Nat.cast_add, Nat.cast_one,
      show ((k : ℝ) + 1 - i) / N - (k / N - i / N) = 1 / N by ring,
      abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (by norm_num) hN.le
  let p : ℝ × ℝ × ℝ × ℝ :=
    (recursionZero m (F.init q) n, scaledCoeff F q n i, scaledCoeff F q n (k + 1 - i),
      scaledCoeff F q (n + 1) k)
  let v : ℝ × ℝ × ℝ × ℝ :=
    (1, f (h - j / N) (i / N), f (h - j / N) (k / N - i / N), f (h - j / N) (k / N))
  have in_left {x : ℝ} (hx : a ≤ x ∧ x ≤ A) : x ∈ Icc l u :=
    ⟨(min_le_left ..).trans hx.1, hx.2.trans (le_max_left ..)⟩
  have in_right {x : ℝ} (hx : b ≤ x ∧ x ≤ B) : x ∈ Icc l u :=
    ⟨(min_le_right ..).trans hx.1, hx.2.trans (le_max_right ..)⟩
  have hmassN (v : ℕ) (hv : v ≤ k) : (v : ℝ) ≤ R * N :=
    (by exact_mod_cast hv : (v : ℝ) ≤ k).trans hjk.2.2
  have hpn := hbnd n hn hnH'
  have hp : p ∈ K := ⟨⟨by linarith [hpn.1.1], hpn.1.2⟩,
    in_right (hpn.2 i hi (hmassN i hik)),
    in_right (hpn.2 (k + 1 - i) (by omega) (hmassN _ hki)),
    in_right ((hbnd (n + 1) hn' hnH).2 k hjk.2.1 hjk.2.2)⟩
  have hv : v ∈ K := ⟨⟨by norm_num, le_rfl⟩, in_left (hprof (h - j / N, i / N) ⟨htime, hmass i hik⟩),
    in_left (hprof (h - j / N, k / N - i / N) ⟨htime, hmass₂⟩), in_left (hprof (h - j / N, k / N) ⟨htime, hmass k le_rfl⟩)⟩
  have hd : dist p v ≤ δ := by
    simp only [p, v, Prod.dist_eq, Real.dist_eq, max_le_iff]
    refine ⟨hz n hn hnH', ?_, ?_, ?_⟩
    · apply hclose n i (h - j / N, i / N) hn hnH' hi (hmassN i hik) ⟨htime, hmass i hik⟩
      simpa only [N, n, dist_prod_same_right, Real.dist_eq] using ht
    · apply hclose n (k + 1 - i) (h - j / N, k / N - i / N) hn hnH' (by omega) (hmassN _ hki) ⟨htime, hmass₂⟩
      exact max_le ht hkid
    · apply hclose (n + 1) k (h - j / N, k / N) hn' hnH hjk.2.1 hjk.2.2 ⟨htime, hmass k le_rfl⟩
      simpa only [N, n, dist_prod_same_right, Real.dist_eq, Nat.cast_add, Nat.cast_one] using ht'
  simpa [θ, p, v, N, n, divisionTheta, TransferProfile.theta, Real.dist_eq] using hmod p hp v hv hd

/-- Uniform convergence of the binary density, with positive bilateral bounds. -/
theorem thetaN_uniform_approximation (F : LocalLimitFamily m h f) {T R : ℝ}
    (hT : T < h) (hT0 : 0 ≤ T) (hR : 0 ≤ R) :
    ∃ a A : ℝ, 0 < a ∧ a ≤ A ∧ ∀ ε > 0, ∀ᶠ q in atTop, ∀ j k,
      DivisionGrid (F.scale q) T R j k → ∀ i, 1 ≤ i → i ≤ k →
      a ≤ divisionTheta F q j i k ∧ divisionTheta F q j i k ≤ A ∧
      |divisionTheta F q j i k -
        TransferProfile.theta h f (j / F.scale q) (i / F.scale q) (k / F.scale q)| ≤ ε := by
  let P : TransferProfile h f := ⟨F.h_pos, F.profile_pos, F.profile_continuousOn⟩
  obtain ⟨a, A, ha, haA, hb⟩ := P.theta_compact_bounds hT0 hR hT
  refine ⟨a / 2, A + a / 2, by positivity, by linarith, ?_⟩
  intro ε hε
  filter_upwards [division_geometry F hT hT0, theta_uniform_close F hT hT0 hR hε,
    theta_uniform_close F hT hT0 hR (show 0 < a / 2 by positivity)] with q hg he hc j k hjk i hi hik
  have hN : 0 < F.scale q := by linarith [hg.1]
  have hd := hb (j / F.scale q) (i / F.scale q) (k / F.scale q) (by positivity)
    (hg.2 j hjk.1).2.2.1 (by positivity)
    (div_le_div_of_nonneg_right (by exact_mod_cast hik) hN.le)
    ((div_le_iff₀ hN).2 hjk.2.2)
  obtain ⟨hl, hu⟩ := abs_le.mp (hc j k hjk i hi hik)
  exact ⟨by linarith [hd.1], by linarith [hd.2], he j k hjk i hi hik⟩

/-- The conditional iid child kernel at the stated depth and parent mass. -/
def divisionKernel (F : LocalLimitFamily m h f) (q j k : ℕ) : Measure (Fin m → ℕ) :=
  let n := remainingHeight h (F.scale q) j
  ProbabilityTheory.cond (Measure.pi fun _ : Fin m => (recursionLaw m (F.init q) n).toMeasure)
    {x | childArrayRoot x = k}

/-- The probability of exactly `r` positive children. -/
def divisionCount (F : LocalLimitFamily m h f) (q j k r : ℕ) : ℝ :=
  (divisionKernel F q j k {x | childPositiveCount x = r}).toReal

/-- The probability of a division at this step. -/
def divisionSigma (F : LocalLimitFamily m h f) (q j k : ℕ) : ℝ :=
  (divisionKernel F q j k {x | 2 ≤ childPositiveCount x}).toReal

/-- The probability of three or more positive children. -/
def divisionHigher (F : LocalLimitFamily m h f) (q j k : ℕ) : ℝ :=
  (divisionKernel F q j k {x | 3 ≤ childPositiveCount x}).toReal

private theorem initLaw_one (μ : PMF ℕ) : initLaw μ 1 = μ := by
  ext k
  cases k with
  | zero => simp [initLaw_apply_zero μ (by norm_num : (0 : ℝ) ≤ 1) le_rfl]
  | succ k => simp [initLaw_apply_succ μ (by norm_num : (0 : ℝ) ≤ 1) le_rfl]

private theorem division_count_formula (F : LocalLimitFamily m h f) {q j k r : ℕ}
    (hk : 0 < k) (hr : 1 ≤ r) (hrm : r ≤ m) :
    let n := remainingHeight h (F.scale q) j
    divisionCount F q j k r =
      ((m.choose r : ℝ) * recursionZero m (F.init q) n ^ (m - r)) /
        ((m : ℝ) * ((m : ℝ) - 1) ^ (r - 1) * recursionCoeff m (F.init q) (n + 1) k) *
          ∑ i ∈ positiveCompositions r (k + 1), ∏ t, recursionCoeff m (F.init q) n (i t) := by
  dsimp only
  let n := remainingHeight h (F.scale q) j
  let μ := F.init q
  have hμ : initLaw μ 1 = μ := initLaw_one μ
  have hpos (t v : ℕ) (hv : 0 < v) :
      wPos m μ 1 t v = recursionCoeff m μ t v := by
    simp [wPos, tiltedCoeff_of_ne_zero _ _ (Nat.ne_of_gt hv), recursionCoeff, recursionLaw, law, hμ]
  have hc := positiveChildren_count_formula F.two_le μ 1 n k r hk hr hrm
  simp only [hpos (n + 1) k hk] at hc
  have hs : (∑ i ∈ positiveCompositions r (k + 1), ∏ t, wPos m μ 1 n (i t)) =
      ∑ i ∈ positiveCompositions r (k + 1), ∏ t, recursionCoeff m μ n (i t) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact Finset.prod_congr rfl fun t _ => hpos _ _ ((mem_positiveCompositions.mp hi).1 t)
  rw [hs] at hc
  simpa [divisionCount, divisionKernel, n, μ, prob, law, recursionLaw, recursionZero,
    show initLaw (F.init q) 1 = F.init q from hμ] using hc

private theorem positiveComposition_part_le {r k : ℕ} (hr : 2 ≤ r) {u : Fin r → ℕ}
    (hu : u ∈ positiveCompositions r (k + 1)) (t : Fin r) : u t ≤ k := by
  classical
  obtain ⟨hpos, hsum⟩ := mem_positiveCompositions.mp hu
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
  obtain ⟨v, hvt⟩ := exists_ne t
  have hle : u v ≤ ∑ s ∈ (Finset.univ.erase t), u s :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hvt, Finset.mem_univ _⟩)
  have heq := Finset.sum_erase_add (Finset.univ : Finset (Fin r)) u (Finset.mem_univ t)
  have := hpos v
  omega

/-- There are `k.choose (r - 1)` ordered positive compositions of `k + 1` into `r` parts. -/
theorem positiveCompositions_card_succ (r k : ℕ) (hr : 1 ≤ r) :
    (positiveCompositions r (k + 1)).card = k.choose (r - 1) := by
  classical
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp only [Nat.succ_sub_one]
  clear hr
  have hsingle (n : ℕ) (hn : 0 < n) : positiveCompositions 1 n = {fun _ => n} := by
    ext u
    simp only [mem_positiveCompositions, Fin.sum_univ_one, Finset.mem_singleton]
    constructor
    · intro hu
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      simpa only [hi] using hu.2
    · rintro rfl
      exact ⟨fun _ => hn, rfl⟩
  induction k generalizing r with
  | zero =>
    cases r with
    | zero =>
      simp [hsingle 1 (by decide)]
    | succ r =>
      have hempty : positiveCompositions (r + 2) 1 = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro u hu
        have hpart := positiveComposition_part_le (by omega : 2 ≤ r + 2) (k := 0) hu 0
        have := (mem_positiveCompositions.mp hu).1 0
        omega
      simp [hempty]
  | succ k ih =>
    cases r with
    | zero =>
      simp [hsingle (k + 2) (by omega)]
    | succ r =>
      let P := positiveCompositions (r + 2) (k + 2)
      have h₁ : (P.filter (fun u => u 0 = 1)).card =
          (positiveCompositions (r + 1) (k + 1)).card := by
        apply Finset.card_bij (fun u _ t => u t.succ)
        · intro u hu
          obtain ⟨hu, hhead⟩ := Finset.mem_filter.mp hu
          obtain ⟨hp, hs⟩ := mem_positiveCompositions.mp hu
          rw [Fin.sum_univ_succ, hhead] at hs
          exact mem_positiveCompositions.mpr ⟨fun t => hp t.succ, by omega⟩
        · intro u hu v hv he
          have hh := (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
          exact funext (fun t => Fin.cases hh (congrFun he) t)
        · intro u hu
          obtain ⟨hp, hs⟩ := mem_positiveCompositions.mp hu
          refine ⟨Fin.cons 1 u, Finset.mem_filter.mpr ⟨?_, rfl⟩, ?_⟩
          · rw [mem_positiveCompositions]
            refine ⟨fun t => Fin.cases (show 0 < (1 : ℕ) by decide) hp t, ?_⟩
            simp [Fin.sum_univ_succ, hs]
            omega
          · funext t
            simp
      have h₂ : (P.filter (fun u => ¬ u 0 = 1)).card =
          (positiveCompositions (r + 2) (k + 1)).card := by
        apply Finset.card_bij (fun u _ => Fin.cons (u 0 - 1) fun t => u t.succ)
        · intro u hu
          obtain ⟨hu, hhead⟩ := Finset.mem_filter.mp hu
          obtain ⟨hp, hs⟩ := mem_positiveCompositions.mp hu
          rw [Fin.sum_univ_succ] at hs
          have h0 := hp 0
          rw [mem_positiveCompositions]
          refine ⟨fun t => Fin.cases (by change 0 < u 0 - 1; omega) (fun t => hp t.succ) t, ?_⟩
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          omega
        · intro u hu v hv he
          have hup := (mem_positiveCompositions.mp (Finset.mem_filter.mp hu).1).1 0
          have hvp := (mem_positiveCompositions.mp (Finset.mem_filter.mp hv).1).1 0
          have he₀ : u 0 - 1 = v 0 - 1 := by simpa only [Fin.cons_zero] using congrFun he 0
          exact funext (fun t => Fin.cases (by omega) (fun a => by
            simpa only [Fin.cons_succ] using congrFun he a.succ) t)
        · intro u hu
          obtain ⟨hp, hs⟩ := mem_positiveCompositions.mp hu
          rw [Fin.sum_univ_succ] at hs
          let v : Fin (r + 2) → ℕ := Fin.cons (u 0 + 1) (fun t : Fin (r + 1) => u t.succ)
          refine ⟨v, Finset.mem_filter.mpr ⟨?_, by simpa [v] using (hp 0).ne'⟩, ?_⟩
          · rw [mem_positiveCompositions]
            refine ⟨fun t => Fin.cases (by simp [v]) (fun t => hp t.succ) t, ?_⟩
            rw [Fin.sum_univ_succ]
            simp only [v, Fin.cons_zero, Fin.cons_succ]
            omega
          · exact funext (fun t => Fin.cases (by simp [v]) (fun a => by simp [v]) t)
      change P.card = (k + 1).choose (r + 1)
      rw [← Finset.card_filter_add_card_filter_not (s := P) (fun u => u 0 = 1), h₁, h₂,
        ih r, ih (r + 1), Nat.choose_succ_succ]

private theorem positiveComposition_card_le (r k : ℕ) (hr : 2 ≤ r) :
    (positiveCompositions r (k + 1)).card ≤ k ^ (r - 1) := by
  rw [positiveCompositions_card_succ r k (by omega)]
  exact Nat.choose_le_pow k (r - 1)

/-- One ordered-composition weight in the conditional count formula. -/
def divisionCompositionWeight (F : LocalLimitFamily m h f) (q j k : ℕ)
    {r : ℕ} (u : Fin r → ℕ) : ℝ :=
  let n := remainingHeight h (F.scale q) j
  ((m.choose r : ℝ) * recursionZero m (F.init q) n ^ (m - r)) /
    ((m : ℝ) * ((m : ℝ) - 1) ^ (r - 1) * recursionCoeff m (F.init q) (n + 1) k) *
    ∏ t, recursionCoeff m (F.init q) n (u t)

private theorem division_count_eq_sum (F : LocalLimitFamily m h f) {q j k r : ℕ}
    (hk : 0 < k) (hr : 1 ≤ r) (hrm : r ≤ m) :
    divisionCount F q j k r =
      ∑ u ∈ positiveCompositions r (k + 1), divisionCompositionWeight F q j k u := by
  rw [division_count_formula F hk hr hrm]
  simp only [divisionCompositionWeight, Finset.mul_sum]

/-- The ordered binary atom with masses \`i, k + 1 - i\` is the scaled density divided by \`N²\`. -/
theorem binary_atom_probability (F : LocalLimitFamily m h f) {q j i k : ℕ}
    (hN : F.scale q ≠ 0) :
    divisionCompositionWeight F q j k (![i, k + 1 - i] : Fin 2 → ℕ) =
      divisionTheta F q j i k / F.scale q ^ 2 := by
  have hm : (1 : ℝ) < m := by exact_mod_cast (show 1 < m from F.two_le)
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hβ : (m : ℝ) - 1 ≠ 0 := by linarith
  simp only [divisionCompositionWeight, divisionTheta, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, scaledCoeff, Nat.cast_choose_two, pow_one,
    show (2 : ℕ) - 1 = 1 by decide]
  let n := remainingHeight h (F.scale q) j
  by_cases hw : recursionCoeff m (F.init q) (n + 1) k = 0
  · simp [n] at hw
    simp [hw]
  · change recursionCoeff m (F.init q) (remainingHeight h (F.scale q) j + 1) k ≠ 0 at hw
    field_simp

/-- The event that the positive children in increasing slot order have masses `u`. -/
def orderedDivisionAtom {r : ℕ} (m : ℕ) (u : Fin r → ℕ) : Set (Fin m → ℕ) :=
  ⋃ s : ↥(Finset.powersetCard r (Finset.univ : Finset (Fin m))),
    {padPositiveComposition s.val (Finset.mem_powersetCard.mp s.property).2 u}

/-- The composition weight is the real conditional probability of the ordered atom. -/
theorem divisionCompositionWeight_eq_probability (F : LocalLimitFamily m h f)
    {q j k r : ℕ} (hk : 0 < k) (hr : 1 ≤ r) {u : Fin r → ℕ}
    (hu : u ∈ positiveCompositions r (k + 1)) :
    (divisionKernel F q j k (orderedDivisionAtom m u)).toReal =
      divisionCompositionWeight F q j k u := by
  classical
  obtain ⟨hup, hus⟩ := mem_positiveCompositions.mp hu
  let n := remainingHeight h (F.scale q) j
  let μ := recursionLaw m (F.init q) n
  let ν := divisionKernel F q j k
  have : IsFiniteMeasure ν := by dsimp [ν, divisionKernel]; infer_instance
  let S := ↥(Finset.powersetCard r (Finset.univ : Finset (Fin m)))
  let x (s : S) := padPositiveComposition s.val (Finset.mem_powersetCard.mp s.property).2 u
  have hsupp (s : S) : childSupport (x s) = s.val :=
    childSupport_padPositiveComposition _ hup
  have hdis : (↑(Finset.univ : Finset S) : Set S).PairwiseDisjoint
      (fun s => ({x s} : Set (Fin m → ℕ))) := by
    intro s _ t _ hst
    apply Set.disjoint_singleton.mpr
    intro he
    apply hst
    apply Subtype.ext
    rw [← hsupp s, ← hsupp t, he]
  have hnext : (step m μ k).toReal = (recursionLaw m (F.init q) (n + 1) k).toReal := by
    simp [μ, recursionLaw, Function.iterate_succ_apply']
  have hraw (s : S) : ν.real {x s} =
      ((step m μ k).toReal)⁻¹ * ((μ 0).toReal ^ (m - r) * ∏ t, (μ (u t)).toReal) := by
    have hroot : childArrayRoot (x s) = k := by
      unfold childArrayRoot x
      rw [childArraySum_padPositiveComposition, hus, Nat.add_sub_cancel_right]
    change (ProbabilityTheory.cond (Measure.pi fun _ : Fin m => μ.toMeasure)
      {y | childArrayRoot y = k} {x s}).toReal = _
    rw [conditional_child_array_atom m μ hk (x s) hroot,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_prod,
      prod_padPositiveComposition μ (Finset.mem_powersetCard.mp s.property).2 hup]
  have hsum : (divisionKernel F q j k (orderedDivisionAtom m u)).toReal =
      (m.choose r : ℝ) *
        (((step m μ k).toReal)⁻¹ * ((μ 0).toReal ^ (m - r) * ∏ t, (μ (u t)).toReal)) := by
    change ν.real (⋃ s : S, {x s}) = _
    rw [show (⋃ s : S, ({x s} : Set (Fin m → ℕ))) =
      ⋃ s ∈ (Finset.univ : Finset S), ({x s} : Set (Fin m → ℕ)) by simp]
    rw [measureReal_biUnion_finset hdis (fun s _ => measurableSet_singleton (x s))]
    simp only [hraw, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      Finset.card_powersetCard, Fintype.card_fin, nsmul_eq_mul, S]
  let β := (m : ℝ) - 1
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m from lt_of_lt_of_le (by decide) F.two_le)
  have hβ : 0 < β := by
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast F.two_le
    dsimp [β]
    linarith
  have hpow : β ^ r = β ^ (r - 1) * β := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
  have hprod : (∏ t, recursionCoeff m (F.init q) n (u t)) =
      β ^ r * (m : ℝ) ^ (k + 1) * ∏ t, (μ (u t)).toReal := by
    change (∏ t, (β * (m : ℝ) ^ u t) * (μ (u t)).toReal) = _
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow_eq_pow_sum, hus]
  rw [hsum, hnext]
  change _ = (m.choose r : ℝ) * (μ 0).toReal ^ (m - r) /
    ((m : ℝ) * β ^ (r - 1) * (β * (m : ℝ) ^ k *
      (recursionLaw m (F.init q) (n + 1) k).toReal)) *
        ∏ t, recursionCoeff m (F.init q) n (u t)
  rw [hprod, hpow, pow_succ (m : ℝ)]
  by_cases hzero : (recursionLaw m (F.init q) (n + 1) k).toReal = 0
  · simp [hzero]
  · field_simp [hm.ne', hβ.ne', hzero]

/-- The ordered two-daughter event has probability `θᴺ/N²`. -/
theorem ordered_binary_atom_probability (F : LocalLimitFamily m h f) {q j i k : ℕ}
    (hN : F.scale q ≠ 0) (hi : 1 ≤ i) (hik : i ≤ k) :
    (divisionKernel F q j k (orderedDivisionAtom m (![i, k + 1 - i] : Fin 2 → ℕ))).toReal =
      divisionTheta F q j i k / F.scale q ^ 2 := by
  rw [divisionCompositionWeight_eq_probability F (by omega) (by decide),
    binary_atom_probability F hN]
  rw [mem_positiveCompositions]
  constructor
  · intro t
    fin_cases t
    · simpa using (show 0 < i from hi)
    · simpa using (show 0 < k + 1 - i by omega)
  · simp [Fin.sum_univ_two]
    omega

theorem binary_count_eq_sum (F : LocalLimitFamily m h f) {q j k : ℕ}
    (hN : F.scale q ≠ 0) (hk : 0 < k) :
    divisionCount F q j k 2 = ∑ i ∈ Finset.range k, divisionTheta F q j (i + 1) k / F.scale q ^ 2 := by
  rw [division_count_eq_sum F hk (by decide) F.two_le]
  symm
  classical
  apply Finset.sum_bij (fun i _ => (![i + 1, k + 1 - (i + 1)] : Fin 2 → ℕ))
  · intro i hi
    have h := Finset.mem_range.mp hi
    rw [mem_positiveCompositions]
    constructor
    · intro t
      fin_cases t
      · simp
      · simp
        omega
    · simp [Fin.sum_univ_two]
      omega
  · intro i _ v _ he
    have h := congrFun he (0 : Fin 2)
    simpa using h
  · intro u hu
    obtain ⟨hp, hs⟩ := mem_positiveCompositions.mp hu
    rw [Fin.sum_univ_two] at hs
    refine ⟨u 0 - 1, Finset.mem_range.mpr (by have := hp 1; omega), ?_⟩
    funext t
    have := hp 0
    fin_cases t <;> simp <;> omega
  · intro i _
    exact (binary_atom_probability F hN).symm

/-- Each higher arity is bounded by a constant times \`(k / N²)^(r-1)\`. -/
theorem higher_arity_composition_bound (F : LocalLimitFamily m h f) {T R : ℝ}
    (hT : T < h) (hT0 : 0 ≤ T) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in atTop, ∀ j k, DivisionGrid (F.scale q) T R j k →
      ∀ r, 3 ≤ r → r ≤ m →
      divisionCount F q j k r ≤ C * ((k : ℝ) / F.scale q ^ 2) ^ (r - 1) := by
  let η := (h - T) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  have hηh : η ≤ h := by dsimp [η]; linarith [F.h_pos]
  obtain ⟨a, A, ha, _, hcoeff⟩ := scaled_coefficients_bilateral_bounds F hη hηh hR
  let B := max A 1
  have hB : 1 ≤ B := le_max_right _ _
  have hB0 : 0 < B := by linarith
  let D : ℝ := 2 ^ m / a
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D * B ^ m, by positivity, ?_⟩
  filter_upwards [division_geometry F hT hT0, hcoeff] with q hg hc j k hjk r hr hrm
  let N := F.scale q
  let n := remainingHeight h N j
  have hN : 0 < N := by dsimp [N]; linarith [hg.1]
  have hN2 : 0 < N ^ 2 := by positivity
  obtain ⟨hn, hnH, _, _, _⟩ := hg.2 j hjk.1
  change η * N ≤ (n : ℝ) at hn
  have hn' : η * N ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hc₀ := hc n hn ((Nat.le_succ n).trans hnH)
  have ha' : a / N ^ 2 ≤ recursionCoeff m (F.init q) (n + 1) k := by
    apply (div_le_iff₀ hN2).2
    simpa [mul_comm, N] using (hc (n + 1) hn' hnH).2 k hjk.2.1 hjk.2.2 |>.1
  have hwpos : 0 < recursionCoeff m (F.init q) (n + 1) k :=
    (div_pos ha hN2).trans_le ha'
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast F.two_le
  have hβ : 1 ≤ ((m : ℝ) - 1) := by linarith
  have hden : a / N ^ 2 ≤
      (m : ℝ) * ((m : ℝ) - 1) ^ (r - 1) * recursionCoeff m (F.init q) (n + 1) k := by
    apply ha'.trans
    exact le_mul_of_one_le_left hwpos.le
      (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hβ))
  have hz0 : 0 ≤ recursionZero m (F.init q) n := by
    linarith [hc₀.1.1]
  have hz := pow_le_one₀ hz0 hc₀.1.2 (n := m - r)
  have hnum : (m.choose r : ℝ) * recursionZero m (F.init q) n ^ (m - r) ≤ (2 : ℝ) ^ m :=
    (mul_le_of_le_one_right (by positivity) hz).trans (by exact_mod_cast Nat.choose_le_two_pow m r)
  have hden0 : 0 < a / N ^ 2 := by positivity
  have hpref : ((m.choose r : ℝ) * recursionZero m (F.init q) n ^ (m - r)) /
      ((m : ℝ) * ((m : ℝ) - 1) ^ (r - 1) * recursionCoeff m (F.init q) (n + 1) k) ≤
      D * N ^ 2 := by
    calc
      _ ≤ (2 : ℝ) ^ m / (a / N ^ 2) :=
        div_le_div₀ (by positivity) hnum hden0 hden
      _ = D * N ^ 2 := by simp [D, div_div_eq_mul_div, div_mul_eq_mul_div]
  have hterm (u : Fin r → ℕ) (hu : u ∈ positiveCompositions r (k + 1)) (t : Fin r) :
      0 ≤ recursionCoeff m (F.init q) n (u t) ∧
      recursionCoeff m (F.init q) n (u t) ≤ B / N ^ 2 := by
    have hut : (u t : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast positiveComposition_part_le (by omega : 2 ≤ r) hu t
    obtain ⟨hl, hb⟩ := hc₀.2 (u t) ((mem_positiveCompositions.mp hu).1 t)
      (hut.trans hjk.2.2)
    refine ⟨?_, (le_div_iff₀ hN2).2 ?_⟩
    · have hpos : 0 < N ^ 2 * recursionCoeff m (F.init q) n (u t) := ha.trans_le hl
      exact (pos_of_mul_pos_right hpos hN2.le).le
    · rw [mul_comm]
      exact hb.trans (show A ≤ B from le_max_left A 1)
  have hprod (u : Fin r → ℕ) (hu : u ∈ positiveCompositions r (k + 1)) :
      (∏ t, recursionCoeff m (F.init q) n (u t)) ≤ (B / N ^ 2) ^ r := by
    calc
      _ ≤ ∏ _t : Fin r, B / N ^ 2 :=
        Finset.prod_le_prod₀ (fun t _ => (hterm u hu t).1) (fun t _ => (hterm u hu t).2)
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcard : ((positiveCompositions r (k + 1)).card : ℝ) ≤ (k : ℝ) ^ (r - 1) := by
    exact_mod_cast positiveComposition_card_le r k (by omega)
  have hsum0 : 0 ≤ ∑ u ∈ positiveCompositions r (k + 1), ∏ t,
      recursionCoeff m (F.init q) n (u t) :=
    Finset.sum_nonneg fun u hu => Finset.prod_nonneg fun t _ => (hterm u hu t).1
  have hsum : (∑ u ∈ positiveCompositions r (k + 1), ∏ t,
      recursionCoeff m (F.init q) n (u t)) ≤ (k : ℝ) ^ (r - 1) * (B / N ^ 2) ^ r := by
    calc
      _ ≤ ∑ _u ∈ positiveCompositions r (k + 1), (B / N ^ 2) ^ r := Finset.sum_le_sum hprod
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
  rw [division_count_formula F (show 0 < k from hjk.2.1) (by omega : 1 ≤ r) hrm]
  change _ / _ * (∑ u ∈ positiveCompositions r (k + 1), ∏ t,
    recursionCoeff m (F.init q) n (u t)) ≤ _
  calc
    _ ≤ D * N ^ 2 * ((k : ℝ) ^ (r - 1) * (B / N ^ 2) ^ r) :=
      mul_le_mul hpref hsum hsum0 (by positivity)
    _ = D * B ^ r * ((k : ℝ) / N ^ 2) ^ (r - 1) := by
      rw [show (B / N ^ 2) ^ r = (B / N ^ 2) ^ (r - 1) * (B / N ^ 2) by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]]
      rw [show B ^ r = B ^ (r - 1) * B by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]]
      rw [div_pow, div_pow]
      field_simp
    _ ≤ D * B ^ m * ((k : ℝ) / N ^ 2) ^ (r - 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hrm) hD.le)
        (by positivity)

theorem division_higher_eq_sum (F : LocalLimitFamily m h f) (q j k : ℕ) :
    divisionHigher F q j k = ∑ r ∈ Finset.Icc 3 m, divisionCount F q j k r := by
  let μ := divisionKernel F q j k
  have : IsFiniteMeasure μ := by dsimp [μ, divisionKernel]; infer_instance
  have hcount (x : Fin m → ℕ) : childPositiveCount x ≤ m := by
    simpa [childPositiveCount] using
      (Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun i => 0 < x i))
  have he : {x : Fin m → ℕ | 3 ≤ childPositiveCount x} =
      childPositiveCount ⁻¹' (↑(Finset.Icc 3 m) : Set ℕ) := by
    ext x
    change 3 ≤ childPositiveCount x ↔ childPositiveCount x ∈ Finset.Icc 3 m
    exact ⟨fun hx => Finset.mem_Icc.mpr ⟨hx, hcount x⟩, fun hx => (Finset.mem_Icc.mp hx).1⟩
  simp only [divisionHigher, divisionCount, he]
  exact (sum_measureReal_preimage_singleton (μ := μ) (Finset.Icc 3 m)
    (fun r _ => (measurable_of_countable childPositiveCount) (measurableSet_singleton r))).symm

theorem division_sigma_eq (F : LocalLimitFamily m h f) (q j k : ℕ) :
    divisionSigma F q j k = divisionCount F q j k 2 + divisionHigher F q j k := by
  let μ := divisionKernel F q j k
  have : IsFiniteMeasure μ := by dsimp [μ, divisionKernel]; infer_instance
  let A : Set (Fin m → ℕ) := {x | childPositiveCount x = 2}
  let B : Set (Fin m → ℕ) := {x | 3 ≤ childPositiveCount x}
  have hB : MeasurableSet B := Set.Countable.measurableSet (Set.to_countable B)
  have hd : Disjoint A B := Set.disjoint_left.mpr (fun _ hx hy => by
    change childPositiveCount _ = 2 at hx
    change 3 ≤ childPositiveCount _ at hy
    omega)
  have he : {x : Fin m → ℕ | 2 ≤ childPositiveCount x} = A ∪ B := by
    ext x
    change 2 ≤ childPositiveCount x ↔ childPositiveCount x = 2 ∨ 3 ≤ childPositiveCount x
    omega
  change (μ _).toReal = (μ A).toReal + (μ B).toReal
  rw [he, measure_union hd hB, ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top μ B)]

/-- Conditioning the child kernel on a division gives the higher-arity ratio used in the bound. -/
theorem division_higher_given_multi_eq (F : LocalLimitFamily m h f) (q j k : ℕ) :
    (ProbabilityTheory.cond (divisionKernel F q j k)
      {x | 2 ≤ childPositiveCount x} {x | 3 ≤ childPositiveCount x}).toReal =
      divisionHigher F q j k / divisionSigma F q j k := by
  let μ := divisionKernel F q j k
  let A : Set (Fin m → ℕ) := {x | 2 ≤ childPositiveCount x}
  let B : Set (Fin m → ℕ) := {x | 3 ≤ childPositiveCount x}
  have hB : MeasurableSet B := (Set.to_countable B).measurableSet
  have hBA : B ⊆ A := fun _ hx => (by decide : 2 ≤ 3).trans hx
  change (ProbabilityTheory.cond μ A B).toReal = (μ B).toReal / (μ A).toReal
  rw [ProbabilityTheory.cond_apply' hB, Set.inter_eq_right.mpr hBA,
    ENNReal.toReal_mul, ENNReal.toReal_inv]
  ring

/-- Binary lower and upper bounds, the higher-arity bound, and the ratio within divisions. -/
theorem division_rates_and_three_given_multi (F : LocalLimitFamily m h f) {T R : ℝ}
    (hT : T < h) (hT0 : 0 ≤ T) (hR : 0 ≤ R) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ q in atTop, ∀ j k,
      DivisionGrid (F.scale q) T R j k →
      a * k / F.scale q ^ 2 ≤ divisionCount F q j k 2 ∧
      divisionCount F q j k 2 ≤ C * k / F.scale q ^ 2 ∧
      divisionHigher F q j k ≤ C * (k : ℝ) ^ 2 / F.scale q ^ 4 ∧
      divisionHigher F q j k / divisionSigma F q j k ≤ C / F.scale q := by
  obtain ⟨a, A, ha, haA, hθ⟩ := thetaN_uniform_approximation F hT hT0 hR
  obtain ⟨D, hD, hcount⟩ := higher_arity_composition_bound F hT hT0 hR
  let E := ((Finset.Icc 3 m).card : ℝ) * D
  have hE : 0 ≤ E := by dsimp [E]; positivity
  let C := max A (max E (E * R / a))
  have hAC : A ≤ C := le_max_left _ _
  have hEC : E ≤ C := (le_max_left ..).trans (le_max_right ..)
  have hRC : E * R / a ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨a, C, ha, ha.trans_le (haA.trans hAC), ?_⟩
  filter_upwards [scale_eventually_ge F 1, scale_eventually_ge F R,
    hθ 1 zero_lt_one, hcount] with q hN₁ hNR hθ hc j k hjk
  let N := F.scale q
  let x := (k : ℝ) / N ^ 2
  have hN : 0 < N := by dsimp [N]; linarith
  have hN2 : 0 < N ^ 2 := by positivity
  have hx : 0 < x := div_pos (by exact_mod_cast (show 0 < k from hjk.2.1)) hN2
  have hxR : x ≤ R / N := by
    calc
      x ≤ (R * N) / N ^ 2 := div_le_div_of_nonneg_right hjk.2.2 hN2.le
      _ = _ := by field_simp
  have hx1 : x ≤ 1 := hxR.trans ((div_le_iff₀ hN).2 (by simpa using hNR))
  have hb : a * x ≤ divisionCount F q j k 2 ∧ divisionCount F q j k 2 ≤ A * x := by
    rw [binary_count_eq_sum F hN.ne' (show 0 < k from hjk.2.1)]
    constructor
    · calc
        a * x = ∑ _i ∈ Finset.range k, a / N ^ 2 := by
          simp only [x, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
        _ ≤ _ := Finset.sum_le_sum fun i hi =>
          div_le_div_of_nonneg_right
            (hθ j k hjk (i + 1) (by omega) (Finset.mem_range.mp hi)).1 hN2.le
    · calc
        _ ≤ ∑ _i ∈ Finset.range k, A / N ^ 2 := Finset.sum_le_sum fun i hi =>
          div_le_div_of_nonneg_right
            (hθ j k hjk (i + 1) (by omega) (Finset.mem_range.mp hi)).2.1 hN2.le
        _ = A * x := by
          simp only [x, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  have hhigh : divisionHigher F q j k ≤ E * x ^ 2 := by
    rw [division_higher_eq_sum]
    calc
      _ ≤ ∑ _r ∈ Finset.Icc 3 m, D * x ^ 2 := by
        apply Finset.sum_le_sum
        intro r hr
        obtain ⟨hr₁, hr₂⟩ := Finset.mem_Icc.mp hr
        exact (hc j k hjk r hr₁ hr₂).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx.le hx1 (by omega)) hD.le)
      _ = _ := by simp [E, mul_assoc]
  have hsig : a * x ≤ divisionSigma F q j k := by
    rw [division_sigma_eq]
    exact hb.1.trans (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  refine ⟨by simpa [x, mul_div_assoc] using hb.1, ?_, ?_, ?_⟩
  · simpa [x, mul_div_assoc] using hb.2.trans (mul_le_mul_of_nonneg_right hAC hx.le)
  · calc
      divisionHigher F q j k ≤ C * x ^ 2 := hhigh.trans
        (mul_le_mul_of_nonneg_right hEC (sq_nonneg x))
      _ = _ := by simp only [x, N, div_pow, ← pow_mul, mul_div_assoc]
  · calc
      _ ≤ (E * x ^ 2) / (a * x) := div_le_div₀ (by positivity) hhigh (mul_pos ha hx) hsig
      _ = (E / a) * x := by field_simp
      _ ≤ (E / a) * (R / N) := mul_le_mul_of_nonneg_left hxR (by positivity)
      _ = (E * R / a) / N := by ring
      _ ≤ C / N := div_le_div_of_nonneg_right hRC hN.le

private theorem integral_cell_error {a b c ε : ℝ} {g : ℝ → ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b)
    (herr : ∀ z ∈ Icc a b, |c - g z| ≤ ε) :
    |c * (b - a) - ∫ z in a..b, g z| ≤ ε * (b - a) := by
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun z => c - g z)
    (a := a) (b := b) (C := ε) (fun z hz =>
      (Real.norm_eq_abs _).symm ▸ herr z (Ioc_subset_Icc_self (by
        rwa [uIoc_of_le hab] at hz)))
  rw [Real.norm_eq_abs, intervalIntegral.integral_sub intervalIntegrable_const hg,
    intervalIntegral.integral_const, smul_eq_mul, abs_of_nonneg (sub_nonneg.mpr hab)] at hb
  simpa only [mul_comm (b - a) c] using hb

private theorem weighted_sample_error {c d v w A δ L : ℝ}
    (hv : |v| ≤ 1) (hd : |d| ≤ A) (hδ : |c - d| ≤ δ) (hL : |v - w| ≤ L) :
    |c * v - d * w| ≤ δ + A * L := by
  rw [show c * v - d * w = (c - d) * v + d * (v - w) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_mul hδ hv (abs_nonneg _) ((abs_nonneg _).trans hδ)
  have h₂ := mul_le_mul hd hL (abs_nonneg _) ((abs_nonneg _).trans hd)
  simpa using add_le_add h₁ h₂

/-- Error on one cell, including the error from sampling a bounded test at the discrete pair. -/
theorem one_interval_riemann_error {a b c A δ L : ℝ} {d φ : ℝ → ℝ} {v : ℝ}
    (hab : a ≤ b) (hint : IntervalIntegrable (fun z => d z * φ z) volume a b)
    (hv : |v| ≤ 1) (hd : ∀ z ∈ Icc a b, |d z| ≤ A)
    (hδ : ∀ z ∈ Icc a b, |c - d z| ≤ δ)
    (hL : ∀ z ∈ Icc a b, |v - φ z| ≤ L) :
    |c * v * (b - a) - ∫ z in a..b, d z * φ z| ≤ (δ + A * L) * (b - a) :=
  integral_cell_error hab hint fun z hz => weighted_sample_error hv (hd z hz) (hδ z hz) (hL z hz)

private theorem grid_quadrature {N ε : ℝ} {l u : ℕ} {a : ℕ → ℝ} {g : ℝ → ℝ}
    (hN : 0 < N) (hlu : l ≤ u)
    (hc : ContinuousOn g (Icc ((l : ℝ) / N) ((u : ℝ) / N)))
    (he : ∀ i ∈ Finset.Ico l u, ∀ z ∈ Icc ((i : ℝ) / N) ((i + 1 : ℕ) / N),
      |a i - g z| ≤ ε) :
    |(∑ i ∈ Finset.Ico l u, a i / N) - ∫ z in (l : ℝ) / N..(u : ℝ) / N, g z| ≤
      ((u - l : ℕ) : ℝ) / N * ε := by
  let t (i : ℕ) : ℝ := i / N
  have ht : Monotone t := fun i j hij => div_le_div_of_nonneg_right (by exact_mod_cast hij) hN.le
  have hi (i : ℕ) (hi : i ∈ Finset.Ico l u) : IntervalIntegrable g volume (t i) (t (i + 1)) := by
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hi
    exact (hc.mono (Icc_subset_Icc (ht hl) (ht (Nat.succ_le_of_lt hu)))).intervalIntegrable_of_Icc
      (ht (Nat.le_succ i))
  change |(∑ i ∈ Finset.Ico l u, a i / N) - ∫ z in t l..t u, g z| ≤ _
  rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico (a := t) (f := g) (μ := volume) hlu
    (fun i hi' => hi i (Finset.mem_Ico.mpr hi')), ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ Finset.Ico l u, |a i / N - ∫ z in t i..t (i + 1), g z| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.Ico l u, ε / N := by
      apply Finset.sum_le_sum
      intro i hmem
      have hs : t (i + 1) - t i = 1 / N := by
        simp only [t, Nat.cast_add, Nat.cast_one]
        ring
      have he' := integral_cell_error (ht (Nat.le_succ i)) (hi i hmem) (he i hmem)
      rw [hs, mul_one_div, mul_one_div] at he'
      exact he'
    _ = _ := by
      simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      ring

/-- The discrete binary rate tested against a two-daughter function, possibly truncated to the
first `l` atoms. The full discrete rate is the case `l = k`. -/
def divisionRateSum (F : LocalLimitFamily m h f) (q j k l : ℕ) (φ : ℝ → ℝ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range l,
    (divisionTheta F q j (i + 1) k *
      φ ((i + 1 : ℕ) / F.scale q) ((k - i : ℕ) / F.scale q)) / F.scale q

/-- Bounded Lipschitz test on two daughters, using the sum of the coordinate distances. -/
def DivisionTest (φ : ℝ → ℝ → ℝ) : Prop :=
  (∀ v w, |φ v w| ≤ 1) ∧
  ∀ v w v' w', |φ v w - φ v' w'| ≤ |v - v'| + |w - w'|

private theorem DivisionTest.continuous {φ : ℝ → ℝ → ℝ} (hφ : DivisionTest φ) :
    Continuous (Function.uncurry φ) := by
  apply (show LipschitzWith 2 (Function.uncurry φ) from LipschitzWith.of_dist_le_mul fun a b => ?_).continuous
  simp only [Real.dist_eq, Prod.dist_eq, Function.uncurry, NNReal.coe_ofNat]
  exact (hφ.2 a.1 a.2 b.1 b.2).trans (by
    linarith [le_max_left |a.1 - b.1| |a.2 - b.2|, le_max_right |a.1 - b.1| |a.2 - b.2|])

/-- On a mesh interval the two daughter coordinates together move by exactly one mesh width. -/
theorem daughter_mesh_distance {N z : ℝ} {i k : ℕ} (hik : i ≤ k)
    (hz : z ∈ Icc ((i : ℝ) / N) ((i + 1 : ℕ) / N)) :
    |((i + 1 : ℕ) : ℝ) / N - z| + |((k - i : ℕ) : ℝ) / N - ((k : ℝ) / N - z)| = 1 / N := by
  have he : ((k - i : ℕ) : ℝ) / N - ((k : ℝ) / N - z) = z - (i : ℝ) / N := by
    rw [Nat.cast_sub hik]
    ring
  rw [abs_of_nonneg (sub_nonneg.mpr hz.2), he, abs_of_nonneg (sub_nonneg.mpr hz.1)]
  push_cast
  ring

private theorem division_prefix_riemann (F : LocalLimitFamily m h f) {T R ε : ℝ}
    (hT : T < h) (hT0 : 0 ≤ T) (hR : 0 ≤ R) (hε : 0 < ε) :
    ∀ᶠ q in atTop, ∀ j k, DivisionGrid (F.scale q) T R j k → ∀ l ≤ k,
      ∀ φ, DivisionTest φ →
      |divisionRateSum F q j k l φ -
        ∫ z in 0..(l : ℝ) / F.scale q,
          TransferProfile.theta h f (j / F.scale q) z (k / F.scale q) *
            φ z (k / F.scale q - z)| ≤ (l : ℝ) / F.scale q * ε := by
  let P : TransferProfile h f := ⟨F.h_pos, F.profile_pos, F.profile_continuousOn⟩
  obtain ⟨a, A, ha, haA, hb⟩ := P.theta_compact_bounds hT0 hR hT
  have hA : 0 < A := ha.trans_le haA
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff_le.mp
    ((TransferProfile.isCompact_triangle T R).uniformContinuousOn_of_continuous
      (P.theta_continuousOn_triangle hT R)) (ε / 3) (by positivity)
  filter_upwards [division_geometry F hT hT0, theta_uniform_close F hT hT0 hR (show 0 < ε / 3 by positivity),
    scale_eventually_ge F (1 / δ), scale_eventually_ge F (3 * A / ε)] with
    q hg hθ hNδ hNε j k hjk l hl φ hφ
  let N := F.scale q
  let s := (j : ℝ) / N
  let y := (k : ℝ) / N
  have hN : 0 < N := by dsimp [N]; linarith [hg.1]
  have ht : Monotone (fun v : ℕ => (v : ℝ) / N) :=
    fun i j hij => div_le_div_of_nonneg_right (by exact_mod_cast hij) hN.le
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hsT : s ≤ T := (hg.2 j hjk.1).2.2.1
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hyR : y ≤ R := (div_le_iff₀ hN).2 hjk.2.2
  have hc : ContinuousOn (fun z => TransferProfile.theta h f s z y * φ z (y - z))
      (Icc ((0 : ℕ) / N) ((l : ℝ) / N)) :=
    ((P.theta_continuousOn_interval hs hsT hT hy).mono
      (Icc_subset_Icc (by simp) (ht hl))).mul
      (hφ.continuous.comp (by fun_prop : Continuous (fun z : ℝ => (z, y - z)))).continuousOn
  have hquad := grid_quadrature hN (Nat.zero_le l)
    (a := fun i => divisionTheta F q j (i + 1) k * φ ((i + 1 : ℕ) / N) ((k - i : ℕ) / N))
    hc (ε := ε) ?_
  · simpa only [divisionRateSum, Nat.Ico_zero_eq_range, Nat.cast_zero, zero_div, Nat.sub_zero] using hquad
  intro i hi z hz
  have hik : i + 1 ≤ k := (Finset.mem_Ico.mp hi).2.trans_le hl
  have hz0 : 0 ≤ z := (show 0 ≤ (i : ℝ) / N by positivity).trans hz.1
  have hzy : z ≤ y := hz.2.trans (ht hik)
  let x := ((i + 1 : ℕ) : ℝ) / N
  have hx : x ≤ y := ht hik
  have htri (w : ℝ) (hw : 0 ≤ w) (hwy : w ≤ y) :
      (s, w, y) ∈ TransferProfile.triangle T R :=
    ⟨⟨hs, hsT⟩, ⟨⟨hw, hwy.trans hyR⟩, ⟨⟨hy, hyR⟩, hwy⟩⟩⟩
  have hd : |x - z| ≤ 1 / N := by
    rw [abs_of_nonneg (sub_nonneg.mpr hz.2)]
    calc
      x - z ≤ x - (i : ℝ) / N := sub_le_sub_left hz.1 _
      _ = _ := by simp only [x, Nat.cast_add, Nat.cast_one]; ring
  have hmd : dist (s, x, y) (s, z, y) ≤ δ := by
    have hh : 1 / N ≤ δ := (div_le_iff₀ hN).2 (by
      simpa only [mul_comm] using (div_le_iff₀ hδ).1 hNδ)
    rw [dist_prod_same_left, dist_prod_same_right, Real.dist_eq]
    exact hd.trans hh
  have hθz : |divisionTheta F q j (i + 1) k - TransferProfile.theta h f s z y| ≤ ε / 3 + ε / 3 :=
    (abs_sub_le ..).trans (add_le_add (hθ j k hjk _ (by omega) hik)
      (by simpa only [Real.dist_eq] using hmod _ (htri x (by positivity) hx) _ (htri z hz0 hzy) hmd))
  have hφz := (hφ.2 x ((k - i : ℕ) / N) z (y - z)).trans_eq
    (daughter_mesh_distance (by omega : i ≤ k) hz)
  have hθb := hb s z y hs hsT hz0 hzy hyR
  have hAb : |TransferProfile.theta h f s z y| ≤ A :=
    (abs_of_nonneg (ha.le.trans hθb.1)).symm ▸ hθb.2
  have hh : A * (1 / N) ≤ ε / 3 := by
    rw [mul_one_div]
    apply (div_le_iff₀ hN).2
    have hmul := (div_le_iff₀ hε).1 hNε
    change 3 * A ≤ N * ε at hmul
    linarith
  exact (weighted_sample_error (hφ.1 _ _) hAb hθz hφz).trans (by linarith)

/-- Uniform bounded Lipschitz estimate for both daughters, retaining the parent mass factor. -/
theorem lipschitz_rate_riemann_bound (F : LocalLimitFamily m h f) {T R ε : ℝ}
    (hT : T < h) (hT0 : 0 ≤ T) (hR : 0 ≤ R) (hε : 0 < ε) :
    ∀ᶠ q in atTop, ∀ j k, DivisionGrid (F.scale q) T R j k → ∀ φ, DivisionTest φ →
      |divisionRateSum F q j k k φ -
        ∫ z in 0..(k : ℝ) / F.scale q,
          TransferProfile.theta h f (j / F.scale q) z (k / F.scale q) *
            φ z (k / F.scale q - z)| ≤ (k : ℝ) / F.scale q * ε := by
  filter_upwards [division_prefix_riemann F hT hT0 hR hε] with q hq j k hjk
  exact hq j k hjk k le_rfl

/-- Unnormalized cumulative binary rate on `(0, z]` when the scale is positive. -/
def divisionRateCDF (F : LocalLimitFamily m h f) (q j k : ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ (Finset.range k).filter (fun i => ((i + 1 : ℕ) : ℝ) / F.scale q ≤ z),
    divisionTheta F q j (i + 1) k / F.scale q

private theorem divisionTest_one : DivisionTest (fun _ _ => 1) :=
  ⟨by simp, fun _ _ _ _ => by simp; positivity⟩

/-- Uniform unnormalized CDF estimate, with one mesh interval of boundary error. -/
theorem cdf_rate_bound (F : LocalLimitFamily m h f) {T R : ℝ}
    (hT : T < h) (hT0 : 0 ≤ T) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε > 0, ∀ᶠ q in atTop, ∀ j k,
      DivisionGrid (F.scale q) T R j k → ∀ z, 0 ≤ z →
      |divisionRateCDF F q j k z -
        ∫ v in 0..min z (k / F.scale q), TransferProfile.theta h f (j / F.scale q) v
          (k / F.scale q)| ≤ (k : ℝ) / F.scale q * ε + C / F.scale q := by
  let P : TransferProfile h f := ⟨F.h_pos, F.profile_pos, F.profile_continuousOn⟩
  obtain ⟨a, A, ha, haA, hb⟩ := P.theta_compact_bounds hT0 hR hT
  have hA : 0 < A := ha.trans_le haA
  refine ⟨A, hA, ?_⟩
  intro ε hε
  filter_upwards [division_geometry F hT hT0, division_prefix_riemann F hT hT0 hR hε] with
    q hg hquad j k hjk z hz
  let N := F.scale q
  let s := (j : ℝ) / N
  let y := (k : ℝ) / N
  let w := min z y
  let l := ⌊w * N⌋₊
  have hN : 0 < N := by dsimp [N]; linarith [hg.1]
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hsT : s ≤ T := (hg.2 j hjk.1).2.2.1
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hyR : y ≤ R := (div_le_iff₀ hN).2 hjk.2.2
  have hw : 0 ≤ w := le_min hz hy
  have hly : (l : ℝ) / N ≤ w := (div_le_iff₀ hN).2 (Nat.floor_le (mul_nonneg hw hN.le))
  have hlk : l ≤ k := by
    exact_mod_cast (div_le_div_iff_of_pos_right hN).mp (hly.trans (min_le_right z y))
  have hgap : w - (l : ℝ) / N ≤ 1 / N := by
    have hh : w * N < (l : ℝ) + 1 := Nat.lt_floor_add_one _
    have h' := (lt_div_iff₀ hN).mpr hh
    linarith [show ((l : ℝ) + 1) / N = (l : ℝ) / N + 1 / N by rw [add_div]]
  have hset : (Finset.range k).filter (fun i => ((i + 1 : ℕ) : ℝ) / N ≤ z) = Finset.range l := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, hiz⟩
      apply Nat.lt_of_succ_le
      apply Nat.le_floor
      have hiy : ((i + 1 : ℕ) : ℝ) / N ≤ y :=
        div_le_div_of_nonneg_right (by exact_mod_cast hi) hN.le
      exact (div_le_iff₀ hN).1 (le_min hiz hiy)
    · intro hi
      refine ⟨hi.trans_le hlk, ?_⟩
      exact (div_le_div_of_nonneg_right (by exact_mod_cast hi : ((i + 1 : ℕ) : ℝ) ≤ l) hN.le).trans
        (hly.trans (min_le_left z y))
  have hsum : divisionRateCDF F q j k z = divisionRateSum F q j k l (fun _ _ => 1) := by
    unfold divisionRateCDF divisionRateSum
    rw [hset]
    simp
  have hcont := P.theta_continuousOn_interval hs hsT hT hy
  have hl0 : 0 ≤ (l : ℝ) / N := by positivity
  have hInt₁ := (hcont.mono (Icc_subset_Icc le_rfl (hly.trans (min_le_right z y)))).intervalIntegrable_of_Icc (μ := volume) hl0
  have hInt₂ := (hcont.mono (Icc_subset_Icc hl0 (min_le_right z y))).intervalIntegrable_of_Icc (μ := volume) hly
  have hbound : |∫ v in (l : ℝ) / N..w, TransferProfile.theta h f s v y| ≤ A / N := by
    have hup := intervalIntegral.norm_integral_le_of_norm_le_const (a := (l : ℝ) / N)
      (b := w) (f := fun v => TransferProfile.theta h f s v y) (C := A) (fun v hv => by
        rw [uIoc_of_le hly] at hv
        obtain ⟨hlo, hhi⟩ := hb s v y hs hsT (hl0.trans hv.1.le)
          (hv.2.trans (min_le_right z y)) hyR
        rwa [Real.norm_eq_abs, abs_of_nonneg (ha.le.trans hlo)])
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hly)] at hup
    exact hup.trans (by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hgap hA.le)
  have hprefix : |divisionRateSum F q j k l (fun _ _ => 1) -
      ∫ v in 0..(l : ℝ) / N, TransferProfile.theta h f s v y| ≤ (l : ℝ) / N * ε := by
    simpa only [mul_one] using hquad j k hjk l hlk _ divisionTest_one
  rw [hsum, ← intervalIntegral.integral_add_adjacent_intervals hInt₁ hInt₂]
  calc
    _ ≤ |divisionRateSum F q j k l (fun _ _ => 1) -
        ∫ v in 0..(l : ℝ) / N, TransferProfile.theta h f s v y| +
        |∫ v in (l : ℝ) / N..w, TransferProfile.theta h f s v y| := by
      rw [← sub_sub]
      simpa only [sub_eq_add_neg, abs_neg] using
        (abs_add_le (divisionRateSum F q j k l (fun _ _ => 1) -
          ∫ v in 0..(l : ℝ) / N, TransferProfile.theta h f s v y)
          (-(∫ v in (l : ℝ) / N..w, TransferProfile.theta h f s v y)))
    _ ≤ y * ε + A / N := add_le_add
      (hprefix.trans (mul_le_mul_of_nonneg_right (hly.trans (min_le_right z y)) hε.le)) hbound

private theorem scaled_binary_eq_rateSum (F : LocalLimitFamily m h f) {q j k : ℕ}
    (hN : F.scale q ≠ 0) (hk : 0 < k) :
    F.scale q * divisionCount F q j k 2 = divisionRateSum F q j k k (fun _ _ => 1) := by
  rw [binary_count_eq_sum F hN hk, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_one]
  field_simp

/-- Uniform convergence of the full division rate with the parent mass factor. -/
theorem total_rate_convergence (F : LocalLimitFamily m h f) {T R ε : ℝ}
    (hT : T < h) (hT0 : 0 ≤ T) (hR : 0 ≤ R) (hε : 0 < ε) :
    ∀ᶠ q in atTop, ∀ j k, DivisionGrid (F.scale q) T R j k →
      |F.scale q * divisionSigma F q j k - TransferProfile.rate h f
        (j / F.scale q) (k / F.scale q)| ≤ (k : ℝ) / F.scale q * ε := by
  obtain ⟨a, C, ha, hC, hbound⟩ := division_rates_and_three_given_multi F hT hT0 hR
  filter_upwards [scale_eventually_ge F 1, scale_eventually_ge F (2 * C * R / ε), hbound,
    lipschitz_rate_riemann_bound F hT hT0 hR (show 0 < ε / 2 by positivity)] with
    q hN₁ hNε hb hquad j k hjk
  let N := F.scale q
  let y := (k : ℝ) / N
  have hN : 0 < N := by dsimp [N]; linarith
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hyR : y ≤ R := (div_le_iff₀ hN).2 hjk.2.2
  have he : C * (R / N) ≤ ε / 2 := by
    have hh := (div_le_iff₀ hε).1 hNε
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hN).2
    change 2 * C * R ≤ N * ε at hh
    nlinarith
  have hhigh : N * divisionHigher F q j k ≤ y * (ε / 2) := by
    calc
      _ ≤ N * (C * (k : ℝ) ^ 2 / N ^ 4) := mul_le_mul_of_nonneg_left (hb j k hjk).2.2.1 hN.le
      _ = y * (C * (y / N)) := by dsimp [y]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hyR hN.le) hC.le).trans he) hy
  have hbin : |divisionRateSum F q j k k (fun _ _ => 1) -
      TransferProfile.rate h f (j / N) y| ≤ y * (ε / 2) := by
    simpa only [TransferProfile.rate, mul_one] using hquad j k hjk _ divisionTest_one
  rw [division_sigma_eq, mul_add, scaled_binary_eq_rateSum F hN.ne' (show 0 < k from hjk.2.1)]
  calc
    _ ≤ |divisionRateSum F q j k k (fun _ _ => 1) - TransferProfile.rate h f (j / N) y| +
        |N * divisionHigher F q j k| := by
      rw [add_sub_right_comm]
      exact abs_add_le ..
    _ ≤ _ := by
      have hn : 0 ≤ N * divisionHigher F q j k := mul_nonneg hN.le ENNReal.toReal_nonneg
      rw [abs_of_nonneg hn]
      linarith

private theorem exists_uniform_error (Q : ℕ → ℝ → Prop)
    (hmono : ∀ q, Monotone (Q q))
    (hQ : ∀ ε > 0, ∀ᶠ q in atTop, Q q ε) :
    ∃ e : ℕ → ℝ, (∀ q, 0 ≤ e q) ∧ Tendsto e atTop (𝓝 0) ∧ ∀ᶠ q in atTop, Q q (e q) := by
  classical
  let S (q : ℕ) := {x : ℝ | 0 ≤ x ∧ Q q x}
  have hbdd (q : ℕ) : BddBelow (S q) := ⟨0, fun _ hx => hx.1⟩
  let d (q : ℕ) : ℝ := if (S q).Nonempty then sInf (S q) else 0
  have hd (q : ℕ) : 0 ≤ d q := by
    by_cases he : (S q).Nonempty
    · simpa only [d, ite_eq_left he] using le_csInf he (fun _ (hx : _ ∈ S q) => hx.1)
    · simp [d, he]
  have hlim : Tendsto d atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall (fun q => ha.trans_le (hd q)), ?_⟩
    intro ε hε
    filter_upwards [hQ (ε / 2) (by positivity)] with q hq
    have hx : ε / 2 ∈ S q := ⟨by positivity, hq⟩
    rw [show d q = sInf (S q) from ite_eq_left ⟨_, hx⟩]
    exact (csInf_le (hbdd q) hx).trans_lt (by linarith)
  let e (q : ℕ) : ℝ := d q + 1 / ((q : ℝ) + 1)
  refine ⟨e, fun q => add_nonneg (hd q) (by positivity), ?_, ?_⟩
  · simpa only [e, add_zero] using hlim.add
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun q : ℕ => 1 / ((q : ℝ) + 1)) atTop (𝓝 0))
  · filter_upwards [hQ 1 zero_lt_one] with q hq
    have he : (S q).Nonempty := ⟨1, zero_le_one, hq⟩
    have hlt : sInf (S q) < e q := by
      dsimp only [e, d]
      rw [ite_eq_left he]
      exact lt_add_of_pos_right _ (by positivity)
    obtain ⟨x, hx, hxe⟩ := exists_lt_of_csInf_lt he hlt
    exact hmono q hxe.le hx.2

/-- One vanishing error sequence works for the scalar and two-daughter tests, the full rate,
and the unnormalized CDF simultaneously. Scalar tests are obtained by ignoring the second
coordinate of the test on pairs. -/
theorem uniform_division_riemann_estimates (F : LocalLimitFamily m h f) {T R : ℝ}
    (hT : T < h) (hT0 : 0 ≤ T) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∃ ε : ℕ → ℝ, (∀ q, 0 ≤ ε q) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ q in atTop, ∀ j k, DivisionGrid (F.scale q) T R j k →
      (∀ φ, DivisionTest φ →
        |divisionRateSum F q j k k φ -
          ∫ z in 0..(k : ℝ) / F.scale q,
            TransferProfile.theta h f (j / F.scale q) z (k / F.scale q) *
              φ z (k / F.scale q - z)| ≤ (k : ℝ) / F.scale q * ε q) ∧
      |F.scale q * divisionSigma F q j k - TransferProfile.rate h f
        (j / F.scale q) (k / F.scale q)| ≤ (k : ℝ) / F.scale q * ε q ∧
      (∀ z, 0 ≤ z →
        |divisionRateCDF F q j k z -
          ∫ v in 0..min z (k / F.scale q), TransferProfile.theta h f (j / F.scale q) v
            (k / F.scale q)| ≤ (k : ℝ) / F.scale q * ε q + C / F.scale q) := by
  obtain ⟨C, hC, hcdf⟩ := cdf_rate_bound F hT hT0 hR
  refine ⟨C, hC, ?_⟩
  let Q (q : ℕ) (ε : ℝ) :=
    1 ≤ F.scale q ∧ ∀ j k, DivisionGrid (F.scale q) T R j k →
    (∀ φ, DivisionTest φ →
      |divisionRateSum F q j k k φ -
        ∫ z in 0..(k : ℝ) / F.scale q,
          TransferProfile.theta h f (j / F.scale q) z (k / F.scale q) *
            φ z (k / F.scale q - z)| ≤ (k : ℝ) / F.scale q * ε) ∧
    |F.scale q * divisionSigma F q j k - TransferProfile.rate h f
      (j / F.scale q) (k / F.scale q)| ≤ (k : ℝ) / F.scale q * ε ∧
    (∀ z, 0 ≤ z →
      |divisionRateCDF F q j k z -
        ∫ v in 0..min z (k / F.scale q), TransferProfile.theta h f (j / F.scale q) v
          (k / F.scale q)| ≤ (k : ℝ) / F.scale q * ε + C / F.scale q)
  have hmono (q : ℕ) : Monotone (Q q) := by
    intro a b hab hq
    refine ⟨hq.1, fun j k hjk => ?_⟩
    have hN : 0 < F.scale q := by linarith [hq.1]
    have hm := mul_le_mul_of_nonneg_left hab (show 0 ≤ (k : ℝ) / F.scale q by positivity)
    obtain ⟨hr, ht, hc⟩ := hq.2 j k hjk
    exact ⟨fun φ hp => (hr φ hp).trans hm, ht.trans hm,
      fun z hz => (hc z hz).trans (add_le_add_left hm _)⟩
  have hevent (d : ℝ) (hd : 0 < d) : ∀ᶠ q in atTop, Q q d := by
    filter_upwards [scale_eventually_ge F 1, lipschitz_rate_riemann_bound F hT hT0 hR hd,
      total_rate_convergence F hT hT0 hR hd, hcdf d hd] with q hN hri hto hc
    exact ⟨hN, fun j k hjk => ⟨hri j k hjk, hto j k hjk, hc j k hjk⟩⟩
  obtain ⟨ε, he0, helim, he⟩ := exists_uniform_error Q hmono hevent
  exact ⟨ε, he0, helim, he.mono fun _ hq => hq.2⟩

/-- A bounded scalar Lipschitz test gives an admissible test on daughter pairs. -/
theorem divisionTest_of_scalar {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ)
    (hb : ∀ z, |φ z| ≤ 1) : DivisionTest (fun v _ => φ v) := by
  refine ⟨fun v _ => hb v, fun v w v' w' => ?_⟩
  have hd := hφ.dist_le_mul v v'
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hd
  exact hd.trans (le_add_of_nonneg_right (abs_nonneg _))

/-- The finite product of no-division probabilities along the proposed unary path. -/
def unarySurvivalProduct (F : LocalLimitFamily m h f) (q j₀ k₀ j : ℕ) : ℝ :=
  ∏ i ∈ Finset.Ico j₀ j, (1 - divisionSigma F q i (k₀ + i - j₀))

/-- The birth, observation, and mass bounds for a unary path through the observation depth. -/
def UnaryDivisionGrid (N T R : ℝ) (j₀ k₀ j : ℕ) : Prop :=
  j₀ ≤ j ∧ j ≤ ⌊N * T⌋₊ ∧ 1 ≤ k₀ ∧ ((k₀ + j - j₀ : ℕ) : ℝ) ≤ R * N

private theorem UnaryDivisionGrid.step {N T R : ℝ} {j₀ k₀ j i : ℕ}
    (hg : UnaryDivisionGrid N T R j₀ k₀ j) (hi : i ∈ Finset.Ico j₀ j) :
    DivisionGrid N T R i (k₀ + i - j₀) := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hi
  obtain ⟨_, hJ, hk, hR⟩ := hg
  refine ⟨hhi.trans_le hJ, by omega, ?_⟩
  exact (by exact_mod_cast (show k₀ + i - j₀ ≤ k₀ + j - j₀ by omega) :
    ((k₀ + i - j₀ : ℕ) : ℝ) ≤ (k₀ + j - j₀ : ℕ)).trans hR

private theorem small_division_sigma (F : LocalLimitFamily m h f) {T R : ℝ}
    (hT : T < h) (hT0 : 0 ≤ T) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in atTop, 0 < F.scale q ∧ ∀ j k,
      DivisionGrid (F.scale q) T R j k → 0 ≤ divisionSigma F q j k ∧
      divisionSigma F q j k ≤ C / F.scale q ∧ divisionSigma F q j k ≤ 1 / 2 := by
  let P : TransferProfile h f := ⟨F.h_pos, F.profile_pos, F.profile_continuousOn⟩
  obtain ⟨a, A, ha, haA, hrate⟩ := P.rate_compact_bounds hT0 hR hT
  let C := (A + 1) * (R + 1)
  have hA : 0 < A := ha.trans_le haA
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [division_geometry F hT hT0, total_rate_convergence F hT hT0 hR zero_lt_one,
    scale_eventually_ge F (2 * C)] with q hg hr hNlarge
  have hN : 0 < F.scale q := by linarith [hg.1]
  refine ⟨hN, fun j k hjk => ?_⟩
  let y := (k : ℝ) / F.scale q
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hyR : y ≤ R := (div_le_iff₀ hN).2 hjk.2.2
  have hr' := (hrate (j / F.scale q) y (by positivity) (hg.2 j hjk.1).2.2.1 hy hyR).2
  have he := (abs_le.mp (hr j k hjk)).2
  have hb : divisionSigma F q j k ≤ C / F.scale q := by
    apply (le_div_iff₀ hN).2
    have hRy : (A + 1) * y ≤ C := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    change F.scale q * divisionSigma F q j k - _ ≤ y * 1 at he
    nlinarith
  exact ⟨ENNReal.toReal_nonneg, hb, hb.trans ((div_le_iff₀ hN).2 (by linarith))⟩

private theorem abs_log_one_sub_add_le {x : ℝ} (hx' : x ≤ 1 / 2) :
    |Real.log (1 - x) + x| ≤ 2 * x ^ 2 := by
  have hp : 0 < 1 - x := by linarith
  have hu := Real.log_le_sub_one_of_pos hp
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hl
  rw [abs_of_nonpos (by linarith [hu])]
  calc
    -(Real.log (1 - x) + x) ≤ (1 - x)⁻¹ - 1 - x := by linarith
    _ = x ^ 2 / (1 - x) := by field_simp; ring
    _ ≤ (2 * x ^ 2) := by
      apply (div_le_iff₀ hp).2
      nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2 * x by linarith)]

/-- Uniform smallness of the division probabilities gives a positive product and a logarithmic
remainder of order `1/N` over all unary paths. -/
theorem uniform_sigma_small_and_log_product (F : LocalLimitFamily m h f) {T R : ℝ}
    (hT : T < h) (hT0 : 0 ≤ T) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in atTop, 0 < F.scale q ∧
      (∀ j k, DivisionGrid (F.scale q) T R j k →
        0 ≤ divisionSigma F q j k ∧ divisionSigma F q j k ≤ C / F.scale q ∧
          divisionSigma F q j k ≤ 1 / 2) ∧
      ∀ j₀ k₀ j, UnaryDivisionGrid (F.scale q) T R j₀ k₀ j →
        0 < unarySurvivalProduct F q j₀ k₀ j ∧ unarySurvivalProduct F q j₀ k₀ j ≤ 1 ∧
        |Real.log (unarySurvivalProduct F q j₀ k₀ j) +
          ∑ i ∈ Finset.Ico j₀ j, divisionSigma F q i (k₀ + i - j₀)| ≤
            2 * C ^ 2 * T / F.scale q := by
  obtain ⟨C, hC, hsmall⟩ := small_division_sigma F hT hT0 hR
  refine ⟨C, hC, ?_⟩
  filter_upwards [hsmall] with q hq
  obtain ⟨hN, hsmall'⟩ := hq
  refine ⟨hN, hsmall', fun j₀ k₀ j hg => ?_⟩
  let N := F.scale q
  let σ (i : ℕ) := divisionSigma F q i (k₀ + i - j₀)
  have hstep (i) (hi : i ∈ Finset.Ico j₀ j) :
      0 ≤ σ i ∧ σ i ≤ C / N ∧ σ i ≤ 1 / 2 := hsmall' _ _ (hg.step hi)
  have hpos (i) (hi : i ∈ Finset.Ico j₀ j) : 0 < 1 - σ i := by linarith [(hstep i hi).2.2]
  refine ⟨Finset.prod_pos hpos, Finset.prod_le_one₀ (fun i hi => (hpos i hi).le)
    (fun i hi => sub_le_self 1 (hstep i hi).1), ?_⟩
  have hj : (j : ℝ) ≤ N * T := (by exact_mod_cast hg.2.1 :
    (j : ℝ) ≤ (⌊N * T⌋₊ : ℕ)).trans (Nat.floor_le (mul_nonneg hN.le hT0))
  have hlen : ((j - j₀ : ℕ) : ℝ) ≤ N * T :=
    (by exact_mod_cast Nat.sub_le j j₀ : ((j - j₀ : ℕ) : ℝ) ≤ j).trans hj
  change |Real.log (∏ i ∈ Finset.Ico j₀ j, (1 - σ i)) + (∑ i ∈ Finset.Ico j₀ j, σ i)| ≤ _
  rw [Real.log_prod (fun i hi => (hpos i hi).ne'), ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ i ∈ Finset.Ico j₀ j, |Real.log (1 - σ i) + σ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.Ico j₀ j, 2 * (C / N) ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨h0, hCN, hh⟩ := hstep i hi
      exact (abs_log_one_sub_add_le hh).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hCN 2) (by norm_num))
    _ ≤ (N * T) * (2 * (C / N) ^ 2) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hlen (by positivity)
    _ = _ := by
      change (N * T) * (2 * (C / N) ^ 2) = 2 * C ^ 2 * T / N
      field_simp

private theorem unary_hazard_riemann (F : LocalLimitFamily m h f) {T R ε : ℝ}
    (hT : T < h) (hT0 : 0 ≤ T) (hR : 0 ≤ R) (hε : 0 < ε) :
    ∀ᶠ q in atTop, ∀ j₀ k₀ j, UnaryDivisionGrid (F.scale q) T R j₀ k₀ j →
      |(∑ i ∈ Finset.Ico j₀ j, divisionSigma F q i (k₀ + i - j₀)) -
        TransferProfile.hazard h f (j₀ / F.scale q) (k₀ / F.scale q) (j / F.scale q)| ≤ ε := by
  let P : TransferProfile h f := ⟨F.h_pos, F.profile_pos, F.profile_continuousOn⟩
  let K : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc 0 R
  let g : ℝ × ℝ → ℝ := fun p => TransferProfile.rate h f p.1 p.2
  let e := ε / (T + 1)
  have he : 0 < e := by dsimp [e]; positivity
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hc : ContinuousOn g K := P.rate_continuousOn hT
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hK.uniformContinuousOn_of_continuous hc) (e / 2) (by positivity)
  filter_upwards [scale_eventually_ge F 1, scale_eventually_ge F (1 / δ),
    total_rate_convergence F hT hT0 hR (show 0 < e / (2 * (R + 1)) by positivity)] with
    q hN₁ hNδ hrate j₀ k₀ j hg
  let N := F.scale q
  let b := (j₀ : ℝ) / N
  let y := (k₀ : ℝ) / N
  let t := (j : ℝ) / N
  have hN : 0 < N := by dsimp [N]; linarith
  have ht : Monotone (fun i : ℕ => (i : ℝ) / N) := fun _ _ hi =>
    div_le_div_of_nonneg_right (by exact_mod_cast hi) hN.le
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have htT : t ≤ T := (div_le_iff₀ hN).2 ((by exact_mod_cast hg.2.1 :
    (j : ℝ) ≤ (⌊N * T⌋₊ : ℕ)).trans (by simpa only [mul_comm] using
      (Nat.floor_le (mul_nonneg hN.le hT0))))
  have hmass_eq (i : ℕ) (hi : j₀ ≤ i) :
      ((k₀ + i - j₀ : ℕ) : ℝ) / N = y + (i : ℝ) / N - b := by
    rw [Nat.cast_sub (by omega), Nat.cast_add]
    dsimp [y, b]
    ring
  have hyR : y + t - b ≤ R := by
    rw [← hmass_eq j hg.1]
    exact (div_le_iff₀ hN).2 hg.2.2.2
  have hline : MapsTo (fun r : ℝ => (r, y + r - b)) (Icc b t) K := by
    intro r hr
    exact ⟨⟨hb.trans hr.1, hr.2.trans htT⟩, ⟨by linarith [hr.1], by linarith [hr.2]⟩⟩
  have hcont : ContinuousOn (fun r => TransferProfile.rate h f r (y + r - b)) (Icc b t) :=
    hc.comp (by fun_prop) hline
  have hlen : ((j - j₀ : ℕ) : ℝ) / N ≤ T :=
    (ht (Nat.sub_le ..)).trans htT
  have hstep (i : ℕ) (hi : i ∈ Finset.Ico j₀ j) (r : ℝ)
      (hr : r ∈ Icc ((i : ℝ) / N) ((i + 1 : ℕ) / N)) :
      |N * divisionSigma F q i (k₀ + i - j₀) -
        TransferProfile.rate h f r (y + r - b)| ≤ e := by
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
    let v := (i : ℝ) / N
    have hv : v ∈ Icc b t := ⟨ht hi₁, ht hi₂.le⟩
    have hr' : r ∈ Icc b t := ⟨hv.1.trans hr.1, hr.2.trans (ht hi₂)⟩
    have hd : dist (v, y + v - b) (r, y + r - b) ≤ δ := by
      have hd' : |v - r| ≤ 1 / N := by
        rw [abs_of_nonpos (sub_nonpos.mpr hr.1)]
        have hs : ((i + 1 : ℕ) : ℝ) / N - v = 1 / N := by
          simp only [v, Nat.cast_add, Nat.cast_one]
          ring
        linarith [hr.2]
      have hmesh : 1 / N ≤ δ := (div_le_iff₀ hN).2 (by
        simpa only [mul_comm] using (div_le_iff₀ hδ).1 hNδ)
      rw [Prod.dist_eq, max_le_iff]
      change |v - r| ≤ δ ∧ |y + v - b - (y + r - b)| ≤ δ
      rw [show y + v - b - (y + r - b) = v - r by ring]
      exact ⟨hd'.trans hmesh, hd'.trans hmesh⟩
    have hcont' := hmod _ (hline hv) _ (hline hr') hd
    change |TransferProfile.rate h f v (y + v - b) -
      TransferProfile.rate h f r (y + r - b)| ≤ e / 2 at hcont'
    have herr := hrate i (k₀ + i - j₀) (hg.step hi)
    change |N * divisionSigma F q i (k₀ + i - j₀) -
      TransferProfile.rate h f v (((k₀ + i - j₀ : ℕ) : ℝ) / N)| ≤
      (((k₀ + i - j₀ : ℕ) : ℝ) / N) * (e / (2 * (R + 1))) at herr
    rw [hmass_eq i hi₁] at herr
    have hmass : (y + v - b) * (e / (2 * (R + 1))) ≤ e / 2 := by
      calc
        _ ≤ (R + 1) * (e / (2 * (R + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith [(hline hv).2.2]) (by positivity)
        _ = _ := by field_simp
    exact (abs_sub_le ..).trans (by linarith [herr.trans hmass])
  have hq := grid_quadrature hN hg.1 hcont hstep
  have hsum : (∑ i ∈ Finset.Ico j₀ j, N * divisionSigma F q i (k₀ + i - j₀) / N) =
      ∑ i ∈ Finset.Ico j₀ j, divisionSigma F q i (k₀ + i - j₀) := by
    apply Finset.sum_congr rfl
    intro i _
    field_simp
  rw [hsum] at hq
  apply hq.trans
  calc
    _ ≤ (T + 1) * e := mul_le_mul_of_nonneg_right (by linarith [hlen]) he.le
    _ = ε := by dsimp [e]; field_simp

private theorem exp_sub_le_of_le_zero {x y : ℝ} (hxy : y ≤ x) (hx : x ≤ 0) :
    Real.exp x - Real.exp y ≤ x - y := by
  have hdiff : 0 ≤ 1 - Real.exp (y - x) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (sub_nonpos.mpr hxy))
  calc
    _ = Real.exp x * (1 - Real.exp (y - x)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, show x + (y - x) = y by ring]
    _ ≤ 1 * (1 - Real.exp (y - x)) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr hx) hdiff
    _ ≤ x - y := by linarith [Real.add_one_le_exp (y - x)]

private theorem abs_exp_sub_le_of_nonpos {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    |Real.exp x - Real.exp y| ≤ |x - y| := by
  rcases le_total y x with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hxy)),
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact exp_sub_le_of_le_zero hxy hx
  · rw [abs_sub_comm (Real.exp x), abs_sub_comm x,
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact exp_sub_le_of_le_zero hyx hy

/-- The finite unary survival product converges uniformly to continuum survival, including
the empty product at the birth depth. -/
theorem unary_survival_riemann_limit (F : LocalLimitFamily m h f) {T R ε : ℝ}
    (hT : T < h) (hT0 : 0 ≤ T) (hR : 0 ≤ R) (hε : 0 < ε) :
    ∀ᶠ q in atTop, ∀ j₀ k₀ j, UnaryDivisionGrid (F.scale q) T R j₀ k₀ j →
      |unarySurvivalProduct F q j₀ k₀ j -
        TransferProfile.survival h f (j₀ / F.scale q) (k₀ / F.scale q) (j / F.scale q)| ≤ ε := by
  obtain ⟨C, hC, hlog⟩ := uniform_sigma_small_and_log_product F hT hT0 hR
  filter_upwards [hlog, unary_hazard_riemann F hT hT0 hR (show 0 < ε / 2 by positivity),
    scale_eventually_ge F (4 * C ^ 2 * T / ε)] with q hq hquad hNε j₀ k₀ j hg
  let N := F.scale q
  let U := unarySurvivalProduct F q j₀ k₀ j
  let A := TransferProfile.hazard h f (j₀ / N) (k₀ / N) (j / N)
  let s := ∑ i ∈ Finset.Ico j₀ j, divisionSigma F q i (k₀ + i - j₀)
  have hN : 0 < N := hq.1
  obtain ⟨hU, hU₁, hu⟩ := hq.2.2 j₀ k₀ j hg
  have hb : (j₀ : ℝ) / N ≤ (j : ℝ) / N :=
    div_le_div_of_nonneg_right (by exact_mod_cast hg.1) hN.le
  have htT : (j : ℝ) / N ≤ T := (div_le_iff₀ hN).2 ((by exact_mod_cast hg.2.1 :
    (j : ℝ) ≤ (⌊N * T⌋₊ : ℕ)).trans (by simpa only [mul_comm] using
      (Nat.floor_le (mul_nonneg hN.le hT0))))
  have hA : 0 ≤ A := by
    let P : TransferProfile h f := ⟨F.h_pos, F.profile_pos, F.profile_continuousOn⟩
    unfold A TransferProfile.hazard
    apply intervalIntegral.integral_nonneg hb
    intro r hr
    exact P.rate_nonneg ((by positivity : 0 ≤ (j₀ : ℝ) / N).trans hr.1)
      (hr.2.trans htT) hT (by linarith [hr.1, show 0 ≤ (k₀ : ℝ) / N by positivity])
  have hrem : 2 * C ^ 2 * T / N ≤ ε / 2 := by
    apply (div_le_iff₀ hN).2
    have hn := (div_le_iff₀ hε).mp hNε
    nlinarith
  change |U - TransferProfile.survival h f (j₀ / N) (k₀ / N) (j / N)| ≤ ε
  rw [TransferProfile.survival, ite_eq_left hb]
  change |U - Real.exp (-A)| ≤ ε
  rw [← Real.exp_log (show 0 < U from hU)]
  apply (abs_exp_sub_le_of_nonpos (Real.log_nonpos hU.le hU₁) (neg_nonpos.mpr hA)).trans
  calc
    _ ≤ |Real.log U + s| + |s - A| := by
      have hh := abs_sub_le (Real.log U) (-s) (-A)
      simpa only [sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm A s] using hh
    _ ≤ ε := by
      have hu' : |Real.log U + s| ≤ ε / 2 := hu.trans hrem
      have hq'' : |s - A| ≤ ε / 2 := hquad j₀ k₀ j hg
      linarith

end DerridaRetaux.Genealogy
