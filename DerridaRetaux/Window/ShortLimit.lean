module

public import DerridaRetaux.Window.Compact
public import DerridaRetaux.Entrance.ProfileIdentification

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # The signed local limit on a common short time interval -/

@[expose] public section

open scoped Topology
open Set Filter MeasureTheory

namespace DerridaRetaux

/-- The lattice moment, with all positive lattice sites enumerated by `k + 1`. -/
noncomputable def windowLatticeMoment (m : ℕ) (Y : PMF ℕ) (N ℓ : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  N * ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) / N) ^ j *
    coeff m Y (criticalParameter m Y + ℓ / N ^ 2) ⌊N * t⌋₊ (k + 1)

private noncomputable def meshCell (N : ℝ) (k : ℕ) : Set ℝ :=
  Ico ((k : ℝ) / N) ((↑(k + 1) : ℝ) / N)

private theorem meshCell_floor {N x : ℝ} {k : ℕ} (hN : 0 < N)
    (hx : x ∈ meshCell N k) : ⌊N * x⌋₊ = k := by
  have hx₀ : 0 ≤ x := (div_nonneg (Nat.cast_nonneg _) hN.le).trans hx.1
  apply (Nat.floor_eq_iff (mul_nonneg hN.le hx₀)).mpr
  simpa only [Nat.cast_add, Nat.cast_one, mul_comm N] using
    And.intro ((div_le_iff₀ hN).mp hx.1) ((lt_div_iff₀ hN).mp hx.2)

private theorem iUnion_meshCell {N : ℝ} (hN : 0 < N) : (⋃ k, meshCell N k) = Ici 0 := by
  ext x
  constructor
  · rintro hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    exact (div_nonneg (Nat.cast_nonneg k) hN.le).trans hk.1
  · intro hx
    refine mem_iUnion.mpr ⟨⌊N * x⌋₊, (div_le_iff₀ hN).mpr ?_, (lt_div_iff₀ hN).mpr ?_⟩
    · simpa only [mul_comm N] using Nat.floor_le (mul_nonneg hN.le hx)
    · simpa only [Nat.cast_add, Nat.cast_one, mul_comm N] using Nat.lt_floor_add_one (N * x)

/-- The error from replacing the coordinate in each cell by its upper endpoint.
At order zero the two moments coincide. -/
theorem cell_to_lattice_moments {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {N ℓ t : ℝ} (hN : 0 < N) (hp : criticalParameter m Y + ℓ / N ^ 2 ∈ Icc (0 : ℝ) 1)
    {j : ℕ} (hj : j ≤ 3) :
    0 ≤ windowLatticeMoment m Y N ℓ j t - Entrance.moment (windowStep m Y N ℓ) j t ∧
    windowLatticeMoment m Y N ℓ j t - Entrance.moment (windowStep m Y N ℓ) j t ≤
      (j : ℝ) / N * windowLatticeMoment m Y N ℓ (j - 1) t := by
  let p := criticalParameter m Y + ℓ / N ^ 2
  let w := fun k : ℕ => coeff m Y p ⌊N * t⌋₊ (k + 1)
  let r := fun k : ℕ => (↑(k + 1) : ℝ) / N
  let B := fun (d k : ℕ) => N * (r k ^ d * w k)
  let F := fun x => x ^ j * windowStep m Y N ℓ t x
  let A := fun k => ∫ x in meshCell N k, F x
  have hw k : 0 ≤ w k := coeff_nonneg (by have := hh.two_le; omega) _ _ _ _
  have hr k : 0 ≤ r k := div_nonneg (Nat.cast_nonneg _) hN.le
  have hB (d : ℕ) (hd : d ≤ 3) : Summable (B d) := by
    have H := (summable_tiltedMoment hh hp.1 hp.2 hd ⌊N * t⌋₊).mul_left (N / N ^ d)
    convert H using 1
    ext k
    dsimp [B, r, w, p]
    rw [div_pow]
    ring
  have hL d : (∑' k, B d k) = windowLatticeMoment m Y N ℓ d t := by
    rw [windowLatticeMoment, ← tsum_mul_left]
  have hconst k (b : ℝ) : (∫ _ in meshCell N k, b) = (1 / N) * b := by
    have hwidth : r k - (k : ℝ) / N = 1 / N := by
      simp only [r, Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left]
    rw [setIntegral_const, smul_eq_mul, measureReal_def, meshCell, Real.volume_Ico,
      show (↑(k + 1) : ℝ) / N = r k from rfl, hwidth, ENNReal.toReal_ofReal (by positivity)]
  have hF k x (hx : x ∈ meshCell N k) : F x = x ^ j * (N ^ 2 * w k) := by
    simp only [F, w, p, windowStep, meshCell_floor hN hx,
      wPos_of_ne_zero _ _ _ _ (Nat.succ_ne_zero _)]
  have hInt k : IntegrableOn F (meshCell N k) := by
    have hc : Continuous (fun x : ℝ => x ^ j * (N ^ 2 * w k)) :=
      (continuous_id.pow j).mul continuous_const
    exact ((hc.continuousOn.integrableOn_compact
      (μ := volume) (isCompact_Icc (a := (k : ℝ) / N) (b := r k))).mono_set
      (show meshCell N k ⊆ Icc ((k : ℝ) / N) (r k) from Ico_subset_Icc_self)).congr_fun
        (fun x hx => (hF k x hx).symm) measurableSet_Ico
  have hFinite k : volume (meshCell N k) ≠ ⊤ := by
    rw [meshCell, Real.volume_Ico]
    exact ENNReal.ofReal_ne_top
  have hBounds k : 0 ≤ A k ∧ A k ≤ B j k ∧ B j k ≤ A k + (j : ℝ) / N * B (j - 1) k := by
    have hx0 (x : ℝ) (hx : x ∈ meshCell N k) : 0 ≤ x :=
      (div_nonneg (Nat.cast_nonneg _) hN.le).trans hx.1
    have hnonneg x (hx : x ∈ meshCell N k) : 0 ≤ F x := by
      rw [hF k x hx]
      exact mul_nonneg (pow_nonneg (hx0 x hx) _) (mul_nonneg (sq_nonneg N) (hw k))
    refine ⟨setIntegral_nonneg measurableSet_Ico hnonneg, ?_, ?_⟩
    · calc
        A k ≤ ∫ _ in meshCell N k, r k ^ j * (N ^ 2 * w k) := by
          apply setIntegral_mono_on (hInt k) (integrableOn_const (hFinite k)) measurableSet_Ico
          intro x hx
          rw [hF k x hx]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hx0 x hx) hx.2.le _)
            (mul_nonneg (sq_nonneg N) (hw k))
        _ = B j k := by rw [hconst]; dsimp [B]; field_simp
    · let E := (j : ℝ) / N * r k ^ (j - 1) * (N ^ 2 * w k)
      calc
        B j k = ∫ _ in meshCell N k, r k ^ j * (N ^ 2 * w k) := by
          rw [hconst]; dsimp [B]; field_simp
        _ ≤ ∫ x in meshCell N k, (F x + E) := by
          apply setIntegral_mono_on (integrableOn_const (hFinite k)) ((hInt k).add (integrableOn_const (hFinite k)))
            measurableSet_Ico
          intro x hx
          have hxr : x ≤ r k := hx.2.le
          have hwidth : r k - x ≤ 1 / N := by
            have hl : (k : ℝ) / N ≤ x := hx.1
            dsimp [r]
            push_cast
            rw [add_div]
            linarith
          have H := abs_pow_sub_pow_le (a := r k) (b := x) (n := j)
          rw [abs_of_nonneg (hr k), abs_of_nonneg (hx0 x hx), max_eq_left hxr,
            abs_of_nonneg (sub_nonneg.mpr hxr),
            abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (hx0 x hx) hxr j))] at H
          have H' := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hwidth (Nat.cast_nonneg j))
            (pow_nonneg (hr k) (j - 1))
          have H'' := mul_le_mul_of_nonneg_right (H.trans H')
            (mul_nonneg (sq_nonneg N) (hw k))
          change r k ^ j * (N ^ 2 * w k) ≤ F x + E
          rw [hF k x hx]
          dsimp [E]
          rw [one_div, inv_mul_eq_div, sub_mul] at H''
          exact sub_le_iff_le_add'.mp H''
        _ = A k + (j : ℝ) / N * B (j - 1) k := by
          rw [integral_add (hInt k) (integrableOn_const (hFinite k)), hconst]
          dsimp [A, E, B]
          field_simp
  have hA : Summable A :=
    Summable.of_nonneg_of_le (fun k => (hBounds k).1) (fun k => (hBounds k).2.1) (hB j hj)
  have hMoment : Entrance.moment (windowStep m Y N ℓ) j t = ∑' k, A k := by
    change (∫ x in Ioi (0 : ℝ), F x) = _
    rw [← integral_Ici_eq_integral_Ioi, ← iUnion_meshCell hN]
    apply integral_iUnion (fun _ => measurableSet_Ico)
    · intro k l hkl
      exact disjoint_left.mpr fun x hx hy =>
        hkl ((meshCell_floor hN hx).symm.trans (meshCell_floor hN hy))
    · apply integrableOn_iUnion_of_summable_integral_norm hInt
      convert hA using 1
      ext k
      apply setIntegral_congr_fun measurableSet_Ico
      intro x hx
      change ‖F x‖ = F x
      rw [Real.norm_eq_abs, hF k x hx]
      exact abs_of_nonneg (mul_nonneg
        (pow_nonneg ((div_nonneg (Nat.cast_nonneg k) hN.le).trans hx.1) _)
        (mul_nonneg (sq_nonneg N) (hw k)))
  have hUpper := (hB j hj).tsum_le_tsum (fun k => (hBounds k).2.2)
    (hA.add ((hB (j - 1) (by omega)).mul_left ((j : ℝ) / N)))
  have hE : (∑' k, (j : ℝ) / N * B (j - 1) k) =
      (j : ℝ) / N * windowLatticeMoment m Y N ℓ (j - 1) t := by
    rw [tsum_mul_left, hL]
  rw [hA.tsum_add ((hB (j - 1) (by omega)).mul_left ((j : ℝ) / N)), hE, hL j] at hUpper
  rw [hMoment]
  refine ⟨sub_nonneg.mpr ?_, sub_le_iff_le_add'.mpr hUpper⟩
  rw [← hL]
  exact hA.tsum_le_tsum (fun k => (hBounds k).2.1) (hB j hj)

private theorem momentAdmissible_of_le_time {c t T : ℝ} (h : MomentAdmissible c T)
    (ht : 0 < t) (htT : t ≤ T) : MomentAdmissible c t :=
  ⟨ht, h.2.imp_right fun hT =>
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htT (Real.sqrt_nonneg c))
      (by norm_num)).trans_lt hT⟩

/-- One entrance contract at the maximal parameter certifies the whole parameter interval. -/
private theorem momentAdmissible_of_endpoint_contract {m : ℕ} {Y : PMF ℕ} {Λ T₀ cₑ Cₑ : ℝ}
    {f : ℝ → ℝ → ℝ} (D : EntranceLimitData T₀ cₑ Cₑ (2 * (kappa m Y ^ 2 * Λ) / 3) f) :
    ∀ ℓ : ℝ, |ℓ| ≤ Λ → MomentAdmissible (kappa m Y ^ 2 * ℓ) (Entrance.correctedTime T₀ cₑ Cₑ) := by
  have hT := Entrance.correctedTime_pos D.T₀_pos D.cₑ_pos D.one_le_Cₑ
  intro ℓ hℓ
  exact momentAdmissible_antitone
    (mul_le_mul_of_nonneg_left ((le_abs_self ℓ).trans hℓ) (sq_nonneg _))
    (Entrance.entrance_momentAdmissible D ⟨hT, le_rfl⟩)

private theorem continuousOn_profile_eval {X : Type*} [TopologicalSpace X] {S : Set X}
    {c t x : X → ℝ} (hc : ContinuousOn c S) (ht : ContinuousOn t S) (hx : ContinuousOn x S)
    (h : ∀ z ∈ S, MomentAdmissible (c z) (t z)) :
    ContinuousOn (fun z => profile (c z) (t z) (x z)) S := by
  have hu := continuous_signedSine.comp_continuousOn (hc.prodMk ht)
  have hv := continuous_signedCos.comp_continuousOn (hc.prodMk ht)
  have hune : ∀ z ∈ S, signedSine (c z) (t z) ≠ 0 :=
    fun z hz => (signedSine_pos_of_momentAdmissible (h z hz)).ne'
  simp only [profile_eq]
  have hExp : ContinuousOn (fun z => Real.exp (-2 * (signedCos (c z) (t z) /
      signedSine (c z) (t z)) * x z)) S :=
    Real.continuous_exp.comp_continuousOn
      (((continuousOn_const (c := (-2 : ℝ))).mul (hv.div hu hune)).mul hx)
  exact ((continuousOn_const (c := (4 : ℝ))).div (hu.pow 2)
    (fun z hz => pow_ne_zero _ (hune z hz))).mul hExp

private theorem continuousOn_profile_moment {X : Type*} [TopologicalSpace X] {S : Set X}
    {c t : X → ℝ} (hc : ContinuousOn c S) (ht : ContinuousOn t S)
    (h : ∀ z ∈ S, MomentAdmissible (c z) (t z)) (j : ℕ) :
    ContinuousOn (fun z => Entrance.moment (profile (c z)) j (t z)) S := by
  have hu := continuous_signedSine.comp_continuousOn (hc.prodMk ht)
  have hv := continuous_signedCos.comp_continuousOn (hc.prodMk ht)
  have hune z hz := (signedSine_pos_of_momentAdmissible (h z hz)).ne'
  have hvne z hz := (signedCos_pos_of_momentAdmissible (h z hz)).ne'
  refine ((((continuousOn_const (c := (4 : ℝ))).div (hu.pow 2)
    (fun z hz => pow_ne_zero _ (hune z hz))).mul
    (continuousOn_const (c := (Nat.factorial j : ℝ)))).mul
    ((hu.div (continuousOn_const.mul hv) (fun z hz => mul_ne_zero two_ne_zero (hvne z hz))).pow
      (j + 1))).congr ?_
  exact fun z hz => integral_pow_mul_profile_of_momentAdmissible (h z hz) j

private theorem lattice_moments_converge {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {N ℓ : ℕ → ℝ} {I : Set ℝ} (hI : IsCompact I) (hN : Tendsto N atTop atTop)
    (hℓ : ∀ᶠ i in atTop, criticalParameter m Y + ℓ i / N i ^ 2 ∈ Icc (0 : ℝ) 1)
    {M : ℕ → ℝ → ℝ} (hc : ∀ j ≤ 3, ContinuousOn (M j) I)
    (hM : ∀ j ≤ 3, TendstoUniformlyOn
      (fun i => Entrance.moment (windowStep m Y (N i) (ℓ i)) j) (M j) atTop I) :
    ∀ j ≤ 3, TendstoUniformlyOn (fun i => windowLatticeMoment m Y (N i) (ℓ i) j) (M j) atTop I := by
  let A := fun j i => Entrance.moment (windowStep m Y (N i) (ℓ i)) j
  let B := fun j i => windowLatticeMoment m Y (N i) (ℓ i) j
  have hN₀ := hN.eventually (eventually_gt_atTop (0 : ℝ))
  intro j hj
  induction j with
  | zero =>
    apply (hM 0 hj).congr
    filter_upwards [hN₀, hℓ] with i hi hp
    intro t _
    have H := cell_to_lattice_moments hh hi hp hj (t := t)
    simp only [Nat.cast_zero, zero_div, zero_mul] at H
    exact (sub_eq_zero.mp (le_antisymm H.2 H.1)).symm
  | succ j ih =>
    have hj' : j ≤ 3 := by omega
    obtain ⟨R, hR⟩ := hI.bddAbove_image (hc j hj')
    have hB : ∀ᶠ i in atTop, ∀ t ∈ I, B j i t ≤ R + 1 := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (ih hj') 1 one_pos] with i hi
      intro t ht
      have hRt := hR (mem_image_of_mem (M j) ht)
      have ht' := hi t ht
      change dist (M j t) (B j i t) < 1 at ht'
      rw [Real.dist_eq] at ht'
      linarith [(abs_lt.mp ht').1]
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hErr : ∀ᶠ i in atTop, ((j + 1 : ℕ) : ℝ) * (R + 1) / N i < ε / 2 := by
      have H := (tendsto_inv_atTop_zero.comp hN).const_mul (((j + 1 : ℕ) : ℝ) * (R + 1))
      rw [mul_zero] at H
      simpa only [div_eq_mul_inv, Function.comp_apply] using H.eventually (gt_mem_nhds (half_pos hε))
    filter_upwards [hN₀, hℓ, hB, hErr,
      Metric.tendstoUniformlyOn_iff.mp (hM (j + 1) hj) (ε / 2) (half_pos hε)] with i hi hp hBi hEi hAi
    intro t ht
    have H := cell_to_lattice_moments hh hi hp hj (t := t)
    change 0 ≤ B (j + 1) i t - A (j + 1) i t ∧
      B (j + 1) i t - A (j + 1) i t ≤ ((j + 1 : ℕ) : ℝ) / N i * B j i t at H
    have hsmall : dist (A (j + 1) i t) (B (j + 1) i t) < ε / 2 := by
      rw [dist_comm, Real.dist_eq, abs_of_nonneg H.1]
      refine H.2.trans_lt ((mul_le_mul_of_nonneg_left (hBi t ht) (by positivity)).trans_lt ?_)
      simpa only [div_mul_eq_mul_div] using hEi
    exact (dist_triangle _ (A (j + 1) i t) _).trans_lt
      (by linarith [hAi t ht, hsmall])

/-- Simultaneous coefficient, cell moment, and lattice moment convergence on short strips. -/
def ShortLimitOn {ι : Type*} (l : Filter ι) (m : ℕ) (Y : PMF ℕ)
    (N ℓ : ι → ℝ) (lam T : ℝ) : Prop :=
  (∀ a b L : ℝ, 0 < a → a ≤ b → b ≤ T → 0 ≤ L →
    TendstoUniformlyOn (fun i z => windowStep m Y (N i) (ℓ i) z.1 z.2)
      (Function.uncurry (profile (kappa m Y ^ 2 * lam))) l (Icc a b ×ˢ Icc 0 L)) ∧
  (∀ a b : ℝ, 0 < a → a ≤ b → b ≤ T → ∀ j ≤ 3,
    TendstoUniformlyOn (fun i => Entrance.moment (windowStep m Y (N i) (ℓ i)) j)
      (Entrance.moment (profile (kappa m Y ^ 2 * lam)) j) l (Icc a b) ∧
    TendstoUniformlyOn (fun i => windowLatticeMoment m Y (N i) (ℓ i) j)
      (Entrance.moment (profile (kappa m Y ^ 2 * lam)) j) l (Icc a b))

/-- Choose both horizons before extraction and identify the limits on the shorter one. -/
theorem short_limit_subsequence {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ T₁ T₀ : ℝ, 0 < T₁ ∧ T₁ < T₀ ∧
      (∀ ℓ : ℝ, |ℓ| ≤ Λ → MomentAdmissible (kappa m Y ^ 2 * ℓ) T₁) ∧
      ∀ (N ℓ : ℕ → ℝ) (lam : ℝ), Tendsto N atTop atTop → Tendsto ℓ atTop (𝓝 lam) →
        (∀ᶠ i in atTop, |ℓ i| ≤ Λ) →
        ∃ σ : ℕ → ℕ, StrictMono σ ∧ ShortLimitOn atTop m Y (N ∘ σ) (ℓ ∘ σ) lam T₁ := by
  obtain ⟨T₀, cₑ, Cₑ, hT₀, hcₑ, _, hCₑ, hExtract⟩ := compact hh Λ hΛ
  let T₁ := Entrance.correctedTime T₀ cₑ Cₑ
  have hT₁ := Entrance.correctedTime_pos hT₀ hcₑ hCₑ
  have hlt := Entrance.correctedTime_lt hT₀ hcₑ hCₑ
  obtain ⟨_, _, _, Dmax, _, _⟩ := hExtract (fun i : ℕ => (i : ℝ)) (fun _ => Λ) Λ
    tendsto_natCast_atTop_atTop tendsto_const_nhds (Eventually.of_forall fun _ => by
      rw [abs_of_nonneg hΛ])
  refine ⟨T₁, T₀, hT₁, hlt, momentAdmissible_of_endpoint_contract Dmax, ?_⟩
  intro N ℓ lam hN hℓ hBound
  obtain ⟨σ, f, hσ, D, hF, hM⟩ := hExtract N ℓ lam hN hℓ hBound
  have hprof := Entrance.entrance_profile_eq D
  have hσN := hN.comp hσ.tendsto_atTop
  have hP : ∀ᶠ i in atTop, criticalParameter m Y + ℓ (σ i) / N (σ i) ^ 2 ∈ Icc (0 : ℝ) 1 := by
    have hB := hσ.tendsto_atTop.eventually hBound
    have hzero := tendsto_bdd_div_atTop_nhds_zero (hB.mono fun i hi => (abs_le.mp hi).1)
      (hB.mono fun i hi => (abs_le.mp hi).2)
      ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hσN)
    have hPc := hzero.const_add (criticalParameter m Y)
    rw [add_zero] at hPc
    exact (hPc.eventually (Ioo_mem_nhds (criticalParameter_pos hh) hh.criticalParameter_lt_one)).mono
      fun _ hi => Ioo_subset_Icc_self hi
  have hOn {a b t : ℝ} (ha : 0 < a) (hb : b ≤ T₁) (ht : t ∈ Icc a b) :
      t ∈ Ioc 0 T₁ := ⟨ha.trans_le ht.1, ht.2.trans hb⟩
  refine ⟨σ, hσ, ?_, ?_⟩
  · intro a b L ha _ hb _
    refine (hF _ (isCompact_Icc.prod isCompact_Icc) ?_).congr_right ?_
    · exact fun z hz => ⟨⟨ha.trans_le hz.1.1, (hz.1.2.trans hb).trans_lt hlt⟩, hz.2.1⟩
    · intro z hz
      exact hprof z.1 (hOn ha hb hz.1) z.2 hz.2.1
  · intro a b ha hab hb j hj
    have hConv d hd := (hM a b ha hab (hb.trans_lt hlt) d hd).congr_right
      (g := Entrance.moment (profile (kappa m Y ^ 2 * lam)) d) (fun t ht => by
        unfold Entrance.moment
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        exact congrArg (x ^ d * ·) (hprof t (hOn ha hb ht) x hx.le))
    have hc d (_hd : d ≤ 3) :
        ContinuousOn (Entrance.moment (profile (kappa m Y ^ 2 * lam)) d) (Icc a b) :=
      continuousOn_profile_moment continuousOn_const continuousOn_id
        (fun _ ht => Entrance.entrance_momentAdmissible D (hOn ha hb ht)) d
    exact ⟨hConv j hj, lattice_moments_converge hh isCompact_Icc hσN hP hc hConv j hj⟩

/-- The common short time chosen from compactness and entrance identification. -/
noncomputable def shortLimitTime {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) : ℝ :=
  (short_limit_subsequence hh hΛ).choose

/-- The short horizon is moment-admissible for every parameter in the compact interval. -/
theorem short_limit_momentAdmissible {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∀ ℓ : ℝ, |ℓ| ≤ Λ → MomentAdmissible (kappa m Y ^ 2 * ℓ) (shortLimitTime hh hΛ) := by
  obtain ⟨_, _, _, hAdm, _⟩ := (short_limit_subsequence hh hΛ).choose_spec
  exact hAdm

/-- Closed form of the profile moments on the same short strip. -/
theorem short_limit_profile_moment_eq {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {Λ ℓ t : ℝ} (hΛ : 0 ≤ Λ) (hℓ : |ℓ| ≤ Λ) (ht : t ∈ Ioc 0 (shortLimitTime hh hΛ))
    (j : ℕ) :
    let c := kappa m Y ^ 2 * ℓ
    Entrance.moment (profile c) j t =
      4 / signedSine c t ^ 2 * (Nat.factorial j : ℝ) *
        (signedSine c t / (2 * signedCos c t)) ^ (j + 1) :=
  integral_pow_mul_profile_of_momentAdmissible
    (momentAdmissible_of_le_time (short_limit_momentAdmissible hh hΛ ℓ hℓ) ht.1 ht.2) j

private theorem uniform_of_further_subsequences {ι X : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {F : ι → X → ℝ} {f : X → ℝ} {S : Set X}
    (h : ∀ u : ℕ → ι, Tendsto u atTop l → ∃ σ : ℕ → ℕ, StrictMono σ ∧
      TendstoUniformlyOn (fun i => F (u (σ i))) f atTop S) :
    TendstoUniformlyOn F f l S := by
  apply tendstoUniformlyOn_of_seq_tendstoUniformlyOn
  intro u hu
  by_contra hFail
  simp only [Metric.tendstoUniformlyOn_iff] at hFail
  push Not at hFail
  obtain ⟨ε, hε, hBad⟩ := hFail
  have hFreq : ∃ᶠ i in atTop, ∃ z ∈ S, ε ≤ dist (f z) (F (u i) z) := hBad
  obtain ⟨τ, hτ, hτBad⟩ := extraction_of_frequently_atTop hFreq
  obtain ⟨σ, _, hσGood⟩ := h (u ∘ τ) (hu.comp hτ.tendsto_atTop)
  obtain ⟨i, hi⟩ := (Metric.tendstoUniformlyOn_iff.mp hσGood ε hε).exists
  obtain ⟨z, hz, hBadz⟩ := hτBad (σ i)
  exact (not_lt_of_ge hBadz) (hi z hz)

/-- The same identified further-subsequence limit forces convergence along the entire family.
In particular, this applies at real and at natural `atTop`. -/
theorem short_limit_whole_family {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {m : ℕ} {Y : PMF ℕ} {Λ T : ℝ}
    (hExtract : ∀ (N ℓ : ℕ → ℝ) (lam : ℝ), Tendsto N atTop atTop → Tendsto ℓ atTop (𝓝 lam) →
      (∀ᶠ i in atTop, |ℓ i| ≤ Λ) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ShortLimitOn atTop m Y (N ∘ σ) (ℓ ∘ σ) lam T)
    {N ℓ : ι → ℝ} {lam : ℝ}
    (hN : Tendsto N l atTop) (hℓ : Tendsto ℓ l (𝓝 lam)) (hBound : ∀ᶠ i in l, |ℓ i| ≤ Λ) :
    ShortLimitOn l m Y N ℓ lam T := by
  have hSub (u : ℕ → ι) (hu : Tendsto u atTop l) :=
    hExtract (N ∘ u) (ℓ ∘ u) lam (hN.comp hu) (hℓ.comp hu) (hu.eventually hBound)
  refine ⟨?_, ?_⟩
  · intro a b L ha hab hb hL
    apply uniform_of_further_subsequences
    intro u hu
    obtain ⟨σ, hσ, h⟩ := hSub u hu
    exact ⟨σ, hσ, h.1 a b L ha hab hb hL⟩
  · intro a b ha hab hb j hj
    constructor <;> apply uniform_of_further_subsequences <;> intro u hu
    · obtain ⟨σ, hσ, h⟩ := hSub u hu
      exact ⟨σ, hσ, (h.2 a b ha hab hb j hj).1⟩
    · obtain ⟨σ, hσ, h⟩ := hSub u hu
      exact ⟨σ, hσ, (h.2 a b ha hab hb j hj).2⟩

private theorem uniform_on_compact_parameters {X : Type*} [PseudoMetricSpace X]
    {S : Set ℝ} {K : Set X} (hS : IsCompact S) (hK : IsCompact K)
    {F : ℝ → ℝ → X → ℝ} {P : ℝ × X → ℝ} (hc : ContinuousOn P (S ×ˢ K))
    (hSeq : ∀ (N ℓ : ℕ → ℝ) (lam : ℝ), Tendsto N atTop atTop → Tendsto ℓ atTop (𝓝 lam) →
      (∀ i, ℓ i ∈ S) → lam ∈ S →
      TendstoUniformlyOn (fun i => F (N i) (ℓ i)) (fun z => P (lam, z)) atTop K) :
    TendstoUniformlyOn (fun N z => F N z.1 z.2) P atTop (S ×ˢ K) := by
  by_contra hFail
  simp only [Metric.tendstoUniformlyOn_iff, eventually_atTop] at hFail
  push Not at hFail
  obtain ⟨ε, hε, hBad⟩ := hFail
  choose N hN z hz hDist using fun i : ℕ => hBad (i : ℝ)
  have hNt : Tendsto N atTop atTop := tendsto_atTop_mono hN tendsto_natCast_atTop_atTop
  obtain ⟨lam, hlam, σ, hσ, hℓ⟩ := hS.tendsto_subseq (fun i => (hz i).1)
  have hGood := Metric.tendstoUniformlyOn_iff.mp
    (hSeq (N ∘ σ) (fun i => (z (σ i)).1) lam (hNt.comp hσ.tendsto_atTop) hℓ
      (fun i => (hz (σ i)).1) hlam) (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ, hP⟩ := Metric.uniformContinuousOn_iff.mp
    ((hS.prod hK).uniformContinuousOn_of_continuous hc) (ε / 2) (half_pos hε)
  have hClose := hℓ.eventually (Metric.ball_mem_nhds lam hδ)
  obtain ⟨i, hi, hδi⟩ := (hGood.and hClose).exists
  have hzi := hz (σ i)
  have hParam := hP (z (σ i)) hzi (lam, (z (σ i)).2) ⟨hlam, hzi.2⟩
    (by
      change dist ((z (σ i)).1, (z (σ i)).2) (lam, (z (σ i)).2) < δ
      rw [dist_prod_same_right]
      exact hδi)
  have hApprox := hi (z (σ i)).2 hzi.2
  change dist (P (lam, (z (σ i)).2)) (F (N (σ i)) (z (σ i)).1 (z (σ i)).2) < ε / 2 at hApprox
  have hSum := dist_triangle (P (z (σ i))) (P (lam, (z (σ i)).2))
    (F (N (σ i)) (z (σ i)).1 (z (σ i)).2)
  exact (not_lt_of_ge (hDist (σ i))) (hSum.trans_lt (by linarith only [hApprox, hParam]))

/-- Uniform convergence to the parameter-dependent profile and its four moments. -/
def ShortLimitCompactOn (m : ℕ) (Y : PMF ℕ) (Λ T : ℝ) : Prop :=
  (∀ a b L : ℝ, 0 < a → a ≤ b → b ≤ T → 0 ≤ L →
    TendstoUniformlyOn (fun N z => windowStep m Y N z.1 z.2.1 z.2.2)
      (fun z => profile (kappa m Y ^ 2 * z.1) z.2.1 z.2.2) atTop
      (Icc (-Λ) Λ ×ˢ (Icc a b ×ˢ Icc 0 L))) ∧
  (∀ a b : ℝ, 0 < a → a ≤ b → b ≤ T → ∀ j ≤ 3,
    TendstoUniformlyOn (fun N z => Entrance.moment (windowStep m Y N z.1) j z.2)
      (fun z => Entrance.moment (profile (kappa m Y ^ 2 * z.1)) j z.2) atTop
      (Icc (-Λ) Λ ×ˢ Icc a b) ∧
    TendstoUniformlyOn (fun N z => windowLatticeMoment m Y N z.1 j z.2)
      (fun z => Entrance.moment (profile (kappa m Y ^ 2 * z.1)) j z.2) atTop
      (Icc (-Λ) Λ ×ˢ Icc a b))

/-- Compact parameter extraction and joint continuity give uniform error over the parameter strip. -/
theorem short_limit_compact_parameters {m : ℕ} {Y : PMF ℕ} {Λ T : ℝ}
    (hAdm : ∀ ℓ : ℝ, |ℓ| ≤ Λ → MomentAdmissible (kappa m Y ^ 2 * ℓ) T)
    (hWhole : ∀ (N ℓ : ℕ → ℝ) (lam : ℝ), Tendsto N atTop atTop → Tendsto ℓ atTop (𝓝 lam) →
      (∀ᶠ i in atTop, |ℓ i| ≤ Λ) → ShortLimitOn atTop m Y N ℓ lam T) :
    ShortLimitCompactOn m Y Λ T := by
  have hAt {a b t ℓ : ℝ} (ha : 0 < a) (hb : b ≤ T) (ht : t ∈ Icc a b)
      (hℓ : ℓ ∈ Icc (-Λ) Λ) : MomentAdmissible (kappa m Y ^ 2 * ℓ) t :=
    momentAdmissible_of_le_time (hAdm ℓ (abs_le.mpr hℓ)) (ha.trans_le ht.1) (ht.2.trans hb)
  have hSeq (N ℓ : ℕ → ℝ) (lam : ℝ) (hN : Tendsto N atTop atTop)
      (hℓ : Tendsto ℓ atTop (𝓝 lam)) (hB : ∀ i, ℓ i ∈ Icc (-Λ) Λ) :=
    hWhole N ℓ lam hN hℓ (Eventually.of_forall fun i => abs_le.mpr (hB i))
  refine ⟨?_, ?_⟩
  · intro a b L ha hab hb hL
    apply uniform_on_compact_parameters (X := ℝ × ℝ)
      (F := fun N ℓ z => windowStep m Y N ℓ z.1 z.2)
      isCompact_Icc (isCompact_Icc.prod isCompact_Icc)
    · exact continuousOn_profile_eval (continuous_const.mul continuous_fst).continuousOn
        (continuous_fst.comp continuous_snd).continuousOn
        (continuous_snd.comp continuous_snd).continuousOn
        (fun _ hz => hAt ha hb hz.2.1 hz.1)
    · intro N ℓ lam hN hℓ hB _
      exact (hSeq N ℓ lam hN hℓ hB).1 a b L ha hab hb hL
  · intro a b ha hab hb j hj
    have hc : ContinuousOn (fun z : ℝ × ℝ =>
        Entrance.moment (profile (kappa m Y ^ 2 * z.1)) j z.2)
        (Icc (-Λ) Λ ×ˢ Icc a b) :=
      continuousOn_profile_moment (continuous_const.mul continuous_fst).continuousOn
        continuous_snd.continuousOn (fun _ hz => hAt ha hb hz.2 hz.1) j
    constructor
    · apply uniform_on_compact_parameters (F := fun N ℓ => Entrance.moment (windowStep m Y N ℓ) j)
        isCompact_Icc isCompact_Icc hc
      intro N ℓ lam hN hℓ hB _
      exact ((hSeq N ℓ lam hN hℓ hB).2 a b ha hab hb j hj).1
    · apply uniform_on_compact_parameters (F := fun N ℓ => windowLatticeMoment m Y N ℓ j)
        isCompact_Icc isCompact_Icc hc
      intro N ℓ lam hN hℓ hB _
      exact ((hSeq N ℓ lam hN hℓ hB).2 a b ha hab hb j hj).2

/-- Lattice coefficient convergence at both endpoints of each mesh cell, with `k + 1`
enumerating the positive sites. The time argument can also be a fixed restart time. -/
def ShortLimitLatticeOn {ι : Type*} (l : Filter ι) (m : ℕ) (Y : PMF ℕ)
    (N ℓ : ι → ℝ) (lam T : ℝ) : Prop :=
  ∀ a b L : ℝ, 0 < a → a ≤ b → b ≤ T → 0 ≤ L → ∀ ε > 0,
    ∀ᶠ i in l, ∀ t ∈ Icc a b, ∀ k : ℕ, (k : ℝ) / N i ≤ L →
      let w := N i ^ 2 * coeff m Y (criticalParameter m Y + ℓ i / N i ^ 2) ⌊N i * t⌋₊ (k + 1)
      |w - profile (kappa m Y ^ 2 * lam) t ((k : ℝ) / N i)| < ε ∧
      |w - profile (kappa m Y ^ 2 * lam) t ((↑(k + 1) : ℝ) / N i)| < ε

/-- Evaluate the step function at the left endpoint of a cell, and use the profile's
uniform continuity to move the target to the right endpoint. -/
theorem short_limit_lattice {ι : Type*} {l : Filter ι} {m : ℕ} {Y : PMF ℕ}
    {N ℓ : ι → ℝ} {lam T : ℝ} (hN : Tendsto N l atTop)
    (hAdm : MomentAdmissible (kappa m Y ^ 2 * lam) T) (h : ShortLimitOn l m Y N ℓ lam T) :
    ShortLimitLatticeOn l m Y N ℓ lam T := by
  intro a b L ha hab hb hL ε hε
  let P := Function.uncurry (profile (kappa m Y ^ 2 * lam))
  have hc : ContinuousOn P (Icc a b ×ˢ Icc 0 (L + 1)) :=
    continuousOn_profile_eval continuousOn_const continuous_fst.continuousOn continuous_snd.continuousOn
      (fun _ hz => momentAdmissible_of_le_time hAdm (ha.trans_le hz.1.1) (hz.1.2.trans hb))
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hc) (ε / 2) (half_pos hε)
  have hMesh := (tendsto_inv_atTop_zero.comp hN).eventually (gt_mem_nhds hδ)
  filter_upwards [hN.eventually (eventually_ge_atTop (1 : ℝ)), hMesh,
    Metric.tendstoUniformlyOn_iff.mp (h.1 a b L ha hab hb hL) (ε / 2) (half_pos hε)]
      with i hi hδi hGood
  intro t ht k hk
  have hNi : 0 < N i := zero_lt_one.trans_le hi
  let x := (k : ℝ) / N i
  let y := (↑(k + 1) : ℝ) / N i
  have hx : x ∈ Icc 0 L := ⟨div_nonneg (Nat.cast_nonneg _) hNi.le, hk⟩
  have hy : y = x + (N i)⁻¹ := by
    simp only [x, y, Nat.cast_add, Nat.cast_one, add_div, one_div]
  have hy' : y ∈ Icc 0 (L + 1) := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hNi.le, ?_⟩
    rw [hy]
    exact add_le_add hk (inv_le_one_of_one_le₀ hi)
  have hClose : dist (t, x) (t, y) < δ := by
    rw [dist_prod_same_left, Real.dist_eq, hy, sub_add_cancel_left,
      abs_neg, abs_of_nonneg (inv_nonneg.mpr hNi.le)]
    exact hδi
  have hP : |P (t, x) - P (t, y)| < ε / 2 := by
    rw [← Real.dist_eq]
    exact hu (t, x) ⟨ht, hx.1, hx.2.trans (le_add_of_nonneg_right zero_le_one)⟩ (t, y) ⟨ht, hy'⟩ hClose
  have hfloor : ⌊N i * x⌋₊ = k := by
    rw [show N i * x = (k : ℝ) by dsimp [x]; field_simp, Nat.floor_natCast]
  have hApprox := hGood (t, x) ⟨ht, hx⟩
  rw [dist_comm, Real.dist_eq] at hApprox
  simp only [Function.uncurry_apply_pair, windowStep, hfloor,
    wPos_of_ne_zero _ _ _ _ (Nat.succ_ne_zero _)] at hApprox
  dsimp only
  let w := N i ^ 2 * coeff m Y (criticalParameter m Y + ℓ i / N i ^ 2) ⌊N i * t⌋₊ (k + 1)
  change |w - P (t, x)| < ε / 2 at hApprox
  change |w - P (t, x)| < ε ∧ |w - P (t, y)| < ε
  exact ⟨hApprox.trans (half_lt_self hε), (abs_sub_le _ (P (t, x)) _).trans_lt
    (by
      change |w - P (t, x)| + |P (t, x) - P (t, y)| < ε
      linarith only [hApprox, hP])⟩

/-- At lattice times the time floor is exact. -/
theorem short_limit_lattice_times {ι : Type*} {l : Filter ι} {m : ℕ} {Y : PMF ℕ}
    {N ℓ : ι → ℝ} {lam T : ℝ} (hN : Tendsto N l atTop)
    (h : ShortLimitLatticeOn l m Y N ℓ lam T)
    {a b L ε : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ T) (hL : 0 ≤ L) (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ n k : ℕ, (n : ℝ) / N i ∈ Icc a b → (k : ℝ) / N i ≤ L →
      let w := N i ^ 2 * coeff m Y (criticalParameter m Y + ℓ i / N i ^ 2) n (k + 1)
      |w - profile (kappa m Y ^ 2 * lam) ((n : ℝ) / N i) ((k : ℝ) / N i)| < ε ∧
      |w - profile (kappa m Y ^ 2 * lam) ((n : ℝ) / N i) ((↑(k + 1) : ℝ) / N i)| < ε := by
  filter_upwards [hN.eventually (eventually_gt_atTop (0 : ℝ)), h a b L ha hab hb hL ε hε]
    with i hi hLocal
  intro n k hn hk
  have hn' : ⌊N i * ((n : ℝ) / N i)⌋₊ = n := by
    rw [show N i * ((n : ℝ) / N i) = (n : ℝ) by field_simp, Nat.floor_natCast]
  simpa only [hn'] using hLocal ((n : ℝ) / N i) hn k hk

/-- The signed local limit on one short interval chosen before the family or parameter.
The filter form includes all real scales and arbitrary sequences of positive real scales. -/
theorem short_signed_local_limit {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    let T₁ := shortLimitTime hh hΛ
    ∃ T₀ : ℝ, 0 < T₁ ∧ T₁ < T₀ ∧ ShortLimitCompactOn m Y Λ T₁ ∧
      ∀ {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
        (N ℓ : ι → ℝ) (lam : ℝ), Tendsto N l atTop → Tendsto ℓ l (𝓝 lam) →
        (∀ᶠ i in l, |ℓ i| ≤ Λ) →
        ShortLimitOn l m Y N ℓ lam T₁ ∧ ShortLimitLatticeOn l m Y N ℓ lam T₁ := by
  obtain ⟨T₀, hT₁, hlt, _, hExtract⟩ := (short_limit_subsequence hh hΛ).choose_spec
  have hAdm := short_limit_momentAdmissible hh hΛ
  refine ⟨T₀, hT₁, hlt, short_limit_compact_parameters hAdm ?_, ?_⟩
  · intro N ℓ lam hN hℓ hBound
    exact short_limit_whole_family hExtract hN hℓ hBound
  · intro ι l _ _ N ℓ lam hN hℓ hBound
    have h := short_limit_whole_family hExtract hN hℓ hBound
    have hlam : lam ∈ Icc (-Λ) Λ :=
      isClosed_Icc.mem_of_tendsto hℓ (hBound.mono fun _ hi => abs_le.mp hi)
    exact ⟨h, short_limit_lattice hN (hAdm lam (abs_le.mpr hlam)) h⟩


end DerridaRetaux
