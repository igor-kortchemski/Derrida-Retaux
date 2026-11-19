module

public import DerridaRetaux.FreeEnergy.Basic
public import DerridaRetaux.Model.Moments
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Basic.ENNReal.BigOperators

/-!
# The finite-moment positivity criterion

This file proves the finite tilted first-moment part of the CDHLS criticality criterion.
The argument only uses the generating-function recursion and the deterministic finite-tree
realization of the iterates.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal BigOperators Topology
open Filter Set MeasureTheory

namespace DerridaRetaux

/-- The criticality defect at an arbitrary real tilt. -/
noncomputable def criticalityDefect (μ : PMF ℕ) (s : ℝ) : ℝ :=
  (s - 1) * realTiltedMoment μ 1 s - realPGF μ s

lemma realTiltedMoment_zero_eq_realPGF (μ : PMF ℕ) (s : ℝ) :
    realTiltedMoment μ 0 s = realPGF μ s := by
  simp [realTiltedMoment, realPGF]

lemma summable_pmf_toReal_tsum (μ : PMF ℕ) : ∑' k : ℕ, (μ k).toReal = 1 := by
  simpa using (PMF.integral_eq_tsum μ (fun _ => (1 : ℝ)) (integrable_const 1)).symm

@[simp] lemma realPGF_one (μ : PMF ℕ) : realPGF μ 1 = 1 := by
  simpa [realPGF] using summable_pmf_toReal_tsum μ

lemma realPGF_nonneg (μ : PMF ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ realPGF μ s := by
  exact tsum_nonneg fun k => mul_nonneg (pow_nonneg hs _) ENNReal.toReal_nonneg

lemma one_le_realPGF (μ : PMF ℕ) {s : ℝ} (hs : 1 ≤ s)
    (h : Summable fun k : ℕ => s ^ k * (μ k).toReal) : 1 ≤ realPGF μ s := by
  rw [← realPGF_one μ]
  have hprob : Summable fun k : ℕ => (1 : ℝ) ^ k * (μ k).toReal := by
    simpa using summable_pmf_toReal μ
  exact hprob.tsum_le_tsum (fun k => by
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one hs k)
      ENNReal.toReal_nonneg) h

lemma summable_realTiltedMoment_mono (μ : PMF ℕ) (j : ℕ) {x z : ℝ}
    (hx : 0 ≤ x) (hxz : x ≤ z)
    (h : Summable fun k : ℕ => (k : ℝ) ^ j * z ^ k * (μ k).toReal) :
    Summable fun k : ℕ => (k : ℝ) ^ j * x ^ k * (μ k).toReal := by
  apply Summable.of_nonneg_of_le (fun k => by positivity) _ h
  intro k
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxz k) (by positivity))
    ENNReal.toReal_nonneg

/-- A finite tilted first moment propagates to every iterate. -/
theorem summable_realTiltedMoment_iterated {m : ℕ} (hm : 1 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal) (n : ℕ) :
    Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k *
      (((step m)^[n] μ) k).toReal := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      simpa only [pow_one] using
        summable_realTiltedMoment_step hm ((step m)^[n] μ) (r := 1) (by omega)
          (by simpa only [pow_one] using ih)

lemma realTiltedMoment_one_eq_mul_factorialMoment (μ : PMF ℕ) {s : ℝ} (hs : s ≠ 0) :
    realTiltedMoment μ 1 s = s * factorialMoment μ 1 s := by
  rw [realTiltedMoment, factorialMoment, ← tsum_mul_left]
  apply tsum_congr
  intro k
  cases k with
  | zero => simp
  | succ k =>
      simp only [pow_one, Nat.cast_add, Nat.cast_one, Nat.descFactorial_one,
        Nat.cast_id, Nat.add_sub_cancel, pow_succ]
      ring

/-- The derivative of the real PGF strictly inside a region of finite tilted first moment. -/
theorem hasDerivAt_realPGF_of_lt (μ : PMF ℕ) {s z : ℝ} (hs : 0 < s) (hsz : s < z)
    (hz : 1 ≤ z) (h : Summable fun k : ℕ => (k : ℝ) * z ^ k * (μ k).toReal) :
    HasDerivAt (realPGF μ) (s⁻¹ * realTiltedMoment μ 1 s) s := by
  have h0 := summable_factorialMoment_of_tilted μ (j := 0) (r := 1) (by omega) hz (by simpa only [pow_one] using h)
  have h1 := summable_factorialMoment_of_tilted μ (j := 1) (r := 1) (by omega) hz (by simpa only [pow_one] using h)
  have hd := hasDerivAt_factorialMoment_of_lt μ 0
    (by rwa [abs_of_pos hs]) (zero_lt_one.trans_le hz) h0 h1
  have heq : factorialMoment μ 0 = realPGF μ := by
    funext x
    simp [factorialMoment, realPGF]
  rw [heq] at hd
  convert hd using 1
  field_simp [hs.ne']
  exact realTiltedMoment_one_eq_mul_factorialMoment μ hs.ne'

lemma continuousOn_realTiltedMoment (μ : PMF ℕ) (j : ℕ) {z : ℝ} (hz : 0 ≤ z)
    (h : Summable fun k : ℕ => (k : ℝ) ^ j * z ^ k * (μ k).toReal) :
    ContinuousOn (realTiltedMoment μ j) (Icc 0 z) := by
  apply continuousOn_tsum (u := fun k : ℕ => (k : ℝ) ^ j * z ^ k * (μ k).toReal)
  · intro k
    exact (continuousOn_const.mul (continuousOn_id.pow k)).mul continuousOn_const
  · exact h
  · intro k x hx
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx.1,
      abs_of_nonneg hk0, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 k) (pow_nonneg hk0 j))
      ENNReal.toReal_nonneg

/-- Positive defect at the endpoint has a single interior witness. -/
theorem positive_defect_has_interior_witness {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal)
    (hd : 0 < criticalityDefect μ (m : ℝ)) :
    ∃ s : ℝ, 1 < s ∧ s < m ∧ 0 < criticalityDefect μ s := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm1 : (1 : ℝ) < m := by exact_mod_cast hm
  have h1 : ContinuousOn (realTiltedMoment μ 1) (Icc 0 (m : ℝ)) :=
    continuousOn_realTiltedMoment μ 1 hm0.le (by simpa only [pow_one] using h)
  have h0s : Summable fun k : ℕ => (k : ℝ) ^ 0 * (m : ℝ) ^ k * (μ k).toReal := by
    simpa using summable_realTiltedMoment_of_le μ (j := 0) (r := 1) (by omega) hm0.le (by simpa only [pow_one] using h)
  have h0 : ContinuousOn (realTiltedMoment μ 0) (Icc 0 (m : ℝ)) :=
    continuousOn_realTiltedMoment μ 0 hm0.le h0s
  have hc : ContinuousOn (criticalityDefect μ) (Icc 0 (m : ℝ)) := by
    rw [show criticalityDefect μ = fun s =>
      (s - 1) * realTiltedMoment μ 1 s - realTiltedMoment μ 0 s from by
        funext s
        simp [criticalityDefect, realTiltedMoment_zero_eq_realPGF]]
    fun_prop
  have hsub : Ioo 1 (m : ℝ) ⊆ Icc 0 (m : ℝ) := by
    intro x hx
    exact ⟨by linarith [hx.1], hx.2.le⟩
  have hlim0 : Tendsto (criticalityDefect μ) (𝓝[Icc 0 (m : ℝ)] (m : ℝ))
      (𝓝 (criticalityDefect μ (m : ℝ))) := hc (m : ℝ) ⟨hm0.le, le_rfl⟩
  have hlim : Tendsto (criticalityDefect μ) (𝓝[Ioo 1 (m : ℝ)] (m : ℝ))
      (𝓝 (criticalityDefect μ (m : ℝ))) :=
    hlim0.mono_left (nhdsWithin_mono _ hsub)
  rw [nhdsWithin_Ioo_eq_nhdsLT hm1] at hlim
  have hev : ∀ᶠ s in 𝓝[<] (m : ℝ), 0 < criticalityDefect μ s :=
    hlim.eventually (Ioi_mem_nhds hd)
  have hmclose : ∀ᶠ x : ℝ in 𝓝[<] (m : ℝ), 1 < x := by
    filter_upwards [Ioo_mem_nhdsLT hm1] with x hx
    exact hx.1
  obtain ⟨s, ⟨⟨hds, hsm⟩, hs⟩⟩ := ((hev.and self_mem_nhdsWithin).and hmclose).exists
  exact ⟨s, hs, hsm, hds⟩

/-- The one-step identity for the defect at an interior tilt. -/
theorem interior_defect_step {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ) {s : ℝ}
    (hs : 1 < s) (hsm : s < m)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal) :
    criticalityDefect (step m μ) s = realPGF μ s ^ (m - 1) *
      (((m : ℝ) / s) * criticalityDefect μ s +
        (((m : ℝ) / s) - 1) * realPGF μ s) := by
  have hs0 : 0 < s := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hderiv : HasDerivAt (realPGF μ) (s⁻¹ * realTiltedMoment μ 1 s) s :=
    hasDerivAt_realPGF_of_lt μ hs0 hsm hm1 h
  have hsumm : Summable fun k : ℕ => (k : ℝ) * s ^ k * (μ k).toReal :=
    by simpa only [pow_one] using
      summable_realTiltedMoment_mono μ 1 hs0.le hsm.le (by simpa only [pow_one] using h)
  have hstep : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (step m μ k).toReal := by
    simpa only [pow_one] using summable_realTiltedMoment_step (by omega) μ (r := 1) (by omega)
      (by simpa only [pow_one] using h)
  have hstepderiv : HasDerivAt (realPGF (step m μ))
      (s⁻¹ * realTiltedMoment (step m μ) 1 s) s :=
    hasDerivAt_realPGF_of_lt (step m μ) hs0 hsm hm1 hstep
  have hfin : extPGF μ (ENNReal.ofReal s) ≠ ∞ := by
    apply (summable_realPGF_iff μ hs0.le).mp
    simpa using summable_realTiltedMoment_of_le μ (j := 0) (r := 1) (z := s)
      (by omega) hs0.le (by simpa using hsumm)
  have hrec : (fun z : ℝ => z * realPGF (step m μ) z) =ᶠ[𝓝 s]
      (fun z => realPGF μ z ^ m + (z - 1) * (μ 0).toReal ^ m) := by
    filter_upwards [Ioo_mem_nhds (show 0 < s by positivity) hsm] with z hz
    have hzsum : Summable fun k : ℕ => (k : ℝ) * z ^ k * (μ k).toReal :=
      by simpa only [pow_one] using
        summable_realTiltedMoment_mono μ 1 hz.1.le hz.2.le (by simpa only [pow_one] using h)
    have hzfin : extPGF μ (ENNReal.ofReal z) ≠ ∞ := by
      apply (summable_realPGF_iff μ hz.1.le).mp
      simpa using summable_realTiltedMoment_of_le μ (j := 0) (r := 1) (z := z)
        (by omega) hz.1.le (by simpa using hzsum)
    exact realPGF_step_recurrence m μ hz.1 hzfin
  have hdl := (hasDerivAt_id s).mul hstepderiv
  have hdr := (hderiv.pow m).add
    (((hasDerivAt_id s).sub_const 1).mul_const ((μ 0).toReal ^ m))
  have hrec' : (id * realPGF (step m μ)) =ᶠ[𝓝 s]
      (realPGF μ ^ m + fun z : ℝ => (z - 1) * (μ 0).toReal ^ m) := hrec
  have heq := hdl.unique (hdr.congr_of_eventuallyEq hrec')
  have hval := realPGF_step_recurrence m μ hs0 hfin
  simp only [id_eq, one_mul, Pi.pow_apply, Pi.add_apply] at heq
  simp only [criticalityDefect]
  field_simp [hs0.ne'] at heq hval ⊢
  have hpow : realPGF μ s * realPGF μ s ^ (m - 1) = realPGF μ s ^ m := by
    rw [← pow_succ']
    congr 2
    omega
  linear_combination (s - 1) * heq - s * hval + s * hpow

/-- Positivity of an interior defect grows geometrically under the recursion. -/
theorem interior_defect_ge_geometric {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ) {s : ℝ}
    (hs : 1 < s) (hsm : s < m)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal)
    (hd : 0 < criticalityDefect μ s) (n : ℕ) :
    ((m : ℝ) / s) ^ n * criticalityDefect μ s ≤
      criticalityDefect ((step m)^[n] μ) s ∧
    0 < criticalityDefect ((step m)^[n] μ) s ∧
    ((m : ℝ) / s) ^ n * criticalityDefect μ s / (s - 1) ≤
      realTiltedMoment ((step m)^[n] μ) 1 s := by
  have hs0 : 0 < s := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hc : 1 < (m : ℝ) / s := (lt_div_iff₀ hs0).mpr (by nlinarith)
  induction n with
  | zero =>
      have hmoment : criticalityDefect μ s / (s - 1) ≤ realTiltedMoment μ 1 s := by
        have hG := realPGF_nonneg μ hs0.le
        dsimp [criticalityDefect]
        apply (div_le_iff₀ (sub_pos.mpr hs)).mpr
        nlinarith
      refine ⟨?_, ?_, ?_⟩
      · simp
      · simpa using hd
      · simpa using hmoment
  | succ n ih =>
      have hn := summable_realTiltedMoment_iterated (by omega) μ h n
      have hG : 1 ≤ realPGF ((step m)^[n] μ) s := by
        apply one_le_realPGF _ hs.le
        simpa using summable_realTiltedMoment_of_le _ (j := 0) (r := 1) (by omega) hs0.le
          (summable_realTiltedMoment_mono _ 1 hs0.le hsm.le (by simpa only [pow_one] using hn))
      have hrec := interior_defect_step hm ((step m)^[n] μ) hs hsm hn
      have hpow : 1 ≤ realPGF ((step m)^[n] μ) s ^ (m - 1) := one_le_pow₀ hG
      have hBnonneg : 0 ≤ ((m : ℝ) / s) * criticalityDefect ((step m)^[n] μ) s +
          (((m : ℝ) / s) - 1) * realPGF ((step m)^[n] μ) s := by
        have h1 : 0 < ((m : ℝ) / s) * criticalityDefect ((step m)^[n] μ) s :=
          mul_pos (by positivity) ih.2.1
        have h2 : 0 ≤ (((m : ℝ) / s) - 1) * realPGF ((step m)^[n] μ) s :=
          mul_nonneg (sub_nonneg.mpr hc.le) (le_trans zero_le_one hG)
        linarith
      have hnext : ((m : ℝ) / s) * criticalityDefect ((step m)^[n] μ) s ≤
          criticalityDefect (step m ((step m)^[n] μ)) s := by
        rw [hrec]
        nlinarith [mul_nonneg (sub_nonneg.mpr hc.le) (le_trans zero_le_one hG)]
      have hgeom : ((m : ℝ) / s) ^ (n + 1) * criticalityDefect μ s ≤
          criticalityDefect (step m ((step m)^[n] μ)) s := by
        rw [pow_succ]
        have := mul_le_mul_of_nonneg_left ih.1 (by positivity : 0 ≤ (m : ℝ) / s)
        nlinarith
      have hnextpos : 0 < criticalityDefect (step m ((step m)^[n] μ)) s :=
        lt_of_lt_of_le (mul_pos (by positivity) ih.2.1) hnext
      refine ⟨by simpa only [Function.iterate_succ_apply'] using hgeom,
        by simpa only [Function.iterate_succ_apply'] using hnextpos, ?_⟩
      have hG0 := realPGF_nonneg (step m ((step m)^[n] μ)) hs0.le
      have hM : criticalityDefect (step m ((step m)^[n] μ)) s / (s - 1) ≤
          realTiltedMoment (step m ((step m)^[n] μ)) 1 s := by
        dsimp [criticalityDefect]
        apply (div_le_iff₀ (sub_pos.mpr hs)).mpr
        nlinarith
      have hdiv := div_le_div_of_nonneg_right hgeom (sub_pos.mpr hs).le
      simpa only [Function.iterate_succ_apply'] using hdiv.trans hM


private lemma sum_sub_one_le_pred_sum {α : Type*} [Fintype α] (f : α → ℕ) :
    (∑ x, (f x - 1)) ≤ (∑ x, f x) - 1 := by
  classical
  induction (Finset.univ : Finset α) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      omega

/-- Every excess leaf mass beyond the height contributes to the deterministic root value. -/
theorem treeRoot_ge_sum_leaf_excess (m H : ℕ) (x : LeafArray m H) :
    (∑ w, (x w - H)) ≤ treeRoot m H x := by
  induction H with
  | zero =>
      have harg : (fun i : Fin 0 => Fin.elim0 i) = (default : Fin 0 → Fin m) :=
        Subsingleton.elim _ _
      simp [treeRoot_zero, harg]
  | succ H ih =>
      have htotal : (∑ j : Fin m, ∑ w : Fin H → Fin m,
          (x (Fin.cons j w) - H)) ≤ ∑ j : Fin m, treeRoot m H (fun w => x (Fin.cons j w)) := by
        exact Finset.sum_le_sum fun j _ => ih _
      calc
        (∑ w : Fin (H + 1) → Fin m, (x w - (H + 1))) =
            ∑ jw : Fin m × (Fin H → Fin m), (x (Fin.cons jw.1 jw.2) - (H + 1)) :=
          (Fintype.sum_equiv (leafSplitEquiv m H) _ _ (fun _ => rfl)).symm
        _ = ∑ jw : Fin m × (Fin H → Fin m), ((x (Fin.cons jw.1 jw.2) - H) - 1) := by
          apply Finset.sum_congr rfl
          intro jw _
          omega
        _ ≤ (∑ jw : Fin m × (Fin H → Fin m), (x (Fin.cons jw.1 jw.2) - H)) - 1 :=
          sum_sub_one_le_pred_sum _
        _ ≤ (∑ j : Fin m, treeRoot m H (fun w => x (Fin.cons j w))) - 1 := by
          apply Nat.sub_le_sub_right _ 1
          simpa only [Fintype.sum_prod_type] using htotal
        _ = treeRoot m (H + 1) x := rfl

/-- The root bounds the number of leaves whose mass exceeds the tree height. -/
theorem treeRoot_count_le (m H : ℕ) (x : LeafArray m H) :
    (∑ w, if H + 1 ≤ x w then 1 else 0) ≤ treeRoot m H x := by
  calc
    (∑ w, if H + 1 ≤ x w then 1 else 0) ≤ ∑ w, (x w - H) := by
      apply Finset.sum_le_sum
      intro w _
      split_ifs <;> omega
    _ ≤ treeRoot m H x := treeRoot_ge_sum_leaf_excess m H x

/-- The real tail probability `P(X ≥ r)`. -/
noncomputable def pmfTail (μ : PMF ℕ) (r : ℕ) : ℝ :=
  ∑' k : ℕ, if r ≤ k then (μ k).toReal else 0

lemma summable_pmfTail (μ : PMF ℕ) (r : ℕ) :
    Summable fun k : ℕ => if r ≤ k then (μ k).toReal else 0 := by
  apply Summable.of_nonneg_of_le (fun k => by positivity) _ (summable_pmf_toReal μ)
  intro k
  split_ifs <;> simp

lemma pmfTail_nonneg (μ : PMF ℕ) (r : ℕ) : 0 ≤ pmfTail μ r := by
  exact tsum_nonneg fun k => by split_ifs <;> simp

lemma integrable_tail_indicator (μ : PMF ℕ) (r : ℕ) :
    Integrable (fun k : ℕ => if r ≤ k then (1 : ℝ) else 0) μ.toMeasure := by
  apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
  filter_upwards with k
  split_ifs <;> simp

lemma integral_pmfTail (μ : PMF ℕ) (r : ℕ) :
    (∫ k : ℕ, (if r ≤ k then (1 : ℝ) else 0) ∂μ.toMeasure) = pmfTail μ r := by
  rw [PMF.integral_eq_tsum μ _ (integrable_tail_indicator μ r)]
  apply tsum_congr
  intro k
  by_cases hk : r ≤ k <;> simp [pmfTail, hk]

/-- The height-`H` tree bound, after taking expectations. -/
theorem pmfTail_mul_pow_le_pmfMean {m : ℕ} (hm : 1 ≤ m) (μ : PMF ℕ)
    (hmean : Summable (pmfMeanTerm μ)) (n H : ℕ) :
    (m : ℝ) ^ H * pmfTail ((step m)^[n] μ) (H + 1) ≤
      pmfMean ((step m)^[n + H] μ) := by
  let ν := (step m)^[n] μ
  let π : Measure (LeafArray m H) := Measure.pi fun _ => ν.toMeasure
  have hνmean : Summable (pmfMeanTerm ν) := summable_iterated_pmfMean hm μ hmean n
  have houtmean : Summable (pmfMeanTerm ((step m)^[H] ν)) :=
    summable_iterated_pmfMean hm ν hνmean H
  have hνint : Integrable (fun k : ℕ => (k : ℝ)) ν.toMeasure :=
    (integrable_natCast_pmf_iff ν).mpr hνmean
  have hev (w : Fin H → Fin m) : Integrable (fun x : LeafArray m H => (x w : ℝ)) π :=
    integrable_comp_eval hνint
  have hsint : Integrable (fun x : LeafArray m H => ((∑ w, x w : ℕ) : ℝ)) π := by
    simp only [Nat.cast_sum]
    exact integrable_finsetSum _ (fun w _ => hev w)
  have hrint : Integrable (fun x : LeafArray m H => (treeRoot m H x : ℝ)) π := by
    apply hsint.mono (measurable_of_countable _).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_natCast]
    exact_mod_cast treeRoot_le_sum m hm H x
  have hcw (w : Fin H → Fin m) :
      Integrable (fun x : LeafArray m H => if H + 1 ≤ x w then (1 : ℝ) else 0) π :=
    by
      dsimp [π]
      exact integrable_comp_eval (μ := fun _ : Fin H → Fin m => ν.toMeasure) (i := w)
        (f := fun k : ℕ => if H + 1 ≤ k then (1 : ℝ) else 0)
          (integrable_tail_indicator ν (H + 1))
  have hcint : Integrable (fun x : LeafArray m H =>
      ∑ w, if H + 1 ≤ x w then (1 : ℝ) else 0) π :=
    integrable_finsetSum _ (fun w _ => hcw w)
  have hpoint (x : LeafArray m H) :
      (∑ w, if H + 1 ≤ x w then (1 : ℝ) else 0) ≤ (treeRoot m H x : ℝ) := by
    have hnat := treeRoot_count_le m H x
    exact_mod_cast hnat
  have hineq := integral_mono hcint hrint hpoint
  have hcount : (∫ x : LeafArray m H,
      (∑ w, if H + 1 ≤ x w then (1 : ℝ) else 0) ∂π) =
      (m : ℝ) ^ H * pmfTail ν (H + 1) := by
    rw [integral_finsetSum _ (fun w _ => hcw w)]
    calc
      (∑ w : Fin H → Fin m,
          ∫ x : LeafArray m H, (if H + 1 ≤ x w then (1 : ℝ) else 0) ∂π) =
          ∑ w : Fin H → Fin m, pmfTail ν (H + 1) := by
        apply Finset.sum_congr rfl
        intro w _
        exact (integral_comp_eval (μ := fun _ : Fin H → Fin m => ν.toMeasure) (i := w)
          (f := fun k : ℕ => if H + 1 ≤ k then (1 : ℝ) else 0)
          (integrable_tail_indicator ν (H + 1)).aestronglyMeasurable).trans
            (integral_pmfTail ν (H + 1))
      _ = (m : ℝ) ^ H * pmfTail ν (H + 1) := by
        simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_fun, mul_comm]
  have hroot : (∫ x : LeafArray m H, (treeRoot m H x : ℝ) ∂π) =
      pmfMean ((step m)^[H] ν) := by
    rw [← integral_natCast_pmf _ houtmean, ← treeRoot_law m hm ν H]
    exact (integral_map (measurable_treeRoot m H).aemeasurable (by fun_prop)).symm
  rw [hcount, hroot] at hineq
  simpa only [ν, Nat.add_comm n H, Function.iterate_add_apply] using hineq

/-- A zero free energy forces every generation's mean to be at most `1 / (m - 1)`. -/
theorem pmfMean_le_inv_of_zero_limit {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (F : ℝ)
    (hlim : Tendsto (fun n => (pmfMean ((step m)^[n] μ) - ((m : ℝ) - 1)⁻¹) /
      (m : ℝ) ^ n) atTop (𝓝 F))
    (hmono : Monotone (fun n => (pmfMean ((step m)^[n] μ) - ((m : ℝ) - 1)⁻¹) /
      (m : ℝ) ^ n)) (hF : F = 0) (n : ℕ) :
    pmfMean ((step m)^[n] μ) ≤ ((m : ℝ) - 1)⁻¹ := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  subst F
  have hn := hmono.ge_of_tendsto hlim n
  have hp : (0 : ℝ) < (m : ℝ) ^ n := pow_pos hm0 n
  have := (div_le_iff₀ hp).mp hn
  simpa using this

/-- Under zero free energy, every generation has the same uniform geometric tail decay. -/
theorem zero_energy_uniform_tail {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (hmean : Summable (pmfMeanTerm μ)) (F : ℝ)
    (hlim : Tendsto (fun n => (pmfMean ((step m)^[n] μ) - ((m : ℝ) - 1)⁻¹) /
      (m : ℝ) ^ n) atTop (𝓝 F))
    (hmono : Monotone (fun n => (pmfMean ((step m)^[n] μ) - ((m : ℝ) - 1)⁻¹) /
      (m : ℝ) ^ n)) (hF : F = 0) (n H : ℕ) :
    (m : ℝ) ^ H * pmfTail ((step m)^[n] μ) (H + 1) ≤ ((m : ℝ) - 1)⁻¹ := by
  exact (pmfTail_mul_pow_le_pmfMean (by omega) μ hmean n H).trans
    (pmfMean_le_inv_of_zero_limit hm μ F hlim hmono hF (n + H))


lemma pmf_apply_toReal_le_pmfTail (μ : PMF ℕ) (r k : ℕ) (hk : r ≤ k) :
    (μ k).toReal ≤ pmfTail μ r := by
  have hs := (summable_pmfTail μ r).le_tsum k (fun j _ => by
    split_ifs <;> simp)
  simp only [hk, if_pos] at hs
  exact hs

/-- Uniform tail decay controls every interior tilted first moment by one fixed constant. -/
theorem uniform_tail_bounds_tilted_first {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (hmean : Summable (pmfMeanTerm μ)) (F : ℝ)
    (hlim : Tendsto (fun n => (pmfMean ((step m)^[n] μ) - ((m : ℝ) - 1)⁻¹) /
      (m : ℝ) ^ n) atTop (𝓝 F))
    (hmono : Monotone (fun n => (pmfMean ((step m)^[n] μ) - ((m : ℝ) - 1)⁻¹) /
      (m : ℝ) ^ n)) (hF : F = 0) {s : ℝ} (hs : 0 < s) (hsm : s < m) (n : ℕ) :
    Summable (fun k : ℕ => (k : ℝ) * s ^ k * (((step m)^[n] μ) k).toReal) ∧
      realTiltedMoment ((step m)^[n] μ) 1 s ≤
        ((m : ℝ) / ((m : ℝ) - 1)) *
          ((s / (m : ℝ)) / (1 - s / (m : ℝ)) ^ 2) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hβ : (0 : ℝ) < (m : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hm)
  let ν := (step m)^[n] μ
  let C : ℝ := (m : ℝ) / ((m : ℝ) - 1) *
    ((s / (m : ℝ)) / (1 - s / (m : ℝ)) ^ 2)
  have hr : 0 < s / (m : ℝ) := div_pos hs hm0
  have hr1 : s / (m : ℝ) < 1 := (div_lt_one hm0).mpr hsm
  have hnorm : ‖s / (m : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hr]
    exact hr1
  have hgeom : Summable (fun k : ℕ => ((m : ℝ) / ((m : ℝ) - 1)) *
      (k : ℝ) * (s / (m : ℝ)) ^ k) := by
    have hg := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.mul_left
      ((m : ℝ) / ((m : ℝ) - 1))
    apply hg.congr
    intro k
    ring
  have hle (k : ℕ) : (k : ℝ) * s ^ k * (ν k).toReal ≤
      ((m : ℝ) / ((m : ℝ) - 1)) * (k : ℝ) * (s / (m : ℝ)) ^ k := by
    cases k with
    | zero => simp
    | succ k =>
        have htail := zero_energy_uniform_tail hm μ hmean F hlim hmono hF n k
        have hsingle : (ν (k + 1)).toReal ≤ pmfTail ν (k + 1) :=
          pmf_apply_toReal_le_pmfTail ν (k + 1) (k + 1) le_rfl
        have hmass : (m : ℝ) ^ k * (ν (k + 1)).toReal ≤ ((m : ℝ) - 1)⁻¹ := by
          calc
            (m : ℝ) ^ k * (ν (k + 1)).toReal ≤ (m : ℝ) ^ k * pmfTail ν (k + 1) := by
              gcongr
            _ ≤ ((m : ℝ) - 1)⁻¹ := htail
        have hmass' : (ν (k + 1)).toReal ≤ ((m : ℝ) - 1)⁻¹ / (m : ℝ) ^ k :=
          (le_div_iff₀ (pow_pos hm0 k)).mpr (by simpa only [mul_comm] using hmass)
        calc
          ((k + 1 : ℕ) : ℝ) * s ^ (k + 1) * (ν (k + 1)).toReal ≤
              ((k + 1 : ℕ) : ℝ) * s ^ (k + 1) * (((m : ℝ) - 1)⁻¹ / (m : ℝ) ^ k) := by
            gcongr
          _ = ((m : ℝ) / ((m : ℝ) - 1)) * ((k + 1 : ℕ) : ℝ) *
              (s / (m : ℝ)) ^ (k + 1) := by
            rw [div_pow]
            field_simp [hm0.ne', hβ.ne']
            rw [pow_succ]
            ring
  have hs : Summable (fun k : ℕ => (k : ℝ) * s ^ k * (ν k).toReal) := by
    apply Summable.of_nonneg_of_le (fun k => by positivity) hle hgeom
  refine ⟨by simpa only [ν] using hs, ?_⟩
  have hsum := hs.tsum_le_tsum hle hgeom
  have hgeo : (∑' k : ℕ, ((m : ℝ) / ((m : ℝ) - 1)) * (k : ℝ) *
      (s / (m : ℝ)) ^ k) = C := by
    calc
      (∑' k : ℕ, ((m : ℝ) / ((m : ℝ) - 1)) * (k : ℝ) *
          (s / (m : ℝ)) ^ k) = ∑' k : ℕ, ((m : ℝ) / ((m : ℝ) - 1)) *
            ((k : ℝ) * (s / (m : ℝ)) ^ k) := by
        apply tsum_congr
        intro k
        ring
      _ = ((m : ℝ) / ((m : ℝ) - 1)) * ∑' k : ℕ,
          ((k : ℝ) * (s / (m : ℝ)) ^ k) := by rw [tsum_mul_left]
      _ = C := by rw [tsum_coe_mul_geometric_of_norm_lt_one hnorm]
  rw [hgeo] at hsum
  simpa only [ν, C, realTiltedMoment, pow_one] using hsum

/-- The CDHLS finite tilted first-moment positivity criterion. -/
theorem free_energy_pos_of_positive_defect {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal)
    (hd : 0 < criticalityDefect μ (m : ℝ)) :
    ∃ F : ℝ,
      Tendsto (fun n => pmfMean ((step m)^[n] μ) / (m : ℝ) ^ n) atTop (𝓝 F) ∧
      Tendsto (fun n => (pmfMean ((step m)^[n] μ) - ((m : ℝ) - 1)⁻¹) /
        (m : ℝ) ^ n) atTop (𝓝 F) ∧
      Antitone (fun n => pmfMean ((step m)^[n] μ) / (m : ℝ) ^ n) ∧
      Monotone (fun n => (pmfMean ((step m)^[n] μ) - ((m : ℝ) - 1)⁻¹) /
        (m : ℝ) ^ n) ∧
      0 < F ∧ F ≤ pmfMean μ := by
  have hmean : Summable (pmfMeanTerm μ) := by
    simpa using summable_realMoment_of_tilted (show 1 ≤ m by omega) μ 1 (by simpa using h)
  obtain ⟨F, hlim, hlim', hanti, hmono, hF0, hFle⟩ := freeEnergy_exists hm μ hmean
  have hpos : 0 < F := by
    by_contra hn
    have hF : F = 0 := le_antisymm (le_of_not_gt hn) hF0
    obtain ⟨s, hs, hsm, hds⟩ := positive_defect_has_interior_witness hm μ h hd
    let C : ℝ := (m : ℝ) / ((m : ℝ) - 1) *
      ((s / (m : ℝ)) / (1 - s / (m : ℝ)) ^ 2)
    have hbound (n : ℕ) : realTiltedMoment ((step m)^[n] μ) 1 s ≤ C := by
      exact (uniform_tail_bounds_tilted_first hm μ hmean F hlim' hmono hF
        (by linarith) hsm n).2
    have hdiv : Tendsto (fun n : ℕ => ((m : ℝ) / s) ^ n *
        criticalityDefect μ s / (s - 1)) atTop atTop := by
      have hc : 1 < (m : ℝ) / s := by
        apply (lt_div_iff₀ (by linarith : 0 < s)).mpr
        nlinarith
      simpa only [div_eq_mul_inv] using
        ((tendsto_pow_atTop_atTop_of_one_lt hc).atTop_mul_const hds).atTop_mul_const
          (inv_pos.mpr (sub_pos.mpr hs))
    have hev := hdiv.eventually (eventually_gt_atTop C)
    obtain ⟨n, hn⟩ := hev.exists
    exact (not_lt_of_ge ((interior_defect_ge_geometric hm μ hs hsm h hds n).2.2.trans
      (hbound n))) hn
  exact ⟨F, hlim, hlim', hanti, hmono, hpos, hFle⟩


namespace TruncatedSeed

/-- The four positive atoms of the truncated profile at scale `t = 2`. -/
noncomputable def raw (m k : ℕ) : ℝ :=
  Real.exp ((k : ℝ) / 2) / (((m : ℝ) - 1) * 4 * (m : ℝ) ^ k)

/-- The total positive, unnormalised mass. -/
noncomputable def mass (m : ℕ) : ℝ := raw m 1 + raw m 2 + raw m 3 + raw m 4

/-- All remaining mass is put at zero. -/
noncomputable def weight (m k : ℕ) : ℝ :=
  if k = 0 then 1 - mass m else if 1 ≤ k ∧ k ≤ 4 then raw m k else 0

private lemma one_le_beta {m : ℕ} (hm : 2 ≤ m) : (1 : ℝ) ≤ (m : ℝ) - 1 := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

private lemma two_le_real {m : ℕ} (hm : 2 ≤ m) : (2 : ℝ) ≤ m := by
  exact_mod_cast hm

private lemma exp_half_le_three : Real.exp (1 / 2 : ℝ) ≤ 3 := by
  exact (Real.exp_le_exp.mpr (by norm_num)).trans (Real.exp_one_lt_d9.le.trans (by norm_num))

private lemma exp_one_le_three : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)

private lemma exp_three_halves_le_nine : Real.exp (3 / 2 : ℝ) ≤ 9 := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.exp_add]
  nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_pos 1, exp_half_le_three, exp_one_le_three]

private lemma exp_two_le_nine : Real.exp 2 ≤ 9 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith [Real.exp_pos 1, exp_one_le_three]

private lemma raw_one_le {m : ℕ} (hm : 2 ≤ m) : raw m 1 ≤ 3 / 8 := by
  have hβ0 : (0 : ℝ) < (m : ℝ) - 1 := by linarith [one_le_beta hm]
  have hpow : (2 : ℝ) ^ 1 ≤ (m : ℝ) ^ 1 := pow_le_pow_left₀ (by norm_num) (two_le_real hm) 1
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < ((m : ℝ) - 1) * 4 * (m : ℝ) ^ 1)).mpr
  norm_num only [Nat.cast_one, one_div, pow_one]
  have he := exp_half_le_three
  have hβ := one_le_beta hm
  nlinarith

private lemma raw_two_le {m : ℕ} (hm : 2 ≤ m) : raw m 2 ≤ 3 / 16 := by
  have hβ0 : (0 : ℝ) < (m : ℝ) - 1 := by linarith [one_le_beta hm]
  have hpow : (2 : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) (two_le_real hm) 2
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < ((m : ℝ) - 1) * 4 * (m : ℝ) ^ 2)).mpr
  norm_num only [Nat.cast_ofNat, Nat.cast_one]
  have he : Real.exp 1 ≤ 3 := by simpa using exp_one_le_three
  have hβ := one_le_beta hm
  nlinarith

private lemma raw_three_le {m : ℕ} (hm : 2 ≤ m) : raw m 3 ≤ 9 / 32 := by
  have hβ0 : (0 : ℝ) < (m : ℝ) - 1 := by linarith [one_le_beta hm]
  have hpow : (2 : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) (two_le_real hm) 3
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < ((m : ℝ) - 1) * 4 * (m : ℝ) ^ 3)).mpr
  norm_num only [Nat.cast_ofNat, Nat.cast_one]
  have he : Real.exp (3 / 2 : ℝ) ≤ 9 := by convert exp_three_halves_le_nine using 1 <;> norm_num
  have hβ := one_le_beta hm
  nlinarith

private lemma raw_four_le {m : ℕ} (hm : 2 ≤ m) : raw m 4 ≤ 9 / 64 := by
  have hβ0 : (0 : ℝ) < (m : ℝ) - 1 := by linarith [one_le_beta hm]
  have hpow : (2 : ℝ) ^ 4 ≤ (m : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) (two_le_real hm) 4
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < ((m : ℝ) - 1) * 4 * (m : ℝ) ^ 4)).mpr
  norm_num only [Nat.cast_ofNat, Nat.cast_one]
  have he : Real.exp 2 ≤ 9 := by simpa using exp_two_le_nine
  have hβ := one_le_beta hm
  nlinarith

lemma mass_nonneg {m : ℕ} (hm : 2 ≤ m) : 0 ≤ mass m := by
  have hβ0 : (0 : ℝ) < (m : ℝ) - 1 := by linarith [one_le_beta hm]
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) (two_le_real hm)
  unfold mass raw
  positivity

lemma mass_le {m : ℕ} (hm : 2 ≤ m) : mass m ≤ 63 / 64 := by
  unfold mass
  linarith [raw_one_le hm, raw_two_le hm, raw_three_le hm, raw_four_le hm]

lemma weight_nonneg {m : ℕ} (hm : 2 ≤ m) (k : ℕ) : 0 ≤ weight m k := by
  have hβ : (0 : ℝ) < (m : ℝ) - 1 := by linarith [one_le_beta hm]
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) (two_le_real hm)
  unfold weight
  split_ifs with h
  · linarith [mass_le hm]
  · unfold raw
    positivity
  · exact le_rfl

lemma total_weight {m : ℕ} (hm : 2 ≤ m) :
    ∑ k ∈ Finset.range 5, ENNReal.ofReal (weight m k) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => weight_nonneg hm k)]
  congr 1
  simp [weight, mass, Finset.sum_range_succ]
  ring

lemma weight_outside {m : ℕ} (hm : 2 ≤ m) {k : ℕ} (hk : k ∉ Finset.range 5) :
    ENNReal.ofReal (weight m k) = 0 := by
  have hk5 : 5 ≤ k := by simpa only [Finset.mem_range, not_lt] using hk
  simp [weight, show k ≠ 0 by omega, show ¬(1 ≤ k ∧ k ≤ 4) by omega]

/-- The explicit truncated profile `γ_2^2(1,1)`, with cutoff `K = 4 = ⌊2t⌋`. -/
noncomputable def pmf (m : ℕ) (hm : 2 ≤ m) : PMF ℕ :=
  PMF.ofFinset (fun k => ENNReal.ofReal (weight m k)) (Finset.range 5)
    (total_weight hm) (fun _ hk => weight_outside hm hk)

@[simp] lemma pmf_apply (m : ℕ) (hm : 2 ≤ m) (k : ℕ) :
    pmf m hm k = ENNReal.ofReal (weight m k) := rfl

lemma pmf_toReal_apply (m : ℕ) (hm : 2 ≤ m) (k : ℕ) :
    (pmf m hm k).toReal = weight m k := by
  rw [pmf_apply, ENNReal.toReal_ofReal (weight_nonneg hm k)]

lemma weight_zero_of_five_le (m : ℕ) {k : ℕ} (hk : 5 ≤ k) : weight m k = 0 := by
  simp [weight, show k ≠ 0 by omega, show ¬(1 ≤ k ∧ k ≤ 4) by omega]

lemma tsum_weight {m : ℕ} (hm : 2 ≤ m) (f : ℕ → ℝ) :
    (∑' k : ℕ, f k * (pmf m hm k).toReal) = ∑ k ∈ Finset.range 5, f k * weight m k := by
  rw [tsum_eq_sum (s := Finset.range 5)]
  · apply Finset.sum_congr rfl
    intro k _
    rw [pmf_toReal_apply]
  · intro k hk
    have hk5 : 5 ≤ k := by simpa only [Finset.mem_range, not_lt] using hk
    rw [pmf_toReal_apply, weight_zero_of_five_le m hk5, mul_zero]

lemma summable_first_moment {m : ℕ} (hm : 2 ≤ m) :
    Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * ((pmf m hm) k).toReal := by
  apply summable_of_ne_finset_zero (s := Finset.range 5)
  intro k hk
  have hk5 : 5 ≤ k := by simpa only [Finset.mem_range, not_lt] using hk
  rw [pmf_toReal_apply, weight_zero_of_five_le m hk5, mul_zero]

noncomputable def A (m : ℕ) : ℝ :=
  Real.exp (1 / 2 : ℝ) + Real.exp 1 + Real.exp (3 / 2 : ℝ) + Real.exp 2

noncomputable def B : ℝ :=
  Real.exp (1 / 2 : ℝ) + 2 * Real.exp 1 + 3 * Real.exp (3 / 2 : ℝ) + 4 * Real.exp 2

lemma beta_first_moment {m : ℕ} (hm : 2 ≤ m) :
    ((m : ℝ) - 1) * realTiltedMoment (pmf m hm) 1 (m : ℝ) = B / 4 := by
  rw [realTiltedMoment, tsum_weight]
  simp only [pow_one]
  simp [weight, A, B, raw, Finset.sum_range_succ]
  have hβ : (0 : ℝ) < (m : ℝ) - 1 := by linarith [one_le_beta hm]
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) (two_le_real hm)
  field_simp [hβ.ne', hm0.ne']
  ring

lemma realPGF_pmf {m : ℕ} (hm : 2 ≤ m) :
    realPGF (pmf m hm) (m : ℝ) =
      1 - mass m + A m / (((m : ℝ) - 1) * 4) := by
  rw [realPGF, tsum_weight]
  simp [weight, A, raw, Finset.sum_range_succ]
  have hβ : (0 : ℝ) < (m : ℝ) - 1 := by linarith [one_le_beta hm]
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) (two_le_real hm)
  field_simp [hβ.ne', hm0.ne']
  ring

lemma mass_le_tilted_mass {m : ℕ} (hm : 2 ≤ m) :
    mass m ≤ A m / (((m : ℝ) - 1) * 4) := by
  have hβ : (1 : ℝ) ≤ (m : ℝ) - 1 := one_le_beta hm
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) (two_le_real hm)
  have hm1 : (1 : ℝ) ≤ m := by linarith [two_le_real hm]
  unfold mass A raw
  have h1 : (1 : ℝ) ≤ (m : ℝ) ^ 1 := one_le_pow₀ hm1
  have h2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
  have h3 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ hm1
  have h4 : (1 : ℝ) ≤ (m : ℝ) ^ 4 := one_le_pow₀ hm1
  have hd1 : ((m : ℝ) - 1) * 4 ≤ (((m : ℝ) - 1) * 4) * (m : ℝ) ^ 1 := by nlinarith
  have hd2 : ((m : ℝ) - 1) * 4 ≤ (((m : ℝ) - 1) * 4) * (m : ℝ) ^ 2 := by nlinarith
  have hd3 : ((m : ℝ) - 1) * 4 ≤ (((m : ℝ) - 1) * 4) * (m : ℝ) ^ 3 := by nlinarith
  have hd4 : ((m : ℝ) - 1) * 4 ≤ (((m : ℝ) - 1) * 4) * (m : ℝ) ^ 4 := by nlinarith
  have e1 := Real.exp_nonneg (1 / 2 : ℝ)
  have e2 := Real.exp_nonneg 1
  have e3 := Real.exp_nonneg (3 / 2 : ℝ)
  have e4 := Real.exp_nonneg 2
  norm_num only [Nat.cast_one, Nat.cast_ofNat]
  rw [add_div, add_div, add_div]
  apply add_le_add
  · apply add_le_add
    · apply add_le_add
      · exact div_le_div_of_nonneg_left e1 (by positivity) hd1
      · exact div_le_div_of_nonneg_left e2 (by positivity) hd2
    · exact div_le_div_of_nonneg_left e3 (by positivity) hd3
  · exact div_le_div_of_nonneg_left e4 (by positivity) hd4

lemma positive_defect {m : ℕ} (hm : 2 ≤ m) : 1 / 2 ≤ criticalityDefect (pmf m hm) (m : ℝ) := by
  have hβ : (1 : ℝ) ≤ (m : ℝ) - 1 := one_le_beta hm
  have hβ0 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hden : ((m : ℝ) - 1) * 4 ≥ 4 := by nlinarith
  have hA : A m / (((m : ℝ) - 1) * 4) ≤ A m / 4 := by
    exact div_le_div_of_nonneg_left (by unfold A; positivity) (by norm_num) hden
  have hpg := realPGF_pmf hm
  have hbm := beta_first_moment hm
  have hma := mass_nonneg hm
  have hAmass := mass_le_tilted_mass hm
  have he1 : (1 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := Real.one_le_exp (by norm_num)
  have he2 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have he3 : (1 : ℝ) ≤ Real.exp (3 / 2 : ℝ) := Real.one_le_exp (by norm_num)
  have he4 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  rw [criticalityDefect, hbm, hpg]
  dsimp [A, B] at *
  nlinarith

/-- A fixed truncated profile with positive defect and positive free energy. -/
theorem free_energy_pos {m : ℕ} (hm : 2 ≤ m) :
    0 < criticalityDefect (pmf m hm) (m : ℝ) ∧
    ∃ F : ℝ,
      Tendsto (fun n => pmfMean ((step m)^[n] (pmf m hm)) / (m : ℝ) ^ n) atTop (𝓝 F) ∧
      Tendsto (fun n => (pmfMean ((step m)^[n] (pmf m hm)) - ((m : ℝ) - 1)⁻¹) /
        (m : ℝ) ^ n) atTop (𝓝 F) ∧
      Antitone (fun n => pmfMean ((step m)^[n] (pmf m hm)) / (m : ℝ) ^ n) ∧
      Monotone (fun n => (pmfMean ((step m)^[n] (pmf m hm)) - ((m : ℝ) - 1)⁻¹) /
        (m : ℝ) ^ n) ∧
      0 < F ∧ F ≤ pmfMean (pmf m hm) := by
  have hd : 0 < criticalityDefect (pmf m hm) (m : ℝ) := by
    linarith [positive_defect hm]
  exact ⟨hd, free_energy_pos_of_positive_defect hm _ (summable_first_moment hm) hd⟩

end TruncatedSeed


/-- The fixed-scale `R₀ = 1` instance of the truncated positive seed. -/
theorem truncated_seed_free_energy_pos {m : ℕ} (hm : 2 ≤ m) :
    0 < criticalityDefect (TruncatedSeed.pmf m hm) (m : ℝ) ∧
    ∃ F : ℝ,
      Tendsto (fun n => pmfMean ((step m)^[n] (TruncatedSeed.pmf m hm)) /
        (m : ℝ) ^ n) atTop (𝓝 F) ∧
      Tendsto (fun n => (pmfMean ((step m)^[n] (TruncatedSeed.pmf m hm)) -
        ((m : ℝ) - 1)⁻¹) / (m : ℝ) ^ n) atTop (𝓝 F) ∧
      Antitone (fun n => pmfMean ((step m)^[n] (TruncatedSeed.pmf m hm)) /
        (m : ℝ) ^ n) ∧
      Monotone (fun n => (pmfMean ((step m)^[n] (TruncatedSeed.pmf m hm)) -
        ((m : ℝ) - 1)⁻¹) / (m : ℝ) ^ n) ∧
      0 < F ∧ F ≤ pmfMean (TruncatedSeed.pmf m hm) :=
  TruncatedSeed.free_energy_pos hm

end DerridaRetaux
