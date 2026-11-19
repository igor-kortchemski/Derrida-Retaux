module

public import DerridaRetaux.Window.ShortLimit
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

import DerridaRetaux.Window.Upper
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Critical asymptotics from the short-time window limit -/

@[expose] public section

open Filter Set Topology Asymptotics

namespace DerridaRetaux

private theorem one_lt_base {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) : (1 : ℝ) < m :=
  by exact_mod_cast (show 1 < m from h.two_le)

private theorem critical_mem_Icc {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    criticalParameter m Y ∈ Icc (0 : ℝ) 1 :=
  ⟨(criticalParameter_pos h).le, h.criticalParameter_lt_one.le⟩

private theorem critical_scale {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    ∃ t > 0,
      ShortLimitOn atTop m Y (fun n : ℕ => (n : ℝ) / t) (fun _ => 0) 0 t ∧
      ShortLimitLatticeOn atTop m Y (fun n : ℕ => (n : ℝ) / t) (fun _ => 0) 0 t ∧
      ∀ j : ℕ, Entrance.moment (profile 0) j t =
        4 / t ^ 2 * (j.factorial : ℝ) * (t / 2) ^ (j + 1) := by
  let hz : (0 : ℝ) ≤ 0 := le_rfl
  let t := shortLimitTime h hz
  obtain ⟨_, ht, _, _, hlim⟩ := short_signed_local_limit h hz
  have hN : Tendsto (fun n : ℕ => (n : ℝ) / t) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const ht
  obtain ⟨hcell, hlat⟩ := hlim (fun n : ℕ => (n : ℝ) / t) (fun _ => 0) 0
    hN tendsto_const_nhds (Eventually.of_forall fun _ => by simp)
  refine ⟨t, ht, hcell, hlat, fun j => ?_⟩
  simpa [signedSine_zero, signedCos_zero] using
    short_limit_profile_moment_eq h hz (ℓ := 0) (by simp) (t := t) ⟨ht, le_rfl⟩ j

private theorem critical_scaled_bound {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n k : ℕ, 0 < n → 1 ≤ k →
      (n : ℝ) ^ 2 * coeff m Y (criticalParameter m Y) n k ≤ C / (1 + (k : ℝ) / n) := by
  obtain ⟨η, C, hη, hC, H⟩ := upper h
  refine ⟨C, hC, fun n k hn hk => ?_⟩
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hb := (H _ n (critical_mem_Icc h) (by simpa using hη.le)).1 k hk
  refine (mul_le_mul_of_nonneg_left hb.2 (sq_nonneg _)).trans ?_
  have hden : (n : ℝ) ^ 2 * (n + 1) * (1 + (k : ℝ) / n) ≤
      ((n : ℝ) + k + 1) ^ 3 := by
    calc
      _ = (n : ℝ) * (n + 1) * ((n : ℝ) + k) := by field_simp
      _ ≤ _ := by
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        rw [pow_succ, pow_two]
        exact mul_le_mul (mul_le_mul (by linarith) (by linarith) (by positivity)
          (by positivity)) (by linarith) (by positivity) (by positivity)
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  convert mul_le_mul_of_nonneg_left hden (show 0 ≤ C by linarith) using 1
  all_goals ring

private theorem critical_local_coeff {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k →
      |(n : ℝ) ^ 2 * coeff m Y (criticalParameter m Y) n k -
        4 * Real.exp (-2 * k / n)| ≤ ε := by
  intro ε hε
  obtain ⟨t, ht, _, H, _⟩ := critical_scale h
  obtain ⟨C, hC, hb⟩ := critical_scaled_bound h
  let R := (C + 4) / ε
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hN : Tendsto (fun n : ℕ => (n : ℝ) / t) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const ht
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    short_limit_lattice_times hN H ht le_rfl le_rfl (mul_nonneg ht.le hR)
      (div_pos hε (sq_pos_of_pos ht))] with n hn hloc
  intro k hk
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  by_cases hsmall : (k : ℝ) / n ≤ R
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have ht' : (n : ℝ) / ((n : ℝ) / t) = t := by field_simp
    have hq : (q : ℝ) / ((n : ℝ) / t) ≤ t * R := by
      rw [div_div_eq_mul_div, mul_comm (q : ℝ) t, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ ht.le
      exact (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ q) hn'.le).trans hsmall
    have Hq := (hloc n q (by rw [ht']; exact ⟨le_rfl, le_rfl⟩) hq).2
    simp only [zero_div, add_zero, mul_zero, ht', profile, signedSine_zero,
      deriv_signedSine, signedCos_zero] at Hq
    have hExp : -2 * (1 / t) * ((↑(q + 1 : ℕ) : ℝ) / ((n : ℝ) / t)) =
        -2 * (↑(q + 1 : ℕ) : ℝ) / n := by field_simp
    rw [hExp] at Hq
    have hmul := mul_lt_mul_of_pos_left Hq (sq_pos_of_pos ht)
    rw [← abs_of_pos (sq_pos_of_pos ht), ← abs_mul, abs_of_pos (sq_pos_of_pos ht)] at hmul
    convert hmul.le using 2 <;> field_simp
  · have hx : 0 ≤ (k : ℝ) / n := by positivity
    have hExp : Real.exp (-2 * k / n) ≤ 1 / (1 + (k : ℝ) / n) := by
      rw [show -2 * (k : ℝ) / n = -(2 * ((k : ℝ) / n)) by ring, Real.exp_neg, one_div]
      apply inv_anti₀ (by positivity)
      linarith [Real.add_one_le_exp (2 * ((k : ℝ) / n))]
    have hpos : 0 ≤ (n : ℝ) ^ 2 * coeff m Y (criticalParameter m Y) n k :=
      mul_nonneg (sq_nonneg _) (coeff_nonneg (by have := h.two_le; omega) _ _ _ _)
    calc
      _ ≤ (n : ℝ) ^ 2 * coeff m Y (criticalParameter m Y) n k +
          4 * Real.exp (-2 * k / n) := by
            have Habs := norm_sub_le ((n : ℝ) ^ 2 * coeff m Y (criticalParameter m Y) n k)
              (4 * Real.exp (-2 * k / n))
            rwa [Real.norm_eq_abs, Real.norm_of_nonneg hpos, Real.norm_of_nonneg (by positivity)] at Habs
      _ ≤ (C + 4) / (1 + (k : ℝ) / n) := by
        rw [add_div]
        have he := mul_le_mul_of_nonneg_left hExp (show (0 : ℝ) ≤ 4 by norm_num)
        refine add_le_add (hb n k hn hk) ?_
        convert he using 1
        all_goals ring
      _ ≤ ε := by
        apply (div_le_iff₀ (by positivity)).2
        have H := (div_le_iff₀ hε).1 (le_of_lt (lt_of_not_ge hsmall))
        nlinarith only [H, hε]

/-- Critical local limit, uniformly over all positive masses. -/
theorem critical_local_limit_proof {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k →
      |((m : ℝ) - 1) * (n : ℝ) ^ 2 * (m : ℝ) ^ k * prob m Y (criticalParameter m Y) n k
        - 4 * Real.exp (-2 * k / n)| ≤ ε := by
  intro ε hε
  filter_upwards [critical_local_coeff h ε hε] with n hn
  intro k hk
  simpa only [coeff, ← mul_assoc, mul_comm ((n : ℝ) ^ 2) ((m : ℝ) - 1)] using hn k hk

private theorem critical_atom_limit {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) (k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * prob m Y (criticalParameter m Y) n (k + 1))
      atTop (𝓝 ((4 / ((m : ℝ) - 1)) * ((m : ℝ)⁻¹) ^ (k + 1))) := by
  have hm : (0 : ℝ) < m := zero_lt_one.trans (one_lt_base h)
  have hβ : 0 < (m : ℝ) - 1 := sub_pos.mpr (one_lt_base h)
  have he : Tendsto (fun n : ℕ => 4 * Real.exp (-2 * ↑(k + 1 : ℕ) / (n : ℝ)))
      atTop (𝓝 (4 : ℝ)) := by
    have ht := (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul ((-2 : ℝ) * ↑(k + 1 : ℕ))
    simpa [div_eq_mul_inv] using (Real.continuous_exp.continuousAt.tendsto.comp ht).const_mul 4
  have hz : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * coeff m Y (criticalParameter m Y) n (k + 1)
      - 4 * Real.exp (-2 * ↑(k + 1 : ℕ) / (n : ℝ))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [critical_local_coeff h (ε / 2) (half_pos hε)] with n hn
    simpa only [Real.dist_eq, sub_zero] using (hn (k + 1) (by omega)).trans_lt (half_lt_self hε)
  have hc := (hz.add he).div_const (((m : ℝ) - 1) * (m : ℝ) ^ (k + 1))
  rw [zero_add] at hc
  convert hc using 1
  · funext n
    rw [sub_add_cancel, coeff]
    field_simp
  · rw [inv_pow]
    congr 1
    field_simp

private theorem critical_atom_bound {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n k : ℕ, 0 < n →
      (n : ℝ) ^ 2 * prob m Y (criticalParameter m Y) n (k + 1) ≤
        A * ((m : ℝ)⁻¹) ^ (k + 1) := by
  obtain ⟨C, hC, hb⟩ := critical_scaled_bound h
  have hm : (0 : ℝ) < m := zero_lt_one.trans (one_lt_base h)
  have hβ : 0 < (m : ℝ) - 1 := sub_pos.mpr (one_lt_base h)
  refine ⟨C / ((m : ℝ) - 1), by positivity, fun n k hn => ?_⟩
  have hk : (0 : ℝ) ≤ (↑(k + 1 : ℕ) : ℝ) / n := by positivity
  have hd := hb n (k + 1) hn (by omega)
  have hle : C / (1 + (↑(k + 1 : ℕ) : ℝ) / n) ≤ C :=
    div_le_self (by linarith) (by linarith)
  rw [inv_pow, div_eq_mul_inv C, mul_assoc, ← mul_inv, ← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).2
  convert hd.trans hle using 1
  rw [coeff]
  ring

private theorem critical_weighted_limit {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (a : ℕ → ℝ) (ha : Summable fun k => ‖a k‖ * ((m : ℝ)⁻¹) ^ (k + 1)) :
    Tendsto (fun n : ℕ => ∑' k : ℕ, a k *
        ((n : ℝ) ^ 2 * prob m Y (criticalParameter m Y) n (k + 1))) atTop
      (𝓝 ((4 / ((m : ℝ) - 1)) * ∑' k : ℕ, a k * ((m : ℝ)⁻¹) ^ (k + 1))) := by
  obtain ⟨A, _, hA⟩ := critical_atom_bound h
  have h := tendsto_tsum_of_dominated_convergence (ha.mul_left A)
    (fun k => (critical_atom_limit h k).const_mul (a k)) (by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      intro k
      rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ (n : ℝ) ^ 2 *
        prob m Y (criticalParameter m Y) n (k + 1) from
        mul_nonneg (sq_nonneg _) (prob_nonneg _ _ _ _ _))]
      rw [mul_left_comm A]
      exact mul_le_mul_of_nonneg_left (hA n k hn) (norm_nonneg _))
  convert h using 2
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  ring

private theorem shifted_geometric {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    ∑' k : ℕ, r ^ (k + 1) = r / (1 - r) := by
  simp_rw [pow_succ' r, tsum_mul_left, tsum_geometric_of_lt_one hr hr', div_eq_mul_inv]

private theorem summable_inv_base_pow {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) (q : ℕ) :
    Summable fun k : ℕ => ((↑(k + 1 : ℕ) : ℝ) ^ q) * ((m : ℝ)⁻¹) ^ (k + 1) := by
  have hm := one_lt_base h
  have hm₀ : (0 : ℝ) < m := zero_lt_one.trans hm
  have hr : ‖((m : ℝ)⁻¹)‖ < 1 := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hm₀.le)]
    exact (inv_lt_one₀ hm₀).mpr hm
  exact (summable_nat_add_iff (f := fun k : ℕ => (k : ℝ) ^ q * ((m : ℝ)⁻¹) ^ k) 1).mpr
    (summable_pow_mul_geometric_of_norm_lt_one q hr)

private theorem critical_survival_scaled {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * survival m Y (criticalParameter m Y) n)
      atTop (𝓝 (4 / (((m : ℝ) - 1) ^ 2))) := by
  have hm := one_lt_base h
  have hm₀ : (0 : ℝ) < m := zero_lt_one.trans hm
  have hlim := critical_weighted_limit h (fun _ => 1) (by
    simpa using summable_inv_base_pow h 0)
  simp only [one_mul] at hlim
  rw [shifted_geometric (inv_nonneg.mpr hm₀.le) ((inv_lt_one₀ hm₀).mpr hm)] at hlim
  convert hlim using 1
  · funext n
    simp only [survival_eq_tsum, tsum_mul_left]
  · congr 1
    field_simp

private theorem equiv_of_scaled_limit {u : ℕ → ℝ} {c : ℝ} {j : ℕ} (hc : c ≠ 0)
    (hu : Tendsto (fun n : ℕ => (n : ℝ) ^ j * u n) atTop (𝓝 c)) :
    u ~[atTop] fun n : ℕ => c / (n : ℝ) ^ j := by
  apply isEquivalent_of_tendsto_one
  have hlim := hu.div_const c
  rw [div_self hc] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Pi.div_apply]
  field_simp

/-- Sharp critical survival asymptotics. -/
theorem critical_survival_proof {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    (fun n : ℕ => survival m Y (criticalParameter m Y) n) ~[atTop]
      fun n : ℕ => 4 / (((m : ℝ) - 1) ^ 2 * (n : ℝ) ^ 2) := by
  have hβ := sub_pos.mpr (one_lt_base h)
  simpa only [div_div] using
    equiv_of_scaled_limit (by positivity : (4 / (((m : ℝ) - 1) ^ 2)) ≠ 0)
      (critical_survival_scaled h)

/-- Sharp critical mean asymptotics. -/
theorem critical_mean_proof {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    (fun n : ℕ => mean m Y (criticalParameter m Y) n) ~[atTop]
      fun n : ℕ => 4 * m / (((m : ℝ) - 1) ^ 3 * (n : ℝ) ^ 2) := by
  have hm := one_lt_base h
  have hm₀ : (0 : ℝ) < m := zero_lt_one.trans hm
  have hβ := sub_pos.mpr hm
  have hp := critical_mem_Icc h
  have hw := critical_weighted_limit h (fun k : ℕ => (↑(k + 1 : ℕ) : ℝ)) (by
    simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _), pow_one] using summable_inv_base_pow h 1)
  have hr : ‖((m : ℝ)⁻¹)‖ < 1 := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hm₀.le)]
    exact (inv_lt_one₀ hm₀).mpr hm
  have hs := (summable_pow_mul_geometric_of_norm_lt_one 1 hr).tsum_eq_zero_add
  simp only [pow_one, Nat.cast_zero, zero_mul, zero_add] at hs
  rw [← hs, tsum_coe_mul_geometric_of_norm_lt_one hr] at hw
  have hl : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * mean m Y (criticalParameter m Y) n)
      atTop (𝓝 (4 * m / (((m : ℝ) - 1) ^ 3))) := by
    convert hw using 1
    · funext n
      rw [mean, (summable_mean h hp.1 hp.2 n).tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_mul, zero_add, ← tsum_mul_left]
      apply tsum_congr
      intro k
      rw [mul_left_comm]
    · congr 1
      field_simp
  simpa only [div_div] using equiv_of_scaled_limit
    (by positivity : (4 * m / (((m : ℝ) - 1) ^ 3)) ≠ 0) hl

private theorem critical_conditioned_atom {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) (k : ℕ) :
    Tendsto (fun n : ℕ => prob m Y (criticalParameter m Y) n (k + 1) /
      survival m Y (criticalParameter m Y) n) atTop
      (𝓝 (((m : ℝ) - 1) * ((m : ℝ)⁻¹) ^ (k + 1))) := by
  have hβ := sub_pos.mpr (one_lt_base h)
  have H := (critical_atom_limit h k).div (critical_survival_scaled h) (by positivity)
  have he : (4 / ((m : ℝ) - 1) * ((m : ℝ)⁻¹) ^ (k + 1)) /
      (4 / ((m : ℝ) - 1) ^ 2) = ((m : ℝ) - 1) * ((m : ℝ)⁻¹) ^ (k + 1) := by
    field_simp
  rw [he] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hn'.ne')

private theorem critical_conditioned_bound {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    ∃ B ≥ (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      prob m Y (criticalParameter m Y) n (k + 1) / survival m Y (criticalParameter m Y) n ≤
        B * ((m : ℝ)⁻¹) ^ (k + 1) := by
  obtain ⟨A, hA, hb⟩ := critical_atom_bound h
  let d := 2 / ((m : ℝ) - 1) ^ 2
  have hβ := sub_pos.mpr (one_lt_base h)
  have hd : 0 < d := by positivity
  have hl : d < 4 / ((m : ℝ) - 1) ^ 2 := by
    exact div_lt_div_of_pos_right (by norm_num) (by positivity)
  refine ⟨A / d, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (critical_survival_scaled h).eventually (Ioi_mem_nhds hl)] with n hn hsn
  intro k
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  change d < (n : ℝ) ^ 2 * survival m Y (criticalParameter m Y) n at hsn
  rw [← mul_div_mul_left _ _ (pow_ne_zero 2 hn'.ne')]
  calc
    _ ≤ ((n : ℝ) ^ 2 * prob m Y (criticalParameter m Y) n (k + 1)) / d :=
      div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (prob_nonneg _ _ _ _ _)) hd hsn.le
    _ ≤ (A * ((m : ℝ)⁻¹) ^ (k + 1)) / d := div_le_div_of_nonneg_right (hb n k hn) hd.le
    _ = _ := by ring

/-- The conditioned positive masses converge in ℓ¹ to the geometric law. -/
theorem critical_conditional_tv_proof {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    Tendsto
      (fun n : ℕ => ∑' k : ℕ,
        |prob m Y (criticalParameter m Y) n (k + 1) / survival m Y (criticalParameter m Y) n
          - ((m : ℝ) - 1) * ((m : ℝ) ^ (k + 1))⁻¹|)
      atTop (𝓝 0) := by
  obtain ⟨B, _, hb⟩ := critical_conditioned_bound h
  have hm : (0 : ℝ) < m := zero_lt_one.trans (one_lt_base h)
  have hβ := sub_pos.mpr (one_lt_base h)
  simp only [← inv_pow]
  have hs : Summable (fun k : ℕ => ((m : ℝ)⁻¹) ^ (k + 1)) := by
    simpa using summable_inv_base_pow h 0
  rw [← (show (∑' _ : ℕ, (0 : ℝ)) = 0 from tsum_zero)]
  apply tendsto_tsum_of_dominated_convergence (hs.mul_left (B + ((m : ℝ) - 1)))
  · intro k
    simpa only [sub_self, abs_zero] using
      ((critical_conditioned_atom h k).sub
        (tendsto_const_nhds (x := ((m : ℝ) - 1) * ((m : ℝ)⁻¹) ^ (k + 1)))).abs
  · filter_upwards [hb] with n hn
    intro k
    let a := prob m Y (criticalParameter m Y) n (k + 1) / survival m Y (criticalParameter m Y) n
    let b := ((m : ℝ) - 1) * ((m : ℝ)⁻¹) ^ (k + 1)
    have ha : 0 ≤ a := div_nonneg (prob_nonneg _ _ _ _ _) (survival_nonneg _ _ _ _)
    have hb' : 0 ≤ b := by positivity
    change ‖|a - b|‖ ≤ _
    rw [Real.norm_of_nonneg (abs_nonneg _), add_mul]
    have H := norm_sub_le a b
    rw [Real.norm_eq_abs, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb'] at H
    exact H.trans (add_le_add (hn k) le_rfl)

private theorem summable_inv_base_rpow {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) (q : ℝ) :
    Summable fun k : ℕ => ((↑(k + 1 : ℕ) : ℝ) ^ q) * ((m : ℝ)⁻¹) ^ (k + 1) := by
  obtain ⟨j, hj⟩ := exists_nat_ge q
  have hm : (0 : ℝ) < m := zero_lt_one.trans (one_lt_base h)
  refine Summable.of_nonneg_of_le (fun k => by positivity) ?_ (summable_inv_base_pow h j)
  intro k
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos k) hj

/-- The positive-state ordinary moments at the critical parameter on the (n^2) scale. -/
theorem critical_ordinary_moments {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) (q : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 *
      ∑' k : ℕ, (↑(k + 1 : ℕ) : ℝ) ^ q * prob m Y (criticalParameter m Y) n (k + 1))
      atTop (𝓝 ((4 / ((m : ℝ) - 1)) *
        ∑' k : ℕ, (↑(k + 1 : ℕ) : ℝ) ^ q * ((m : ℝ)⁻¹) ^ (k + 1))) := by
  have H := critical_weighted_limit h (fun k => (↑(k + 1 : ℕ) : ℝ) ^ q) (by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using
      summable_inv_base_rpow h q)
  refine H.congr fun n => ?_
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  ring

/-- Every positive real ordinary moment converges under survival conditioning.
The proof works for all real orders because the conditional law is supported on positive integers. -/
theorem critical_conditional_moments_proof {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (q : ℝ) (_hq : 0 < q) :
    Tendsto
      (fun n : ℕ => ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ q *
        (prob m Y (criticalParameter m Y) n (k + 1) / survival m Y (criticalParameter m Y) n))
      atTop
      (𝓝 (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ q * (((m : ℝ) - 1) * ((m : ℝ) ^ (k + 1))⁻¹))) := by
  obtain ⟨B, _, hb⟩ := critical_conditioned_bound h
  have hm : (0 : ℝ) < m := zero_lt_one.trans (one_lt_base h)
  have hs := summable_inv_base_rpow h q
  simp only [← inv_pow]
  apply tendsto_tsum_of_dominated_convergence (hs.mul_left B)
  · exact fun k => (critical_conditioned_atom h k).const_mul _
  · filter_upwards [hb] with n hn
    intro k
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
      (div_nonneg (prob_nonneg _ _ _ _ _) (survival_nonneg _ _ _ _))), mul_left_comm B]
    exact mul_le_mul_of_nonneg_left (hn k) (by positivity)


private theorem critical_pgf_sub_one_eq {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    {s : ℝ} (hs : 0 ≤ s) (hsm : s ≤ m) (n : ℕ) :
    pgf m Y (criticalParameter m Y) n s - 1 =
      ∑' k : ℕ, (s ^ (k + 1) - 1) * prob m Y (criticalParameter m Y) n (k + 1) := by
  let p := criticalParameter m Y
  have hp := critical_mem_Icc h
  have hG := summable_pgf h hp.1 hp.2 hs hsm n
  have hP := hasSum_prob m Y p n
  have hsum := (hG.sub hP.summable).tsum_eq_zero_add
  rw [hG.tsum_sub hP.summable, hP.tsum_eq] at hsum
  simpa only [p, pgf, pow_zero, one_mul, sub_self, zero_add, sub_mul] using hsum

private theorem critical_pgf_geometric {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    {s : ℝ} (hs : 0 ≤ s) (hsm : s < m) :
    (∑' k : ℕ, (s ^ (k + 1) - 1) * ((4 / ((m : ℝ) - 1)) * ((m : ℝ)⁻¹) ^ (k + 1))) =
      4 * m * (s - 1) / (((m : ℝ) - 1) ^ 2 * (m - s)) := by
  have hm := one_lt_base h
  have hm₀ := zero_lt_one.trans hm
  have hr := (inv_lt_one₀ hm₀).mpr hm
  have hz : s / m < 1 := (div_lt_one₀ hm₀).mpr hsm
  have hSr := (summable_nat_add_iff (f := fun k : ℕ => ((m : ℝ)⁻¹) ^ k) 1).mpr
    (summable_geometric_of_lt_one (inv_nonneg.mpr hm₀.le) hr)
  have hSz := (summable_nat_add_iff (f := fun k : ℕ => (s / m) ^ k) 1).mpr
    (summable_geometric_of_lt_one (div_nonneg hs hm₀.le) hz)
  calc
    _ = (4 / ((m : ℝ) - 1)) *
        ∑' k : ℕ, ((s / m) ^ (k + 1) - ((m : ℝ)⁻¹) ^ (k + 1)) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      rw [div_eq_mul_inv s, mul_pow]
      ring
    _ = _ := by
      rw [hSz.tsum_sub hSr, shifted_geometric (div_nonneg hs hm₀.le) hz,
        shifted_geometric (inv_nonneg.mpr hm₀.le) hr]
      have hβ := sub_pos.mpr hm
      have hms := sub_pos.mpr hsm
      have hz' := sub_pos.mpr hz
      have hr' := sub_pos.mpr hr
      field_simp
      all_goals ring

/-- The rescaled PGF converges locally uniformly below the tilt. -/
theorem critical_pgf_proof {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (s : ℝ) => (n : ℝ) ^ 2 * (pgf m Y (criticalParameter m Y) n s - 1))
      (fun s => 4 * m * (s - 1) / (((m : ℝ) - 1) ^ 2 * (m - s))) atTop
      (Set.Ioo 0 (m : ℝ)) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_Ioo]
  intro K hK hcompact
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact tendstoUniformlyOn_empty
  obtain ⟨b, hb, hbmax⟩ := hcompact.exists_isMaxOn hne continuous_id.continuousOn
  have hb0 := (hK hb).1
  have hbm := (hK hb).2
  have hm := one_lt_base h
  have hm₀ := zero_lt_one.trans hm
  have hβ := sub_pos.mpr hm
  let r : ℝ := (m : ℝ)⁻¹
  let D : ℝ := 4 / ((m : ℝ) - 1)
  let F := fun n k : ℕ => (n : ℝ) ^ 2 * prob m Y (criticalParameter m Y) n (k + 1)
  let G := fun k : ℕ => D * r ^ (k + 1)
  let B := fun k : ℕ => b ^ (k + 1) + 1
  have hB (k : ℕ) : 0 ≤ B k := by dsimp [B]; positivity
  have hr : r < 1 := (inv_lt_one₀ hm₀).mpr hm
  have hz : b * r < 1 := by dsimp [r]; rw [← div_eq_mul_inv]; exact (div_lt_one₀ hm₀).mpr hbm
  have hs : Summable (fun k : ℕ => B k * r ^ (k + 1)) := by
    have h₁ := (summable_nat_add_iff (f := fun k : ℕ => (b * r) ^ k) 1).mpr
      (summable_geometric_of_lt_one (by dsimp [r]; positivity) hz)
    have h₂ := (summable_nat_add_iff (f := fun k : ℕ => r ^ k) 1).mpr
      (summable_geometric_of_lt_one (by dsimp [r]; positivity) hr)
    simpa only [B, add_mul, one_mul, mul_pow] using h₁.add h₂
  obtain ⟨A, hA, hnA⟩ := critical_atom_bound h
  have hErr (n k : ℕ) (hn : 0 < n) : |F n k - G k| ≤ (A + D) * r ^ (k + 1) := by
    have hf : 0 ≤ F n k := mul_nonneg (sq_nonneg _) (prob_nonneg _ _ _ _ _)
    have hg : 0 ≤ G k := by dsimp [G, D, r]; positivity
    have H := norm_sub_le (F n k) (G k)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hf, Real.norm_of_nonneg hg] at H
    rw [add_mul]
    exact H.trans (add_le_add (hnA n k hn) le_rfl)
  -- This error bound is independent of the PGF argument in the compact set.
  have hlim : Tendsto (fun n : ℕ => ∑' k : ℕ, B k * |F n k - G k|) atTop (𝓝 0) := by
    rw [← (show (∑' _ : ℕ, (0 : ℝ)) = 0 from tsum_zero)]
    apply tendsto_tsum_of_dominated_convergence (hs.mul_left (A + D))
    · intro k
      have hl : Tendsto (fun n => F n k) atTop (𝓝 (G k)) := critical_atom_limit h k
      simpa only [sub_self, abs_zero, mul_zero] using
        ((hl.sub (tendsto_const_nhds (x := G k))).abs).const_mul (B k)
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      intro k
      rw [Real.norm_of_nonneg (mul_nonneg (hB k) (abs_nonneg _)), mul_left_comm (A + D)]
      exact mul_le_mul_of_nonneg_left (hErr n k hn) (hB k)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_gt_atTop (0 : ℕ), hlim.eventually (Iio_mem_nhds hε)] with n hn hnε
  intro s hsK
  have hs₀ := (hK hsK).1
  have hsm := (hK hsK).2
  have hsB : s ≤ b := hbmax hsK
  have hw (k : ℕ) : |s ^ (k + 1) - 1| ≤ B k := by
    calc
      _ ≤ s ^ (k + 1) + 1 := by
        have H := norm_sub_le (s ^ (k + 1)) (1 : ℝ)
        simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs₀.le _), abs_one] using H
      _ ≤ _ := add_le_add (pow_le_pow_left₀ hs₀.le hsB _) le_rfl
  have hSn : Summable (fun k : ℕ => (s ^ (k + 1) - 1) * F n k) := by
    refine (hs.mul_left A).of_norm_bounded (fun k => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (show 0 ≤ F n k from
      mul_nonneg (sq_nonneg _) (prob_nonneg _ _ _ _ _)), mul_left_comm A]
    exact mul_le_mul (hw k) (hnA n k hn)
      (mul_nonneg (sq_nonneg _) (prob_nonneg _ _ _ _ _)) (hB k)
  have hSg : Summable (fun k : ℕ => (s ^ (k + 1) - 1) * G k) := by
    refine (hs.mul_left D).of_norm_bounded (fun k => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (show 0 ≤ G k by
      dsimp [G, D, r]; positivity), mul_left_comm D]
    exact mul_le_mul_of_nonneg_right (hw k) (by dsimp [G, D, r]; positivity)
  have heq : (n : ℝ) ^ 2 * (pgf m Y (criticalParameter m Y) n s - 1) =
      ∑' k : ℕ, (s ^ (k + 1) - 1) * F n k := by
    rw [critical_pgf_sub_one_eq h hs₀.le hsm.le, ← tsum_mul_left]
    apply tsum_congr
    intro k
    dsimp [F]
    ring
  rw [dist_comm, dist_eq_norm, heq, ← critical_pgf_geometric h hs₀.le hsm]
  rw [← hSn.tsum_sub hSg]
  have hdom : Summable (fun k : ℕ => B k * |F n k - G k|) :=
    (hs.mul_left (A + D)).of_nonneg_of_le (fun k => mul_nonneg (hB k) (abs_nonneg _))
      (fun k => by
        rw [mul_left_comm (A + D)]
        exact mul_le_mul_of_nonneg_left (hErr n k hn) (hB k))
  have hterm (k : ℕ) :
      ‖(s ^ (k + 1) - 1) * F n k - (s ^ (k + 1) - 1) * G k‖ ≤ B k * |F n k - G k| := by
    rw [← mul_sub, norm_mul]
    simp only [Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hw k) (abs_nonneg _)
  have hnorm := hdom.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  exact (norm_tsum_le_tsum_norm hnorm).trans_lt ((hnorm.tsum_le_tsum hterm hdom).trans_lt hnε)


/-- Critical lattice moment limits through order three, in the coefficient normalization. -/
theorem critical_low_tilted_moments {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (j : ℕ) (hj : j ≤ 3) :
    Tendsto (fun n : ℕ => (n : ℝ) / (n : ℝ) ^ j *
      tiltedMoment m Y (criticalParameter m Y) n j)
      atTop (𝓝 (2 * (j.factorial : ℝ) / 2 ^ j)) := by
  obtain ⟨t, ht, H, _, hformula⟩ := critical_scale h
  have Ht := (H.2 t t ht le_rfl le_rfl j hj).2.tendsto_at (show t ∈ Icc t t from ⟨le_rfl, le_rfl⟩)
  rw [mul_zero, hformula j] at Ht
  have Hs := Ht.const_mul (t / t ^ j)
  have hvalue : t / t ^ j * (4 / t ^ 2 * (j.factorial : ℝ) * (t / 2) ^ (j + 1)) =
      2 * (j.factorial : ℝ) / 2 ^ j := by
    rw [div_pow, pow_succ t, pow_succ (2 : ℝ)]
    have htj : t ^ j ≠ 0 := pow_ne_zero _ ht.ne'
    have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
    field_simp
    ring
  rw [hvalue] at Hs
  refine Hs.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnT : ⌊((n : ℝ) / t) * t⌋₊ = n := by rw [div_mul_cancel₀ _ ht.ne', Nat.floor_natCast]
  simp only [windowLatticeMoment, hnT, zero_div, add_zero]
  let N : ℝ := (n : ℝ) / t
  let w := tiltedMoment m Y (criticalParameter m Y) n j
  have hsum : (∑' k : ℕ, ((↑(k + 1 : ℕ) : ℝ) / N) ^ j *
      coeff m Y (criticalParameter m Y) n (k + 1)) = (N ^ j)⁻¹ * w := by
    rw [show w = tiltedMoment m Y (criticalParameter m Y) n j from rfl, tiltedMoment, ← tsum_mul_left]
    apply tsum_congr
    intro k
    rw [div_pow, div_eq_mul_inv]
    ring
  change (t / t ^ j) * (N * _) = _ * w
  rw [hsum]
  have hnj : (n : ℝ) ^ j ≠ 0 := pow_ne_zero _ hn'.ne'
  have htj : t ^ j ≠ 0 := pow_ne_zero _ ht.ne'
  dsimp only [N]
  rw [div_pow]
  field_simp

private theorem critical_tilted_mass_identity {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) (n : ℕ) :
    tiltedMoment m Y (criticalParameter m Y) n 0 = ((m : ℝ) - 1) *
      (pgf m Y (criticalParameter m Y) n m - 1 + survival m Y (criticalParameter m Y) n) := by
  have hp := critical_mem_Icc h
  have hs := (summable_pgf h hp.1 hp.2 (Nat.cast_nonneg m) le_rfl n).tsum_eq_zero_add
  change pgf m Y (criticalParameter m Y) n m = _ at hs
  rw [hs, survival]
  simp only [pow_zero, one_mul]
  have he : prob m Y (criticalParameter m Y) n 0 +
      (∑' k : ℕ, (m : ℝ) ^ (k + 1) * prob m Y (criticalParameter m Y) n (k + 1)) - 1 +
      (1 - prob m Y (criticalParameter m Y) n 0) =
      ∑' k : ℕ, (m : ℝ) ^ (k + 1) * prob m Y (criticalParameter m Y) n (k + 1) := by ring
  rw [he, ← tsum_mul_left]
  apply tsum_congr
  intro k
  simp only [pow_zero, one_mul, coeff, mul_assoc]

private theorem critical_survival_times_n {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    Tendsto (fun n : ℕ => (n : ℝ) * survival m Y (criticalParameter m Y) n) atTop (𝓝 0) := by
  have hi := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have H := (critical_survival_scaled h).mul hi
  rw [mul_zero] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  change (n : ℝ) ^ 2 * survival m Y (criticalParameter m Y) n * (n : ℝ)⁻¹ = _
  field_simp

/-- The excess PGF at the tilt is asymptotic to `2/((m-1)n)`. -/
theorem critical_tilted_mass_proof {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    (fun n : ℕ => pgf m Y (criticalParameter m Y) n m - 1) ~[atTop]
      fun n : ℕ => 2 / (((m : ℝ) - 1) * n) := by
  have hβ := sub_pos.mpr (one_lt_base h)
  have H := critical_low_tilted_moments h 0 (by decide)
  simp only [pow_zero, div_one, Nat.factorial_zero, Nat.cast_one, mul_one] at H
  have H' := (H.div_const ((m : ℝ) - 1)).sub (critical_survival_times_n h)
  rw [sub_zero] at H'
  have hl : Tendsto (fun n : ℕ => (n : ℝ) * (pgf m Y (criticalParameter m Y) n m - 1))
      atTop (𝓝 (2 / ((m : ℝ) - 1))) := by
    refine H'.congr (fun n => ?_)
    rw [critical_tilted_mass_identity h]
    field_simp
    ring
  simpa only [pow_one, div_div] using
    equiv_of_scaled_limit (j := 1) (by positivity : 2 / ((m : ℝ) - 1) ≠ 0)
      (by simpa only [pow_one] using hl)


private theorem critical_tiltedMoment_eq {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (n : ℕ) {j : ℕ} (hj : j ≤ 3) (hj0 : j ≠ 0) :
    tiltedMoment m Y (criticalParameter m Y) n j = ((m : ℝ) - 1) *
      ∑' k : ℕ, (k : ℝ) ^ j * (m : ℝ) ^ k * prob m Y (criticalParameter m Y) n k := by
  let a := fun k : ℕ => (k : ℝ) ^ j * (m : ℝ) ^ k * prob m Y (criticalParameter m Y) n k
  have hp := critical_mem_Icc h
  have ha : Summable a := summable_tilted_law_of_le_three h hp.1 hp.2 hj n
  change _ = ((m : ℝ) - 1) * ∑' k, a k
  rw [ha.tsum_eq_zero_add, show a 0 = 0 by simp [a, zero_pow hj0], zero_add, ← tsum_mul_left]
  apply tsum_congr
  intro k
  dsimp [a, coeff]
  ring

private theorem critical_cubic_moment_identity {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (n : ℕ) :
    let β : ℝ := (m : ℝ) - 1
    let W := tiltedMoment m Y (criticalParameter m Y) n
    P m Y (criticalParameter m Y) n = W 3 + (1 - 1 / β) * W 2 - W 1 / β := by
  let p := criticalParameter m Y
  let β : ℝ := (m : ℝ) - 1
  let a := fun (j k : ℕ) => (k : ℝ) ^ j * (m : ℝ) ^ k * prob m Y p n k
  let W := tiltedMoment m Y p n
  have hβ : 0 < β := sub_pos.mpr (one_lt_base h)
  have hp := critical_mem_Icc h
  have ha (j : ℕ) (hj : j ≤ 3) : Summable (a j) :=
    summable_tilted_law_of_le_three h hp.1 hp.2 hj n
  have hW (j : ℕ) (hj : j ≤ 3) (hj0 : j ≠ 0) : W j = β * ∑' k, a j k :=
    critical_tiltedMoment_eq h n hj hj0
  have hP : P m Y p n = β * (∑' k, a 3 k) + (β - 1) * (∑' k, a 2 k) - ∑' k, a 1 k := by
    calc
      _ = ∑' k, (β * a 3 k + (β - 1) * a 2 k - a 1 k) := by
        apply tsum_congr
        intro k
        dsimp [P, a, β]
        ring
      _ = _ := by
        have h₃ := (ha 3 (by decide)).mul_left β
        have h₂ := (ha 2 (by decide)).mul_left (β - 1)
        rw [(h₃.add h₂).tsum_sub (ha 1 (by decide)), h₃.tsum_add h₂, tsum_mul_left, tsum_mul_left]
  change _ = W 3 + (1 - 1 / β) * W 2 - W 1 / β
  rw [hP, hW 1 (by decide) (by decide), hW 2 (by decide) (by decide), hW 3 (by decide) (by decide)]
  field_simp

private theorem critical_tilted_positive_scaled {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (j : ℕ) (hj : j ≤ 2) :
    Tendsto (fun n : ℕ => tiltedMoment m Y (criticalParameter m Y) n (j + 1) / (n : ℝ) ^ j)
      atTop (𝓝 ((Nat.factorial (j + 1) : ℝ) / 2 ^ j)) := by
  have H := critical_low_tilted_moments h (j + 1) (by omega)
  rw [pow_succ (2 : ℝ), mul_comm (2 : ℝ), mul_div_mul_right _ _ (by norm_num : (2 : ℝ) ≠ 0)] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  change (n : ℝ) / (n : ℝ) ^ (j + 1) * _ = _
  rw [pow_succ, mul_comm ((n : ℝ) ^ j), div_mul_eq_mul_div₀, mul_div_mul_left _ _ hn'.ne']

/-- The manuscript's tilted moment formula for orders one through three. -/
theorem critical_positive_low_tilted_moments {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 3) :
    Tendsto
      (fun n : ℕ => (n : ℝ) ^ ((1 : ℤ) - j) *
        ∑' k : ℕ, (k : ℝ) ^ j * (m : ℝ) ^ k * prob m Y (criticalParameter m Y) n k)
      atTop (𝓝 ((j.factorial : ℝ) / (((m : ℝ) - 1) * 2 ^ (j - 1)))) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hβ := sub_pos.mpr (one_lt_base h)
  have H := (critical_tilted_positive_scaled h r (by omega)).div_const ((m : ℝ) - 1)
  rw [div_div, mul_comm ((2 : ℝ) ^ r)] at H
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [critical_tiltedMoment_eq h n (by omega : r.succ ≤ 3) (Nat.succ_ne_zero r)]
  rw [zpow_sub₀ hn'.ne', zpow_one, zpow_natCast, pow_succ]
  field_simp

private theorem critical_cubic_scaled {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    Tendsto (fun n : ℕ => P m Y (criticalParameter m Y) n / (n : ℝ) ^ 2) atTop
      (𝓝 (3 / 2 : ℝ)) := by
  let β : ℝ := (m : ℝ) - 1
  let W := fun n j => tiltedMoment m Y (criticalParameter m Y) n j
  have hβ : 0 < β := sub_pos.mpr (one_lt_base h)
  have hi := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₁ := ((critical_tilted_positive_scaled h 0 (by decide)).mul (hi.pow 2)).div_const β
  have h₂ := (((critical_tilted_positive_scaled h 1 (by decide)).mul hi)).const_mul (1 - 1 / β)
  have h₃ := critical_tilted_positive_scaled h 2 (by decide)
  have H := (h₃.add h₂).sub h₁
  have H' : Tendsto (fun n : ℕ => W n 3 / (n : ℝ) ^ 2 +
      (1 - 1 / β) * (W n 2 / (n : ℝ) ^ 1 * (n : ℝ)⁻¹) -
      (W n 1 / (n : ℝ) ^ 0 * ((n : ℝ)⁻¹) ^ 2) / β) atTop (𝓝 (3 / 2 : ℝ)) := by
    have hv : ((Nat.factorial (2 + 1) : ℝ) / (2 : ℝ) ^ 2) = 3 / 2 := by
      norm_num [Nat.factorial]
    simpa only [W, Function.comp_apply, hv, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_div, add_zero, sub_zero] using H
  refine H'.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [critical_cubic_moment_identity h]
  change W n 3 / (n : ℝ) ^ 2 + (1 - 1 / β) * (W n 2 / (n : ℝ) ^ 1 * (n : ℝ)⁻¹) -
      (W n 1 / (n : ℝ) ^ 0 * ((n : ℝ)⁻¹) ^ 2) / β =
      (W n 3 + (1 - 1 / β) * W n 2 - W n 1 / β) / (n : ℝ) ^ 2
  field_simp

/-- The critical product of PGF powers grows as `3n²/(2P_c)`. -/
theorem critical_tiltedPi_asymptotics {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    (fun n : ℕ => tiltedPi m Y (criticalParameter m Y) n) ~[atTop]
      fun n : ℕ => 3 * (n : ℝ) ^ 2 / (2 * cubicConstant m Y) := by
  have hPc := cubicConstant_pos h
  apply isEquivalent_of_tendsto_one
  have H := (critical_cubic_scaled h).div_const (3 / 2)
  rw [div_self (by norm_num : (3 / 2 : ℝ) ≠ 0)] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Pi.div_apply, P_critical_eq_cubicConstant_mul_tiltedPi h]
  field_simp


end DerridaRetaux
