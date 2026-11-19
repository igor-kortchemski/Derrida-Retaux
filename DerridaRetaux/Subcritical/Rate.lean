module

public import DerridaRetaux.Subcritical.DualScalar
public import DerridaRetaux.Subcritical.RadiusLower
public import DerridaRetaux.Subcritical.HeavyTailExample

/-! # Trapping, escape and the subcritical rate -/

@[expose] public section

open scoped ENNReal Topology
open Filter Set MeasureTheory

namespace DerridaRetaux

private theorem iterated_finite_at {m : ℕ} {μ : PMF ℕ} {s : ℝ} {n : ℕ} (hs : 1 ≤ s)
    (hfin : extPGF (iteratedLaw m μ n) (ENNReal.ofReal s) ≠ ∞) (j : ℕ) :
    extPGF (iteratedLaw m μ (n + j)) (ENNReal.ofReal s) ≠ ∞ := by
  induction j with
  | zero => simpa using hfin
  | succ j =>
    exact ne_top_of_le_ne_top (ENNReal.pow_ne_top ‹_›)
      (extPGF_iterated_le m μ (ENNReal.one_le_ofReal.mpr hs) (n + j))

/-- Trapping and escape, part (i). The contraction factor at the trapping generation
works at every later generation. -/
theorem trap_from_one_generation {m : ℕ} (hm : 1 ≤ m) (μ : PMF ℕ) {s : ℝ}
    (hs : 1 < s) (n₀ : ℕ) (hfin : extPGF (iteratedLaw m μ n₀) (ENNReal.ofReal s) ≠ ∞)
    (htrap : (m : ℝ) / s * realPGF (iteratedLaw m μ n₀) s ^ (m - 1) < 1) :
    ∀ j : ℕ, realPGF (iteratedLaw m μ (n₀ + j)) s - 1 ≤
      ((m : ℝ) / s * realPGF (iteratedLaw m μ n₀) s ^ (m - 1)) ^ j *
        (realPGF (iteratedLaw m μ n₀) s - 1) := by
  let G := fun n => realPGF (iteratedLaw m μ n) s
  let q := (m : ℝ) / s * G n₀ ^ (m - 1)
  have hG (j : ℕ) : 1 ≤ G (n₀ + j) :=
    one_le_realPGF_at hs.le
      (summable_realPGF _ (by linarith) (iterated_finite_at hs.le hfin j))
  have hG₀ : 1 ≤ G n₀ := by simpa using hG 0
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have h (j : ℕ) : G (n₀ + j) - 1 ≤ q ^ j * (G n₀ - 1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hle : G (n₀ + j) ≤ G n₀ := by
        have hpow := pow_le_one₀ hq htrap.le (n := j)
        linarith only [ih, mul_le_of_le_one_left (sub_nonneg.mpr hG₀) hpow]
      have hfactor : (m : ℝ) / s * G (n₀ + j) ^ (m - 1) ≤ q := by
        dsimp [q]
        gcongr
        exact zero_le_one.trans (hG j)
      calc
        _ ≤ ((m : ℝ) / s * G (n₀ + j) ^ (m - 1)) * (G (n₀ + j) - 1) := by
          simp only [G, Nat.add_succ, iteratedLaw_succ]
          exact realPGF_step_excess_le hm _ hs.le (iterated_finite_at hs.le hfin j)
        _ ≤ q * (q ^ j * (G n₀ - 1)) :=
          (mul_le_mul_of_nonneg_right hfactor (sub_nonneg.mpr (hG j))).trans
            (mul_le_mul_of_nonneg_left ih hq)
        _ = _ := by rw [pow_succ']; ring
  exact h

private theorem dual_argument_gt_one {m : ℕ} (hm : 2 ≤ m) {a N : ℝ}
    (ha : 0 < a) (hN : 0 < N) : 1 < dualArgument m a N := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have he := Real.one_lt_exp_iff.mpr (div_pos ha hN)
  unfold dualArgument
  nlinarith

private theorem quadratic_pow_lower {v : ℝ} (hv : 0 ≤ v) (m : ℕ) :
    1 + (m : ℝ) * v + (m : ℝ) * ((m : ℝ) - 1) / 2 * v ^ 2 ≤ (1 + v) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 + v by positivity)
    have hc : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hm))
    refine le_trans ?_ h
    nlinarith only [mul_nonneg hc (pow_nonneg hv 3)]

/-- The generating-function excess at the moving subcritical argument. -/
noncomputable def dualExcess (m : ℕ) (Y : PMF ℕ) (a N : ℝ) (n : ℕ) : ℝ :=
  pgf m Y (dualParameter m Y N) n (dualArgument m a N) - 1

private theorem dual_excess_nonneg {m : ℕ} {Y : PMF ℕ} {a N : ℝ}
    (hs : 1 ≤ dualArgument m a N) {n : ℕ}
    (hf : extPGF (law m Y (dualParameter m Y N) n)
      (ENNReal.ofReal (dualArgument m a N)) ≠ ∞) :
    0 ≤ dualExcess m Y a N n :=
  sub_nonneg.mpr (one_le_realPGF_at hs
    (summable_realPGF _ (zero_le_one.trans hs) hf))

/-- The escape drift bound applies at every sufficiently late generation and every
value of the excess. -/
theorem escape_drift_all_future_generations {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    {s₀ a t_b : ℝ} (hs₀ : (m : ℝ) < s₀)
    (hY : Summable fun k : ℕ => s₀ ^ k * (Y k).toReal) (ha : 0 < a) (ht_b : 0 < t_b) :
    ∃ C > 0, ∀ᶠ N : ℝ in atTop, ∀ n : ℕ, t_b * N ≤ n →
      dualExcess m Y a N (n + 1) - dualExcess m Y a N n ≥
        -(a / N) * dualExcess m Y a N n +
          ((m : ℝ) - 1) / 4 * dualExcess m Y a N n ^ 2 - C / N ^ 2 := by
  obtain ⟨_, C, _, _, hC, _, _, hb⟩ := subcritical_all_generation_bounds h hs₀ hY
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast h.two_le
  refine ⟨(m : ℝ) * C / t_b ^ 2, by positivity, ?_⟩
  filter_upwards [dual_parameter_eventually h, dual_eventually_finite h hs₀ hY (a := a),
    eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2 * a)] with N hp hf hN hNa
  intro n hn
  let s := dualArgument m a N
  let v := dualExcess m Y a N n
  let w := dualExcess m Y a N (n + 1)
  let z := prob m Y (dualParameter m Y N) n 0
  have hs : 1 < s := dual_argument_gt_one h.two_le ha hN
  have hv : 0 ≤ v := dual_excess_nonneg hs.le (hf n)
  have hz₀ : 0 ≤ z := ENNReal.toReal_nonneg
  have hz₁ : z ≤ 1 := mass_toReal_le_one _ 0
  have hq := (hb n _ hp.1.le hp.2.le).2.1
  change 1 - z ≤ C / ((n : ℝ) + 1) ^ 2 at hq
  have hq' : 1 - z ^ m ≤ (m : ℝ) * C / t_b ^ 2 / N ^ 2 := by
    have hpow := one_add_mul_sub_le_pow (show -1 ≤ z by linarith) m
    have hc : C / ((n : ℝ) + 1) ^ 2 ≤ C / (t_b * N) ^ 2 := by
      gcongr
      linarith
    calc
      _ ≤ (m : ℝ) * (1 - z) := by linarith only [hpow]
      _ ≤ (m : ℝ) * (C / (t_b * N) ^ 2) :=
        mul_le_mul_of_nonneg_left (hq.trans hc) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  have hzpow : 0 ≤ 1 - z ^ m :=
    sub_nonneg.mpr (pow_le_one₀ hz₀ hz₁)
  have hrec := pgf_law_recurrence m Y (dualParameter m Y N) n
    (zero_lt_one.trans hs) (hf n)
  have hrec' : s * (w + 1) = (1 + v) ^ m + (s - 1) * z ^ m := by
    simpa only [s, v, w, z, dualExcess, sub_add_cancel, add_sub_cancel, add_sub_assoc,
      add_comm 1] using hrec
  have hpw := quadratic_pow_lower hv m
  have hmul : (m : ℝ) / s = Real.exp (-(a / N)) := by
    dsimp [s, dualArgument]
    rw [Real.exp_neg]
    field_simp
  have hlin : -(a / N) ≤ (m : ℝ) / s - 1 := by
    rw [hmul]
    linarith only [Real.one_sub_le_exp_neg (a / N)]
  have hhalf : 1 / 2 ≤ (m : ℝ) / s := by
    rw [hmul]
    have hdiv : a / N ≤ 1 / 2 := (div_le_iff₀ hN).mpr (by linarith)
    linarith only [hdiv, Real.one_sub_le_exp_neg (a / N)]
  have hquad : ((m : ℝ) - 1) / 4 ≤ (m : ℝ) / s * ((m : ℝ) - 1) / 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hhalf (show 0 ≤ (m : ℝ) - 1 by linarith)]
  have hdrift : w - v ≥ ((m : ℝ) / s - 1) * v +
      (m : ℝ) / s * ((m : ℝ) - 1) / 2 * v ^ 2 - (1 - z ^ m) := by
    have h' : (m : ℝ) / s * v + (m : ℝ) / s * ((m : ℝ) - 1) / 2 * v ^ 2 -
        (1 - z ^ m) ≤ w := by
      apply (mul_le_mul_iff_right₀ (zero_lt_one.trans hs)).mp
      have hcancel : s * ((m : ℝ) / s) = m := by field_simp
      rw [mul_sub, mul_add, ← mul_assoc, hcancel]
      have heq : s * ((m : ℝ) / s * ((m : ℝ) - 1) / 2 * v ^ 2) =
          (m : ℝ) * ((m : ℝ) - 1) / 2 * v ^ 2 := by
        field_simp
      rw [heq]
      have hnonneg := mul_nonneg (sub_nonneg.mpr hs.le) hzpow
      nlinarith only [hrec', hpw, hnonneg, hzpow]
    linarith only [h']
  exact le_trans (sub_le_sub (add_le_add (mul_le_mul_of_nonneg_right hlin hv)
    (mul_le_mul_of_nonneg_right hquad (sq_nonneg v))) hq') hdrift

private theorem linear_growth_unbounded {v : ℕ → ℝ} {n : ℕ} {D c : ℝ}
    (hc : 0 < c) (hn : D ≤ v n)
    (hstep : ∀ j ≥ n, D ≤ v j → v j + c ≤ v (j + 1)) :
    ∀ B : ℝ, ∃ j, B < v j := by
  have hgrow (j : ℕ) : v n + j * c ≤ v (n + j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hDj : D ≤ v (n + j) := by
        linarith only [hn, ih, mul_nonneg (Nat.cast_nonneg j) hc.le]
      have hj := hstep (n + j) (Nat.le_add_right _ _) hDj
      change v n + ((j + 1 : ℕ) : ℝ) * c ≤ v (n + j + 1)
      rw [Nat.cast_succ]
      linarith only [ih, hj]
  intro B
  obtain ⟨j, hj⟩ := exists_nat_gt ((B - v n) / c)
  have hlt : B < v n + (j : ℝ) * c := by linarith only [(div_lt_iff₀ hc).mp hj]
  exact ⟨n + j, hlt.trans_le (hgrow j)⟩

/-- Trapping and escape, part (ii). Once a sufficiently late generation crosses
the threshold, the supremum of the extended PGFs is infinite. -/
theorem persistent_threshold_unbounded {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    {s₀ a t_b : ℝ} (hs₀ : (m : ℝ) < s₀)
    (hY : Summable fun k : ℕ => s₀ ^ k * (Y k).toReal) (ha : 0 < a) (ht_b : 0 < t_b) :
    ∃ D > 0, ∀ᶠ N : ℝ in atTop, ∀ n : ℕ, t_b * N ≤ n →
      D / N ≤ dualExcess m Y a N n →
      (⨆ j : ℕ, extPGF (law m Y (dualParameter m Y N) j)
        (ENNReal.ofReal (dualArgument m a N))) = ∞ := by
  obtain ⟨C, hC, hd⟩ := escape_drift_all_future_generations h hs₀ hY ha ht_b
  let b := ((m : ℝ) - 1) / 8
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast h.two_le
  have hb : 0 < b := by dsimp [b]; linarith
  let D := max 1 ((a + C) / b)
  have hD₁ : 1 ≤ D := le_max_left _ _
  have hD : 0 < D := zero_lt_one.trans_le hD₁
  have hDb : a + C ≤ b * D := by
    simpa [mul_comm] using (div_le_iff₀ hb).mp (le_max_right 1 ((a + C) / b))
  refine ⟨D, hD, ?_⟩
  filter_upwards [hd, dual_eventually_finite h hs₀ hY (a := a),
    eventually_gt_atTop (0 : ℝ)] with N hstep hfin hN
  intro n hn hvn
  let v := dualExcess m Y a N
  let c := b * (D / N) ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hg (j : ℕ) (hj : n ≤ j) (hvj : D / N ≤ v j) : v j + c ≤ v (j + 1) := by
    have ht : t_b * N ≤ (j : ℝ) := hn.trans (by exact_mod_cast hj)
    have hdj := hstep j ht
    change v (j + 1) - v j ≥ _ at hdj
    rw [show ((m : ℝ) - 1) / 4 = 2 * b by dsimp [b]; ring] at hdj
    change v (j + 1) - v j ≥ -(a / N) * v j + 2 * b * v j ^ 2 - C / N ^ 2 at hdj
    have hNv : D ≤ N * v j := by
      simpa [mul_comm] using (div_le_iff₀ hN).mp hvj
    have h1 : 1 ≤ N * v j := hD₁.trans hNv
    have h2 : a + C ≤ b * (N * v j) :=
      hDb.trans (mul_le_mul_of_nonneg_left hNv hb.le)
    have h3 : a * (N * v j) + C ≤ b * (N * v j) ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_right h2 (zero_le_one.trans h1),
        mul_le_mul_of_nonneg_left h1 hC.le]
    have herror : (a / N) * v j + C / N ^ 2 ≤ b * v j ^ 2 := by
      apply (mul_le_mul_iff_right₀ (pow_pos hN 2)).mp
      convert h3 using 1 <;> field_simp
    have hsq : c ≤ b * v j ^ 2 := by
      dsimp [c]
      gcongr
    linarith only [hdj, herror, hsq]
  by_contra htop
  let B := ⨆ j : ℕ, extPGF (law m Y (dualParameter m Y N) j)
    (ENNReal.ofReal (dualArgument m a N))
  obtain ⟨j, hj⟩ := linear_growth_unbounded hc hvn hg B.toReal
  have hle := ENNReal.toReal_mono htop (le_iSup (fun j : ℕ =>
    extPGF (law m Y (dualParameter m Y N) j) (ENNReal.ofReal (dualArgument m a N))) j)
  rw [extPGF_toReal _ (by unfold dualArgument; positivity) (hfin j)] at hle
  have hle' : v j + 1 ≤ B.toReal := by
    change pgf m Y (dualParameter m Y N) j (dualArgument m a N) - 1 + 1 ≤ B.toReal
    rw [sub_add_cancel]
    exact hle
  exact (not_le_of_gt hj) (by linarith only [hle'])

private theorem trap_mem_boundedMomentArguments {m : ℕ} (hm : 1 ≤ m) (μ : PMF ℕ)
    {s : ℝ} (hs : 1 < s) (n : ℕ)
    (hfin : ∀ j, extPGF (iteratedLaw m μ j) (ENNReal.ofReal s) ≠ ∞)
    (htrap : (m : ℝ) / s * realPGF (iteratedLaw m μ n) s ^ (m - 1) < 1) :
    ENNReal.ofReal s ∈ boundedMomentArguments m μ := by
  classical
  let G := fun j => realPGF (iteratedLaw m μ j) s
  let q := (m : ℝ) / s * G n ^ (m - 1)
  have hG (j : ℕ) : 1 ≤ G j := one_le_realPGF_at hs.le
    (summable_realPGF _ (by linarith) (hfin j))
  let E := fun j => extPGF (iteratedLaw m μ j) (ENNReal.ofReal s)
  refine ⟨ENNReal.one_le_ofReal.mpr hs.le, (Finset.range (n + 1)).sup E,
    Finset.sup_lt_iff (by simp) |>.mpr (fun j _ => lt_top_iff_ne_top.mpr (hfin j)) |>.ne, ?_⟩
  intro j
  by_cases hj : j ≤ n
  · exact Finset.le_sup (f := E) (Finset.mem_range_succ_iff.mpr hj)
  · have hnj : n ≤ j := by omega
    have hbound := trap_from_one_generation hm μ hs n (hfin n) htrap (j - n)
    change G (n + (j - n)) - 1 ≤ q ^ (j - n) * (G n - 1) at hbound
    rw [Nat.add_sub_of_le hnj] at hbound
    have hq : 0 ≤ q :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg m) (by linarith))
        (pow_nonneg (zero_le_one.trans (hG n)) _)
    have hle : G j ≤ G n := by
      linarith only [hbound, mul_le_of_le_one_left (sub_nonneg.mpr (hG n))
        (pow_le_one₀ hq htrap.le (n := j - n))]
    refine le_trans ?_ (Finset.le_sup (f := E) (Finset.mem_range_succ_iff.mpr le_rfl))
    have hj' : (E j).toReal ≤ (E n).toReal := by
      simpa only [E, extPGF_toReal _ (zero_le_one.trans hs.le) (hfin _)] using hle
    exact (ENNReal.toReal_le_toReal (hfin j) (hfin n)).mp hj'

private theorem exists_large_atom {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y) :
    ∃ k : ℕ, 0 < k ∧ 2 ≤ (m - 1) * k ∧ 0 < (Y k).toReal := by
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from by have := h.two_le; omega)
  have hsum : 0 < ∑' k, criticalWeight m Y k := by
    have hpc := h.criticalParameter_lt_one
    change 1 / (1 + ∑' k, criticalWeight m Y k) < 1 at hpc
    have hden : 0 < 1 + ∑' k, criticalWeight m Y k := by
      have hp := criticalParameter_pos h
      change 0 < 1 / (1 + ∑' k, criticalWeight m Y k) at hp
      exact (div_pos_iff.mp hp).resolve_right (by norm_num) |>.2
    linarith only [(div_lt_iff₀ hden).mp hpc]
  have hex : ∃ k, 0 < criticalWeight m Y k := by
    by_contra! hz
    exact (not_lt_of_ge (tsum_nonpos hz)) hsum
  obtain ⟨k, hk⟩ := hex
  have hk₀ : 0 < k := by
    by_contra! hzero
    have : k = 0 := by omega
    subst k
    simp [h.apply_zero] at hk
  have hmass : 0 < (Y k).toReal := by
    by_contra! hz
    have hz' := le_antisymm hz ENNReal.toReal_nonneg
    simp [criticalWeight, hz'] at hk
  have hβk : 1 < ((m : ℝ) - 1) * k := by
    by_contra! hz
    unfold criticalWeight at hk
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) (by positivity)) hmass.le)) hk
  have hnat : 1 < (m - 1) * k := by
    exact_mod_cast (show (1 : ℝ) < (((m - 1) * k : ℕ) : ℝ) by
      simpa only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ m by exact_mod_cast hm), Nat.cast_one]
        using hβk)
  exact ⟨k, hk₀, by omega, hmass⟩

private theorem momentRadius_le_of_initial_above {m : ℕ} (hm : 2 ≤ m)
    (μ : PMF ℕ) {x : ℝ} (hx : 1 < x)
    (hG : ENNReal.ofReal x < extPGF μ (ENNReal.ofReal (x ^ (m - 1)))) :
    momentRadius m μ ≤ ENNReal.ofReal (x ^ (m - 1)) := by
  let s := x ^ (m - 1)
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hs : 1 ≤ s := one_le_pow₀ hx.le
  by_contra! hR
  obtain ⟨_, B, hB, hbound⟩ :=
    bounded_argument_below_momentRadius (ENNReal.one_le_ofReal.mpr hs) hR
  have hf (n : ℕ) := ne_top_of_le_ne_top hB (hbound n)
  let u : ℕ → ℝ := fun n => realPGF (iteratedLaw m μ n) s / x
  have hu : 1 < u 0 := by
    apply (lt_div_iff₀ hx₀).mpr
    have he := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (hf 0)).mpr
      (show ENNReal.ofReal x < extPGF (iteratedLaw m μ 0) (ENNReal.ofReal s) by simpa using hG)
    rw [extPGF_toReal _ (zero_le_one.trans hs) (hf 0), ENNReal.toReal_ofReal hx₀.le] at he
    simpa using he
  have hpow (n : ℕ) : u n ^ m ≤ u (n + 1) := by
    have h := ENNReal.toReal_mono (hf (n + 1)) (extPGF_iterated_lower m μ
      (ENNReal.ofReal_ne_zero_iff.mpr (zero_lt_one.trans_le hs))
      (ENNReal.one_le_ofReal.mpr hs) ENNReal.ofReal_ne_top n)
    rw [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofReal (zero_le_one.trans hs),
      extPGF_toReal _ (zero_le_one.trans hs) (hf n),
      extPGF_toReal _ (zero_le_one.trans hs) (hf (n + 1))] at h
    dsimp [u]
    rw [div_pow, show x ^ m = s * x by
      rw [show m = (m - 1) + 1 by omega, pow_succ]]
    rwa [← div_div, div_le_div_iff_of_pos_right hx₀]
  let c := u 0 - 1
  have hc : 0 < c := sub_pos.mpr hu
  have hg (j : ℕ) (_ : 0 ≤ j) (hj : u 0 ≤ u j) : u j + c ≤ u (j + 1) := by
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have h0 : 0 ≤ u j - 1 := by linarith only [hu, hj]
    have h := one_add_mul_sub_le_pow (show -1 ≤ u j by linarith only [h0]) m
    nlinarith only [h, hpow j, hj, mul_nonneg (sub_nonneg.mpr hm') h0]
  obtain ⟨j, hj⟩ := linear_growth_unbounded hc (le_refl (u 0)) hg (B.toReal / x)
  apply (not_le_of_gt hj)
  apply div_le_div_of_nonneg_right _ hx₀.le
  have he := ENNReal.toReal_mono hB (hbound j)
  rwa [extPGF_toReal _ (zero_le_one.trans hs) (hf j)] at he

/-- Every nondegenerate subcritical mixture has finite radius and nonzero survival. -/
theorem finite_radius_positive_survival {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    {p : ℝ} (hp : 0 < p) (hpc : p < criticalParameter m Y) :
    momentRadius m (initLaw Y p) ≠ ∞ ∧
      ∀ n, 0 < survival m Y p n ∧ survival m Y p n ≤ mean m Y p n := by
  have hp₁ : p ≤ 1 := (hpc.trans h.criticalParameter_lt_one).le
  refine ⟨?_, fun n => ⟨survival_pos m Y hp hp₁ h.apply_zero h.two_le n, ?_⟩⟩
  · obtain ⟨k, hk, hpow, hmass⟩ := exists_large_atom h
    let c := (initLaw Y p k).toReal
    have hc : 0 < c := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      dsimp [c]
      rw [initLaw_toReal_apply_succ Y hp.le hp₁]
      exact mul_pos hp hmass
    let x := 1 + c⁻¹
    have hx : 1 < x := lt_add_of_pos_right _ (inv_pos.mpr hc)
    have hcx : 1 < c * x := by
      dsimp [x]
      rw [mul_add, mul_one, mul_inv_cancel₀ hc.ne']
      linarith
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top (momentRadius_le_of_initial_above h.two_le _ hx ?_)
    have hterm : x < c * (x ^ (m - 1)) ^ k := by
      rw [← pow_mul]
      calc
        x < c * x * x := by simpa using mul_lt_mul_of_pos_right hcx (zero_lt_one.trans hx)
        _ = c * x ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx.le hpow) hc.le
    have he := (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < c * (x ^ (m - 1)) ^ k)).mpr hterm
    refine he.trans_le ?_
    rw [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
      ENNReal.ofReal_pow (by positivity)]
    unfold extPGF
    exact ENNReal.le_tsum (f := fun j : ℕ => initLaw Y p j * ENNReal.ofReal (x ^ (m - 1)) ^ j) k
  · have hm : 1 ≤ m := by have := h.two_le; omega
    have hs := summable_mean_iteratedLaw hm _ (summable_first_initLaw h hp.le hp₁) n
    simpa only [realSurvival_eq_one_sub, survival, prob, mean, law, iteratedLaw,
      pmfMean, pmfMeanTerm] using realSurvival_le_pmfMean hs

/-- The candidate subcritical rate, expressed through the uniform moment radius. -/
noncomputable def subcriticalDecayRate (m : ℕ) (Y : PMF ℕ) (p : ℝ) : ℝ :=
  Real.log ((momentRadius m (initLaw Y p)).toReal / (m : ℝ))

private theorem dual_test_log {m : ℕ} (hm : 2 ≤ m) (a N : ℝ) :
    Real.log (dualArgument m a N / (m : ℝ)) = a / N := by
  have hm₀ : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  unfold dualArgument
  rw [mul_div_cancel_left₀ _ hm₀, Real.log_exp]

private theorem subcritical_radius_toReal_ge_m {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    {p : ℝ} (hp : 0 < p) (hpc : p < criticalParameter m Y) :
    (m : ℝ) ≤ (momentRadius m (initLaw Y p)).toReal := by
  have hp₁ := (hpc.trans h.criticalParameter_lt_one).le
  have hR := (finite_radius_positive_survival h hp hpc).1
  simpa using ENNReal.toReal_mono hR
    (momentRadius_ge_m h.two_le _ (summable_first_initLaw h hp.le hp₁)
      (iteratedDefect_initLaw_neg h hp.le hp₁ hpc))

/-- Subthreshold tilts lie at or below the uniform moment radius at large scales. -/
theorem trap_places_radius_above_test_point {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    {s₀ a : ℝ} (hs₀ : (m : ℝ) < s₀)
    (hY : Summable fun k : ℕ => s₀ ^ k * (Y k).toReal)
    (ha : 0 < a) (haκ : a < 2 * kappa m Y) :
    ∀ᶠ N : ℝ in atTop,
      ENNReal.ofReal (dualArgument m a N) ≤ momentRadius m (initLaw Y (dualParameter m Y N)) := by
  obtain ⟨hdom, hlim⟩ := dual_reference_no_pole (kappa_pos h) haκ.le
  obtain ⟨T, hT, hV⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((hlim haκ).eventually (gt_mem_nhds (show 0 < a / 2 by positivity)))).exists
  have hT' : T ∈ dualTimeDomain (kappa m Y) a := by rwa [hdom]
  have hclose := ((dual_scalar_locally_uniform h hs₀ hY ha).tendsto_at hT').eventually
    (gt_mem_nhds (show dualReference (kappa m Y) a T < a by linarith))
  filter_upwards [hclose, dual_eventually_finite h hs₀ hY (a := a),
    eventually_gt_atTop (0 : ℝ)] with N hsmall hf hN
  let n := ⌊N * T⌋₊
  let s := dualArgument m a N
  let μ := initLaw Y (dualParameter m Y N)
  let G := realPGF (iteratedLaw m μ n) s
  have hs : 1 < s := dual_argument_gt_one h.two_le ha hN
  have hG : 1 ≤ G := one_le_realPGF_at hs.le
    (summable_realPGF _ (zero_le_one.trans hs.le) (hf n))
  have hm : 1 ≤ m := by have := h.two_le; omega
  have hβ : (0 : ℝ) ≤ (m : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hm)
  have hv : ((m : ℝ) - 1) * (G - 1) < a / N := by
    apply (lt_div_iff₀ hN).mpr
    change ((m : ℝ) - 1) * N * (G - 1) < a at hsmall
    linarith only [hsmall]
  have hlog : ((m : ℝ) - 1) * Real.log G < a / N :=
    (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hG)) hβ).trans_lt hv
  have hpow : G ^ (m - 1) < Real.exp (a / N) := by
    rw [← Real.exp_log (zero_lt_one.trans_le hG), ← Real.exp_nat_mul, Real.exp_lt_exp, Nat.cast_sub hm, Nat.cast_one]
    exact hlog
  apply le_sSup (trap_mem_boundedMomentArguments hm μ hs n hf ?_)
  change (m : ℝ) / s * G ^ (m - 1) < 1
  have hms : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hs_eq : (m : ℝ) / s * Real.exp (a / N) = 1 := by
    dsimp [s, dualArgument]
    field_simp
  rw [← hs_eq]
  exact mul_lt_mul_of_pos_left hpow (div_pos hms (zero_lt_one.trans hs))

/-- Above the dual threshold the test point bounds the moment radius from above. -/
theorem escape_places_radius_below_test_point {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    {s₀ a : ℝ} (hs₀ : (m : ℝ) < s₀)
    (hY : Summable fun k : ℕ => s₀ ^ k * (Y k).toReal)
    (haκ : 2 * kappa m Y < a) :
    ∀ᶠ N : ℝ in atTop,
      momentRadius m (initLaw Y (dualParameter m Y N)) ≤ ENNReal.ofReal (dualArgument m a N) := by
  have hκ := kappa_pos h
  have ha : 0 < a := by linarith
  obtain ⟨T₀, hT₀, _, hdom, hlim⟩ := dual_reference_pole hκ haκ
  let t_b := T₀ / 2
  have ht_b : 0 < t_b := by dsimp [t_b]; positivity
  obtain ⟨D, hD, hescape⟩ := persistent_threshold_unbounded h hs₀ hY ha ht_b
  have hnear : ∀ᶠ t in 𝓝[<] T₀, t ∈ Ioo t_b T₀ :=
    Ioo_mem_nhdsLT_of_mem ⟨by dsimp [t_b]; linarith, le_rfl⟩
  obtain ⟨T, hT, hV⟩ := (hnear.and
    (hlim.eventually (eventually_gt_atTop (((m : ℝ) - 1) * D)))).exists
  have hTpos : 0 < T := ht_b.trans hT.1
  have hTdom : T ∈ dualTimeDomain (kappa m Y) a := by
    rw [hdom]
    exact ⟨hTpos, hT.2⟩
  have hlarge := ((dual_scalar_locally_uniform h hs₀ hY ha).tendsto_at hTdom).eventually
    (lt_mem_nhds hV)
  have hfloor : Tendsto (fun N : ℝ => (⌊N * T⌋₊ : ℝ) / N) atTop (𝓝 T) := by
    simpa only [mul_comm] using tendsto_nat_floor_mul_div_atTop (R := ℝ) hTpos.le
  filter_upwards [hescape, hlarge, hfloor.eventually (lt_mem_nhds hT.1),
    eventually_gt_atTop (0 : ℝ)] with N he hv ht hN
  let n := ⌊N * T⌋₊
  have ht' : t_b * N ≤ (n : ℝ) := ((lt_div_iff₀ hN).mp ht).le
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast h.two_le
  have hβ : 0 < (m : ℝ) - 1 := by linarith
  have hv' : D / N ≤ dualExcess m Y a N n := by
    apply (div_le_iff₀ hN).mpr
    have hv₁ : ((m : ℝ) - 1) * D <
        ((m : ℝ) - 1) * (dualExcess m Y a N n * N) := by
      change ((m : ℝ) - 1) * D < ((m : ℝ) - 1) * N * dualExcess m Y a N n at hv
      simpa only [mul_assoc, mul_comm N (dualExcess m Y a N n)] using hv
    exact ((mul_lt_mul_iff_right₀ hβ).mp hv₁).le
  have htop := he n ht' hv'
  by_contra! hR
  have hs := dual_argument_gt_one h.two_le ha hN
  obtain ⟨_, B, hB, hbound⟩ :=
    bounded_argument_below_momentRadius (ENNReal.one_le_ofReal.mpr hs.le) hR
  have hle : (⨆ j : ℕ, extPGF (law m Y (dualParameter m Y N) j)
      (ENNReal.ofReal (dualArgument m a N))) ≤ B := iSup_le hbound
  rw [htop] at hle
  exact hB (top_le_iff.mp hle)

private theorem scaled_subcritical_rate {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    {s₀ : ℝ} (hs₀ : (m : ℝ) < s₀)
    (hY : Summable fun k : ℕ => s₀ ^ k * (Y k).toReal) :
    Tendsto (fun N : ℝ => N * subcriticalDecayRate m Y (dualParameter m Y N))
      atTop (𝓝 (2 * kappa m Y)) := by
  have hκ := kappa_pos h
  have h_m : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by have := h.two_le; omega)
  let R := fun p => momentRadius m (initLaw Y p)
  let r := subcriticalDecayRate m Y
  have hlog₁ (a : ℝ) (ha : 0 < a) (haκ : a < 2 * kappa m Y) :
      ∀ᶠ N : ℝ in atTop, a ≤ N * r (dualParameter m Y N) := by
    filter_upwards [trap_places_radius_above_test_point h hs₀ hY ha haκ,
      dual_parameter_eventually h, eventually_gt_atTop (0 : ℝ)] with N hR hp hN
    have hfin := (finite_radius_positive_survival h hp.1 hp.2).1
    have hs := dual_argument_gt_one h.two_le ha hN
    have hsR : dualArgument m a N ≤ (R (dualParameter m Y N)).toReal := by
      simpa only [ENNReal.toReal_ofReal (zero_le_one.trans hs.le)] using ENNReal.toReal_mono hfin hR
    have he := Real.log_le_log (div_pos (zero_lt_one.trans hs) h_m)
      (div_le_div_of_nonneg_right hsR h_m.le)
    rw [dual_test_log h.two_le] at he
    change a / N ≤ r (dualParameter m Y N) at he
    simpa only [mul_comm N] using (div_le_iff₀ hN).mp he
  have hlog₂ (a : ℝ) (haκ : 2 * kappa m Y < a) :
      ∀ᶠ N : ℝ in atTop, N * r (dualParameter m Y N) ≤ a := by
    filter_upwards [escape_places_radius_below_test_point h hs₀ hY haκ,
      dual_parameter_eventually h, eventually_gt_atTop (0 : ℝ)] with N hR hp hN
    have hs : 1 < dualArgument m a N := dual_argument_gt_one h.two_le (by linarith) hN
    have hsR : (R (dualParameter m Y N)).toReal ≤ dualArgument m a N := by
      simpa only [ENNReal.toReal_ofReal (zero_le_one.trans hs.le)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hR
    have hRpos := h_m.trans_le (subcritical_radius_toReal_ge_m h hp.1 hp.2)
    have he := Real.log_le_log (div_pos hRpos h_m) (div_le_div_of_nonneg_right hsR h_m.le)
    rw [dual_test_log h.two_le] at he
    change r (dualParameter m Y N) ≤ a / N at he
    simpa only [mul_comm N] using (le_div_iff₀ hN).mp he
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨a, ha, haκ⟩ := exists_between (show max b 0 < 2 * kappa m Y by
      exact max_lt hb (by linarith))
    exact (hlog₁ a ((le_max_right b 0).trans_lt ha) haκ).mono fun N hN =>
      ((le_max_left b 0).trans_lt ha).trans_le hN
  · intro b hb
    obtain ⟨a, haκ, hab⟩ := exists_between hb
    exact (hlog₂ a haκ).mono fun N hN => hN.trans_lt hab

/-- The full one-sided limit in the parameter, obtained from the real-scale limit. -/
theorem dual_constant_left_limit {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    {s₀ : ℝ} (hs₀ : (m : ℝ) < s₀)
    (hY : Summable fun k : ℕ => s₀ ^ k * (Y k).toReal) :
    Tendsto (fun p => subcriticalDecayRate m Y p / Real.sqrt (criticalParameter m Y - p))
      (𝓝[<] criticalParameter m Y) (𝓝 (2 * kappa m Y)) := by
  let pc := criticalParameter m Y
  let N : ℝ → ℝ := fun p => (Real.sqrt (pc - p))⁻¹
  have hside : ∀ᶠ p in 𝓝[<] pc, p < pc := self_mem_nhdsWithin
  have hshift : Tendsto (fun p => pc - p) (𝓝[<] pc) (𝓝 0) := by
    have ht : Tendsto (fun p : ℝ => p) (𝓝[<] pc) (𝓝 pc) := nhdsWithin_le_nhds
    simpa only [sub_self] using ht.const_sub pc
  have hsqrt : Tendsto (fun p => Real.sqrt (pc - p)) (𝓝[<] pc) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, hside.mono fun p hp => Real.sqrt_pos_of_pos (sub_pos.mpr hp)⟩
    simpa only [Real.sqrt_zero, Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hshift
  have hN : Tendsto N (𝓝[<] pc) atTop := tendsto_inv_nhdsGT_zero.comp hsqrt
  apply ((scaled_subcritical_rate h hs₀ hY).comp hN).congr'
  filter_upwards [hside] with p hp
  have hpar : dualParameter m Y (N p) = p := by
    simp only [dualParameter, N, inv_pow, one_div, inv_inv, Real.sq_sqrt (sub_nonneg.mpr hp.le)]
    change pc - (pc - p) = p
    ring
  change N p * subcriticalDecayRate m Y (dualParameter m Y (N p)) =
    subcriticalDecayRate m Y p / Real.sqrt (pc - p)
  rw [hpar]
  dsimp only [N]
  rw [div_eq_mul_inv, mul_comm]

private theorem momentRadius_antitone_parameter {m : ℕ} {Y : PMF ℕ} (hm : 2 ≤ m)
    {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) (hpq : p ≤ q) :
    momentRadius m (initLaw Y q) ≤ momentRadius m (initLaw Y p) := by
  apply sSup_le
  rintro s ⟨hs, B, hB, hbound⟩
  apply le_sSup
  refine ⟨hs, B, hB, fun n => le_trans ?_ (hbound n)⟩
  have hcdf := pmfCdf_iterated_le hm (initLaw_cdf_antitone_param Y hp hq hpq) n
  obtain ⟨ρ, _, hfst, hsnd, hord⟩ := exists_ordered_pmf_coupling hcdf
  have hPGF (μ : PMF ℕ) : extPGF μ s = ∫⁻ k : ℕ, s ^ k ∂μ.toMeasure := by
    rw [lintegral_countable', extPGF]
    apply tsum_congr
    intro k
    rw [μ.toMeasure_apply_singleton k (measurableSet_singleton k), mul_comm]
  change Measure.map Prod.fst ρ = (iteratedLaw m (initLaw Y p) n).toMeasure at hfst
  change Measure.map Prod.snd ρ = (iteratedLaw m (initLaw Y q) n).toMeasure at hsnd
  rw [hPGF, hPGF, ← hfst, ← hsnd]
  have hmeas : Measurable (fun k : ℕ => s ^ k) := measurable_of_countable _
  rw [lintegral_map hmeas measurable_fst, lintegral_map hmeas measurable_snd]
  exact lintegral_mono_ae (hord.mono fun _ hab => pow_le_pow_right' hs hab)

/-- The radius formula gives the same strictly positive logarithmic rate for survival
and the mean at each fixed subcritical parameter. -/
theorem common_positive_rate_on_subcritical_interval {m : ℕ} {Y : PMF ℕ}
    (h : StandingHyp m Y) {s₀ : ℝ} (hs₀ : (m : ℝ) < s₀)
    (hY : Summable fun k : ℕ => s₀ ^ k * (Y k).toReal)
    {p : ℝ} (hp : 0 < p) (hpc : p < criticalParameter m Y) :
    0 < subcriticalDecayRate m Y p ∧
    Tendsto (fun n : ℕ => -Real.log (survival m Y p n) / n) atTop
      (𝓝 (subcriticalDecayRate m Y p)) ∧
    Tendsto (fun n : ℕ => -Real.log (mean m Y p n) / n) atTop
      (𝓝 (subcriticalDecayRate m Y p)) := by
  have hp₁ := (hpc.trans h.criticalParameter_lt_one).le
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by have := h.two_le; omega)
  have hf := (finite_radius_positive_survival h hp hpc).1
  have hR := subcritical_radius_toReal_ge_m h hp hpc
  have hpos : 0 < subcriticalDecayRate m Y p := by
    have hneigh := (dual_constant_left_limit h hs₀ hY).eventually
      (lt_mem_nhds (show 0 < 2 * kappa m Y by linarith [kappa_pos h]))
    have hnear : ∀ᶠ q in 𝓝[<] criticalParameter m Y, q ∈ Ioo p (criticalParameter m Y) :=
      Ioo_mem_nhdsLT_of_mem ⟨hpc, le_rfl⟩
    obtain ⟨q, hq, hrate⟩ := (hnear.and hneigh).exists
    have hq₀ := hp.trans hq.1
    have hq₁ := (hq.2.trans h.criticalParameter_lt_one).le
    have hqpos := ((div_pos_iff.mp hrate).resolve_right
      (fun hz => (not_lt_of_ge (Real.sqrt_nonneg _)) hz.2)).1
    have hmono := momentRadius_antitone_parameter (Y := Y) h.two_le
      ⟨hp.le, hp₁⟩ ⟨hq₀.le, hq₁⟩ hq.1.le
    have hcomp := ENNReal.toReal_mono hf hmono
    have hqR := hm.trans_le (subcritical_radius_toReal_ge_m h hq₀ hq.2)
    exact hqpos.trans_le (Real.log_le_log (div_pos hqR hm)
      (div_le_div_of_nonneg_right hcomp hm.le))
  obtain ⟨hS, hM⟩ := tendsto_real_log_rates_at_finite_radius h.two_le (initLaw Y p)
    (summable_first_initLaw h hp.le hp₁) (iteratedDefect_initLaw_neg h hp.le hp₁ hpc) hf
  have hlog : -Real.log ((m : ℝ) / (momentRadius m (initLaw Y p)).toReal) =
      subcriticalDecayRate m Y p := by
    unfold subcriticalDecayRate
    rw [Real.log_div hm.ne' (hm.trans_le hR).ne', Real.log_div (hm.trans_le hR).ne' hm.ne']
    ring
  refine ⟨hpos, ?_, ?_⟩
  · simpa only [hlog, neg_div, realSurvival_eq_one_sub, survival, prob, law, iteratedLaw]
      using hS.neg
  · simpa only [hlog, neg_div, mean, pmfMean, pmfMeanTerm, prob, law, iteratedLaw]
      using hM.neg

/-- The subcritical half of Theorem 1.3, with the exact frozen type in
`Main/Energy.lean`. -/
theorem subcritical_rate_proof {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (s₀ : ℝ) (hs₀ : (m : ℝ) < s₀) (hY : Summable fun k : ℕ => s₀ ^ k * (Y k).toReal) :
    ∃ r : ℝ → ℝ,
      (∀ p : ℝ, 0 < p → p < criticalParameter m Y →
        0 < r p ∧
        Tendsto (fun n : ℕ => -Real.log (survival m Y p n) / n) atTop (𝓝 (r p)) ∧
        Tendsto (fun n : ℕ => -Real.log (mean m Y p n) / n) atTop (𝓝 (r p))) ∧
      Tendsto (fun p => r p / Real.sqrt (criticalParameter m Y - p))
        (𝓝[<] criticalParameter m Y) (𝓝 (2 * kappa m Y)) := by
  exact ⟨subcriticalDecayRate m Y,
    fun _ => common_positive_rate_on_subcritical_interval h hs₀ hY,
    dual_constant_left_limit h hs₀ hY⟩

end DerridaRetaux
