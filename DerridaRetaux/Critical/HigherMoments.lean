module

public import DerridaRetaux.Critical.Consequences
public import DerridaRetaux.Imported.DerivativeBounds

/-!
# Higher tilted moments at criticality

The right derivatives of the transformed PGF satisfy an exact finite-order
recurrence. The first derivative vanishes at criticality, so the terms with
two differentiated factors determine the leading increment after division
by the critical product.
-/

@[expose] public section

open scoped Topology BigOperators ENNReal
open Filter Finset Set

namespace DerridaRetaux

/-- A limit for successive increments gives the same limit for the ratios
when the denominator is increasing and diverges. -/
private theorem tendsto_div_of_increment {u b : ℕ → ℝ} {L : ℝ}
    (hb : ∀ n, b n < b (n + 1)) (hbtop : Tendsto b atTop atTop)
    (h : Tendsto (fun n => (u (n + 1) - u n) / (b (n + 1) - b n)) atTop (𝓝 L)) :
    Tendsto (fun n => u n / b n) atTop (𝓝 L) := by
  have bound (a : ℝ) (ha : L < a) :
      ∃ c : ℝ, ∀ᶠ n in atTop, u n ≤ a * b n + c := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp h).2 a ha)
    refine ⟨u N - a * b N, eventually_atTop.mpr ⟨N, ?_⟩⟩
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => linarith
    | succ n hn ih =>
      have hu := (div_lt_iff₀ (sub_pos.mpr (hb n))).mp (hN n hn)
      linarith
  have lower (a : ℝ) (ha : a < L) :
      ∃ c : ℝ, ∀ᶠ n in atTop, a * b n + c ≤ u n := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp h).1 a ha)
    refine ⟨u N - a * b N, eventually_atTop.mpr ⟨N, ?_⟩⟩
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => linarith
    | succ n hn ih =>
      have hu := (lt_div_iff₀ (sub_pos.mpr (hb n))).mp (hN n hn)
      linarith
  have hlim (a c : ℝ) : Tendsto (fun n => a + c * (b n)⁻¹) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add
      ((tendsto_inv_atTop_zero.comp hbtop).const_mul c)
  have hpos : ∀ᶠ n in atTop, 0 < b n := hbtop.eventually_gt_atTop 0
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨q, haq, hqL⟩ := exists_between ha
    obtain ⟨c, hc⟩ := lower q hqL
    filter_upwards [hc, hpos, (tendsto_order.mp (hlim q c)).1 a haq] with n hn hp hh
    exact hh.trans_le ((le_div_iff₀ hp).mpr (by
      simpa [add_mul, mul_assoc, hp.ne'] using hn))
  · intro a ha
    obtain ⟨q, hLq, hqa⟩ := exists_between ha
    obtain ⟨c, hc⟩ := bound q hLq
    filter_upwards [hc, hpos, (tendsto_order.mp (hlim q c)).2 a hqa] with n hn hp hh
    exact ((div_le_iff₀ hp).mpr (by
      simpa [add_mul, mul_assoc, hp.ne'] using hn)).trans_lt hh

private theorem tendsto_power_increment (d : ℕ) :
    Tendsto
      (fun n : ℕ => (((n : ℝ) + 1) ^ (d + 1) - (n : ℝ) ^ (d + 1)) / (n : ℝ) ^ d)
      atTop (𝓝 ((d : ℝ) + 1)) := by
  have hi := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hq : Tendsto (fun n : ℕ => 1 + (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa only [Function.comp_apply, add_zero] using hi.const_add (1 : ℝ)
  have H := tendsto_finsetSum (range (d + 1)) (fun i _ => hq.pow i)
  simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, Nat.cast_add,
    Nat.cast_one] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  apply (eq_div_iff (pow_ne_zero _ hn'.ne')).mpr
  rw [sum_mul]
  have hs := geom_sum₂_mul ((n : ℝ) + 1) (n : ℝ) (d + 1)
  rw [add_sub_cancel_left, mul_one] at hs
  rw [← hs]
  apply sum_congr rfl
  intro i hi
  have hid : i ≤ d := by simpa [Nat.lt_succ_iff] using hi
  rw [show 1 + (n : ℝ)⁻¹ = ((n : ℝ) + 1) / n by field_simp,
    div_pow, div_mul_eq_mul_div, mul_div_assoc]
  rw [div_eq_mul_inv, ← pow_sub₀ _ hn'.ne' hid, Nat.add_sub_cancel]

private theorem tendsto_div_pow_of_increment {u : ℕ → ℝ} {L : ℝ} {d : ℕ}
    (h : Tendsto (fun n : ℕ => (u (n + 1) - u n) / (n : ℝ) ^ d) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => u n / (n : ℝ) ^ (d + 1)) atTop (𝓝 (L / ((d : ℝ) + 1))) := by
  have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  refine tendsto_div_of_increment (b := fun n : ℕ => (n : ℝ) ^ (d + 1)) ?_ ?_ ?_
  · intro n
    exact pow_lt_pow_left₀ (by exact_mod_cast Nat.lt_succ_self n) (Nat.cast_nonneg n)
      (Nat.succ_ne_zero d)
  · exact (tendsto_pow_atTop (Nat.succ_ne_zero d)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  refine (h.div (tendsto_power_increment d) hd.ne').congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Pi.div_apply, Nat.cast_add, Nat.cast_one]
  rw [div_div_div_cancel_right₀ (pow_ne_zero _ hn'.ne')]

private def derivativeInterval : Set ℝ := Icc 0 1

private theorem derivativeInterval_unique : UniqueDiffOn ℝ derivativeInterval :=
  uniqueDiffOn_Icc (by norm_num)

private theorem zero_mem_derivativeInterval : (0 : ℝ) ∈ derivativeInterval :=
  ⟨le_rfl, zero_le_one⟩

/-- Differentiate a dominated series on an interval, including its endpoints. -/
private theorem hasDerivWithinAt_tsum_interval {f f' : ℕ → ℝ → ℝ}
    {A B : ℕ → ℝ} (hA : Summable A) (hB : Summable B)
    (hf : ∀ k x, x ∈ derivativeInterval → HasDerivAt (f k) (f' k x) x)
    (hfa : ∀ k x, x ∈ derivativeInterval → ‖f k x‖ ≤ A k)
    (hfb : ∀ k x, x ∈ derivativeInterval → ‖f' k x‖ ≤ B k)
    {x : ℝ} (hx : x ∈ derivativeInterval) :
    HasDerivWithinAt (fun y => ∑' k, f k y) (∑' k, f' k x) derivativeInterval x := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hlimit (k : ℕ) :
      Tendsto (slope (f k) x) (𝓝[derivativeInterval \ {x}] x) (𝓝 (f' k x)) :=
    (hf k x hx).tendsto_slope.mono_left (nhdsWithin_mono _ (fun _ hy => hy.2))
  have hslope : ∀ᶠ y in 𝓝[derivativeInterval \ {x}] x, ∀ k, ‖slope (f k) x y‖ ≤ B k := by
    filter_upwards [self_mem_nhdsWithin] with y hy k
    have hxy : y - x ≠ 0 := sub_ne_zero.mpr (by simpa using hy.2)
    have H := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hf k z hz).hasDerivWithinAt) (hfb k) hx hy.1
    rw [slope, vsub_eq_sub, smul_eq_mul, norm_mul, norm_inv, inv_mul_eq_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr hxy)).mpr H
  refine (tendsto_tsum_of_dominated_convergence hB hlimit hslope).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hsy := Summable.of_norm_bounded hA (fun k => hfa k y hy.1)
  have hsx := Summable.of_norm_bounded hA (fun k => hfa k x hx)
  simp only [slope, vsub_eq_sub, smul_eq_mul]
  rw [tsum_mul_left, hsy.tsum_sub hsx]

/-- The falling product for the exponent of the summand of the transformed PGF. -/
private noncomputable def exponentFactor (β : ℝ) (k j : ℕ) : ℝ :=
  ∏ i ∈ range j, (1 - β * (k : ℝ) - i)

private noncomputable def hTerm (β : ℝ) (w : ℕ → ℝ) (j k : ℕ) (v : ℝ) : ℝ :=
  w k * exponentFactor β k j * (1 + v) ^ (1 - β * (k : ℝ) - j)

private theorem hasDerivAt_hTerm (β : ℝ) (w : ℕ → ℝ) (j k : ℕ)
    {v : ℝ} (hv : v ∈ derivativeInterval) :
    HasDerivAt (hTerm β w j k) (hTerm β w (j + 1) k v) v := by
  have hv' : (0 : ℝ) < 1 + v := by linarith [hv.1]
  have H := ((Real.hasDerivAt_rpow_const (p := 1 - β * (k : ℝ) - j)
    (Or.inl hv'.ne')).comp v ((hasDerivAt_id v).const_add 1)).const_mul
    (w k * exponentFactor β k j)
  convert H using 1
  · rfl
  simp only [hTerm, exponentFactor, prod_range_succ, Nat.cast_add, Nat.cast_one, mul_one]
  rw [show (1 - β * (k : ℝ) - ((j : ℝ) + 1)) =
    (1 - β * (k : ℝ) - (j : ℝ) - 1) by ring]
  ring

private theorem norm_hTerm_le {β : ℝ} (hβ : 0 ≤ β) (w : ℕ → ℝ) (j k : ℕ)
    {v : ℝ} (hv : v ∈ derivativeInterval) :
    ‖hTerm β w j k v‖ ≤ 2 * (1 + β + (j : ℝ)) ^ j * ((k : ℝ) + 1) ^ j * ‖w k‖ := by
  have hbase : (1 : ℝ) ≤ 1 + v := by linarith [hv.1]
  have hpow : (1 + v : ℝ) ^ (1 - β * (k : ℝ) - j) ≤ 2 := by
    calc
      _ ≤ (1 + v : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hbase (by
          have : 0 ≤ β * (k : ℝ) := by positivity
          linarith [Nat.cast_nonneg (α := ℝ) j])
      _ ≤ 2 := by rw [Real.rpow_one]; linarith [hv.2]
  have hfactor : ‖exponentFactor β k j‖ ≤
      ((1 + β + (j : ℝ)) * ((k : ℝ) + 1)) ^ j := by
    rw [exponentFactor, norm_prod]
    conv_rhs => rw [← card_range j, ← prod_const]
    simp only [card_range]
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro i hi
    have hij : (i : ℝ) ≤ j := by exact_mod_cast (Nat.le_of_lt (mem_range.mp hi))
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [mul_nonneg hβ hk, mul_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j) hk]
  rw [hTerm, norm_mul, norm_mul, Real.norm_eq_abs ( (1 + v : ℝ) ^ _),
    abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hbase) _)]
  rw [mul_pow] at hfactor
  calc
    _ ≤ (‖w k‖ * ((1 + β + (j : ℝ)) ^ j * ((k : ℝ) + 1) ^ j)) * 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hfactor (norm_nonneg _)) hpow
        (Real.rpow_nonneg (zero_le_one.trans hbase) _) (by positivity)
    _ = _ := by ring

private noncomputable def hSeries (β : ℝ) (w : ℕ → ℝ) (j : ℕ) (v : ℝ) : ℝ :=
  ∑' k, hTerm β w j k v

private theorem summable_hTerm_bound {β : ℝ} {w : ℕ → ℝ} {r j : ℕ} (hjr : j ≤ r)
    (hw : Summable fun k : ℕ => ((k : ℝ) + 1) ^ r * ‖w k‖) :
    Summable fun k : ℕ => 2 * (1 + β + (j : ℝ)) ^ j * ((k : ℝ) + 1) ^ j * ‖w k‖ := by
  have hj : Summable fun k : ℕ => ((k : ℝ) + 1) ^ j * ‖w k‖ :=
    hw.of_nonneg_of_le (fun _ => by positivity) (fun k =>
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (show 1 ≤ (k : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) k]) hjr) (norm_nonneg _))
  simpa only [mul_assoc] using hj.mul_left (2 * (1 + β + (j : ℝ)) ^ j)

private theorem hasDerivWithinAt_hSeries {β : ℝ} {w : ℕ → ℝ} {r j : ℕ} (hj : j + 1 ≤ r)
    (hβ : 0 ≤ β) (hw : Summable fun k : ℕ => ((k : ℝ) + 1) ^ r * ‖w k‖)
    {v : ℝ} (hv : v ∈ derivativeInterval) :
    HasDerivWithinAt (hSeries β w j) (hSeries β w (j + 1) v) derivativeInterval v :=
  hasDerivWithinAt_tsum_interval
    (summable_hTerm_bound (β := β) (by omega : j ≤ r) hw) (summable_hTerm_bound (β := β) hj hw)
    (fun k _ hv => hasDerivAt_hTerm β w j k hv)
    (fun k _ hv => norm_hTerm_le hβ w j k hv)
    (fun k _ hv => norm_hTerm_le hβ w (j + 1) k hv) hv

private theorem contDiffOn_hSeries {β : ℝ} {w : ℕ → ℝ} {r : ℕ}
    (hβ : 0 ≤ β) (hw : Summable fun k : ℕ => ((k : ℝ) + 1) ^ r * ‖w k‖)
    (d j : ℕ) (hj : j + d ≤ r) :
    ContDiffOn ℝ d (hSeries β w j) derivativeInterval := by
  induction d generalizing j with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact continuousOn_tsum
      (fun k v hv => (hasDerivAt_hTerm β w j k hv).continuousAt.continuousWithinAt)
      (summable_hTerm_bound (β := β) (by omega : j ≤ r) hw)
      (fun k _ hv => norm_hTerm_le hβ w j k hv)
  | succ d ih =>
    have H (v : ℝ) (hv : v ∈ derivativeInterval) :=
      hasDerivWithinAt_hSeries (by omega : j + 1 ≤ r) hβ hw hv
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin derivativeInterval_unique]
    refine ⟨fun v hv => (H v hv).differentiableWithinAt, by simp, ?_⟩
    exact (ih (j + 1) (by omega)).congr (fun v hv =>
      (H v hv).derivWithin (derivativeInterval_unique v hv))

private theorem iteratedDerivWithin_hSeries {β : ℝ} {w : ℕ → ℝ} {r : ℕ}
    (hβ : 0 ≤ β) (hw : Summable fun k : ℕ => ((k : ℝ) + 1) ^ r * ‖w k‖)
    (j : ℕ) (hj : j ≤ r) :
    EqOn (iteratedDerivWithin j (hSeries β w 0) derivativeInterval)
      (hSeries β w j) derivativeInterval := by
  induction j with
  | zero => exact fun _ _ => by simp
  | succ j ih =>
    intro v hv
    rw [iteratedDerivWithin_succ]
    have heq : hSeries β w j =ᶠ[𝓝[derivativeInterval] v]
        iteratedDerivWithin j (hSeries β w 0) derivativeInterval :=
      (ih (by omega)).symm.eventuallyEq_of_mem self_mem_nhdsWithin
    have hd := (heq.hasDerivWithinAt_iff ((ih (by omega)) hv).symm).mp
      (hasDerivWithinAt_hSeries hj hβ hw hv)
    exact hd.derivWithin (derivativeInterval_unique v hv)

private theorem h_eq_hSeries (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) :
    EqOn (h m Y p n)
      (hSeries ((m : ℝ) - 1) (fun k => (m : ℝ) ^ k * prob m Y p n k) 0)
      derivativeInterval := by
  intro v hv
  have hv' : 0 < 1 + v := by linarith [hv.1]
  simp only [h, realPGF, hSeries, ← tsum_mul_left]
  apply tsum_congr
  intro k
  simp only [hTerm, exponentFactor, prod_range_zero, mul_one, Nat.cast_zero, sub_zero,
    prob, mul_pow]
  rw [← Real.rpow_mul_natCast hv'.le, show 1 - ((m : ℝ) - 1) * (k : ℝ) =
    -((m : ℝ) - 1) * (k : ℝ) + 1 by ring, Real.rpow_add_one hv'.ne']
  ring

private theorem summable_shifted_moment {w : ℕ → ℝ} {r : ℕ}
    (hw : Summable fun k : ℕ => (k : ℝ) ^ r * ‖w k‖) :
    Summable fun k : ℕ => ((k : ℝ) + 1) ^ r * ‖w k‖ := by
  rw [← summable_nat_add_iff 1]
  apply ((summable_nat_add_iff 1).mpr hw |>.mul_left ((2 : ℝ) ^ r)).of_nonneg_of_le
    (fun _ => by positivity)
  intro k
  rw [← mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
    r

/-- The right Taylor coefficient of order `j` at zero. -/
private noncomputable def derivativeCoeff (f : ℝ → ℝ) (j : ℕ) : ℝ :=
  iteratedDerivWithin j f derivativeInterval 0 / (j.factorial : ℝ)

private theorem derivativeCoeff_mul {f g : ℝ → ℝ} {j : ℕ}
    (hf : ContDiffOn ℝ j f derivativeInterval) (hg : ContDiffOn ℝ j g derivativeInterval) :
    derivativeCoeff (f * g) j =
      ∑ i ∈ range (j + 1), derivativeCoeff f i * derivativeCoeff g (j - i) := by
  have hx := zero_mem_derivativeInterval
  unfold derivativeCoeff
  rw [iteratedDerivWithin_mul hx derivativeInterval_unique (hf 0 hx) (hg 0 hx),
    div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro i hi
  have hij : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
  have hfac : (j.choose i : ℝ) * i.factorial * (j - i).factorial = j.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hij
  have hi0 : (i.factorial : ℝ) ≠ 0 := by positivity
  have hji0 : ((j - i).factorial : ℝ) ≠ 0 := by positivity
  have hj0 : (j.factorial : ℝ) ≠ 0 := by positivity
  rw [← div_eq_mul_inv]
  field_simp
  linear_combination
    iteratedDerivWithin i f derivativeInterval 0 *
      iteratedDerivWithin (j - i) g derivativeInterval 0 * hfac

private theorem derivativeCoeff_mul_split {f g : ℝ → ℝ} {j : ℕ} (hj : 2 ≤ j)
    (hf : ContDiffOn ℝ j f derivativeInterval) (hg : ContDiffOn ℝ j g derivativeInterval)
    (hf1 : derivativeCoeff f 1 = 0) (hg1 : derivativeCoeff g 1 = 0) :
    derivativeCoeff (f * g) j =
      derivativeCoeff f 0 * derivativeCoeff g j + derivativeCoeff f j * derivativeCoeff g 0 +
        ∑ i ∈ Finset.Icc 2 (j - 2), derivativeCoeff f i * derivativeCoeff g (j - i) := by
  let s := Finset.Icc 2 (j - 2)
  let t := insert 0 (insert j s)
  rw [derivativeCoeff_mul hf hg, ← sum_subset (s₁ := t) (s₂ := range (j + 1))]
  · have hjs : j ∉ s := by simp [s, Finset.mem_Icc]; omega
    have h0s : 0 ∉ insert j s := by simp [s, show 0 ≠ j by omega]
    rw [sum_insert h0s, sum_insert hjs, Nat.sub_zero, Nat.sub_self, ← add_assoc]
  · intro i hi
    simp only [t, s, Finset.mem_insert, Finset.mem_Icc, Finset.mem_range] at hi ⊢
    omega
  · intro i hi hit
    simp only [t, s, Finset.mem_insert, Finset.mem_Icc, Finset.mem_range] at hi hit
    have hz : i = 1 ∨ j - i = 1 := by omega
    rcases hz with h | h <;> simp [h, hf1, hg1]

private theorem derivativeCoeff_pow_zero (f : ℝ → ℝ) (l : ℕ) :
    derivativeCoeff (f ^ l) 0 = f 0 ^ l := by
  simp [derivativeCoeff]

private theorem derivativeCoeff_pow_one_zero {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f derivativeInterval) (h1 : derivativeCoeff f 1 = 0) (l : ℕ) :
    derivativeCoeff (f ^ l) 1 = 0 := by
  induction l with
  | zero => simp [derivativeCoeff]
  | succ l ih =>
    rw [pow_succ, derivativeCoeff_mul (f := f ^ l) (hf.pow l) hf]
    simp [sum_range_succ, ih, h1]

private theorem tendsto_inverse_nat_pow {d : ℕ} (hd : d ≠ 0) :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ d)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hd).comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))

private theorem tendsto_scaled_product {a b : ℕ → ℝ} {A B : ℝ} {i j : ℕ}
    (ha : Tendsto (fun n : ℕ => a n / (n : ℝ) ^ i) atTop (𝓝 A))
    (hb : Tendsto (fun n : ℕ => b n / (n : ℝ) ^ j) atTop (𝓝 B)) :
    Tendsto (fun n : ℕ => (a n * b n) / (n : ℝ) ^ (i + j)) atTop (𝓝 (A * B)) := by
  simpa only [Pi.mul_apply, pow_add, div_mul_div_comm] using ha.mul hb

private theorem tendsto_scaled_zero {a : ℕ → ℝ} {A : ℝ} {i j : ℕ} (hij : i < j)
    (ha : Tendsto (fun n : ℕ => a n / (n : ℝ) ^ i) atTop (𝓝 A)) :
    Tendsto (fun n : ℕ => a n / (n : ℝ) ^ j) atTop (𝓝 0) := by
  have H := tendsto_scaled_product ha (b := fun _ => 1)
    (by simpa only [one_div] using tendsto_inverse_nat_pow (d := j - i) (by omega))
  simpa only [show i + (j - i) = j by omega, mul_one, mul_zero] using H

private noncomputable def powerResidual (f : ℕ → ℝ → ℝ) (l j n : ℕ) : ℝ :=
  derivativeCoeff (f n ^ l) j - (l : ℝ) * f n 0 ^ (l - 1) * derivativeCoeff (f n) j

private theorem powerResidual_succ {f : ℝ → ℝ} {j l : ℕ} (hj : 2 ≤ j)
    (hf : ContDiffOn ℝ j f derivativeInterval) (hf1 : derivativeCoeff f 1 = 0) :
    powerResidual (fun _ => f) (l + 1) j 0 =
      powerResidual (fun _ => f) l j 0 * f 0 +
        ∑ i ∈ Finset.Icc 2 (j - 2), derivativeCoeff (f ^ l) i * derivativeCoeff f (j - i) := by
  have hf' : ContDiffOn ℝ 1 f derivativeInterval :=
    hf.of_le (by exact_mod_cast (show 1 ≤ j by omega))
  unfold powerResidual
  have hfl : ContDiffOn ℝ j (f ^ l) derivativeInterval := hf.pow l
  rw [pow_succ, derivativeCoeff_mul_split hj hfl hf
    (derivativeCoeff_pow_one_zero hf' hf1 l) hf1, derivativeCoeff_pow_zero]
  simp only [derivativeCoeff, iteratedDerivWithin_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    Nat.add_sub_cancel, Nat.cast_add]
  have hpow : (l : ℝ) * f 0 ^ (l - 1) * f 0 = (l : ℝ) * f 0 ^ l := by
    cases l with
    | zero => simp
    | succ l => simp [pow_succ, mul_assoc]
  linear_combination (iteratedDerivWithin j f derivativeInterval 0 / (j.factorial : ℝ)) * hpow

private theorem powerResidual_succ_apply {f : ℕ → ℝ → ℝ} {j l n : ℕ} (hj : 2 ≤ j)
    (hf : ContDiffOn ℝ j (f n) derivativeInterval) (hf1 : derivativeCoeff (f n) 1 = 0) :
    powerResidual f (l + 1) j n =
      powerResidual f l j n * f n 0 +
        ∑ i ∈ Finset.Icc 2 (j - 2), derivativeCoeff (f n ^ l) i * derivativeCoeff (f n) (j - i) :=
  powerResidual_succ (l := l) hj hf hf1

/-- Multiplication by one more copy of `f` adds `l` copies of each ordered split
with both orders at least two to the leading residual. All cross terms vanish on
the scale of the single-factor coefficient. -/
private theorem tendsto_power_coefficients {f : ℕ → ℝ → ℝ} {J : ℕ} {a : ℝ}
    (hJ : 4 ≤ J)
    (hf : ∀ n, ContDiffOn ℝ J (f n) derivativeInterval)
    (hf1 : ∀ n, derivativeCoeff (f n) 1 = 0)
    (hg : Tendsto (fun n => f n 0) atTop (𝓝 1))
    (hcoeff : ∀ j, 2 ≤ j → j < J →
      Tendsto (fun n : ℕ => derivativeCoeff (f n) j / (n : ℝ) ^ (j - 1))
        atTop (𝓝 (-a ^ (j - 1)))) (l : ℕ) :
    (∀ j, 2 ≤ j → j < J →
      Tendsto (fun n : ℕ => derivativeCoeff (f n ^ l) j / (n : ℝ) ^ (j - 1))
        atTop (𝓝 ((l : ℝ) * (-a ^ (j - 1))))) ∧
    Tendsto (fun n : ℕ => powerResidual f l J n / (n : ℝ) ^ (J - 2))
      atTop (𝓝 ((l : ℝ) * ((l : ℝ) - 1) / 2 * (J - 3 : ℕ) * a ^ (J - 2))) := by
  induction l with
  | zero =>
    have hz (j : ℕ) (hj : j ≠ 0) : derivativeCoeff (1 : ℝ → ℝ) j = 0 := by
      change iteratedDerivWithin j (fun _ : ℝ => (1 : ℝ)) derivativeInterval 0 / _ = _
      rw [iteratedDerivWithin_const, ite_eq_right hj, zero_div]
    constructor
    · intro j hj _
      simp [hz _ (by omega : j ≠ 0)]
    · simp [powerResidual, hz _ (by omega : J ≠ 0)]
  | succ l ih =>
    have hcross (j : ℕ) (hj : 2 ≤ j) (hjJ : j ≤ J) :
        Tendsto (fun n : ℕ =>
          (∑ i ∈ Finset.Icc 2 (j - 2),
            derivativeCoeff (f n ^ l) i * derivativeCoeff (f n) (j - i)) / (n : ℝ) ^ (j - 2))
          atTop (𝓝 ((j - 3 : ℕ) * ((l : ℝ) * a ^ (j - 2)))) := by
      have H (i : ℕ) (hi : i ∈ Finset.Icc 2 (j - 2)) :
          Tendsto (fun n : ℕ =>
            (derivativeCoeff (f n ^ l) i * derivativeCoeff (f n) (j - i)) / (n : ℝ) ^ (j - 2))
            atTop (𝓝 ((l : ℝ) * a ^ (j - 2))) := by
        have ⟨hi2, hij⟩ := Finset.mem_Icc.mp hi
        have hsum : i - 1 + (j - i - 1) = j - 2 := by omega
        have HT := tendsto_scaled_product (ih.1 i hi2 (by omega))
          (hcoeff (j - i) (by omega) (by omega))
        convert HT using 1
        · simp only [hsum]
        · congr 1
          rw [← hsum, pow_add]
          ring
      have HT := tendsto_finsetSum (Finset.Icc 2 (j - 2)) H
      have hc : (Finset.Icc 2 (j - 2)).card = j - 3 := by
        rw [Nat.card_Icc]
        omega
      simpa only [sum_div, sum_const, nsmul_eq_mul, hc] using HT
    constructor
    · intro j hj hjJ
      have hgpow := hg.pow l
      rw [one_pow] at hgpow
      have HA := (hgpow.mul (hcoeff j hj hjJ))
      have HB := ((ih.1 j hj hjJ).mul hg)
      have HC := tendsto_scaled_zero (show j - 2 < j - 1 by omega) (hcross j hj hjJ.le)
      have H := (HA.add HB).add HC
      convert H using 1
      · funext n
        have hfj : ContDiffOn ℝ j (f n) derivativeInterval :=
          (hf n).of_le (by exact_mod_cast hjJ.le)
        have hf' : ContDiffOn ℝ 1 (f n) derivativeInterval :=
          (hf n).of_le (by exact_mod_cast (show 1 ≤ J by omega))
        have hfl : ContDiffOn ℝ j (f n ^ l) derivativeInterval := hfj.pow l
        rw [pow_succ, derivativeCoeff_mul_split hj hfl hfj
          (derivativeCoeff_pow_one_zero hf' (hf1 n) l) (hf1 n), derivativeCoeff_pow_zero]
        simp only [derivativeCoeff, iteratedDerivWithin_zero,
          Nat.factorial_zero, Nat.cast_one, div_one, add_div]
        ring
      · congr 1
        push_cast
        ring
    · have H := (ih.2.mul hg).add (hcross J (by omega) (le_refl J))
      convert H using 1
      · funext n
        rw [powerResidual_succ_apply (j := J) (by omega) (hf n) (hf1 n)]
        simp only [add_div]
        ring
      · congr 1
        push_cast
        ring

open Asymptotics

private noncomputable def critH (m : ℕ) (Y : PMF ℕ) : ℕ → ℝ → ℝ :=
  h m Y (criticalParameter m Y)

private noncomputable def critWeight (m : ℕ) (Y : PMF ℕ) (n k : ℕ) : ℝ :=
  (m : ℝ) ^ k * prob m Y (criticalParameter m Y) n k

private noncomputable def rawMoment (m : ℕ) (Y : PMF ℕ) (j n : ℕ) : ℝ :=
  ∑' k : ℕ, (k : ℝ) ^ j * critWeight m Y n k

private theorem base_sub_one_pos {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y) :
    0 < (m : ℝ) - 1 := by
  apply sub_pos.mpr
  exact_mod_cast (show 1 < m from hh.two_le)

private theorem critH_zero (m : ℕ) (Y : PMF ℕ) (n : ℕ) :
    critH m Y n 0 = g m Y (criticalParameter m Y) n := by
  simp [critH, h, g]

private theorem critH_first {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y) (n : ℕ) :
    derivativeCoeff (critH m Y n) 1 = 0 := by
  have H := (hasDerivWithinAt_h_zero hh (criticalParameter_pos hh).le
    hh.criticalParameter_lt_one.le n).mono
    (show derivativeInterval ⊆ Ici 0 from fun _ hv => hv.1)
  rw [d_critical_eq_zero hh, neg_zero] at H
  simpa [derivativeCoeff, critH, iteratedDerivWithin_one] using
    H.derivWithin (derivativeInterval_unique 0 zero_mem_derivativeInterval)

private theorem tendsto_critH_zero {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y) :
    Tendsto (fun n => critH m Y n 0) atTop (𝓝 1) := by
  have H : Tendsto (fun n : ℕ => 2 / (((m : ℝ) - 1) * n)) atTop (𝓝 0) := by
    simpa only [← div_div] using tendsto_const_div_atTop_nhds_zero_nat
      (2 / ((m : ℝ) - 1))
  have H' := (critical_tilted_mass_proof hh).symm.tendsto_nhds H
  simpa [critH_zero, g, realPGF_law, Pi.add_apply, sub_add_cancel] using H'.add_const 1

private theorem summable_critWeight {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {r : ℕ} (hr : 1 ≤ r)
    (hs : Summable fun k : ℕ => (k : ℝ) ^ r * (m : ℝ) ^ k * (Y k).toReal)
    (j n : ℕ) (hj : j ≤ r) :
    Summable fun k : ℕ => (k : ℝ) ^ j * critWeight m Y n k := by
  have hm : 1 ≤ m := by have := hh.two_le; omega
  have H := summable_realTiltedMoment_law hm Y
    (criticalParameter_pos hh).le hh.criticalParameter_lt_one.le hr hs n
  simpa only [critWeight, mul_assoc, prob, realTiltedMoment] using
    summable_realTiltedMoment_of_le (law m Y (criticalParameter m Y) n) hj
      (Nat.cast_nonneg m) H

private theorem contDiffOn_critH {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {r : ℕ} (hr : 1 ≤ r)
    (hs : Summable fun k : ℕ => (k : ℝ) ^ r * (m : ℝ) ^ k * (Y k).toReal)
    (n : ℕ) :
    ContDiffOn ℝ r (critH m Y n) derivativeInterval := by
  have hw : Summable fun k : ℕ => (k : ℝ) ^ r * ‖critWeight m Y n k‖ := by
    have hw0 (k : ℕ) : 0 ≤ critWeight m Y n k := mul_nonneg (by positivity) (prob_nonneg ..)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hw0 _)] using
      summable_critWeight hh hr hs r n le_rfl
  exact (contDiffOn_hSeries (base_sub_one_pos hh).le (summable_shifted_moment hw) r 0
    (by simp)).congr (h_eq_hSeries m Y (criticalParameter m Y) n)

private theorem critH_coeff_eq_tsum {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {r : ℕ} (hr : 1 ≤ r)
    (hs : Summable fun k : ℕ => (k : ℝ) ^ r * (m : ℝ) ^ k * (Y k).toReal)
    (j n : ℕ) (hj : j ≤ r) :
    derivativeCoeff (critH m Y n) j =
      (∑' k, critWeight m Y n k * exponentFactor ((m : ℝ) - 1) k j) / (j.factorial : ℝ) := by
  have hw : Summable fun k : ℕ => (k : ℝ) ^ r * ‖critWeight m Y n k‖ := by
    have hw0 (k : ℕ) : 0 ≤ critWeight m Y n k := mul_nonneg (by positivity) (prob_nonneg ..)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hw0 _)] using
      summable_critWeight hh hr hs r n le_rfl
  unfold derivativeCoeff
  have heq : EqOn (critH m Y n) (hSeries ((m : ℝ) - 1) (critWeight m Y n) 0)
      derivativeInterval := h_eq_hSeries m Y _ n
  rw [iteratedDerivWithin_congr heq zero_mem_derivativeInterval,
    iteratedDerivWithin_hSeries (base_sub_one_pos hh).le
      (summable_shifted_moment hw) j hj zero_mem_derivativeInterval]
  simp [hSeries, hTerm]

private theorem critical_coeff_recurrence {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {j n : ℕ} (hn : ContDiffOn ℝ j (critH m Y n) derivativeInterval) :
    derivativeCoeff (critH m Y (n + 1)) j =
      g m Y (criticalParameter m Y) n ^ (m - 1) * derivativeCoeff (critH m Y n) j +
        (powerResidual (critH m Y) m j n +
          prob m Y (criticalParameter m Y) n 0 ^ m * derivativeCoeff (varphi m) j) / m := by
  have hm : (m : ℝ) ≠ 0 := by have := hh.two_le; positivity
  have hx := zero_mem_derivativeInterval
  have hp : ContDiffOn ℝ j (varphi m) derivativeInterval := by
    unfold varphi
    fun_prop
  have heq : EqOn (critH m Y (n + 1))
      (fun v => (m : ℝ)⁻¹ * (critH m Y n v ^ m +
        prob m Y (criticalParameter m Y) n 0 ^ m * varphi m v)) derivativeInterval :=
    fun _ hv => h_identity hh (criticalParameter_pos hh).le hh.criticalParameter_lt_one.le n hv.1
  have hhpow : ContDiffWithinAt ℝ j (critH m Y n ^ m) derivativeInterval 0 :=
    (hn.pow m) 0 hx
  have hconst : ContDiffWithinAt ℝ j
      (fun v => prob m Y (criticalParameter m Y) n 0 ^ m * varphi m v)
      derivativeInterval 0 := contDiffWithinAt_const.mul (hp 0 hx)
  unfold powerResidual derivativeCoeff
  rw [iteratedDerivWithin_congr heq hx,
    iteratedDerivWithin_const_mul_field,
    show (fun v => critH m Y n v ^ m + prob m Y (criticalParameter m Y) n 0 ^ m * varphi m v) =
      critH m Y n ^ m + (fun v => prob m Y (criticalParameter m Y) n 0 ^ m * varphi m v) from rfl,
    iteratedDerivWithin_add hx derivativeInterval_unique hhpow hconst,
    iteratedDerivWithin_const_mul_field, critH_zero]
  field_simp
  ring

private theorem exponentFactor_expansion {β : ℝ} (hβ : β ≠ 0) (j : ℕ) :
    ∃ c : ℕ → ℝ, ∀ k : ℕ, exponentFactor β k j =
      (-β) ^ j * (k : ℝ) ^ j + ∑ i ∈ range j, c i * (k : ℝ) ^ i := by
  let q (i : ℕ) : Polynomial ℝ :=
    Polynomial.C (-β) * (Polynomial.X + Polynomial.C ((1 - (i : ℝ)) / (-β)))
  let p := ∏ i ∈ range j, q i
  have hq (i : ℕ) : (q i).natDegree = 1 := by
    dsimp only [q]
    rw [Polynomial.natDegree_C_mul (neg_ne_zero.mpr hβ), Polynomial.natDegree_X_add_C]
  have hlead (i : ℕ) : (q i).leadingCoeff = -β := by
    simp [q, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_add_C]
  have hpdeg : p.natDegree = j := by
    dsimp only [p]
    rw [Polynomial.natDegree_prod']
    · simp [hq]
    · simp [hlead, hβ]
  have hpc : p.coeff j = (-β) ^ j := by
    calc
      p.coeff j = p.leadingCoeff := by rw [← hpdeg, Polynomial.coeff_natDegree]
      _ = (-β) ^ j := by
        dsimp only [p]
        rw [Polynomial.leadingCoeff_prod]
        simp only [hlead, prod_const, card_range]
  refine ⟨p.coeff, fun k => ?_⟩
  have heval : p.eval (k : ℝ) = exponentFactor β k j := by
    simp only [p, Polynomial.eval_prod, exponentFactor]
    apply prod_congr rfl
    intro i hi
    simp only [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X]
    field_simp
    ring
  have H := congrArg (Polynomial.eval (k : ℝ))
    (p.as_sum_range_C_mul_X_pow' (show p.natDegree < j + 1 by omega))
  simpa only [heval, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add, sum_range_succ, hpc, add_comm] using H

/-- The leading monomial of the right derivative gives the ordinary tilted moment.
The remaining terms involve strictly lower orders. -/
private theorem critH_coeff_expansion {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {r : ℕ} (hr : 1 ≤ r)
    (hs : Summable fun k : ℕ => (k : ℝ) ^ r * (m : ℝ) ^ k * (Y k).toReal)
    (j : ℕ) (hj : j ≤ r) :
    ∃ c : ℕ → ℝ, ∀ n : ℕ,
      derivativeCoeff (critH m Y n) j =
        ((-((m : ℝ) - 1)) ^ j * rawMoment m Y j n +
          ∑ i ∈ range j, c i * rawMoment m Y i n) / (j.factorial : ℝ) := by
  obtain ⟨c, hc⟩ := exponentFactor_expansion (base_sub_one_pos hh).ne' j
  refine ⟨c, fun n => ?_⟩
  rw [critH_coeff_eq_tsum hh hr hs j n hj]
  have hmain : Summable (fun k : ℕ =>
      (-((m : ℝ) - 1)) ^ j * ((k : ℝ) ^ j * critWeight m Y n k)) :=
    (summable_critWeight hh hr hs j n hj).mul_left _
  have hrest (i : ℕ) (hi : i ∈ range j) :
      Summable (fun k : ℕ => c i * ((k : ℝ) ^ i * critWeight m Y n k)) :=
    (summable_critWeight hh hr hs i n ((Nat.le_of_lt (Finset.mem_range.mp hi)).trans hj)).mul_left _
  have hsum := summable_sum (s := range j) hrest
  congr 1
  calc
    _ = ∑' k : ℕ, ((-((m : ℝ) - 1)) ^ j * ((k : ℝ) ^ j * critWeight m Y n k) +
          ∑ i ∈ range j, c i * ((k : ℝ) ^ i * critWeight m Y n k)) := by
      apply tsum_congr
      intro k
      rw [hc, mul_add, mul_sum]
      simp only [mul_left_comm (critWeight m Y n k), mul_comm (critWeight m Y n k) ((k : ℝ) ^ _)]
    _ = _ := by
      rw [hmain.tsum_add hsum, Summable.tsum_finsetSum hrest]
      simp only [rawMoment, tsum_mul_left]

private theorem rawMoment_zero {m : ℕ} {Y : PMF ℕ} (n : ℕ) :
    rawMoment m Y 0 n = critH m Y n 0 := by
  simp [rawMoment, critWeight, critH_zero, g, realPGF, prob]

private theorem one_sub_zpow_eq_inv {n j : ℕ} (hj : 1 ≤ j) :
    (n : ℝ) ^ ((1 : ℤ) - j) = ((n : ℝ) ^ (j - 1))⁻¹ := by
  have hji : (1 : ℤ) - (j : ℤ) = -((j - 1 : ℕ) : ℤ) := by
    rw [Int.natCast_sub hj]
    push_cast
    ring
  rw [hji, zpow_neg, zpow_natCast]

private theorem tendsto_rawMoment_low {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {j : ℕ} (hj : 1 ≤ j) (hj3 : j ≤ 3) :
    Tendsto (fun n : ℕ => rawMoment m Y j n / (n : ℝ) ^ (j - 1))
      atTop (𝓝 ((j.factorial : ℝ) / (((m : ℝ) - 1) * 2 ^ (j - 1)))) := by
  refine (critical_positive_low_tilted_moments hh j hj hj3).congr' ?_
  apply Eventually.of_forall
  intro n
  dsimp only
  rw [one_sub_zpow_eq_inv hj, div_eq_mul_inv, mul_comm]
  simp only [rawMoment, critWeight, mul_assoc]

private theorem moment_constant {β : ℝ} (hβ : β ≠ 0) {j : ℕ} (hj : 1 ≤ j) :
    ((-β) ^ j / (j.factorial : ℝ)) * ((j.factorial : ℝ) / (β * 2 ^ (j - 1))) =
      -(-β / 2) ^ (j - 1) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hfac : (i.succ.factorial : ℝ) ≠ 0 := by positivity
  simp only [Nat.succ_sub_one, pow_succ (-β), div_pow]
  field_simp

private theorem tendsto_lower_moment_sum {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {j : ℕ} (hj : 2 ≤ j)
    (hi : ∀ i, 1 ≤ i → i < j →
      Tendsto (fun n : ℕ => rawMoment m Y i n / (n : ℝ) ^ (i - 1)) atTop
        (𝓝 ((i.factorial : ℝ) / (((m : ℝ) - 1) * 2 ^ (i - 1)))))
    (c : ℕ → ℝ) :
    Tendsto (fun n : ℕ => (∑ i ∈ range j, c i * rawMoment m Y i n) / (n : ℝ) ^ (j - 1))
      atTop (𝓝 0) := by
  have H (i : ℕ) (hi' : i ∈ range j) :
      Tendsto (fun n : ℕ => c i * rawMoment m Y i n / (n : ℝ) ^ (j - 1)) atTop (𝓝 0) := by
    have hij := Finset.mem_range.mp hi'
    have hzero : Tendsto (fun n : ℕ => rawMoment m Y i n / (n : ℝ) ^ (i - 1)) atTop
        (𝓝 (if i = 0 then 1 else (i.factorial : ℝ) / (((m : ℝ) - 1) * 2 ^ (i - 1)))) := by
      by_cases h : i = 0
      · subst i
        simpa [rawMoment_zero] using tendsto_critH_zero hh
      · simpa [h] using hi i (by omega) hij
    have HT := (tendsto_scaled_zero (show i - 1 < j - 1 by omega) hzero).const_mul (c i)
    simpa only [mul_zero, mul_div_assoc] using HT
  simpa only [sum_div, sum_const_zero] using tendsto_finsetSum (range j) H


set_option maxHeartbeats 500000 in
private theorem tendsto_of_normalized_recurrence {D E Q G : ℕ → ℝ} {P A : ℝ} {d : ℕ}
    (hP : P ≠ 0) (hQ : ∀ n, Q n ≠ 0)
    (hQt : Tendsto (fun n : ℕ => Q n / (n : ℝ) ^ 2) atTop (𝓝 P))
    (hG : Tendsto G atTop (𝓝 1))
    (hQs : ∀ n, Q (n + 1) = Q n * G n)
    (hD : ∀ n, D (n + 1) = G n * D n + E n)
    (hE : Tendsto (fun n : ℕ => E n / (n : ℝ) ^ (d + 2)) atTop
      (𝓝 (((d : ℝ) + 1) * A))) :
    Tendsto (fun n : ℕ => D n / (n : ℝ) ^ (d + 3)) atTop (𝓝 A) := by
  have hQst : Tendsto (fun n : ℕ => Q (n + 1) / (n : ℝ) ^ 2) atTop (𝓝 P) := by
    have H := hQt.mul hG
    rw [mul_one] at H
    exact H.congr (fun n => by simp only [hQs]; ring)
  have hΔ :
      Tendsto (fun n : ℕ =>
        (D (n + 1) / Q (n + 1) - D n / Q n) / (n : ℝ) ^ d) atTop
        (𝓝 (((d : ℝ) + 1) * (A / P))) := by
    have H := hE.div hQst hP
    rw [mul_div_assoc] at H
    refine H.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hGn : G n ≠ 0 := by
      intro hz
      apply hQ (n + 1)
      rw [hQs, hz, mul_zero]
    simp only [Pi.div_apply, hD, hQs, pow_add]
    rw [← div_div (E n) ((n : ℝ) ^ d) ((n : ℝ) ^ 2),
      div_div_div_cancel_right₀ (pow_ne_zero 2 hn'), add_div, mul_comm (G n) (D n),
      mul_div_mul_right _ _ hGn, add_sub_cancel_left]
    rw [div_div, div_div, mul_comm ((n : ℝ) ^ d)]
  have hdn : (d : ℝ) + 1 ≠ 0 := by positivity
  have H := tendsto_div_pow_of_increment (u := fun n => D n / Q n) hΔ
  have he : (((d : ℝ) + 1) * (A / P)) / ((d : ℝ) + 1) = A / P := by
    field_simp
  rw [he] at H
  have H' := tendsto_scaled_product H hQt
  rw [div_mul_cancel₀ _ hP] at H'
  refine H'.congr ?_
  intro n
  simp only [Nat.add_assoc, show 1 + 2 = 3 by decide]
  rw [div_mul_cancel₀ _ (hQ n)]

private theorem tendsto_critical_coeff {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {J : ℕ} (hJ : 4 ≤ J)
    (hf : ∀ n, ContDiffOn ℝ J (critH m Y n) derivativeInterval)
    (hcoeff : ∀ i, 2 ≤ i → i < J →
      Tendsto (fun n : ℕ => derivativeCoeff (critH m Y n) i / (n : ℝ) ^ (i - 1))
        atTop (𝓝 (-(-((m : ℝ) - 1) / 2) ^ (i - 1)))) :
    Tendsto (fun n : ℕ => derivativeCoeff (critH m Y n) J / (n : ℝ) ^ (J - 1))
      atTop (𝓝 (-(-((m : ℝ) - 1) / 2) ^ (J - 1))) := by
  let pc := criticalParameter m Y
  let a : ℝ := -((m : ℝ) - 1) / 2
  let Q := tiltedPi m Y pc
  let G := fun n => g m Y pc n ^ (m - 1)
  let z := fun n => prob m Y pc n 0 ^ m
  let C := derivativeCoeff (varphi m) J
  let E := fun n => (powerResidual (critH m Y) m J n + z n * C) / (m : ℝ)
  let P := 3 / (2 * cubicConstant m Y)
  have hP : 0 < P := by dsimp [P]; positivity [cubicConstant_pos hh]
  have hm : (m : ℝ) ≠ 0 := by have := hh.two_le; positivity
  have hQ n := (tiltedPi_pos_of_standing hh (criticalParameter_pos hh).le
    hh.criticalParameter_lt_one.le n).ne'
  have hQt : Tendsto (fun n : ℕ => Q n / (n : ℝ) ^ 2) atTop (𝓝 P) := by
    have hz : ∀ᶠ n : ℕ in atTop, 3 * (n : ℝ) ^ 2 / (2 * cubicConstant m Y) ≠ 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      have : 0 < (n : ℝ) := by exact_mod_cast hn
      positivity [cubicConstant_pos hh]
    have H := ((isEquivalent_iff_tendsto_one hz).mp (critical_tiltedPi_asymptotics hh)).mul_const P
    rw [one_mul] at H
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have : 0 < (n : ℝ) := by exact_mod_cast hn
    have hPc := (cubicConstant_pos hh).ne'
    simp only [Pi.div_apply, Q, P, pc]
    field_simp
  have hG : Tendsto G atTop (𝓝 1) := by
    simpa only [one_pow, critH_zero] using (tendsto_critH_zero hh).pow (m - 1)
  have hR := (tendsto_power_coefficients hJ hf (critH_first hh) (tendsto_critH_zero hh) hcoeff m).2
  have hZ : Tendsto (fun n : ℕ => z n * C / (n : ℝ) ^ (J - 2)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n : ℕ => |C| * ((n : ℝ) ^ (J - 2))⁻¹)
    · intro n
      have hz0 : 0 ≤ z n := pow_nonneg (prob_nonneg ..) _
      have hz1 : z n ≤ 1 := pow_le_one₀ (prob_nonneg ..) (prob_le_one ..)
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hz0,
        abs_of_nonneg (pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (J - 2)), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) hz1)
        (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg n) _))
    · simpa only [mul_zero] using
        (tendsto_inverse_nat_pow (d := J - 2) (by omega)).const_mul |C|
  have hEt : Tendsto (fun n : ℕ => E n / (n : ℝ) ^ (J - 2)) atTop
      (𝓝 ((J - 3 : ℕ) * (-a ^ (J - 1)))) := by
    have H := (hR.add hZ).div_const (m : ℝ)
    have hpow : a ^ (J - 1) = a ^ (J - 2) * a := by
      rw [show J - 1 = (J - 2) + 1 by omega, pow_succ]
    have heq : ((m : ℝ) * ((m : ℝ) - 1) / 2 * ↑(J - 3) * a ^ (J - 2) + 0) / (m : ℝ) =
        ↑(J - 3) * (-a ^ (J - 1)) := by
      rw [hpow]
      dsimp only [a]
      field_simp
      ring
    rw [heq] at H
    exact H.congr (fun n => by simp only [E, add_div]; ring)
  have hJE : J - 2 = J - 4 + 2 := by omega
  have hJd : ((J - 3 : ℕ) : ℝ) = ((J - 4 : ℕ) : ℝ) + 1 := by
    rw [show J - 3 = J - 4 + 1 by omega, Nat.cast_add, Nat.cast_one]
  rw [hJE, hJd] at hEt
  have H := tendsto_of_normalized_recurrence
    (D := fun n => derivativeCoeff (critH m Y n) J) (E := E) (Q := Q)
    hP.ne' hQ hQt hG
    (fun n => tiltedPi_succ m Y pc n) (fun n => critical_coeff_recurrence hh (hf n)) hEt
  rwa [show J - 4 + 3 = J - 1 by omega] at H

private theorem tendsto_critical_moments_through {m : ℕ} {Y : PMF ℕ}
    (hh : StandingHyp m Y) {r : ℕ} (hr : 1 ≤ r)
    (hs : Summable fun k : ℕ => (k : ℝ) ^ r * (m : ℝ) ^ k * (Y k).toReal)
    (j : ℕ) (hj : j ≤ r) (hj1 : 1 ≤ j) :
    Tendsto (fun n : ℕ => rawMoment m Y j n / (n : ℝ) ^ (j - 1))
      atTop (𝓝 ((j.factorial : ℝ) / (((m : ℝ) - 1) * 2 ^ (j - 1)))) ∧
    (2 ≤ j →
      Tendsto (fun n : ℕ => derivativeCoeff (critH m Y n) j / (n : ℝ) ^ (j - 1))
        atTop (𝓝 (-(-((m : ℝ) - 1) / 2) ^ (j - 1)))) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases h1 : j = 1
    · subst j
      exact ⟨tendsto_rawMoment_low hh le_rfl (by decide), fun h => by omega⟩
    have hj2 : 2 ≤ j := by omega
    obtain ⟨c, hc⟩ := critH_coeff_expansion hh hr hs j hj
    let A := (-((m : ℝ) - 1)) ^ j / (j.factorial : ℝ)
    let M := (j.factorial : ℝ) / (((m : ℝ) - 1) * 2 ^ (j - 1))
    let L := -(-((m : ℝ) - 1) / 2) ^ (j - 1)
    let T := fun n => (∑ i ∈ range j, c i * rawMoment m Y i n) / (n : ℝ) ^ (j - 1) / (j.factorial : ℝ)
    have hA : A ≠ 0 := by
      dsimp only [A]
      exact div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (base_sub_one_pos hh).ne')) (by positivity)
    have hAM : A * M = L := moment_constant (base_sub_one_pos hh).ne' hj1
    have hT : Tendsto T atTop (𝓝 0) := by
      simpa only [zero_div] using
        (tendsto_lower_moment_sum hh hj2 (fun i hi hij => (ih i hij (hij.le.trans hj) hi).1) c).div_const
          (j.factorial : ℝ)
    have hEq (n : ℕ) :
        derivativeCoeff (critH m Y n) j / (n : ℝ) ^ (j - 1) =
          A * (rawMoment m Y j n / (n : ℝ) ^ (j - 1)) + T n := by
      rw [hc]
      dsimp only [A, T]
      ring
    by_cases hj3 : j ≤ 3
    · have hM := tendsto_rawMoment_low hh hj1 hj3
      refine ⟨hM, fun _ => ?_⟩
      have H := (hM.const_mul A).add hT
      rw [add_zero, hAM] at H
      exact H.congr (fun n => (hEq n).symm)
    · have hC := tendsto_critical_coeff hh (show 4 ≤ j by omega)
        (fun n => (contDiffOn_critH hh hr hs n).of_le (by exact_mod_cast hj))
        (fun i hi hij => (ih i hij (hij.le.trans hj) (by omega)).2 hi)
      refine ⟨?_, fun _ => hC⟩
      have H := (hC.sub hT).div_const A
      change Tendsto _ atTop (𝓝 ((L - 0) / A)) at H
      rw [sub_zero, ← hAM, mul_comm A M, mul_div_cancel_right₀ _ hA] at H
      refine H.congr (fun n => ?_)
      simp only [hEq, add_sub_cancel_right]
      rw [mul_comm A, mul_div_cancel_right₀ _ hA]

/-- At the critical parameter, the normalized tilted moment of each fixed positive order
converges under finiteness of the initial tilted moment through that order and order three. -/
theorem critical_higher_tilted_moments_proof {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (r : ℕ) (hr : 1 ≤ r)
    (hY : Summable fun k : ℕ => (k : ℝ) ^ max 3 r * (m : ℝ) ^ k * (Y k).toReal) :
    Tendsto
      (fun n : ℕ => (n : ℝ) ^ ((1 : ℤ) - r) *
        ∑' k : ℕ, (k : ℝ) ^ r * (m : ℝ) ^ k * prob m Y (criticalParameter m Y) n k)
      atTop (𝓝 ((r.factorial : ℝ) / (((m : ℝ) - 1) * 2 ^ (r - 1)))) := by
  have H := (tendsto_critical_moments_through h (r := max 3 r) (hr.trans (le_max_right _ _))
    hY r (le_max_right _ _) hr).1
  refine H.congr (fun n => ?_)
  rw [one_sub_zpow_eq_inv hr, div_eq_mul_inv, mul_comm]
  simp only [rawMoment, critWeight, mul_assoc]


end DerridaRetaux
