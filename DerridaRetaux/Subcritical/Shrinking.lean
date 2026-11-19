module

public import DerridaRetaux.Imported.DerivativeBounds
public import DerridaRetaux.Window.Upper
public import DerridaRetaux.Window.Matching

/-!
# Exponential moments in a shrinking neighbourhood

At criticality, expand the PGF at the tilt using the binomial theorem and sum
the derivative bounds. Stochastic domination transfers the estimates to the
whole subcritical parameter interval.
-/

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory Set

namespace DerridaRetaux

/-- A finite exponential moment of the positive component propagates to each generation. -/
theorem summable_mixture_realPGF {m : ℕ} (hm : 1 ≤ m) {Y : PMF ℕ} {s : ℝ}
    (hs : 1 ≤ s) (hY : Summable fun k : ℕ => s ^ k * (Y k).toReal)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    Summable fun k : ℕ => s ^ k * (law m Y p n k).toReal := by
  have hinit : Summable fun k : ℕ => s ^ k * (initLaw Y p k).toReal := by
    simpa only [pow_zero, one_mul] using
      summable_realTiltedMoment_initLaw Y hp.1 hp.2 0 s (by simpa only [pow_zero, one_mul] using hY)
  exact summable_iter_realPGF hm (initLaw Y p) hs hinit n

set_option maxHeartbeats 400000 in
private lemma realPGF_binomial_series (μ : PMF ℕ) {x t : ℝ}
    (hx : 0 ≤ x) (ht : 0 ≤ t)
    (hs : Summable fun k : ℕ => (x + t) ^ k * (μ k).toReal) :
    (Summable fun j : ℕ => t ^ j / j.factorial * factorialMoment μ j x) ∧
      realPGF μ (x + t) = ∑' j : ℕ, t ^ j / j.factorial * factorialMoment μ j x := by
  let F (k j : ℕ) : ℝ := t ^ j * x ^ (k - j) * (k.choose j : ℝ) * (μ k).toReal
  have hF (k j : ℕ) : 0 ≤ F k j := by dsimp [F]; positivity
  have hz (k j : ℕ) (hj : j ∉ Finset.range (k + 1)) : F k j = 0 := by
    have hkj : k < j := by simpa [Finset.mem_range, Nat.lt_succ_iff, not_le] using hj
    simp [F, Nat.choose_eq_zero_of_lt hkj]
  have hrow (k : ℕ) : Summable (F k) := summable_of_ne_finset_zero (hz k)
  have hrow_eq (k : ℕ) : (∑' j, F k j) = (x + t) ^ k * (μ k).toReal := by
    rw [tsum_eq_sum (hz k)]
    rw [add_comm x t, add_pow, Finset.sum_mul]
  have htotal : Summable (fun p : ℕ × ℕ => F p.1 p.2) :=
    (summable_prod_of_nonneg (fun p => hF p.1 p.2)).2 ⟨hrow, hs.congr fun k => (hrow_eq k).symm⟩
  have hswap : Summable (fun p : ℕ × ℕ => F p.2 p.1) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr htotal
  obtain ⟨hcol, hcols⟩ := (summable_prod_of_nonneg (fun p => hF p.2 p.1)).1 hswap
  have hcol_eq (j : ℕ) :
      (∑' k, F k j) = t ^ j / j.factorial * factorialMoment μ j x := by
    rw [factorialMoment, ← tsum_mul_left]
    apply tsum_congr
    intro k
    simp only [F, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    have hj : (j.factorial : ℝ) ≠ 0 := by positivity
    calc
      _ = t ^ j / (j.factorial : ℝ) * (j.factorial : ℝ) *
          (x ^ (k - j) * (k.choose j : ℝ) * (μ k).toReal) := by
        rw [div_mul_cancel₀ _ hj]
        ring
      _ = _ := by ring
  refine ⟨hcols.congr hcol_eq, ?_⟩
  calc
    realPGF μ (x + t) = ∑' k, ∑' j, F k j := by simp only [realPGF, hrow_eq]
    _ = ∑' j, ∑' k, F k j := (htotal.tsum_comm' hrow hcol).symm
    _ = _ := tsum_congr hcol_eq

private lemma extPGF_mono_parameter {m : ℕ} (hm : 2 ≤ m) (Y : PMF ℕ)
    {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) (hpq : p ≤ q)
    (n : ℕ) {z : ℝ≥0∞} (hz : 1 ≤ z) :
    extPGF (law m Y p n) z ≤ extPGF (law m Y q n) z := by
  have hcdf := pmfCdf_iterated_le hm (initLaw_cdf_antitone_param Y hp hq hpq) n
  obtain ⟨ρ, _, hfst, hsnd, hord⟩ := exists_ordered_pmf_coupling hcdf
  have hPGF (μ : PMF ℕ) : extPGF μ z = ∫⁻ k : ℕ, z ^ k ∂μ.toMeasure := by
    rw [lintegral_countable', extPGF]
    apply tsum_congr
    intro k
    rw [μ.toMeasure_apply_singleton k (measurableSet_singleton k), mul_comm]
  change Measure.map Prod.fst ρ = (law m Y p n).toMeasure at hfst
  change Measure.map Prod.snd ρ = (law m Y q n).toMeasure at hsnd
  rw [hPGF, hPGF, ← hfst, ← hsnd]
  have hmeas : Measurable (fun k : ℕ => z ^ k) := measurable_of_countable _
  rw [lintegral_map hmeas measurable_fst, lintegral_map hmeas measurable_snd]
  exact lintegral_mono_ae (hord.mono fun _ hab => pow_le_pow_right' hz hab)

/-- The all-order critical derivative bound and the all-generation subcritical
exponential-moment and survival bounds, with constants uniform in both indices. -/
theorem subcritical_all_generation_bounds {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {s₀ : ℝ} (hms : (m : ℝ) < s₀)
    (hY : Summable fun k : ℕ => s₀ ^ k * (Y k).toReal) :
    ∃ C₀ C ω : ℝ, 0 < C₀ ∧ 0 < C ∧ 0 < ω ∧
      (∀ n k : ℕ, 1 ≤ k →
        0 ≤ iteratedDeriv k (criticalG m Y n) (m : ℝ) ∧
        iteratedDeriv k (criticalG m Y n) (m : ℝ) ≤
          (k.factorial : ℝ) * C₀ ^ k * (n + 1 : ℝ) ^ (k - 1)) ∧
      ∀ (n : ℕ) (p : ℝ), 0 ≤ p → p ≤ criticalParameter m Y →
        realPGF (law m Y p n) ((m : ℝ) + ω / (n + 1 : ℝ)) - 1 ≤ C / (n + 1 : ℝ) ∧
        survival m Y p n ≤ C / (n + 1 : ℝ) ^ 2 ∧
        extPGF (law m Y p n) (ENNReal.ofReal s₀) ≠ ∞ := by
  obtain ⟨C₀, hC₀, hderiv⟩ := critical_mixture_derivatives hh hms hY
  obtain ⟨_, A, _, _, _, hA, _, _, hcoarse⟩ := critical_coarse_bounds hh
  obtain ⟨η, B, hη, hB, hupper⟩ := upper hh
  let pc := criticalParameter m Y
  have hpc : pc ∈ Icc (0 : ℝ) 1 := ⟨(criticalParameter_pos hh).le, hh.criticalParameter_lt_one.le⟩
  have hm : 1 ≤ m := by have := hh.two_le; omega
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) ≤ m := zero_le_one.trans hm₁
  have hs₁ := hm₁.trans hms.le
  obtain ⟨b, hmb, hbs⟩ := exists_between hms
  let ω := min ((s₀ - m) / 2) ((2 * C₀)⁻¹)
  have hω : 0 < ω := lt_min (by linarith) (by positivity)
  have hωs : ω < s₀ - m := (min_le_left _ _).trans_lt (by linarith)
  have hratio : C₀ * ω ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right ((s₀ - m) / 2) ((2 * C₀)⁻¹)) hC₀.le
    convert h using 1
    field_simp
  let C := max (A + 2) B
  refine ⟨C₀, C, ω, hC₀, lt_of_lt_of_le (by linarith : 0 < A + 2) (le_max_left _ _),
    hω, hderiv, ?_⟩
  intro n p hp₀ hple
  have hp : p ∈ Icc (0 : ℝ) 1 := ⟨hp₀, hple.trans hpc.2⟩
  have hsPc := summable_mixture_realPGF hm hs₁ hY hpc n
  have hsP := summable_mixture_realPGF hm hs₁ hY hp n
  let d : ℝ := (n : ℝ) + 1
  let t := ω / d
  have hd₁ : 1 ≤ d := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hd : 0 < d := zero_lt_one.trans_le hd₁
  have ht : 0 ≤ t := div_nonneg hω.le hd.le
  have hz₁ : 1 ≤ (m : ℝ) + t := hm₁.trans (le_add_of_nonneg_right ht)
  have hz₀ := zero_le_one.trans hz₁
  have hzs : (m : ℝ) + t < s₀ := by
    have htω : t ≤ ω := div_le_self hω.le hd₁
    linarith [htω.trans_lt hωs]
  have hzabs : |(m : ℝ) + t| < s₀ := by rwa [abs_of_nonneg hz₀]
  have hzPc := summable_realPGF_of_abs_lt (criticalLawAt m Y n) hzabs
    (zero_lt_one.trans_le hs₁) hsPc
  have hzP := summable_realPGF_of_abs_lt (law m Y p n) hzabs
    (zero_lt_one.trans_le hs₁) hsP
  have hmono : realPGF (law m Y p n) ((m : ℝ) + t) ≤ criticalG m Y n ((m : ℝ) + t) := by
    have hfinPc := (summable_realPGF_iff _ hz₀).mp hzPc
    have hfinP := (summable_realPGF_iff _ hz₀).mp hzP
    change _ ≤ realPGF (criticalLawAt m Y n) ((m : ℝ) + t)
    rw [← extPGF_toReal _ hz₀ hfinP, ← extPGF_toReal _ hz₀ hfinPc]
    apply ENNReal.toReal_mono hfinPc
    apply extPGF_mono_parameter hh.two_le Y hp hpc hple n
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hz₁
  obtain ⟨hseries, hexpand⟩ := realPGF_binomial_series (criticalLawAt m Y n) hm₀ ht hzPc
  let a (k : ℕ) := t ^ k / k.factorial * factorialMoment (criticalLawAt m Y n) k (m : ℝ)
  have ha₀ : a 0 = g m Y pc n := by simp [a, g, factorialMoment, realPGF, pc]
  have hinit : Summable fun k : ℕ => s₀ ^ k * (initLaw Y pc k).toReal := by
    simpa only [law_zero] using summable_mixture_realPGF hm hs₁ hY hpc 0
  have hmoment (k : ℕ) :
      factorialMoment (criticalLawAt m Y n) k (m : ℝ) =
        iteratedDeriv k (criticalG m Y n) (m : ℝ) :=
    (iteratedDeriv_iterLaw hm (initLaw Y pc) hmb hbs hs₁ hinit n k).symm
  have hterm (k : ℕ) : a (k + 1) ≤ (1 / 2 : ℝ) ^ k * d⁻¹ := by
    have hfact : 0 < ((k + 1).factorial : ℝ) := by positivity
    have hbound := mul_le_mul_of_nonneg_left (hderiv n (k + 1) (by omega)).2
      (div_nonneg (pow_nonneg ht (k + 1)) hfact.le)
    simp only [Nat.add_sub_cancel] at hbound
    calc
      a (k + 1) ≤ t ^ (k + 1) * C₀ ^ (k + 1) * d ^ k := by
        dsimp only [a]
        rw [hmoment]
        refine hbound.trans_eq ?_
        calc
          _ = (t ^ (k + 1) / ((k + 1).factorial : ℝ) * ((k + 1).factorial : ℝ)) *
              (C₀ ^ (k + 1) * d ^ k) := by
            change _ * (_ * _ * d ^ k) = _
            ring
          _ = _ := by rw [div_mul_cancel₀ _ hfact.ne']; ring
      _ = (C₀ * ω) ^ (k + 1) * d⁻¹ := by
        rw [← mul_pow, show t * C₀ = (C₀ * ω) / d by dsimp [t]; ring, div_pow,
          pow_succ d k]
        field_simp
      _ ≤ (1 / 2 : ℝ) ^ k * d⁻¹ := by
        gcongr
        exact (pow_le_pow_left₀ (by positivity) hratio _).trans (by
          rw [pow_succ]
          exact mul_le_of_le_one_right (by positivity) (by norm_num))
  have htail : (∑' k, a (k + 1)) ≤ 2 / d := by
    calc
      _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ k * d⁻¹ :=
        ((summable_nat_add_iff 1).mpr hseries).tsum_le_tsum hterm
          (summable_geometric_two.mul_right _)
      _ = _ := by rw [tsum_mul_right, tsum_geometric_two, div_eq_mul_inv]
  have hcrit : criticalG m Y n ((m : ℝ) + t) - 1 ≤ (A + 2) / d := by
    change realPGF (criticalLawAt m Y n) ((m : ℝ) + t) - 1 ≤ _
    rw [hexpand, show (∑' k, a k) = a 0 + ∑' k, a (k + 1) from hseries.tsum_eq_zero_add, ha₀,
      add_div]
    have hbase : g m Y pc n - 1 ≤ A / d := (hcoarse n).2.1
    linarith
  have hsurv : survival m Y p n ≤ survival m Y pc n := by
    simpa [tailProb, survival] using parameter_stochastic_order hh.two_le Y hp hpc hple n 1
  refine ⟨(sub_le_sub_right hmono 1).trans
    (hcrit.trans (div_le_div_of_nonneg_right (le_max_left _ _) hd.le)), ?_,
    (summable_realPGF_iff _ (zero_le_one.trans hs₁)).mp hsP⟩
  have hwindow : |pc - criticalParameter m Y| * d ^ 2 ≤ η := by simpa [pc] using hη.le
  exact hsurv.trans ((hupper pc n hpc hwindow).2.2.trans
    (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg d)))

end DerridaRetaux
