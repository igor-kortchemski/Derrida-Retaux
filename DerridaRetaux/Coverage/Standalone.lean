module

public import DerridaRetaux.Genealogy.CouplingLaw
public import DerridaRetaux.FreeEnergy.Transfer
public import DerridaRetaux.Main.Energy

/-! # Standalone statements for the manuscript coverage table -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology

namespace DerridaRetaux.Genealogy

/-- Extend the birth record recursively after prescribing a next-event record. -/
private def birthsFromEvents (root : Option (ℕ × ℕ))
    (event : Word → Option (ℕ × List ℕ)) : Word → Option (ℕ × ℕ)
  | [] => root
  | i :: u => (birthsFromEvents root event u).bind fun _ =>
      (event u).bind fun e => e.2[i]?.map fun y => (e.1 + 1, y)

/-- The generation clause of `lem:tree-kernel`. Given an actual history through the
births of generation `g`, any prescribed row on the grid has conditional probability
equal to the product of the individual cells' next-event kernels. -/
theorem tree_generations_actual {m : ℕ} {h : ℝ} {f : ℝ → ℝ → ℝ}
    (F : LocalLimitFamily m h f) {T R : ℝ} (hT : T < h) (hT0 : 0 ≤ T) (hR : 0 ≤ R) :
    ∀ᶠ q in atTop, ∀ (Y : PMF ℕ) (p : ℝ), initLaw Y p = F.init q →
      ∀ (k : ℕ), 0 < k →
        let N := F.scale q
        let J := ⌊N * T⌋₊
        let H := ⌊N * h⌋₊
        ((k + J : ℕ) : ℝ) ≤ R * N →
        leafLaw m H Y p {a | vertexMass a [] = k} ≠ 0 →
        ∀ a : Leaves m H, vertexMass a [] = k →
          ∀ g : ℕ, ∃ S : Finset Word,
            (∀ u, u ∈ S ↔ u.length = g ∧ (truncate (discreteCells N a) T u).isSome) ∧
            let birth := discreteBirthAt a J
            let E := discreteTracePrefix (m := m) (H := H) J k birth (discreteEventAt a J) g
            let μ := rootConditioned m H Y p k
            μ E ≠ 0 →
            ∀ row : Word → Option (ℕ × List ℕ),
              (∀ u ∈ S, DiscreteEventOnGrid N T R ((birth u).getD (0, 0)) (row u)) →
              cond μ E {b | ∀ u ∈ S, discreteEventAt b J u = row u} =
                ∏ u ∈ S, discreteEventWeight F q T ((birth u).getD (0, 0)) (row u) := by
  classical
  filter_upwards [discreteTracePrefix_succ_measure F hT hT0 hR,
    discrete_truncated_table_atom_measure F hT hT0 hR,
    F.tendsto_scale.eventually (eventually_gt_atTop 0)] with
    q hprefix hatom hN Y p hY k hk N J H hbound hroot a ha g
  obtain ⟨W, hW, _⟩ := hatom Y p hY k hk hbound hroot a ha
  let S := W.filter fun u => u.length = g
  have hS (u : Word) : u ∈ S ↔ u.length = g ∧ (truncate (discreteCells N a) T u).isSome := by
    rw [Finset.mem_filter, hW, and_comm]
  refine ⟨S, hS, ?_⟩
  dsimp only
  intro hpos row hgrid
  let birth := discreteBirthAt a J
  let event := discreteEventAt a J
  let event' (u : Word) := if u.length = g then row u else event u
  let birth' := birthsFromEvents (birth []) event'
  have hstep (i : ℕ) (u : Word) :
      birth' (i :: u) = (birth' u).bind fun _ =>
        (event' u).bind fun e => e.2[i]?.map fun y => (e.1 + 1, y) := rfl
  have hbefore (u : Word) (hu : u.length < g) : event' u = event u :=
    ite_eq_right (ne_of_lt hu)
  have hagree (u : Word) (hu : u.length ≤ g) : birth' u = birth u := by
    induction u with
    | nil => rfl
    | cons i u ih =>
      have hu' : u.length < g := Nat.lt_of_succ_le hu
      rw [hstep, ih hu'.le, hbefore u hu']
      exact (discreteBirthAt_cons a J i u).symm
  have hmem (u : Word) : u ∈ S ↔ u.length = g ∧ (birth' u).isSome := by
    rw [hS, truncate_discreteCells_eq_read a hN hT0]
    apply and_congr_right
    intro hu
    rw [hagree u hu.le]
    change ((birth u).map _).isSome = true ↔ (birth u).isSome = true
    cases birth u <;> rfl
  have hrow (u : Word) (hu : u ∈ S) : event' u = row u :=
    ite_eq_left ((hmem u).mp hu).1
  let ν := leafLaw m H Y p
  let A : Set (Leaves m H) := {b | vertexMass b [] = k}
  let E := discreteTracePrefix (m := m) (H := H) J k birth event g
  let C : Set (Leaves m H) := {b | ∀ u ∈ S, discreteEventAt b J u = row u}
  have hE : discreteTracePrefix (m := m) (H := H) J k birth' event' g = E := by
    ext b
    simp only [E, discreteTracePrefix, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨hr, hb, he⟩ <;> refine ⟨hr, ?_, ?_⟩
    · intro u hu
      simpa only [hagree u hu] using hb u hu
    · intro u hu hs
      simpa only [hbefore u hu] using he u hu (by rwa [hagree u hu.le])
    · intro u hu
      simpa only [hagree u hu] using hb u hu
    · intro u hu hs
      simpa only [hbefore u hu] using he u hu (by rwa [hagree u hu.le] at hs)
  have hnext : discreteTracePrefix (m := m) (H := H) J k birth' event' (g + 1) = E ∩ C := by
    rw [discreteTracePrefix_succ _ _ _ _ hstep, hE]
    ext b
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · intro hb u hu
      obtain ⟨hlen, hsome⟩ := (hmem u).mp hu
      rw [← hrow u hu]
      exact hb u hlen hsome
    · intro hb u hlen hsome
      have hu := (hmem u).mpr ⟨hlen, hsome⟩
      rw [hrow u hu]
      exact hb u hu
  have hgrid' (u : Word) (hu : u ∈ S) :
      DiscreteEventOnGrid N T R ((birth' u).getD (0, 0)) (event' u) := by
    rw [hagree u ((hmem u).mp hu).1.le, hrow u hu]
    exact hgrid u hu
  have hprob := hprefix Y p hY k g birth' event' S hstep hmem hgrid'
  change ν (discreteTracePrefix J k birth' event' (g + 1)) =
    ν (discreteTracePrefix J k birth' event' g) *
      (∏ u ∈ S, discreteEventWeight F q T ((birth' u).getD (0, 0)) (event' u)) at hprob
  rw [hnext, hE] at hprob
  have hsub : A ∩ E = E := Set.inter_eq_right.mpr fun _ hb => hb.1
  have hne : ν E ≠ 0 := by
    intro hz
    apply hpos
    change cond ν A E = 0
    rw [cond_apply' (Set.to_countable E).measurableSet, hsub, hz, mul_zero]
  change cond (cond ν A) E C = _
  rw [cond_cond_eq_cond_inter (Set.to_countable A).measurableSet
    (Set.to_countable E).measurableSet, hsub, cond_apply' (Set.to_countable C).measurableSet,
    hprob, ← mul_assoc, ENNReal.inv_mul_cancel hne (measure_ne_top _ _), one_mul]
  apply Finset.prod_congr rfl
  intro u hu
  rw [hagree u ((hmem u).mp hu).1.le, hrow u hu]

end DerridaRetaux.Genealogy

namespace DerridaRetaux

/-- `eq:truncation-error`. The same sublinear exponent error works at every
generation, and bounds the free-energy loss with the generation exponent set to zero. -/
theorem truncation_error {m : ℕ} (hm : 2 ≤ m) {μ : ℝ → PMF ℕ} {L : ℝ} (hL : 0 < L)
    (hfin : ∀ᶠ N in atTop, extPGF (μ N) (ENNReal.ofReal m) ≠ ∞)
    (hg : Tendsto (fun N => Real.log (realPGF (μ N) m) / N) atTop (𝓝 0)) :
    ∃ err : ℝ → ℝ, Tendsto (fun N => err N / N) atTop (𝓝 0) ∧
      ∀ᶠ N in atTop,
        (∀ j : ℕ, pmfMean ((step m)^[j] (μ N)) -
          pmfMean ((step m)^[j] (truncatedLaw (μ N) (L * N))) ≤
          Real.exp (((j : ℝ) - L * N) * Real.log m + err N)) ∧
        freeEnergy m (μ N) - freeEnergy m (truncatedLaw (μ N) (L * N)) ≤
          Real.exp (-(L * N) * Real.log m + err N) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hm0 : (0 : ℝ) < m := zero_lt_one.trans_le hm1
  refine ⟨fun N => Real.log (L * N) + Real.log (realPGF (μ N) m), ?_, ?_⟩
  · have hlog : Tendsto (fun N : ℝ => Real.log N / N) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hconst : Tendsto (fun N : ℝ => Real.log L / N) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using
        tendsto_inv_atTop_zero.const_mul (Real.log L)
    have hsum := (hconst.add hlog).add hg
    simp only [add_zero] at hsum
    apply hsum.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    rw [add_div, Real.log_mul hL.ne' hN.ne', add_div]
  · filter_upwards [hfin, eventually_ge_atTop (2 / L)] with N hfinN hN
    have hu : 2 ≤ L * N := by
      rw [mul_comm]
      exact (div_le_iff₀ hL).mp hN
    have hu0 : 0 < L * N := by linarith
    have hpgf := summable_realPGF (μ N) hm0.le hfinN
    have hmean : Summable (pmfMeanTerm (μ N)) := by
      apply hpgf.of_nonneg_of_le
      · intro k
        unfold pmfMeanTerm
        positivity
      · intro k
        have hk : k ≤ m ^ k := k.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hm k)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) ENNReal.toReal_nonneg
    have htail := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinN)
      (extTruncationRemainder_le hm (μ N) hu)
    rw [extTruncationRemainder_toReal hmean, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), extPGF_toReal _ hm0.le hfinN] at htail
    have hG : 0 < realPGF (μ N) m :=
      zero_lt_one.trans_le (one_le_realPGF (μ N) hm1 hpgf)
    have hrewrite (j : ℕ) :
        (m : ℝ) ^ j * (L * N * (m : ℝ) ^ (-(L * N)) * realPGF (μ N) m) =
          Real.exp (((j : ℝ) - L * N) * Real.log m +
            (Real.log (L * N) + Real.log (realPGF (μ N) m))) := by
      rw [sub_mul, Real.exp_add, Real.exp_sub, Real.exp_add, Real.exp_log hu0,
        Real.exp_log hG, Real.exp_nat_mul, Real.exp_log hm0, Real.rpow_def_of_pos hm0]
      rw [mul_neg, mul_comm (Real.log m) (L * N), Real.exp_neg, div_eq_mul_inv]
      ring
    refine ⟨fun j => ?_, ?_⟩
    · rw [← hrewrite j]
      exact (truncationRemainder_iterated_bound hm hmean (L * N) j).2.trans
        (mul_le_mul_of_nonneg_left htail (by positivity))
    · have hzero := hrewrite 0
      simp only [pow_zero, one_mul, Nat.cast_zero, zero_sub] at hzero
      rw [← hzero]
      exact (freeEnergy_truncatedLaw_bounds hm hmean (L * N)).2.trans htail

/-- The remark after Theorem 1.3. The positive free-energy constant and the
subcritical rate constant have product `2π log m`. -/
theorem energy_constants_product {m : ℕ} {Y : PMF ℕ} (h : StandingHyp m Y)
    (s₀ : ℝ) (hs₀ : (m : ℝ) < s₀) (hY : Summable fun k : ℕ => s₀ ^ k * (Y k).toReal) :
    ∃ F r : ℝ → ℝ,
      (∀ p : ℝ, 0 ≤ p → p ≤ 1 →
        Tendsto (fun n : ℕ => mean m Y p n / (m : ℝ) ^ n) atTop (𝓝 (F p))) ∧
      (∀ p : ℝ, 0 < p → p < criticalParameter m Y →
        0 < r p ∧
        Tendsto (fun n : ℕ => -Real.log (survival m Y p n) / n) atTop (𝓝 (r p)) ∧
        Tendsto (fun n : ℕ => -Real.log (mean m Y p n) / n) atTop (𝓝 (r p))) ∧
      Tendsto (fun p => -(Real.sqrt (p - criticalParameter m Y) * Real.log (F p)))
        (𝓝[>] criticalParameter m Y) (𝓝 (Real.pi * Real.log m / kappa m Y)) ∧
      Tendsto (fun p => r p / Real.sqrt (criticalParameter m Y - p))
        (𝓝[<] criticalParameter m Y) (𝓝 (2 * kappa m Y)) ∧
      (Real.pi * Real.log m / kappa m Y) * (2 * kappa m Y) = 2 * Real.pi * Real.log m := by
  obtain ⟨F, hF, hlimit⟩ := free_energy_constant h
  obtain ⟨r, hr, hrate⟩ := subcritical_rate h s₀ hs₀ hY
  refine ⟨F, r, hF, hr, ?_, hrate, ?_⟩
  · simpa only [neg_neg] using hlimit.neg
  · field_simp [(kappa_pos h).ne']

end DerridaRetaux
