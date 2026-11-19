module

public import DerridaRetaux.Genealogy.Population
public import DerridaRetaux.Genealogy.CellSystem

/-!
# Common-seed coupling of the truncated genealogies (`prop:tree-coupling`)

Source: manuscript Proposition 7.7, `prop:tree-coupling` (lines 2109–2130).

The seeds are those of the general limiting cell system: `ω : GeneralSeeds = Seeds × Aux`.
For a word `u` the four uniforms of the manuscript are

* `U⁽¹⁾ = ω.1 (u, false)` (lifetime clock; shared with the limit),
* `U⁽³⁾ = ω.1 (u, true)` (binary split; shared with the limit),
* `U⁽²⁾ = ω.2 (u, false)` (binary versus higher arity),
* `U⁽⁴⁾ = ω.2 (u, true)` (higher-arity daughters).

Row `q` of a `LocalLimitFamily` (scale `N = F.scale q`, observation depth `j_T = ⌊N T⌋`) is
coupled with the limit by `seededCells`: a cell born at depth `j₀` with mass `k₀` branches at
the first depth `l ∈ [j₀, j_T)` with `U⁽¹⁾ < 1 - S^N_{j₀,k₀}(l+1)` (`seededBranch`), the
parent mass then being `k̂ = k₀ + l - j₀`; the binary branch is chosen when
`P(J ≥ 3 | J ≥ 2, k̂) ≤ U⁽²⁾`, and the first daughter mass is the inverse distribution function
of the weights `ϑ^N_l(i, k̂)` evaluated at `U⁽³⁾` (`seededFirstMass`).

Main results.

* `unarySurvival_uniform_tendsto` (item 4): uniform convergence of the discrete lifetime
  distribution functions when the scaled birth data converge.
* `seededBranch_eventually_none`, `seededBranch_tendsto` (items 5–6): one-event clock stability.
* `eventually_binary` (item 7): the common threshold `U⁽²⁾ > 0` eventually selects the binary
  branch.
* `rateCDF_ratio_tendsto`, `seededFirstMass_tendsto` (items 8–9): normalized binary split
  convergence at a positive limiting parent mass, and convergence of the daughter masses;
  `seededEvent_tendsto`, `seededEvent_eventually_none` combine them.
* `ae_goodSeeds`, `seeded_birth_tendsto`, `seeded_coupling_of_goodSeeds` (item 10): on the
  almost-sure event excluding all countably many threshold null events, induction over the
  generations of the finite limiting skeleton gives eventual equality of the label sets and of
  the internal labels (no extra discrete descendants after the last limiting generation) and
  convergence of all coordinates.
* `seeded_coupling_ae`, `seeded_coupling_error_ae`: the almost-sure coupling statement of
  `prop:tree-coupling` for the seeded tables, with `Δ_q → 0`.
* `volume_seededBranch_some`, `volume_seededBranch_none`, `volume_seededFirstMass_eq`,
  `generalSeedMeasure_seededEventAt_none`, `generalSeedMeasure_seededEventAt_binary` (item 2,
  partial): exact laws of the seeded clock, of the seeded binary split, and of the no-division
  and binary outcomes of a seeded event under the product seed law.

Not proved here: the law of the higher-arity outcome, the identification of the law of the
whole seeded table with the root-conditioned discrete skeleton law (item 3), and hence the
discrete marginals (item 11) and the attachment of full arrays (item 12).
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology unitInterval

namespace DerridaRetaux.Genealogy

open DerridaRetaux
open TransferProfile (generalCells generalSeedMeasure seedMeasure divisionTimeReal)

variable {m : ℕ} {h : ℝ} {f : ℝ → ℝ → ℝ}

/-! ## Item 1: the seeded discrete construction -/

open Classical in
/-- The seeded branching depth of a discrete cell born at depth `j₀` with mass `k₀`: the least
`l ∈ [j₀, j_T)` with `U < 1 - S^N_{j₀,k₀}(l+1)`, and `none` if there is none (no division by
`T`). Its division time is `(l + 1) / N`. -/
def seededBranch (F : LocalLimitFamily m h f) (T : ℝ) (q j₀ k₀ : ℕ) (U : ℝ) : Option ℕ :=
  if hl : ∃ l, j₀ ≤ l ∧ l < ⌊F.scale q * T⌋₊ ∧
      U < 1 - unarySurvivalProduct F q j₀ k₀ (l + 1) then
    some (Nat.find hl)
  else none

open Classical in
/-- The inverse distribution function of the first binary daughter mass, with weights
`ϑ^N_l(i, k)`, `1 ≤ i ≤ k`, evaluated at `U`. -/
def seededFirstMass (F : LocalLimitFamily m h f) (q l k : ℕ) (U : ℝ) : ℕ :=
  if hi : ∃ i, 1 ≤ i ∧ i ≤ k ∧
      U * divisionRateCDF F q l k ((k : ℝ) / F.scale q) ≤
        divisionRateCDF F q l k ((i : ℝ) / F.scale q) then
    Nat.find hi
  else k

/-- Sampling from a finite list with nonnegative weights: the first element at which the
cumulative weight reaches the threshold `t`. -/
def pickByWeight {α : Type*} (d : α) (w : α → ℝ) : List α → ℝ → α
  | [], _ => d
  | a :: L, t => if t ≤ w a then a else pickByWeight d w L (t - w a)

/-- The ordered positive daughter masses of a division into at least three daughters from a
parent of mass `k`, i.e. the ordered positive compositions of `k + 1` with `3 ≤ r ≤ m` parts. -/
def higherCandidates (m k : ℕ) : List (List ℕ) :=
  (List.range (m + 1)).flatMap fun r =>
    if 3 ≤ r then ((positiveCompositions r (k + 1)).image fun u => List.ofFn u).toList else []

/-- The higher-arity daughters, sampled from the conditional composition weights. -/
def higherDaughters (F : LocalLimitFamily m h f) (q l k : ℕ) (U : ℝ) : List ℕ :=
  let w : List ℕ → ℝ := fun L => divisionCompositionWeight F q l k L.get
  pickByWeight [] w (higherCandidates m k) (U * ((higherCandidates m k).map w).sum)

/-- The ordered positive daughter masses of a seeded division at depth `l` of a parent of mass
`k`: binary when `P(J ≥ 3 | J ≥ 2) ≤ U₂`, with first mass `seededFirstMass … U₃`. -/
def seededDaughters (F : LocalLimitFamily m h f) (q l k : ℕ) (U₂ U₃ U₄ : ℝ) : List ℕ :=
  if divisionHigher F q l k / divisionSigma F q l k ≤ U₂ then
    [seededFirstMass F q l k U₃, k + 1 - seededFirstMass F q l k U₃]
  else higherDaughters F q l k U₄

/-- The seeded next event of a discrete cell born at depth `j₀` with mass `k₀`: `none` if it
does not branch before `j_T`, otherwise the branching depth and the ordered positive daughter
masses (all born at depth `l + 1`). -/
def seededEvent (F : LocalLimitFamily m h f) (T : ℝ) (q j₀ k₀ : ℕ) (U₁ U₂ U₃ U₄ : ℝ) :
    Option (ℕ × List ℕ) :=
  (seededBranch F T q j₀ k₀ U₁).map fun l => (l, seededDaughters F q l (k₀ + l - j₀) U₂ U₃ U₄)

/-- The seeded next event of the cell with label `u` and integer birth data `p`. -/
def seededEventAt (F : LocalLimitFamily m h f) (T : ℝ) (q : ℕ) (ω : GeneralSeeds) (u : Word)
    (p : ℕ × ℕ) : Option (ℕ × List ℕ) :=
  seededEvent F T q p.1 p.2 (ω.1 (u, false)) (ω.2 (u, false)) (ω.1 (u, true)) (ω.2 (u, true))

/-- The integer birth data (depth, mass) of the seeded discrete cells of row `q`, with root mass
`k q`. -/
def seededBirth (F : LocalLimitFamily m h f) (T : ℝ) (k : ℕ → ℕ) (q : ℕ) (ω : GeneralSeeds) :
    Word → Option (ℕ × ℕ)
  | [] => some (0, k q)
  | i :: u => (seededBirth F T k q ω u).bind fun p =>
      (seededEventAt F T q ω u p).bind fun e => e.2[i]?.map fun y => (e.1 + 1, y)

/-- The seeded discrete truncated cell table of row `q`: birth `j₀/N`, mass `k₀/N` and
division time `(l+1)/N`. -/
def seededCells (F : LocalLimitFamily m h f) (T : ℝ) (k : ℕ → ℕ) (q : ℕ) (ω : GeneralSeeds)
    (u : Word) : Option Cell :=
  (seededBirth F T k q ω u).map fun p =>
    ⟨(p.1 : ℝ) / F.scale q, (p.2 : ℝ) / F.scale q,
      (seededEventAt F T q ω u p).map fun e => ((e.1 + 1 : ℕ) : ℝ) / F.scale q⟩

/-! ### Elementary properties of the seeded clock and split -/

theorem seededBranch_eq_none_iff {F : LocalLimitFamily m h f} {T : ℝ} {q j₀ k₀ : ℕ} {U : ℝ} :
    seededBranch F T q j₀ k₀ U = none ↔
      ∀ l, j₀ ≤ l → l < ⌊F.scale q * T⌋₊ → 1 - unarySurvivalProduct F q j₀ k₀ (l + 1) ≤ U := by
  unfold seededBranch
  split_ifs with hl
  · constructor
    · intro H
      exact absurd H (by simp)
    · intro H
      obtain ⟨l, h1, h2, h3⟩ := hl
      exact absurd (H l h1 h2) (not_le.mpr h3)
  · exact ⟨fun _ l h1 h2 => le_of_not_gt fun h3 => hl ⟨l, h1, h2, h3⟩, fun _ => rfl⟩

theorem seededBranch_spec {F : LocalLimitFamily m h f} {T : ℝ} {q j₀ k₀ : ℕ} {U : ℝ} {l : ℕ}
    (H : seededBranch F T q j₀ k₀ U = some l) :
    j₀ ≤ l ∧ l < ⌊F.scale q * T⌋₊ ∧ U < 1 - unarySurvivalProduct F q j₀ k₀ (l + 1) := by
  unfold seededBranch at H
  split_ifs at H with hl
  obtain rfl := Option.some.inj H
  exact Nat.find_spec hl

theorem seededBranch_min {F : LocalLimitFamily m h f} {T : ℝ} {q j₀ k₀ : ℕ} {U : ℝ} {l : ℕ}
    (H : seededBranch F T q j₀ k₀ U = some l) {l' : ℕ} (h1 : j₀ ≤ l')
    (h2 : l' < ⌊F.scale q * T⌋₊) (h3 : U < 1 - unarySurvivalProduct F q j₀ k₀ (l' + 1)) :
    l ≤ l' := by
  unfold seededBranch at H
  split_ifs at H with hl
  obtain rfl := Option.some.inj H
  exact Nat.find_min' hl ⟨h1, h2, h3⟩

theorem seededBranch_exists {F : LocalLimitFamily m h f} {T : ℝ} {q j₀ k₀ : ℕ} {U : ℝ}
    {l' : ℕ} (h1 : j₀ ≤ l') (h2 : l' < ⌊F.scale q * T⌋₊)
    (h3 : U < 1 - unarySurvivalProduct F q j₀ k₀ (l' + 1)) :
    ∃ l, seededBranch F T q j₀ k₀ U = some l := by
  unfold seededBranch
  rw [dite_eq_left ⟨l', h1, h2, h3⟩]
  exact ⟨_, rfl⟩

theorem seededFirstMass_spec {F : LocalLimitFamily m h f} {q l k : ℕ} {U : ℝ} {i : ℕ}
    (hi : 1 ≤ i) (hik : i ≤ k)
    (hU : U * divisionRateCDF F q l k ((k : ℝ) / F.scale q) ≤
      divisionRateCDF F q l k ((i : ℝ) / F.scale q)) :
    1 ≤ seededFirstMass F q l k U ∧ seededFirstMass F q l k U ≤ i ∧
      seededFirstMass F q l k U ≤ k ∧
      U * divisionRateCDF F q l k ((k : ℝ) / F.scale q) ≤
        divisionRateCDF F q l k ((seededFirstMass F q l k U : ℕ) / F.scale q) := by
  have hex : ∃ i, 1 ≤ i ∧ i ≤ k ∧
      U * divisionRateCDF F q l k ((k : ℝ) / F.scale q) ≤
        divisionRateCDF F q l k ((i : ℝ) / F.scale q) := ⟨i, hi, hik, hU⟩
  have he : seededFirstMass F q l k U = Nat.find hex := by
    unfold seededFirstMass
    rw [dite_eq_left hex]
  rw [he]
  obtain ⟨s1, s2, s3⟩ := Nat.find_spec hex
  exact ⟨s1, Nat.find_min' hex ⟨hi, hik, hU⟩, s2, s3⟩

/-! ### Survival helpers -/

theorem survival_eq_max (b y t : ℝ) :
    TransferProfile.survival h f b y t = TransferProfile.survival h f b y (max b t) := by
  by_cases hbt : b ≤ t
  · rw [max_eq_right hbt]
  · rw [max_eq_left (le_of_not_ge hbt), TransferProfile.survival_self]
    simp [TransferProfile.survival, hbt]

theorem survival_antitone (P : TransferProfile h f) {b y T t₁ t₂ : ℝ} (hb : 0 ≤ b)
    (hbT : b ≤ T) (hT : T < h) (hy : 0 ≤ y) (ht : t₁ ≤ t₂) (ht₂ : t₂ ≤ T) :
    TransferProfile.survival h f b y t₂ ≤ TransferProfile.survival h f b y t₁ := by
  rw [survival_eq_max b y t₁, survival_eq_max b y t₂]
  rcases (max_le_max (le_refl b) ht).eq_or_lt with he | hlt
  · exact le_of_eq (by rw [he])
  · exact (TransferProfile.survival_strict P hb hbT hT hy (le_max_left b t₁) hlt
      (max_le hbT ht₂)).le

/-- `S` is jointly continuous on the full compact box of birth data and observation times,
including observation times before birth (where it is one). -/
theorem survival_continuousOn_box (P : TransferProfile h f) {T R : ℝ} (hT : T < h) :
    ContinuousOn (fun p : (ℝ × ℝ) × ℝ => TransferProfile.survival h f p.1.1 p.1.2 p.2)
      ((Icc 0 T ×ˢ Icc 0 R) ×ˢ Icc 0 T) := by
  have hg : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => ((p.1.1, p.1.2), max p.1.1 p.2))
      ((Icc 0 T ×ˢ Icc 0 R) ×ˢ Icc 0 T) := by fun_prop
  have hmaps : MapsTo (fun p : (ℝ × ℝ) × ℝ => ((p.1.1, p.1.2), max p.1.1 p.2))
      ((Icc 0 T ×ˢ Icc 0 R) ×ˢ Icc 0 T) (TransferProfile.hazardDomain T R) := by
    intro p hp
    obtain ⟨⟨hb, hy⟩, ht⟩ := hp
    exact ⟨hb, hy, ⟨le_max_of_le_left hb.1, max_le hb.2 ht.2⟩, le_max_left _ _⟩
  refine ((TransferProfile.survival_continuousOn P hT).comp hg hmaps).congr ?_
  intro p _
  change _ = (if p.1.1 ≤ max p.1.1 p.2 then
    TransferProfile.survival h f p.1.1 p.1.2 (max p.1.1 p.2) else 1)
  rw [ite_eq_left (le_max_left _ _)]
  exact survival_eq_max p.1.1 p.1.2 p.2

/-! ## Item 4: uniform convergence of the discrete lifetime distribution functions -/

/-- **Item 4 (`lifetime_df_uniform_convergence`).** If the scaled birth data of discrete cells
converge to `(b, y)`, their unary survival products converge to the continuum survival function
`S_{b,y}`, uniformly over all grid times `j₀ ≤ j ≤ j_T`. -/
theorem unarySurvival_uniform_tendsto (F : LocalLimitFamily m h f) {T b y : ℝ}
    (hT0 : 0 ≤ T) (hT : T < h) (hb0 : 0 ≤ b) (hbT : b ≤ T) (hy0 : 0 ≤ y)
    {j₀ k₀ : ℕ → ℕ}
    (hjb : Tendsto (fun q => (j₀ q : ℝ) / F.scale q) atTop (𝓝 b))
    (hky : Tendsto (fun q => (k₀ q : ℝ) / F.scale q) atTop (𝓝 y))
    (hk1 : ∀ᶠ q in atTop, 1 ≤ k₀ q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in atTop, ∀ j, j₀ q ≤ j → j ≤ ⌊F.scale q * T⌋₊ →
      |unarySurvivalProduct F q (j₀ q) (k₀ q) j -
        TransferProfile.survival h f b y ((j : ℝ) / F.scale q)| ≤ ε := by
  let P : TransferProfile h f := ⟨F.h_pos, F.profile_pos, F.profile_continuousOn⟩
  have hR : 0 ≤ y + T + 1 := by linarith
  have hK : IsCompact ((Icc 0 T ×ˢ Icc 0 (y + T + 1)) ×ˢ Icc 0 T) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hK.uniformContinuousOn_of_continuous (survival_continuousOn_box P (R := y + T + 1) hT))
      (ε / 2) (by positivity)
  have hδ' : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
  have hb_ev : ∀ᶠ q in atTop, |(j₀ q : ℝ) / F.scale q - b| < δ := by
    filter_upwards [(Metric.tendsto_nhds.mp hjb) δ hδ] with q hq
    rwa [Real.dist_eq] at hq
  have hy_ev : ∀ᶠ q in atTop, |(k₀ q : ℝ) / F.scale q - y| < min δ (1 / 2) := by
    filter_upwards [(Metric.tendsto_nhds.mp hky) _ hδ'] with q hq
    rwa [Real.dist_eq] at hq
  filter_upwards [unary_survival_riemann_limit F hT hT0 hR (show 0 < ε / 2 by positivity),
    hb_ev, hy_ev, hk1, F.tendsto_scale.eventually (eventually_gt_atTop 0)] with
    q hq hbq hyq hkq hN j hj hjT
  have hjN : (j : ℝ) ≤ F.scale q * T :=
    (Nat.cast_le.mpr hjT).trans (Nat.floor_le (mul_nonneg hN.le hT0))
  have hj₀j : (j₀ q : ℝ) ≤ j := Nat.cast_le.mpr hj
  have hyq1 := lt_of_lt_of_le hyq (min_le_right _ _)
  have hyqδ := lt_of_lt_of_le hyq (min_le_left _ _)
  have hk₀ : (k₀ q : ℝ) / F.scale q ≤ y + 1 / 2 := by linarith [(abs_lt.mp hyq1).2]
  have hk₀' : (k₀ q : ℝ) ≤ (y + 1 / 2) * F.scale q := (div_le_iff₀ hN).mp hk₀
  have hgrid : UnaryDivisionGrid (F.scale q) T (y + T + 1) (j₀ q) (k₀ q) j := by
    refine ⟨hj, hjT, hkq, ?_⟩
    have hsub : ((k₀ q + j - j₀ q : ℕ) : ℝ) ≤ (k₀ q : ℝ) + j := by
      exact_mod_cast Nat.sub_le (k₀ q + j) (j₀ q)
    nlinarith
  have h1 := hq (j₀ q) (k₀ q) j hgrid
  have htT : (j : ℝ) / F.scale q ≤ T := (div_le_iff₀ hN).mpr (by linarith)
  have ht0 : 0 ≤ (j : ℝ) / F.scale q := by positivity
  have hb'T : (j₀ q : ℝ) / F.scale q ≤ T :=
    (div_le_div_of_nonneg_right hj₀j hN.le).trans htT
  have hmem₁ : (((j₀ q : ℝ) / F.scale q, (k₀ q : ℝ) / F.scale q), (j : ℝ) / F.scale q) ∈
      (Icc 0 T ×ˢ Icc 0 (y + T + 1)) ×ˢ Icc 0 T :=
    ⟨⟨⟨by positivity, hb'T⟩, ⟨by positivity, by linarith⟩⟩, ⟨ht0, htT⟩⟩
  have hmem₂ : ((b, y), (j : ℝ) / F.scale q) ∈ (Icc 0 T ×ˢ Icc 0 (y + T + 1)) ×ˢ Icc 0 T :=
    ⟨⟨⟨hb0, hbT⟩, ⟨hy0, by linarith⟩⟩, ⟨ht0, htT⟩⟩
  have hdist : dist (((j₀ q : ℝ) / F.scale q, (k₀ q : ℝ) / F.scale q), (j : ℝ) / F.scale q)
      ((b, y), (j : ℝ) / F.scale q) ≤ δ := by
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, Real.dist_eq, Real.dist_eq]
    exact max_le (max_le hbq.le hyqδ.le) hδ.le
  have h2 := hmod _ hmem₁ _ hmem₂ hdist
  simp only [Real.dist_eq] at h2
  calc _ ≤ |unarySurvivalProduct F q (j₀ q) (k₀ q) j - TransferProfile.survival h f
          ((j₀ q : ℝ) / F.scale q) ((k₀ q : ℝ) / F.scale q) ((j : ℝ) / F.scale q)| +
        |TransferProfile.survival h f ((j₀ q : ℝ) / F.scale q) ((k₀ q : ℝ) / F.scale q)
          ((j : ℝ) / F.scale q) - TransferProfile.survival h f b y ((j : ℝ) / F.scale q)| :=
        abs_sub_le _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := by ring

/-! ## Items 5–6: one-event stability of the clock -/

/-- **Item 5 (`one_event_no_division_stable`).** If the lifetime seed lies strictly above the
limiting probability of a division by `T`, the discrete cell is eventually undivided. -/
theorem seededBranch_eventually_none (F : LocalLimitFamily m h f) {T b y : ℝ}
    (hT0 : 0 ≤ T) (hT : T < h) (hb0 : 0 ≤ b) (hbT : b ≤ T) (hy0 : 0 ≤ y)
    {j₀ k₀ : ℕ → ℕ}
    (hjb : Tendsto (fun q => (j₀ q : ℝ) / F.scale q) atTop (𝓝 b))
    (hky : Tendsto (fun q => (k₀ q : ℝ) / F.scale q) atTop (𝓝 y))
    (hk1 : ∀ᶠ q in atTop, 1 ≤ k₀ q) {U : ℝ}
    (hU : 1 - TransferProfile.survival h f b y T < U) :
    ∀ᶠ q in atTop, seededBranch F T q (j₀ q) (k₀ q) U = none := by
  let P : TransferProfile h f := ⟨F.h_pos, F.profile_pos, F.profile_continuousOn⟩
  have hε : 0 < (U - (1 - TransferProfile.survival h f b y T)) / 2 := by linarith
  filter_upwards [unarySurvival_uniform_tendsto F hT0 hT hb0 hbT hy0 hjb hky hk1 hε,
    F.tendsto_scale.eventually (eventually_gt_atTop 0)] with q hq hN
  rw [seededBranch_eq_none_iff]
  intro l hl0 hlT
  have hjT : l + 1 ≤ ⌊F.scale q * T⌋₊ := hlT
  have h1 := hq (l + 1) (by omega) hjT
  have htT : ((l + 1 : ℕ) : ℝ) / F.scale q ≤ T := by
    rw [div_le_iff₀ hN]
    calc ((l + 1 : ℕ) : ℝ) ≤ (⌊F.scale q * T⌋₊ : ℝ) := Nat.cast_le.mpr hjT
      _ ≤ F.scale q * T := Nat.floor_le (mul_nonneg hN.le hT0)
      _ = T * F.scale q := mul_comm _ _
  have hanti := survival_antitone P hb0 hbT hT hy0 htT le_rfl
  have habs := (abs_le.mp h1).1
  linarith

/-- **Item 6 (`one_event_division_time_mass`), clock part.** If the limiting cell born at
`(b, y)` divides at `τ ∈ (b, T)`, i.e. `U = 1 - S_{b,y}(τ)`, the discrete cell eventually
branches, and its division time `(l + 1)/N` converges to `τ`. -/
theorem seededBranch_tendsto (F : LocalLimitFamily m h f) {T b y τ : ℝ}
    (hT0 : 0 ≤ T) (hT : T < h) (hb0 : 0 ≤ b) (hy0 : 0 ≤ y) (hbτ : b < τ) (hτT : τ < T)
    {j₀ k₀ : ℕ → ℕ}
    (hjb : Tendsto (fun q => (j₀ q : ℝ) / F.scale q) atTop (𝓝 b))
    (hky : Tendsto (fun q => (k₀ q : ℝ) / F.scale q) atTop (𝓝 y))
    (hk1 : ∀ᶠ q in atTop, 1 ≤ k₀ q) {U : ℝ}
    (hU : U = 1 - TransferProfile.survival h f b y τ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in atTop, ∃ l, seededBranch F T q (j₀ q) (k₀ q) U = some l ∧
      |((l + 1 : ℕ) : ℝ) / F.scale q - τ| ≤ ε := by
  let P : TransferProfile h f := ⟨F.h_pos, F.profile_pos, F.profile_continuousOn⟩
  have hbT : b ≤ T := by linarith
  obtain ⟨e, he0, heε, heT⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ ε / 2 ∧ e ≤ (T - τ) / 2 :=
    ⟨min (ε / 2) ((T - τ) / 2), lt_min (by linarith) (by linarith), min_le_left _ _,
      min_le_right _ _⟩
  have ht₂T : τ + e < T := by linarith
  have hS₂ : TransferProfile.survival h f b y (τ + e) <
      TransferProfile.survival h f b y τ :=
    TransferProfile.survival_strict P hb0 hbT hT hy0 hbτ.le (by linarith) ht₂T.le
  have hS₁ : TransferProfile.survival h f b y τ <
      TransferProfile.survival h f b y (τ - e) := by
    rw [survival_eq_max b y (τ - e)]
    exact TransferProfile.survival_strict P hb0 hbT hT hy0 (le_max_left b (τ - e))
      (max_lt hbτ (by linarith)) hτT.le
  obtain ⟨δ, hδ, hδ₁, hδ₂⟩ : ∃ δ : ℝ, 0 < δ ∧
      δ < TransferProfile.survival h f b y (τ - e) - TransferProfile.survival h f b y τ ∧
      δ < TransferProfile.survival h f b y τ - TransferProfile.survival h f b y (τ + e) := by
    refine ⟨min (TransferProfile.survival h f b y (τ - e) - TransferProfile.survival h f b y τ)
      (TransferProfile.survival h f b y τ - TransferProfile.survival h f b y (τ + e)) / 2,
      by positivity, ?_, ?_⟩
    · have := min_le_left (TransferProfile.survival h f b y (τ - e) -
        TransferProfile.survival h f b y τ)
        (TransferProfile.survival h f b y τ - TransferProfile.survival h f b y (τ + e))
      linarith
    · have := min_le_right (TransferProfile.survival h f b y (τ - e) -
        TransferProfile.survival h f b y τ)
        (TransferProfile.survival h f b y τ - TransferProfile.survival h f b y (τ + e))
      linarith
  have hgap : 0 < T - (τ + e) := by linarith
  filter_upwards [unarySurvival_uniform_tendsto F hT0 hT hb0 hbT hy0 hjb hky hk1 hδ,
    F.tendsto_scale.eventually (eventually_gt_atTop 0),
    F.tendsto_scale.eventually (eventually_ge_atTop (1 / e)),
    F.tendsto_scale.eventually (eventually_ge_atTop (1 / (T - (τ + e)))),
    hjb.eventually_lt_const (show b < τ + e by linarith)] with q hq hN hNe hNT hj₀
  have ht₂N : 0 ≤ (τ + e) * F.scale q := mul_nonneg (by linarith) hN.le
  have h1T : 1 ≤ F.scale q * (T - (τ + e)) := (div_le_iff₀ hgap).mp hNT
  have h1e : 1 ≤ F.scale q * e := (div_le_iff₀ he0).mp hNe
  have hjj : ⌊(τ + e) * F.scale q⌋₊ + 1 ≤ ⌊F.scale q * T⌋₊ := by
    rw [← Nat.floor_add_one ht₂N]
    apply Nat.floor_mono
    nlinarith
  have hj₀jj : j₀ q ≤ ⌊(τ + e) * F.scale q⌋₊ := by
    apply Nat.le_floor
    have := (div_lt_iff₀ hN).mp hj₀
    linarith
  have hfl := Nat.floor_le ht₂N
  have hfl' := Nat.lt_floor_add_one ((τ + e) * F.scale q)
  have hwit : U < 1 - unarySurvivalProduct F q (j₀ q) (k₀ q) (⌊(τ + e) * F.scale q⌋₊ + 1) := by
    have h1 := hq (⌊(τ + e) * F.scale q⌋₊ + 1) (by omega) hjj
    have hlo : τ + e ≤ ((⌊(τ + e) * F.scale q⌋₊ + 1 : ℕ) : ℝ) / F.scale q := by
      rw [le_div_iff₀ hN]
      push_cast
      linarith
    have hhi : ((⌊(τ + e) * F.scale q⌋₊ + 1 : ℕ) : ℝ) / F.scale q ≤ T := by
      rw [div_le_iff₀ hN]
      have := (Nat.cast_le (α := ℝ)).mpr hjj
      have := Nat.floor_le (mul_nonneg hN.le hT0)
      linarith
    have hanti := survival_antitone P hb0 hbT hT hy0 hlo hhi
    have := (abs_le.mp h1).2
    linarith
  obtain ⟨l, hl⟩ := seededBranch_exists (T := T) hj₀jj (by omega) hwit
  refine ⟨l, hl, ?_⟩
  obtain ⟨hl0, hlT, hlU⟩ := seededBranch_spec hl
  have hlmin : l ≤ ⌊(τ + e) * F.scale q⌋₊ := seededBranch_min hl hj₀jj (by omega) hwit
  have hup : ((l + 1 : ℕ) : ℝ) / F.scale q ≤ τ + e + 1 / F.scale q := by
    rw [div_le_iff₀ hN, add_mul, div_mul_cancel₀ _ hN.ne']
    have : (l : ℝ) ≤ ⌊(τ + e) * F.scale q⌋₊ := Nat.cast_le.mpr hlmin
    push_cast
    linarith
  have h1N : 1 / F.scale q ≤ e := by
    rw [div_le_iff₀ hN]
    linarith
  have hlow : τ - e < ((l + 1 : ℕ) : ℝ) / F.scale q := by
    by_contra hcon
    push Not at hcon
    have h1 := hq (l + 1) (by omega) hlT
    have hanti := survival_antitone P hb0 hbT hT hy0 hcon (by linarith)
    have := (abs_le.mp h1).1
    linarith
  rw [abs_le]
  constructor <;> linarith

/-! ## Item 7: eventual binary selection through the common threshold `U⁽²⁾` -/

/-- **Item 7 (`eventual_binary_selection`).** Since `P(J ≥ 3 | J ≥ 2) ≤ C/N` uniformly on the
grid, a fixed positive threshold eventually selects the binary branch. -/
theorem eventually_binary (F : LocalLimitFamily m h f) {T R : ℝ} (hT0 : 0 ≤ T) (hT : T < h)
    (hR : 0 ≤ R) {U : ℝ} (hU : 0 < U) :
    ∀ᶠ q in atTop, ∀ j k, DivisionGrid (F.scale q) T R j k →
      divisionHigher F q j k / divisionSigma F q j k ≤ U := by
  obtain ⟨a, C, ha, hC, hrates⟩ := division_rates_and_three_given_multi F hT hT0 hR
  filter_upwards [hrates, F.tendsto_scale.eventually (eventually_gt_atTop (C / U))] with
    q hq hN j k hg
  have hN0 : 0 < F.scale q := lt_trans (by positivity) hN
  have hCN : C / F.scale q ≤ U := by
    rw [div_le_iff₀ hN0]
    have := (div_lt_iff₀ hU).mp hN
    linarith
  exact (hq j k hg).2.2.2.trans hCN

/-! ## Items 8–9: normalized binary split and daughter masses -/

/-- The unnormalized discrete binary CDF is nondecreasing when the weights are nonnegative. -/
theorem divisionRateCDF_mono {F : LocalLimitFamily m h f} {q j k : ℕ}
    (hθ : ∀ i < k, 0 ≤ divisionTheta F q j (i + 1) k) (hN : 0 < F.scale q) {z₁ z₂ : ℝ}
    (hz : z₁ ≤ z₂) : divisionRateCDF F q j k z₁ ≤ divisionRateCDF F q j k z₂ := by
  unfold divisionRateCDF
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.trans hz⟩
  · intro i hi _
    rw [Finset.mem_filter] at hi
    exact div_nonneg (hθ i (Finset.mem_range.mp hi.1)) hN.le

theorem divisionRateCDF_nonneg {F : LocalLimitFamily m h f} {q j k : ℕ}
    (hθ : ∀ i < k, 0 ≤ divisionTheta F q j (i + 1) k) (hN : 0 < F.scale q) (z : ℝ) :
    0 ≤ divisionRateCDF F q j k z :=
  Finset.sum_nonneg fun i hi =>
    div_nonneg (hθ i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)) hN.le

/-- The discrete CDF only jumps on the mesh `ℕ/N`. -/
theorem divisionRateCDF_floor {F : LocalLimitFamily m h f} {q j k : ℕ} (hN : 0 < F.scale q)
    {z : ℝ} (hz : 0 ≤ z) :
    divisionRateCDF F q j k (((⌊z * F.scale q⌋₊ : ℕ) : ℝ) / F.scale q) =
      divisionRateCDF F q j k z := by
  unfold divisionRateCDF
  congr 1
  apply Finset.filter_congr
  intro i _
  rw [div_le_div_iff_of_pos_right hN, Nat.cast_le, Nat.le_floor_iff (mul_nonneg hz hN.le),
    div_le_iff₀ hN]

/-- **Item 8 (`normalized_binary_cdf_convergence`).**
Along grid parameters with `l/N → τ` and `k/N → y > 0`, the normalized discrete binary CDF
converges to the limiting split CDF `𝖥_{τ,y}` at every fixed `z ≥ 0`. The normalization is only
performed at the positive limiting parent mass `y`. -/
theorem rateCDF_ratio_tendsto (F : LocalLimitFamily m h f) {T τ y z R : ℝ}
    (hT0 : 0 ≤ T) (hT : T < h) (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) (hy : 0 < y) (hz : 0 ≤ z)
    (hR : 0 ≤ R) {l k : ℕ → ℕ}
    (hl : Tendsto (fun q => (l q : ℝ) / F.scale q) atTop (𝓝 τ))
    (hk : Tendsto (fun q => (k q : ℝ) / F.scale q) atTop (𝓝 y))
    (hgrid : ∀ᶠ q in atTop, DivisionGrid (F.scale q) T R (l q) (k q)) :
    Tendsto (fun q => divisionRateCDF F q (l q) (k q) z /
      divisionRateCDF F q (l q) (k q) ((k q : ℝ) / F.scale q)) atTop
      (𝓝 (TransferProfile.splitCDF h f τ y z)) := by
  let P : TransferProfile h f := ⟨F.h_pos, F.profile_pos, F.profile_continuousOn⟩
  obtain ⟨C, hC, hcdf⟩ := cdf_rate_bound F hT hT0 hR
  have herr : ∀ w : ℕ → ℝ, (∀ᶠ q in atTop, 0 ≤ w q) →
      Tendsto (fun q => divisionRateCDF F q (l q) (k q) (w q) -
        ∫ v in 0..min (w q) ((k q : ℝ) / F.scale q),
          TransferProfile.theta h f ((l q : ℝ) / F.scale q) v ((k q : ℝ) / F.scale q))
        atTop (𝓝 0) := by
    intro w hw
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε' : 0 < ε / (2 * (R + 1)) := by positivity
    filter_upwards [hcdf _ hε', hgrid, hw, F.tendsto_scale.eventually (eventually_gt_atTop 0),
      F.tendsto_scale.eventually (eventually_gt_atTop (2 * C / ε))] with q hq hg hwq hN hNC
    have h1 := hq (l q) (k q) hg (w q) hwq
    have hyR : (k q : ℝ) / F.scale q ≤ R := (div_le_iff₀ hN).2 hg.2.2
    have hCN : C / F.scale q < ε / 2 := by
      rw [div_lt_iff₀ hN]
      have := (div_lt_iff₀ hε).mp hNC
      linarith
    have hRe : (k q : ℝ) / F.scale q * (ε / (2 * (R + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    rw [Real.dist_eq, sub_zero]
    linarith
  have hev : ∀ᶠ q in atTop, ((l q : ℝ) / F.scale q, (k q : ℝ) / F.scale q) ∈
      Icc 0 T ×ˢ Icc 0 (y + 1) ∧ 0 < (k q : ℝ) / F.scale q := by
    filter_upwards [hgrid, F.tendsto_scale.eventually (eventually_gt_atTop 0),
      hk.eventually_lt_const (show y < y + 1 by linarith), hk.eventually_const_lt hy] with
      q hg hN hky hkpos
    refine ⟨⟨⟨by positivity, ?_⟩, ⟨hkpos.le, hky.le⟩⟩, hkpos⟩
    rw [div_le_iff₀ hN]
    have := (Nat.cast_le (α := ℝ)).mpr hg.1.le
    have := Nat.floor_le (mul_nonneg hN.le hT0)
    linarith
  have hrate : Tendsto (fun q => TransferProfile.rate h f ((l q : ℝ) / F.scale q)
      ((k q : ℝ) / F.scale q)) atTop (𝓝 (TransferProfile.rate h f τ y)) := by
    have hc := TransferProfile.rate_continuousOn P hT (R := y + 1)
    have hmem : (τ, y) ∈ Icc 0 T ×ˢ Icc 0 (y + 1) := ⟨⟨hτ0, hτT⟩, ⟨hy.le, by linarith⟩⟩
    have hφ : Tendsto (fun q => ((l q : ℝ) / F.scale q, (k q : ℝ) / F.scale q)) atTop
        (𝓝[Icc 0 T ×ˢ Icc 0 (y + 1)] (τ, y)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hl.prodMk_nhds hk, hev.mono fun _ hq => hq.1⟩
    have hcomp := (hc _ hmem).tendsto.comp hφ
    exact hcomp
  have hsplit : Tendsto (fun q => TransferProfile.splitCDF h f ((l q : ℝ) / F.scale q)
      ((k q : ℝ) / F.scale q) z) atTop (𝓝 (TransferProfile.splitCDF h f τ y z)) := by
    have hc := TransferProfile.splitCDF_continuousOn_joint P hT (R := max (y + 1) z)
    have hmem : ((τ, y), z) ∈ TransferProfile.splitInputDomain T (max (y + 1) z) :=
      ⟨⟨hτ0, hτT⟩, ⟨hy, (by linarith : y ≤ y + 1).trans (le_max_left _ _)⟩,
        ⟨hz, le_max_right _ _⟩⟩
    have hev' : ∀ᶠ q in atTop, (((l q : ℝ) / F.scale q, (k q : ℝ) / F.scale q), z) ∈
        TransferProfile.splitInputDomain T (max (y + 1) z) := by
      filter_upwards [hev] with q hq
      exact ⟨hq.1.1, ⟨hq.2, hq.1.2.2.trans (le_max_left _ _)⟩, ⟨hz, le_max_right _ _⟩⟩
    have hφ : Tendsto (fun q => (((l q : ℝ) / F.scale q, (k q : ℝ) / F.scale q), z)) atTop
        (𝓝[TransferProfile.splitInputDomain T (max (y + 1) z)] ((τ, y), z)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(hl.prodMk_nhds hk).prodMk_nhds tendsto_const_nhds, hev'⟩
    have hcomp := (hc _ hmem).tendsto.comp hφ
    exact hcomp
  have hr0 : 0 < TransferProfile.rate h f τ y := TransferProfile.rate_pos P hτ0 hτT hT hy
  have hnum : Tendsto (fun q => divisionRateCDF F q (l q) (k q) z) atTop
      (𝓝 (0 + TransferProfile.splitCDF h f τ y z * TransferProfile.rate h f τ y)) := by
    refine ((herr (fun _ => z) (Eventually.of_forall fun _ => hz)).add
      (hsplit.mul hrate)).congr' ?_
    filter_upwards [hev] with q hq
    have hne : TransferProfile.rate h f ((l q : ℝ) / F.scale q) ((k q : ℝ) / F.scale q) ≠ 0 :=
      (TransferProfile.rate_pos P hq.1.1.1 hq.1.1.2 hT hq.2).ne'
    rw [TransferProfile.splitCDF, div_mul_cancel₀ _ hne]
    ring
  have hden : Tendsto (fun q => divisionRateCDF F q (l q) (k q) ((k q : ℝ) / F.scale q)) atTop
      (𝓝 (0 + TransferProfile.rate h f τ y)) := by
    refine ((herr (fun q => (k q : ℝ) / F.scale q) (hev.mono fun _ hq => hq.2.le)).add
      hrate).congr' (Eventually.of_forall fun q => ?_)
    beta_reduce
    rw [min_self, TransferProfile.rate]
    ring
  have hlim : (0 + TransferProfile.splitCDF h f τ y z * TransferProfile.rate h f τ y) /
      (0 + TransferProfile.rate h f τ y) = TransferProfile.splitCDF h f τ y z := by
    rw [zero_add, zero_add, mul_div_assoc, div_self hr0.ne', mul_one]
  rw [← hlim]
  exact hnum.div hden (by rw [zero_add]; exact hr0.ne')

/-- **Item 9 (`one_event_split_and_full_data`), split part.** Along grid parameters with
`l/N → τ ≤ T` and `k/N → y > 0`, the seeded first daughter mass, read through the common
interior seed `U`, converges to the limiting quantile `𝖥_{τ,y}^{-1}(U)`. -/
theorem seededFirstMass_tendsto (F : LocalLimitFamily m h f) {T τ y R : ℝ}
    (hT0 : 0 ≤ T) (hT : T < h) (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) (hy : 0 < y) (hR : 0 ≤ R)
    {l k : ℕ → ℕ}
    (hl : Tendsto (fun q => (l q : ℝ) / F.scale q) atTop (𝓝 τ))
    (hk : Tendsto (fun q => (k q : ℝ) / F.scale q) atTop (𝓝 y))
    (hgrid : ∀ᶠ q in atTop, DivisionGrid (F.scale q) T R (l q) (k q))
    (U : unitInterval) (hU0 : 0 < (U : ℝ)) (hU1 : (U : ℝ) < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in atTop, 1 ≤ seededFirstMass F q (l q) (k q) U ∧
      seededFirstMass F q (l q) (k q) U ≤ k q ∧
      |(seededFirstMass F q (l q) (k q) U : ℝ) / F.scale q -
        TransferProfile.splitQuantile h f τ y U| ≤ ε := by
  let P : TransferProfile h f := ⟨F.h_pos, F.profile_pos, F.profile_continuousOn⟩
  have hτh : τ < h := lt_of_le_of_lt hτT hT
  obtain ⟨z, hzdef⟩ : ∃ z, z = TransferProfile.splitQuantile h f τ y U := ⟨_, rfl⟩
  have hz0 : 0 < z := by
    by_contra hcon
    push Not at hcon
    have h1 := (splitQuantile_le_iff P hτ0 hτh le_rfl hy U).mp
      (by rw [← hzdef]; exact hcon)
    rw [TransferProfile.splitCDF_zero P hτ0 hτT hT hy] at h1
    linarith
  have hzy : z < y := by
    have hc := TransferProfile.splitCDF_continuousOn P hτ0 hτT hT hy
    have h1 : TransferProfile.splitCDF h f τ y y = 1 :=
      TransferProfile.splitCDF_self P hτ0 hτT hT hy
    obtain ⟨δ, hδ, hδc⟩ := Metric.continuousWithinAt_iff.mp (hc y ⟨hy.le, le_rfl⟩)
      (1 - (U : ℝ)) (by linarith)
    have hw0 : 0 ≤ max 0 (y - δ / 2) := le_max_left _ _
    have hwy : max 0 (y - δ / 2) < y := max_lt hy (by linarith)
    have hdist : dist (max 0 (y - δ / 2)) y < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have := le_max_right 0 (y - δ / 2)
      linarith
    have h2 := hδc ⟨hw0, hwy.le⟩ hdist
    simp only [Real.dist_eq] at h2
    rw [h1] at h2
    have hFw : (U : ℝ) ≤ TransferProfile.splitCDF h f τ y (max 0 (y - δ / 2)) := by
      linarith [(abs_lt.mp h2).1]
    have := (splitQuantile_le_iff P hτ0 hτh hw0 hwy U).mpr hFw
    rw [← hzdef] at this
    exact lt_of_le_of_lt this hwy
  obtain ⟨e, he0, heε, hez, hey⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ ε ∧ e < z ∧ e < y - z :=
    ⟨min ε (min (z / 2) ((y - z) / 2)), lt_min hε (lt_min (by linarith) (by linarith)),
      min_le_left _ _, (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith)),
      (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))⟩
  have hF₁ : TransferProfile.splitCDF h f τ y (z - e) < U := by
    by_contra hcon
    push Not at hcon
    have := (splitQuantile_le_iff P hτ0 hτh (by linarith) (by linarith) U).mpr hcon
    rw [← hzdef] at this
    linarith
  have hF₂ : (U : ℝ) < TransferProfile.splitCDF h f τ y (z + e) := by
    have hm : (U : ℝ) ≤ TransferProfile.splitCDF h f τ y (z + e / 2) :=
      (splitQuantile_le_iff P hτ0 hτh (by linarith) (by linarith) U).mp
        (by rw [← hzdef]; linarith)
    have hs : TransferProfile.splitCDF h f τ y (z + e / 2) <
        TransferProfile.splitCDF h f τ y (z + e) :=
      TransferProfile.splitCDF_strictMonoOn P hτ0 hτT hT hy ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ (by linarith)
    linarith
  obtain ⟨a, A, ha, -, hθ⟩ := thetaN_uniform_approximation F hT hT0 hR
  filter_upwards [(rateCDF_ratio_tendsto F hT0 hT hτ0 hτT hy (by linarith : 0 ≤ z - e) hR hl hk
      hgrid).eventually_lt_const hF₁,
    (rateCDF_ratio_tendsto F hT0 hT hτ0 hτT hy (by linarith : 0 ≤ z + e) hR hl hk
      hgrid).eventually_const_lt hF₂,
    hgrid, hθ 1 one_pos, F.tendsto_scale.eventually (eventually_gt_atTop 0),
    F.tendsto_scale.eventually (eventually_ge_atTop (1 / (z + e))),
    hk.eventually_const_lt (show z + e < y by linarith)] with q hq₁ hq₂ hg hθq hN hNz hkq
  have hθnn : ∀ i < k q, 0 ≤ divisionTheta F q (l q) (i + 1) (k q) := fun i hi =>
    ha.le.trans (hθq (l q) (k q) hg (i + 1) (by omega) hi).1
  have htot_ge : divisionRateCDF F q (l q) (k q) (z + e) ≤
      divisionRateCDF F q (l q) (k q) ((k q : ℝ) / F.scale q) :=
    divisionRateCDF_mono hθnn hN hkq.le
  have hnn := divisionRateCDF_nonneg hθnn hN (z + e)
  have htot : 0 < divisionRateCDF F q (l q) (k q) ((k q : ℝ) / F.scale q) := by
    rcases (hnn.trans htot_ge).eq_or_lt with h0 | h0
    · rw [← h0, div_zero] at hq₂
      linarith
    · exact h0
  have h₁ : divisionRateCDF F q (l q) (k q) (z - e) <
      U * divisionRateCDF F q (l q) (k q) ((k q : ℝ) / F.scale q) := (div_lt_iff₀ htot).mp hq₁
  have h₂ : (U : ℝ) * divisionRateCDF F q (l q) (k q) ((k q : ℝ) / F.scale q) <
      divisionRateCDF F q (l q) (k q) (z + e) := (lt_div_iff₀ htot).mp hq₂
  have hze0 : 0 ≤ (z + e) * F.scale q := mul_nonneg (by linarith) hN.le
  have hi1 : 1 ≤ ⌊(z + e) * F.scale q⌋₊ := by
    apply Nat.le_floor
    have := (div_le_iff₀ (by linarith : 0 < z + e)).mp hNz
    push_cast
    linarith
  have hik : ⌊(z + e) * F.scale q⌋₊ ≤ k q := by
    have h1 := Nat.floor_le hze0
    have h2 : (z + e) * F.scale q < k q := by
      have := (lt_div_iff₀ hN).mp hkq
      linarith
    exact Nat.cast_le.mp (h1.trans h2.le)
  have hwit : (U : ℝ) * divisionRateCDF F q (l q) (k q) ((k q : ℝ) / F.scale q) ≤
      divisionRateCDF F q (l q) (k q) (((⌊(z + e) * F.scale q⌋₊ : ℕ) : ℝ) / F.scale q) := by
    rw [divisionRateCDF_floor hN (by linarith : 0 ≤ z + e)]
    exact h₂.le
  obtain ⟨s1, s2, s3, -⟩ := seededFirstMass_spec hi1 hik hwit
  refine ⟨s1, s3, ?_⟩
  have hup : (seededFirstMass F q (l q) (k q) U : ℝ) / F.scale q ≤ z + e := by
    rw [div_le_iff₀ hN]
    have := (Nat.cast_le (α := ℝ)).mpr s2
    have := Nat.floor_le hze0
    linarith
  have hlow : z - e < (seededFirstMass F q (l q) (k q) U : ℝ) / F.scale q := by
    by_contra hcon
    push Not at hcon
    have h3 := divisionRateCDF_mono hθnn hN hcon
    obtain ⟨-, -, -, s4⟩ := seededFirstMass_spec hi1 hik hwit
    linarith
  rw [abs_le]
  constructor <;> linarith

/-! ## One-event stability (items 5–9 combined) -/

/-- **Item 5, event form.** A limiting cell which does not divide by `T` is eventually matched by
an undivided discrete cell. -/
theorem seededEvent_eventually_none (F : LocalLimitFamily m h f) {T b y : ℝ}
    (hT0 : 0 ≤ T) (hT : T < h) (hb0 : 0 ≤ b) (hbT : b ≤ T) (hy0 : 0 ≤ y)
    {j₀ k₀ : ℕ → ℕ}
    (hjb : Tendsto (fun q => (j₀ q : ℝ) / F.scale q) atTop (𝓝 b))
    (hky : Tendsto (fun q => (k₀ q : ℝ) / F.scale q) atTop (𝓝 y))
    (hk1 : ∀ᶠ q in atTop, 1 ≤ k₀ q) {U₁ U₂ U₃ U₄ : ℝ}
    (hU : 1 - TransferProfile.survival h f b y T < U₁) :
    ∀ᶠ q in atTop, seededEvent F T q (j₀ q) (k₀ q) U₁ U₂ U₃ U₄ = none := by
  filter_upwards [seededBranch_eventually_none F hT0 hT hb0 hbT hy0 hjb hky hk1 hU] with q hq
  simp [seededEvent, hq]

/-- **Items 6–9 combined.** A limiting cell born at `(b, y)` which divides at `τ ∈ (b, T)`
(lifetime seed `U₁ = 1 - S_{b,y}(τ)`), with positive threshold `U₂` and interior split seed
`U₃`, is eventually matched by a binary discrete division whose time and two daughter masses
converge to `τ`, `z = 𝖥_{τ,y'}^{-1}(U₃)` and `y' - z`, where `y' = y + τ - b > 0`. -/
theorem seededEvent_tendsto (F : LocalLimitFamily m h f) {T b y τ : ℝ}
    (hT0 : 0 ≤ T) (hT : T < h) (hb0 : 0 ≤ b) (hy0 : 0 ≤ y) (hbτ : b < τ) (hτT : τ < T)
    {j₀ k₀ : ℕ → ℕ}
    (hjb : Tendsto (fun q => (j₀ q : ℝ) / F.scale q) atTop (𝓝 b))
    (hky : Tendsto (fun q => (k₀ q : ℝ) / F.scale q) atTop (𝓝 y))
    (hk1 : ∀ᶠ q in atTop, 1 ≤ k₀ q) {U₁ U₂ U₄ : ℝ} (U₃ : unitInterval)
    (hU₁ : U₁ = 1 - TransferProfile.survival h f b y τ) (hU₂ : 0 < U₂)
    (hU₃0 : 0 < (U₃ : ℝ)) (hU₃1 : (U₃ : ℝ) < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in atTop, ∃ l i, seededEvent F T q (j₀ q) (k₀ q) U₁ U₂ U₃ U₄ =
        some (l, [i, k₀ q + l - j₀ q + 1 - i]) ∧ l < ⌊F.scale q * T⌋₊ ∧
      1 ≤ i ∧ i ≤ k₀ q + l - j₀ q ∧
      |((l + 1 : ℕ) : ℝ) / F.scale q - τ| ≤ ε ∧
      |(i : ℝ) / F.scale q - TransferProfile.splitQuantile h f τ (y + τ - b) U₃| ≤ ε ∧
      |((k₀ q + l - j₀ q + 1 - i : ℕ) : ℝ) / F.scale q -
        (y + τ - b - TransferProfile.splitQuantile h f τ (y + τ - b) U₃)| ≤ ε := by
  let L : ℕ → ℕ := fun q => (seededBranch F T q (j₀ q) (k₀ q) U₁).getD 0
  have hLev : ∀ e > 0, ∀ᶠ q in atTop, seededBranch F T q (j₀ q) (k₀ q) U₁ = some (L q) ∧
      |((L q + 1 : ℕ) : ℝ) / F.scale q - τ| ≤ e := by
    intro e he
    filter_upwards [seededBranch_tendsto F hT0 hT hb0 hy0 hbτ hτT hjb hky hk1 hU₁ he] with
      q hq
    obtain ⟨l, hl, hle⟩ := hq
    have hL : L q = l := by simp only [L, hl, Option.getD_some]
    rw [hL]
    exact ⟨hl, hle⟩
  have hinvN : Tendsto (fun q => 1 / F.scale q) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp F.tendsto_scale).congr fun q => by simp
  have hL1 : Tendsto (fun q => ((L q + 1 : ℕ) : ℝ) / F.scale q) atTop (𝓝 τ) := by
    rw [Metric.tendsto_nhds]
    intro e he
    filter_upwards [hLev (e / 2) (by positivity)] with q hq
    rw [Real.dist_eq]
    linarith [hq.2]
  have hL : Tendsto (fun q => (L q : ℝ) / F.scale q) atTop (𝓝 τ) := by
    have := hL1.sub hinvN
    rw [sub_zero] at this
    refine this.congr' (Eventually.of_forall fun q => ?_)
    beta_reduce
    push_cast
    ring
  have hj₀L : ∀ᶠ q in atTop, j₀ q ≤ L q := by
    filter_upwards [hLev 1 one_pos] with q hq
    exact (seededBranch_spec hq.1).1
  have hK : Tendsto (fun q => ((k₀ q + L q - j₀ q : ℕ) : ℝ) / F.scale q) atTop
      (𝓝 (y + τ - b)) := by
    refine ((hky.add hL).sub hjb).congr' ?_
    filter_upwards [hj₀L] with q hq
    rw [Nat.cast_sub (by omega : j₀ q ≤ k₀ q + L q)]
    push_cast
    ring
  have hy' : 0 < y + τ - b := by linarith
  have hR : 0 ≤ y + τ - b + 1 := by linarith
  have hgrid : ∀ᶠ q in atTop,
      DivisionGrid (F.scale q) T (y + τ - b + 1) (L q) (k₀ q + L q - j₀ q) := by
    filter_upwards [hLev 1 one_pos, hk1,
      hK.eventually_lt_const (show y + τ - b < y + τ - b + 1 by linarith),
      F.tendsto_scale.eventually (eventually_gt_atTop 0)] with q hq hk hKq hN
    have hsp := seededBranch_spec hq.1
    refine ⟨hsp.2.1, by omega, ?_⟩
    have := (div_lt_iff₀ hN).mp hKq
    linarith
  have hε3 : 0 < ε / 3 := by positivity
  filter_upwards [hLev (ε / 3) hε3, hgrid, eventually_binary F hT0 hT hR hU₂,
    seededFirstMass_tendsto F hT0 hT (by linarith : 0 ≤ τ) hτT.le hy' hR hL hK hgrid U₃ hU₃0
      hU₃1 hε3,
    (Metric.tendsto_nhds.mp hK) _ hε3,
    F.tendsto_scale.eventually (eventually_gt_atTop 0),
    F.tendsto_scale.eventually (eventually_ge_atTop (3 / ε))] with
    q hq hg hbin hfm hKq hN hNε
  obtain ⟨hl, hle⟩ := hq
  have hbinq := hbin (L q) (k₀ q + L q - j₀ q) hg
  refine ⟨L q, seededFirstMass F q (L q) (k₀ q + L q - j₀ q) U₃, ?_,
    (seededBranch_spec hl).2.1, hfm.1, hfm.2.1, by linarith, by linarith [hfm.2.2], ?_⟩
  · rw [seededEvent, hl]
    show some (L q, seededDaughters F q (L q) (k₀ q + L q - j₀ q) U₂ U₃ U₄) = _
    rw [seededDaughters, ite_eq_left hbinq]
  · have hik : seededFirstMass F q (L q) (k₀ q + L q - j₀ q) U₃ ≤ k₀ q + L q - j₀ q := hfm.2.1
    have hcast : ((k₀ q + L q - j₀ q + 1 - seededFirstMass F q (L q) (k₀ q + L q - j₀ q) U₃ :
        ℕ) : ℝ) = ((k₀ q + L q - j₀ q : ℕ) : ℝ) + 1 -
          (seededFirstMass F q (L q) (k₀ q + L q - j₀ q) U₃ : ℝ) := by
      have hle1 : seededFirstMass F q (L q) (k₀ q + L q - j₀ q) U₃ ≤
          k₀ q + L q - j₀ q + 1 := by omega
      rw [Nat.cast_sub hle1, Nat.cast_add, Nat.cast_one]
    rw [hcast, show ∀ a b : ℝ, (a + 1 - b) / F.scale q = a / F.scale q + 1 / F.scale q -
      b / F.scale q from fun a b => by ring]
    have h1N : 1 / F.scale q ≤ ε / 3 := by
      rw [div_le_iff₀ hN]
      have := (div_le_iff₀ hε).mp hNε
      linarith
    have h1N0 : 0 < 1 / F.scale q := by positivity
    rw [Real.dist_eq] at hKq
    obtain ⟨a1, a2⟩ := abs_lt.mp hKq
    obtain ⟨b1, b2⟩ := abs_le.mp hfm.2.2
    rw [abs_le]
    constructor <;> linarith

/-! ## Item 10: stability of the whole truncated skeleton -/

/-- Seed regularity used by the pathwise coupling: interior seeds in both factors, no limiting
division at the observation time `T`, and finitely many limiting cells born by `T`. -/
structure GoodSeeds (h : ℝ) (f : ℝ → ℝ → ℝ) (x T : ℝ) (ω : GeneralSeeds) : Prop where
  interior₁ : ∀ u b, 0 < (ω.1 (u, b) : ℝ) ∧ (ω.1 (u, b) : ℝ) < 1
  interior₂ : ∀ u b, 0 < (ω.2 (u, b) : ℝ) ∧ (ω.2 (u, b) : ℝ) < 1
  noT : ∀ u v, generalCells h f x ω u = some v → v.division ≠ some T
  finite : {u | ∃ v, generalCells h f x ω u = some v ∧ v.birth ≤ T}.Finite

/-- The countably many null threshold events are excluded simultaneously. -/
theorem ae_goodSeeds (P : TransferProfile h f) {x T : ℝ} (hx : 0 ≤ x) (hT : T < h) :
    ∀ᵐ ω ∂generalSeedMeasure, GoodSeeds h f x T ω := by
  have hsnd : MeasurePreserving Prod.snd generalSeedMeasure seedMeasure := measurePreserving_snd
  have h2 : ∀ᵐ ω ∂generalSeedMeasure, ∀ i, 0 < (ω.2 i : ℝ) ∧ (ω.2 i : ℝ) < 1 :=
    ae_of_ae_map (p := fun s : Seeds => ∀ i, 0 < (s i : ℝ) ∧ (s i : ℝ) < 1)
      measurable_snd.aemeasurable (by rw [hsnd.map_eq]; exact ae_interior_seeds)
  filter_upwards [ae_general_interior, h2, ae_generalCells_division_ne P hx T,
    ae_generalCells_locallyFinite P hx] with ω h1 h2 h3 h4
  exact ⟨h1, fun u b => h2 (u, b), h3, h4 T hT⟩

theorem generalCells_cons_some {x : ℝ} {ω : GeneralSeeds} {i : ℕ} {u : Word} {w : Cell}
    (hw : generalCells h f x ω (i :: u) = some w) :
    i < 2 ∧ ∃ v t, generalCells h f x ω u = some v ∧ v.division = some t ∧ w.birth = t ∧
      w.mass = if i = 0 then
          TransferProfile.splitQuantile h f t (v.mass + t - v.birth) (ω.1 (u, true))
        else v.mass + t - v.birth -
          TransferProfile.splitQuantile h f t (v.mass + t - v.birth) (ω.1 (u, true)) := by
  simp only [generalCells] at hw
  by_cases hi : 2 ≤ i
  · simp [hi] at hw
  cases hp : generalCells h f x ω u with
  | none => simp [hi, hp] at hw
  | some v =>
    cases hd : v.division with
    | none => simp [hi, hp, hd] at hw
    | some t =>
      simp [hi, hp, hd] at hw
      subst hw
      exact ⟨by omega, v, t, rfl, hd, rfl, rfl⟩

theorem generalCells_cons_isSome {x : ℝ} {ω : GeneralSeeds} {i : ℕ} {u : Word} {v : Cell}
    {t : ℝ} (hi : i < 2) (hv : generalCells h f x ω u = some v) (ht : v.division = some t) :
    ∃ w, generalCells h f x ω (i :: u) = some w ∧ w.birth = t := by
  cases hw : generalCells h f x ω (i :: u) with
  | none =>
    simp only [generalCells] at hw
    simp [show ¬ 2 ≤ i by omega, hv, ht] at hw
  | some w =>
    obtain ⟨-, v', t', hv', ht', hb, -⟩ := generalCells_cons_some hw
    rw [hv] at hv'
    cases hv'
    rw [ht] at ht'
    cases ht'
    exact ⟨w, rfl, hb⟩

theorem truncate_isSome_iff {a : Cells} {T : ℝ} {u : Word} :
    (truncate a T u).isSome ↔ ∃ v, a u = some v ∧ v.birth ≤ T := by
  cases hu : a u with
  | none => simp [truncate, hu]
  | some v => by_cases hb : v.birth ≤ T <;> simp [truncate, hu, hb]

theorem truncate_eq_some_of {a : Cells} {T : ℝ} {u : Word} {v : Cell} (hv : a u = some v)
    (hb : v.birth ≤ T) :
    truncate a T u = some {v with division := v.division.filter (· ≤ T)} := by
  simp [truncate, hv, hb]

theorem filter_eq_some {o : Option ℝ} {T t : ℝ} (h : o.filter (· ≤ T) = some t) :
    o = some t ∧ t ≤ T := by
  cases o with
  | none => simp at h
  | some t' =>
    by_cases ht' : t' ≤ T
    · simp [Option.filter, ht'] at h
      subst h
      exact ⟨rfl, ht'⟩
    · simp [Option.filter, ht'] at h

theorem seededBirth_cons_of {F : LocalLimitFamily m h f} {T : ℝ} {k : ℕ → ℕ} {q : ℕ}
    {ω : GeneralSeeds} {i : ℕ} {u : Word} {p : ℕ × ℕ} {e : ℕ × List ℕ}
    (hp : seededBirth F T k q ω u = some p) (he : seededEventAt F T q ω u p = some e) :
    seededBirth F T k q ω (i :: u) = e.2[i]?.map fun y => (e.1 + 1, y) := by
  simp [seededBirth, hp, he]

theorem seededBirth_cons_of_none {F : LocalLimitFamily m h f} {T : ℝ} {k : ℕ → ℕ} {q : ℕ}
    {ω : GeneralSeeds} {i : ℕ} {u : Word} {p : ℕ × ℕ}
    (hp : seededBirth F T k q ω u = some p) (he : seededEventAt F T q ω u p = none) :
    seededBirth F T k q ω (i :: u) = none := by
  simp [seededBirth, hp, he]

theorem seededBirth_cons_none {F : LocalLimitFamily m h f} {T : ℝ} {k : ℕ → ℕ} {q : ℕ}
    {ω : GeneralSeeds} {i : ℕ} {u : Word} (hp : seededBirth F T k q ω u = none) :
    seededBirth F T k q ω (i :: u) = none := by
  simp [seededBirth, hp]

/-- Convergence of the scaled integer birth data of the seeded cell `u` to `(b, y)`. -/
def SeededBirthTendsto (F : LocalLimitFamily m h f) (T : ℝ) (k : ℕ → ℕ) (ω : GeneralSeeds)
    (u : Word) (b y : ℝ) : Prop :=
  (∀ᶠ q in atTop, (seededBirth F T k q ω u).isSome) ∧
  Tendsto (fun q => (((seededBirth F T k q ω u).getD (0, 0)).1 : ℝ) / F.scale q) atTop (𝓝 b) ∧
  Tendsto (fun q => (((seededBirth F T k q ω u).getD (0, 0)).2 : ℝ) / F.scale q) atTop (𝓝 y) ∧
  ∀ᶠ q in atTop, 1 ≤ ((seededBirth F T k q ω u).getD (0, 0)).2

/-- **One-event stability at a realized limiting cell.** If the seeded birth data of `u` converge
to the birth data of the limiting cell `v` (born by `T`), then: if `v` does not divide by `T`,
the seeded cell is eventually undivided; if `v` divides at `t ≤ T`, the seeded cell eventually
divides into two daughters, with division time and daughter masses converging to those of the
limiting split. -/
theorem seeded_eventAt (F : LocalLimitFamily m h f) {T x : ℝ} (hT0 : 0 ≤ T) (hT : T < h)
    (hx : 0 ≤ x) {k : ℕ → ℕ} {ω : GeneralSeeds} (hω : GoodSeeds h f x T ω) {u : Word}
    {v : Cell} (hv : generalCells h f x ω u = some v) (hvT : v.birth ≤ T)
    (hB : SeededBirthTendsto F T k ω u v.birth v.mass) :
    (v.division.filter (· ≤ T) = none → ∀ᶠ q in atTop, ∃ p,
      seededBirth F T k q ω u = some p ∧ seededEventAt F T q ω u p = none) ∧
    (∀ t, v.division = some t → t ≤ T → ∀ ε > 0, ∀ᶠ q in atTop, ∃ p l i,
      seededBirth F T k q ω u = some p ∧
      seededEventAt F T q ω u p = some (l, [i, p.2 + l - p.1 + 1 - i]) ∧
      1 ≤ i ∧ i ≤ p.2 + l - p.1 ∧
      |((l + 1 : ℕ) : ℝ) / F.scale q - t| ≤ ε ∧
      |(i : ℝ) / F.scale q -
        TransferProfile.splitQuantile h f t (v.mass + t - v.birth) (ω.1 (u, true))| ≤ ε ∧
      |((p.2 + l - p.1 + 1 - i : ℕ) : ℝ) / F.scale q - (v.mass + t - v.birth -
        TransferProfile.splitQuantile h f t (v.mass + t - v.birth) (ω.1 (u, true)))| ≤ ε) := by
  let P : TransferProfile h f := ⟨F.h_pos, F.profile_pos, F.profile_continuousOn⟩
  obtain ⟨hsome, hjb, hky, hk1⟩ := hB
  have hval := generalCells_valid F.h_pos hx f ω u v hv
  have hb0 : 0 ≤ v.birth := hval.1
  have hy0 : 0 ≤ v.mass := hval.2.2.1
  have hdiv : v.division = divisionTimeReal h f v.birth v.mass (ω.1 (u, false)) :=
    generalCells_division_eq ω u v hv
  have hp : ∀ᶠ q in atTop, seededBirth F T k q ω u =
      some (((seededBirth F T k q ω u).getD (0, 0)).1,
        ((seededBirth F T k q ω u).getD (0, 0)).2) := by
    filter_upwards [hsome] with q hq
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hq
    rw [hp]
    rfl
  constructor
  · intro hnone
    have hU : 1 - TransferProfile.survival h f v.birth v.mass T < (ω.1 (u, false) : ℝ) := by
      rcases hvT.lt_or_eq with hlt | heq
      · by_contra hcon
        push Not at hcon
        obtain ⟨t, ht, htT⟩ :=
          (divisionTimeReal_le_iff P hb0 hy0 hlt hT (ω.1 (u, false))).mpr hcon
        rw [← hdiv] at ht
        rw [ht] at hnone
        simp [Option.filter, htT] at hnone
      · rw [heq, TransferProfile.survival_self]
        linarith [(hω.interior₁ u false).1]
    filter_upwards [seededEvent_eventually_none F hT0 hT hb0 hvT hy0 hjb hky hk1
      (U₂ := (ω.2 (u, false) : ℝ)) (U₃ := (ω.1 (u, true) : ℝ)) (U₄ := (ω.2 (u, true) : ℝ)) hU,
      hp] with q hq hpq
    exact ⟨_, hpq, hq⟩
  · intro t ht htT ε hε
    have htne : t ≠ T := fun h' => hω.noT u v hv (h' ▸ ht)
    have htT' : t < T := lt_of_le_of_ne htT htne
    have hdt : divisionTimeReal h f v.birth v.mass (ω.1 (u, false)) = some t := hdiv ▸ ht
    have hbt : v.birth < t :=
      divisionTimeReal_gt_birth P hb0 hy0 (ω.1 (u, false)) (hω.interior₁ u false).1 hdt
    have hU₁ : (ω.1 (u, false) : ℝ) = 1 - TransferProfile.survival h f v.birth v.mass t :=
      divisionTimeReal_threshold P hb0 hy0 _ hdt
    filter_upwards [seededEvent_tendsto F hT0 hT hb0 hy0 hbt htT' hjb hky hk1 (ω.1 (u, true))
      (U₄ := (ω.2 (u, true) : ℝ)) hU₁ (hω.interior₂ u false).1 (hω.interior₁ u true).1
      (hω.interior₁ u true).2 hε, hp] with q hq hpq
    obtain ⟨l, i, he, -, h1i, hik, e1, e2, e3⟩ := hq
    exact ⟨_, l, i, hpq, he, h1i, hik, e1, e2, e3⟩

/-- **Item 10, birth data.** On good seeds, every limiting cell born by `T` is eventually
matched by a seeded discrete cell with the same label, whose scaled birth data converge. The
proof is an induction over the generations of the (finite) limiting skeleton. -/
theorem seeded_birth_tendsto (F : LocalLimitFamily m h f) {T x : ℝ} (hT0 : 0 ≤ T) (hT : T < h)
    (hx : 0 ≤ x) {k : ℕ → ℕ} (hk1 : ∀ q, 1 ≤ k q)
    (hk : Tendsto (fun q => (k q : ℝ) / F.scale q) atTop (𝓝 x))
    {ω : GeneralSeeds} (hω : GoodSeeds h f x T ω) :
    ∀ u v, generalCells h f x ω u = some v → v.birth ≤ T →
      SeededBirthTendsto F T k ω u v.birth v.mass := by
  intro u
  induction u with
  | nil =>
    intro v hv _
    simp only [generalCells, Option.some.injEq] at hv
    subst hv
    refine ⟨Eventually.of_forall fun q => rfl, ?_, ?_, Eventually.of_forall fun q => hk1 q⟩
    · simp [seededBirth]
    · simpa [seededBirth] using hk
  | cons i u ih =>
    intro w hw hwT
    obtain ⟨hi, v, t, hv, ht, hwb, hwm⟩ := generalCells_cons_some hw
    have hval := generalCells_valid F.h_pos hx f ω u v hv
    have hvt : v.birth ≤ t := (hval.2.2.2 t ht).1
    have htT : t ≤ T := by rw [← hwb]; exact hwT
    have hB := ih v hv (hvt.trans htT)
    have hev := (seeded_eventAt F hT0 hT hx hω hv (hvt.trans htT) hB).2 t ht htT
    have key : ∀ ε > 0, ∀ᶠ q in atTop, ∃ l c, seededBirth F T k q ω (i :: u) = some (l + 1, c) ∧
        1 ≤ c ∧ |((l + 1 : ℕ) : ℝ) / F.scale q - w.birth| ≤ ε ∧
        |(c : ℝ) / F.scale q - w.mass| ≤ ε := by
      intro ε hε
      filter_upwards [hev ε hε] with q hq
      obtain ⟨p, l, j, hp, he, h1j, hjk, e1, e2, e3⟩ := hq
      have hb := seededBirth_cons_of (i := i) hp he
      rw [hwb]
      interval_cases i
      · refine ⟨l, j, by simpa using hb, h1j, e1, ?_⟩
        simpa [hwm] using e2
      · refine ⟨l, p.2 + l - p.1 + 1 - j, by simpa using hb, by omega, e1, ?_⟩
        simpa [hwm] using e3
    refine ⟨?_, ?_, ?_, ?_⟩
    · filter_upwards [key 1 one_pos] with q hq
      obtain ⟨l, c, hb, -⟩ := hq
      simp [hb]
    · rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [key (ε / 2) (by positivity)] with q hq
      obtain ⟨l, c, hb, -, e1, -⟩ := hq
      rw [hb, Real.dist_eq]
      exact lt_of_le_of_lt e1 (by linarith)
    · rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [key (ε / 2) (by positivity)] with q hq
      obtain ⟨l, c, hb, -, -, e2⟩ := hq
      rw [hb, Real.dist_eq]
      exact lt_of_le_of_lt e2 (by linarith)
    · filter_upwards [key 1 one_pos] with q hq
      obtain ⟨l, c, hb, hc, -⟩ := hq
      rw [hb]
      exact hc

/-- The coordinate error `|Δb| + |Δy| + |Δτ|` of two optional cells, reading an absent cell as
`default` and an absent division time as `T`, as in `skeletonDist`. -/
def cellError (T : ℝ) (a b : Option Cell) : ℝ :=
  |(a.getD default).birth - (b.getD default).birth| +
    |(a.getD default).mass - (b.getD default).mass| +
    |(a.getD default).division.getD T - (b.getD default).division.getD T|

theorem cellError_nonneg (T : ℝ) (a b : Option Cell) : 0 ≤ cellError T a b := by
  unfold cellError
  positivity

/-- Coordinate convergence at a limiting cell born by `T`. -/
theorem seeded_cellError_tendsto (F : LocalLimitFamily m h f) {T x : ℝ} (hT0 : 0 ≤ T)
    (hT : T < h) (hx : 0 ≤ x) {k : ℕ → ℕ} (hk1 : ∀ q, 1 ≤ k q)
    (hk : Tendsto (fun q => (k q : ℝ) / F.scale q) atTop (𝓝 x))
    {ω : GeneralSeeds} (hω : GoodSeeds h f x T ω) {u : Word} {v : Cell}
    (hv : generalCells h f x ω u = some v) (hvT : v.birth ≤ T) :
    Tendsto (fun q => cellError T (seededCells F T k q ω u)
      (truncate (generalCells h f x ω) T u)) atTop (𝓝 0) := by
  have hB := seeded_birth_tendsto F hT0 hT hx hk1 hk hω u v hv hvT
  obtain ⟨hnone, hsome⟩ := seeded_eventAt F hT0 hT hx hω hv hvT hB
  obtain ⟨hs, hb, hy, -⟩ := hB
  have htr := truncate_eq_some_of (T := T) hv hvT
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  have hdiv : ∀ᶠ q in atTop, ∀ p, seededBirth F T k q ω u = some p →
      |((seededEventAt F T q ω u p).map fun e => ((e.1 + 1 : ℕ) : ℝ) / F.scale q).getD T -
        (v.division.filter (· ≤ T)).getD T| ≤ ε / 3 := by
    cases hfil : v.division.filter (· ≤ T) with
    | none =>
      filter_upwards [hnone hfil] with q hq p hp
      obtain ⟨p', hp', he⟩ := hq
      rw [hp] at hp'
      cases hp'
      simp [he, hε3.le]
    | some t =>
      obtain ⟨ht, htT⟩ := filter_eq_some hfil
      filter_upwards [hsome t ht htT _ hε3] with q hq p hp
      obtain ⟨p', l, j, hp', he, -, -, e1, -⟩ := hq
      rw [hp] at hp'
      cases hp'
      simpa [he] using e1
  filter_upwards [hs, (Metric.tendsto_nhds.mp hb) _ hε3, (Metric.tendsto_nhds.mp hy) _ hε3,
    hdiv] with q hsq hbq hyq hdq
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hsq
  have hb' : |(p.1 : ℝ) / F.scale q - v.birth| < ε / 3 := by
    rw [hp] at hbq
    rwa [Real.dist_eq] at hbq
  have hy' : |(p.2 : ℝ) / F.scale q - v.mass| < ε / 3 := by
    rw [hp] at hyq
    rwa [Real.dist_eq] at hyq
  have hd := hdq p hp
  have hcell : seededCells F T k q ω u = some ⟨(p.1 : ℝ) / F.scale q, (p.2 : ℝ) / F.scale q,
      (seededEventAt F T q ω u p).map fun e => ((e.1 + 1 : ℕ) : ℝ) / F.scale q⟩ := by
    unfold seededCells
    rw [hp]
    rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (cellError_nonneg _ _ _), hcell, htr]
  show |(p.1 : ℝ) / F.scale q - v.birth| + |(p.2 : ℝ) / F.scale q - v.mass| +
    |((seededEventAt F T q ω u p).map fun e => ((e.1 + 1 : ℕ) : ℝ) / F.scale q).getD T -
      (v.division.filter (· ≤ T)).getD T| < ε
  linarith

/-- **Item 10 (`whole_finite_skeleton_stability`), deterministic form.** On good seeds, the
seeded discrete table and the truncated limiting skeleton eventually have the same labels and
the same internal labels (in particular the same plane tree, with no extra discrete cells after
the last limiting generation), and every coordinate converges. -/
theorem seeded_coupling_of_goodSeeds (F : LocalLimitFamily m h f) {T x : ℝ} (hT0 : 0 ≤ T)
    (hT : T < h) (hx : 0 ≤ x) {k : ℕ → ℕ} (hk1 : ∀ q, 1 ≤ k q)
    (hk : Tendsto (fun q => (k q : ℝ) / F.scale q) atTop (𝓝 x))
    {ω : GeneralSeeds} (hω : GoodSeeds h f x T ω) :
    (∀ᶠ q in atTop, ∀ u,
      ((seededCells F T k q ω u).isSome ↔ (truncate (generalCells h f x ω) T u).isSome) ∧
      (((seededCells F T k q ω u).bind Cell.division).isSome ↔
        ((truncate (generalCells h f x ω) T u).bind Cell.division).isSome)) ∧
    ∀ u, Tendsto (fun q => cellError T (seededCells F T k q ω u)
      (truncate (generalCells h f x ω) T u)) atTop (𝓝 0) := by
  have hcellsIff : ∀ q u, (seededCells F T k q ω u).isSome ↔ (seededBirth F T k q ω u).isSome := by
    intro q u
    simp [seededCells]
  have claim : ∀ u ∈ {u : Word | ∃ v, generalCells h f x ω u = some v ∧ v.birth ≤ T},
      ∀ᶠ q in atTop, ∀ v, generalCells h f x ω u = some v →
      (∃ p, seededBirth F T k q ω u = some p ∧
        ((seededEventAt F T q ω u p).isSome ↔ (v.division.filter (· ≤ T)).isSome)) ∧
      (∀ i, (seededBirth F T k q ω (i :: u)).isSome ↔
        (truncate (generalCells h f x ω) T (i :: u)).isSome) := by
    rintro u ⟨v, hv, hvT⟩
    have hB := seeded_birth_tendsto F hT0 hT hx hk1 hk hω u v hv hvT
    obtain ⟨hnone, hsome⟩ := seeded_eventAt F hT0 hT hx hω hv hvT hB
    cases hfil : v.division.filter (· ≤ T) with
    | none =>
      filter_upwards [hnone hfil] with q hq v' hv'
      rw [hv] at hv'
      cases hv'
      obtain ⟨p, hp, he⟩ := hq
      refine ⟨⟨p, hp, by simp [he, hfil]⟩, fun i => ?_⟩
      rw [seededBirth_cons_of_none hp he]
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      intro hc
      obtain ⟨w, hw, hwT⟩ := truncate_isSome_iff.mp hc
      obtain ⟨-, v'', t, hv'', ht, hwb, -⟩ := generalCells_cons_some hw
      rw [hv] at hv''
      cases hv''
      have htT : t ≤ T := by rw [← hwb]; exact hwT
      rw [ht] at hfil
      simp [Option.filter, htT] at hfil
    | some t =>
      obtain ⟨ht, htT⟩ := filter_eq_some hfil
      filter_upwards [hsome t ht htT 1 one_pos] with q hq v' hv'
      rw [hv] at hv'
      cases hv'
      obtain ⟨p, l, j, hp, he, -⟩ := hq
      refine ⟨⟨p, hp, by simp [he, hfil]⟩, fun i => ?_⟩
      rw [seededBirth_cons_of hp he]
      constructor
      · intro hc
        have hi : i < 2 := by
          by_contra hi
          push Not at hi
          have hnone' : ([j, p.2 + l - p.1 + 1 - j] : List ℕ)[i]? = none :=
            List.getElem?_eq_none_iff.mpr (by simp; omega)
          simp [hnone'] at hc
        obtain ⟨w, hw, hwb⟩ := generalCells_cons_isSome hi hv ht
        exact truncate_isSome_iff.mpr ⟨w, hw, hwb ▸ htT⟩
      · intro hc
        obtain ⟨w, hw, -⟩ := truncate_isSome_iff.mp hc
        obtain ⟨hi, -⟩ := generalCells_cons_some hw
        interval_cases i <;> simp
  have hall := hω.finite.eventually_all.mpr claim
  have hsupp : ∀ᶠ q in atTop, ∀ u, ((seededBirth F T k q ω u).isSome ↔
      (truncate (generalCells h f x ω) T u).isSome) := by
    filter_upwards [hall] with q hq
    intro u
    induction u with
    | nil =>
      have h0 : (truncate (generalCells h f x ω) T []).isSome :=
        truncate_isSome_iff.mpr ⟨_, rfl, hT0⟩
      simp [seededBirth, h0]
    | cons i u ih =>
      by_cases hu : ∃ v, generalCells h f x ω u = some v ∧ v.birth ≤ T
      · obtain ⟨v, hv, hvT⟩ := hu
        exact ((hq u ⟨v, hv, hvT⟩) v hv).2 i
      · have hn : ¬ (truncate (generalCells h f x ω) T u).isSome :=
          fun hc => hu (truncate_isSome_iff.mp hc)
        have hsn : seededBirth F T k q ω u = none := by
          cases hs : seededBirth F T k q ω u with
          | none => rfl
          | some p => exact absurd (ih.mp (by simp [hs])) hn
        rw [seededBirth_cons_none hsn]
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
        intro hc
        obtain ⟨w, hw, hwT⟩ := truncate_isSome_iff.mp hc
        obtain ⟨-, v, t, hv, ht, hwb, -⟩ := generalCells_cons_some hw
        have hval := generalCells_valid F.h_pos hx f ω u v hv
        exact hu ⟨v, hv, (hval.2.2.2 t ht).1.trans (by rw [← hwb]; exact hwT)⟩
  refine ⟨?_, fun u => ?_⟩
  · filter_upwards [hall, hsupp] with q hq hsq
    intro u
    have hcells := hcellsIff q u
    refine ⟨hcells.trans (hsq u), ?_⟩
    by_cases hu : ∃ v, generalCells h f x ω u = some v ∧ v.birth ≤ T
    · obtain ⟨v, hv, hvT⟩ := hu
      obtain ⟨⟨p, hp, hpe⟩, -⟩ := hq u ⟨v, hv, hvT⟩ v hv
      rw [truncate_eq_some_of hv hvT]
      have hcell : seededCells F T k q ω u = some ⟨(p.1 : ℝ) / F.scale q,
          (p.2 : ℝ) / F.scale q,
          (seededEventAt F T q ω u p).map fun e => ((e.1 + 1 : ℕ) : ℝ) / F.scale q⟩ := by
        unfold seededCells
        rw [hp]
        rfl
      rw [hcell]
      simpa using hpe
    · have hn : (truncate (generalCells h f x ω) T u) = none := by
        cases ht : truncate (generalCells h f x ω) T u with
        | none => rfl
        | some w => exact absurd (truncate_isSome_iff.mp (by simp [ht])) hu
      have hsn : seededCells F T k q ω u = none := by
        cases hs : seededCells F T k q ω u with
        | none => rfl
        | some w =>
          have := (hcells.trans (hsq u)).mp (by simp [hs])
          simp [hn] at this
      simp [hn, hsn]
  · by_cases hu : ∃ v, generalCells h f x ω u = some v ∧ v.birth ≤ T
    · obtain ⟨v, hv, hvT⟩ := hu
      exact seeded_cellError_tendsto F hT0 hT hx hk1 hk hω hv hvT
    · have hn : (truncate (generalCells h f x ω) T u) = none := by
        cases ht : truncate (generalCells h f x ω) T u with
        | none => rfl
        | some w => exact absurd (truncate_isSome_iff.mp (by simp [ht])) hu
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hsupp] with q hsq
      have hsn : seededCells F T k q ω u = none := by
        cases hs : seededCells F T k q ω u with
        | none => rfl
        | some w =>
          have := ((hcellsIff q u).trans (hsq u)).mp (by simp [hs])
          simp [hn] at this
      rw [hsn, hn]
      simp [cellError]

/-- **`prop:tree-coupling`, convergence part (items 4–10).** Fix `0 ≤ T < h` and positive root
masses with `k_q / N_q → x`. For almost every common seed `ω`, the seeded discrete truncated
tables of all rows and the truncated limiting skeleton built from the same seeds eventually have
identical label sets (hence identical plane trees, with no extra discrete descendants after the
last limiting generation) and identical internal labels, and every coordinate error
`|Δb_u| + |Δy_u| + |Δτ_u|` tends to zero. The limiting table is the general cell system on its
own seed law. That each seeded table has the law of the root-conditioned discrete skeleton
(item 3) is *not* part of this statement. -/
theorem seeded_coupling_ae (F : LocalLimitFamily m h f) {T x : ℝ} (hT0 : 0 ≤ T) (hT : T < h)
    {k : ℕ → ℕ} (hk1 : ∀ q, 1 ≤ k q)
    (hk : Tendsto (fun q => (k q : ℝ) / F.scale q) atTop (𝓝 x)) :
    ∀ᵐ ω ∂generalSeedMeasure,
      (∀ᶠ q in atTop, ∀ u,
        ((seededCells F T k q ω u).isSome ↔ (truncate (generalCells h f x ω) T u).isSome) ∧
        (((seededCells F T k q ω u).bind Cell.division).isSome ↔
          ((truncate (generalCells h f x ω) T u).bind Cell.division).isSome)) ∧
      ∀ u, Tendsto (fun q => cellError T (seededCells F T k q ω u)
        (truncate (generalCells h f x ω) T u)) atTop (𝓝 0) := by
  let P : TransferProfile h f := ⟨F.h_pos, F.profile_pos, F.profile_continuousOn⟩
  have hx : 0 ≤ x := ge_of_tendsto hk ((F.tendsto_scale.eventually (eventually_gt_atTop 0)).mono
    fun q hq => by positivity)
  filter_upwards [ae_goodSeeds P hx hT] with ω hω
  exact seeded_coupling_of_goodSeeds F hT0 hT hx hk1 hk hω

/-- **Proposition 7.7, error form (`eq:tree-coupling-error`).** Almost surely the truncated limiting
skeleton has a finite label set `S`, the seeded discrete skeletons eventually have exactly the
labels `S`, and the coupling error `Δ_q = ∑_{u ∈ S} (|Δb_u| + |Δy_u| + |Δτ_u|)` tends to zero.
(On a fixed finite label set this sum and the manuscript's `Δ_N` bound each other.) -/
theorem seeded_coupling_error_ae (F : LocalLimitFamily m h f) {T x : ℝ} (hT0 : 0 ≤ T)
    (hT : T < h) {k : ℕ → ℕ} (hk1 : ∀ q, 1 ≤ k q)
    (hk : Tendsto (fun q => (k q : ℝ) / F.scale q) atTop (𝓝 x)) :
    ∀ᵐ ω ∂generalSeedMeasure, ∃ S : Finset Word,
      (∀ u, (truncate (generalCells h f x ω) T u).isSome ↔ u ∈ S) ∧
      (∀ᶠ q in atTop, ∀ u, (seededCells F T k q ω u).isSome ↔ u ∈ S) ∧
      Tendsto (fun q => ∑ u ∈ S, cellError T (seededCells F T k q ω u)
        (truncate (generalCells h f x ω) T u)) atTop (𝓝 0) := by
  let P : TransferProfile h f := ⟨F.h_pos, F.profile_pos, F.profile_continuousOn⟩
  have hx : 0 ≤ x := ge_of_tendsto hk ((F.tendsto_scale.eventually (eventually_gt_atTop 0)).mono
    fun q hq => by positivity)
  filter_upwards [ae_goodSeeds P hx hT] with ω hω
  obtain ⟨hsupp, hconv⟩ := seeded_coupling_of_goodSeeds F hT0 hT hx hk1 hk hω
  refine ⟨hω.finite.toFinset, fun u => ?_, ?_, ?_⟩
  · rw [Set.Finite.mem_toFinset, truncate_isSome_iff]
    rfl
  · filter_upwards [hsupp] with q hq u
    rw [(hq u).1, Set.Finite.mem_toFinset, truncate_isSome_iff]
    rfl
  · simpa using tendsto_finsetSum _ fun u _ => hconv u

/-! ## Item 2: the laws of the seeded clock and of the seeded binary split -/

theorem divisionSigma_mem (F : LocalLimitFamily m h f) (q j k : ℕ) :
    0 ≤ divisionSigma F q j k ∧ divisionSigma F q j k ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have h1 : divisionKernel F q j k {x | 2 ≤ childPositiveCount x} ≤ 1 :=
    MeasureTheory.prob_le_one
  have h2 := ENNReal.toReal_mono ENNReal.one_ne_top h1
  rwa [ENNReal.toReal_one] at h2

theorem unarySurvivalProduct_self (F : LocalLimitFamily m h f) (q j₀ k₀ : ℕ) :
    unarySurvivalProduct F q j₀ k₀ j₀ = 1 := by
  simp [unarySurvivalProduct]

theorem unarySurvivalProduct_succ (F : LocalLimitFamily m h f) {q j₀ k₀ j : ℕ} (hj : j₀ ≤ j) :
    unarySurvivalProduct F q j₀ k₀ (j + 1) =
      unarySurvivalProduct F q j₀ k₀ j * (1 - divisionSigma F q j (k₀ + j - j₀)) := by
  unfold unarySurvivalProduct
  rw [Finset.prod_Ico_succ_top hj]

theorem unarySurvivalProduct_mem (F : LocalLimitFamily m h f) (q j₀ k₀ j : ℕ) :
    0 ≤ unarySurvivalProduct F q j₀ k₀ j ∧ unarySurvivalProduct F q j₀ k₀ j ≤ 1 := by
  unfold unarySurvivalProduct
  refine ⟨Finset.prod_nonneg fun i _ => ?_, Finset.prod_le_one₀ (fun i _ => ?_) (fun i _ => ?_)⟩
  · linarith [(divisionSigma_mem F q i (k₀ + i - j₀)).2]
  · linarith [(divisionSigma_mem F q i (k₀ + i - j₀)).2]
  · linarith [(divisionSigma_mem F q i (k₀ + i - j₀)).1]

theorem unarySurvivalProduct_anti (F : LocalLimitFamily m h f) {q j₀ k₀ a b : ℕ}
    (ha : j₀ ≤ a) (hab : a ≤ b) :
    unarySurvivalProduct F q j₀ k₀ b ≤ unarySurvivalProduct F q j₀ k₀ a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    rw [unarySurvivalProduct_succ F (ha.trans hab)]
    obtain ⟨h1, -⟩ := unarySurvivalProduct_mem F q j₀ k₀ b
    obtain ⟨h2, -⟩ := divisionSigma_mem F q b (k₀ + b - j₀)
    nlinarith

/-- The seeded clock branches at `l` exactly when the seed lies in `[1 - S^N(l), 1 - S^N(l+1))`. -/
theorem seededBranch_eq_some_iff {F : LocalLimitFamily m h f} {T : ℝ} {q j₀ k₀ l : ℕ} {U : ℝ}
    (hU : 0 ≤ U) (hl₀ : j₀ ≤ l) (hlT : l < ⌊F.scale q * T⌋₊) :
    seededBranch F T q j₀ k₀ U = some l ↔
      1 - unarySurvivalProduct F q j₀ k₀ l ≤ U ∧
        U < 1 - unarySurvivalProduct F q j₀ k₀ (l + 1) := by
  constructor
  · intro H
    obtain ⟨-, -, hU'⟩ := seededBranch_spec H
    refine ⟨?_, hU'⟩
    rcases hl₀.eq_or_lt with heq | hlt
    · subst heq
      rw [unarySurvivalProduct_self]
      linarith
    · by_contra hcon
      push Not at hcon
      have hmin := seededBranch_min H (l' := l - 1) (by omega) (by omega)
        (by rw [show l - 1 + 1 = l by omega]; exact hcon)
      omega
  · rintro ⟨h1, h2⟩
    obtain ⟨l', hl'⟩ := seededBranch_exists hl₀ hlT h2
    have hle := seededBranch_min hl' hl₀ hlT h2
    obtain ⟨hl'0, -, hU'⟩ := seededBranch_spec hl'
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq] at hl'
      exact hl'
    · exfalso
      have := unarySurvivalProduct_anti F (q := q) (k₀ := k₀) (Nat.le_succ_of_le hl'0)
        (show l' + 1 ≤ l from hlt)
      linarith

/-- **Item 2, clock.** Under a uniform seed the seeded clock branches at depth `l ∈ [j₀, j_T)`
with probability `S^N_{j₀,k₀}(l) σ_l(k₀ + l - j₀)`, as in the discrete unary chain. -/
theorem volume_seededBranch_some (F : LocalLimitFamily m h f) {T : ℝ} {q j₀ k₀ l : ℕ}
    (hl₀ : j₀ ≤ l) (hlT : l < ⌊F.scale q * T⌋₊) :
    volume {U : unitInterval | seededBranch F T q j₀ k₀ U = some l} =
      ENNReal.ofReal (unarySurvivalProduct F q j₀ k₀ l *
        divisionSigma F q l (k₀ + l - j₀)) := by
  obtain ⟨hS0, hS1⟩ := unarySurvivalProduct_mem F q j₀ k₀ l
  obtain ⟨hS0', hS1'⟩ := unarySurvivalProduct_mem F q j₀ k₀ (l + 1)
  have hanti := unarySurvivalProduct_anti F (q := q) (k₀ := k₀) hl₀ (Nat.le_succ l)
  let a : unitInterval := ⟨1 - unarySurvivalProduct F q j₀ k₀ l, by linarith, by linarith⟩
  let b : unitInterval := ⟨1 - unarySurvivalProduct F q j₀ k₀ (l + 1), by linarith, by linarith⟩
  have hset : {U : unitInterval | seededBranch F T q j₀ k₀ U = some l} = Ico a b := by
    ext U
    show seededBranch F T q j₀ k₀ U = some l ↔ (a : ℝ) ≤ U ∧ (U : ℝ) < b
    exact seededBranch_eq_some_iff U.2.1 hl₀ hlT
  rw [hset, unitInterval.volume_Ico]
  congr 1
  show (1 - unarySurvivalProduct F q j₀ k₀ (l + 1)) - (1 - unarySurvivalProduct F q j₀ k₀ l) = _
  rw [unarySurvivalProduct_succ F hl₀]
  ring

/-- **Item 2, clock.** Under a uniform seed the seeded cell is undivided by `T` with probability
`S^N_{j₀,k₀}(j_T)`. -/
theorem volume_seededBranch_none (F : LocalLimitFamily m h f) {T : ℝ} {q j₀ k₀ : ℕ}
    (hj : j₀ ≤ ⌊F.scale q * T⌋₊) :
    volume {U : unitInterval | seededBranch F T q j₀ k₀ U = none} =
      ENNReal.ofReal (unarySurvivalProduct F q j₀ k₀ ⌊F.scale q * T⌋₊) := by
  obtain ⟨hS0, hS1⟩ := unarySurvivalProduct_mem F q j₀ k₀ ⌊F.scale q * T⌋₊
  let c : unitInterval :=
    ⟨1 - unarySurvivalProduct F q j₀ k₀ ⌊F.scale q * T⌋₊, by linarith, by linarith⟩
  have hset : {U : unitInterval | seededBranch F T q j₀ k₀ U = none} = Ici c := by
    ext U
    show seededBranch F T q j₀ k₀ U = none ↔ (c : ℝ) ≤ U
    rw [seededBranch_eq_none_iff]
    constructor
    · intro H
      rcases hj.eq_or_lt with heq | hlt
      · show 1 - unarySurvivalProduct F q j₀ k₀ ⌊F.scale q * T⌋₊ ≤ U
        rw [← heq, unarySurvivalProduct_self]
        linarith [U.2.1]
      · have := H (⌊F.scale q * T⌋₊ - 1) (by omega) (by omega)
        rwa [show ⌊F.scale q * T⌋₊ - 1 + 1 = ⌊F.scale q * T⌋₊ by omega] at this
    · intro H l hl0 hlT
      have hc : (c : ℝ) = 1 - unarySurvivalProduct F q j₀ k₀ ⌊F.scale q * T⌋₊ := rfl
      have := unarySurvivalProduct_anti F (q := q) (k₀ := k₀) (Nat.le_succ_of_le hl0)
        (show l + 1 ≤ ⌊F.scale q * T⌋₊ from hlT)
      linarith
  rw [hset, unitInterval.volume_Ici]
  congr 1
  show 1 - (1 - unarySurvivalProduct F q j₀ k₀ ⌊F.scale q * T⌋₊) = _
  ring

theorem divisionRateCDF_grid {F : LocalLimitFamily m h f} {q l k : ℕ} (hN : 0 < F.scale q)
    {i : ℕ} (hik : i ≤ k) :
    divisionRateCDF F q l k ((i : ℝ) / F.scale q) =
      ∑ i' ∈ Finset.range i, divisionTheta F q l (i' + 1) k / F.scale q := by
  unfold divisionRateCDF
  congr 1
  ext i'
  simp only [Finset.mem_filter, Finset.mem_range]
  rw [div_le_div_iff_of_pos_right hN, Nat.cast_le]
  omega

theorem seededFirstMass_le_iff {F : LocalLimitFamily m h f} {q l k : ℕ} (hN : 0 < F.scale q)
    (hθ : ∀ i < k, 0 ≤ divisionTheta F q l (i + 1) k) {U : ℝ} (hU1 : U ≤ 1) (hk : 1 ≤ k)
    {i : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) :
    seededFirstMass F q l k U ≤ i ↔
      U * divisionRateCDF F q l k ((k : ℝ) / F.scale q) ≤
        divisionRateCDF F q l k ((i : ℝ) / F.scale q) := by
  have htot := divisionRateCDF_nonneg hθ hN ((k : ℝ) / F.scale q)
  constructor
  · intro hle
    have hw : U * divisionRateCDF F q l k ((k : ℝ) / F.scale q) ≤
        divisionRateCDF F q l k ((k : ℝ) / F.scale q) := by nlinarith
    obtain ⟨-, -, -, hs⟩ := seededFirstMass_spec hk le_rfl hw
    exact hs.trans (divisionRateCDF_mono hθ hN
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) hN.le))
  · intro hU
    exact (seededFirstMass_spec hi hik hU).2.1

theorem seededFirstMass_pos {F : LocalLimitFamily m h f} {q l k : ℕ} (hN : 0 < F.scale q)
    (hθ : ∀ i < k, 0 ≤ divisionTheta F q l (i + 1) k) (hk : 1 ≤ k) (U : unitInterval) :
    1 ≤ seededFirstMass F q l k U := by
  have htot := divisionRateCDF_nonneg hθ hN ((k : ℝ) / F.scale q)
  have hw : (U : ℝ) * divisionRateCDF F q l k ((k : ℝ) / F.scale q) ≤
      divisionRateCDF F q l k ((k : ℝ) / F.scale q) := by nlinarith [U.2.2]
  exact (seededFirstMass_spec hk le_rfl hw).1

theorem seededFirstMass_le_set {F : LocalLimitFamily m h f} {q l k : ℕ} (hN : 0 < F.scale q)
    (hθ : ∀ i < k, 0 ≤ divisionTheta F q l (i + 1) k) (hk : 1 ≤ k)
    (htot : 0 < divisionRateCDF F q l k ((k : ℝ) / F.scale q)) {j : ℕ} (hj : 1 ≤ j)
    (hjk : j ≤ k) :
    ∃ c : unitInterval, (c : ℝ) = divisionRateCDF F q l k ((j : ℝ) / F.scale q) /
        divisionRateCDF F q l k ((k : ℝ) / F.scale q) ∧
      {U : unitInterval | seededFirstMass F q l k U ≤ j} = Iic c := by
  have h0 := divisionRateCDF_nonneg hθ hN ((j : ℝ) / F.scale q)
  have h1 : divisionRateCDF F q l k ((j : ℝ) / F.scale q) ≤
      divisionRateCDF F q l k ((k : ℝ) / F.scale q) :=
    divisionRateCDF_mono hθ hN (div_le_div_of_nonneg_right (Nat.cast_le.mpr hjk) hN.le)
  refine ⟨⟨_, div_nonneg h0 htot.le, (div_le_one htot).mpr h1⟩, rfl, ?_⟩
  ext U
  show seededFirstMass F q l k U ≤ j ↔ (U : ℝ) ≤ divisionRateCDF F q l k ((j : ℝ) / F.scale q) /
    divisionRateCDF F q l k ((k : ℝ) / F.scale q)
  rw [seededFirstMass_le_iff hN hθ U.2.2 hk hj hjk, le_div_iff₀ htot]

/-- **Item 2, binary split.** Under a uniform seed, the seeded first daughter mass has law
`P(i) = (ϑ^N_l(i, k)/N) / ∑_{i'=1}^{k} (ϑ^N_l(i', k)/N)`, `1 ≤ i ≤ k`. -/
theorem volume_seededFirstMass_eq {F : LocalLimitFamily m h f} {q l k : ℕ} (hN : 0 < F.scale q)
    (hθ : ∀ i < k, 0 ≤ divisionTheta F q l (i + 1) k) (hk : 1 ≤ k)
    (htot : 0 < divisionRateCDF F q l k ((k : ℝ) / F.scale q)) {i : ℕ} (hi : 1 ≤ i)
    (hik : i ≤ k) :
    volume {U : unitInterval | seededFirstMass F q l k U = i} =
      ENNReal.ofReal (divisionTheta F q l i k / F.scale q /
        divisionRateCDF F q l k ((k : ℝ) / F.scale q)) := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  obtain ⟨c₂, hc₂, hs₂⟩ := seededFirstMass_le_set hN hθ hk htot hi hik
  have hsplit : {U : unitInterval | seededFirstMass F q l k U = i' + 1} =
      {U : unitInterval | seededFirstMass F q l k U ≤ i' + 1} \
        {U : unitInterval | seededFirstMass F q l k U ≤ i'} := by
    ext U
    show seededFirstMass F q l k U = i' + 1 ↔
      seededFirstMass F q l k U ≤ i' + 1 ∧ ¬ seededFirstMass F q l k U ≤ i'
    omega
  have hgrid₂ := divisionRateCDF_grid (l := l) hN hik
  rcases Nat.eq_zero_or_pos i' with rfl | hi'
  · have hempty : {U : unitInterval | seededFirstMass F q l k U ≤ 0} = ∅ := by
      ext U
      show seededFirstMass F q l k U ≤ 0 ↔ False
      have := seededFirstMass_pos hN hθ hk U
      constructor
      · intro h0
        omega
      · intro h0
        exact h0.elim
    rw [hsplit, hempty, Set.sdiff_empty, hs₂, unitInterval.volume_Iic, hc₂, hgrid₂]
    congr 1
    simp
  · obtain ⟨c₁, hc₁, hs₁⟩ := seededFirstMass_le_set hN hθ hk htot hi' (by omega)
    have hgrid₁ := divisionRateCDF_grid (l := l) hN (show i' ≤ k by omega)
    rw [hsplit, hs₂, hs₁, Set.Iic_sdiff_Iic, unitInterval.volume_Ioc, hc₂, hc₁, hgrid₂, hgrid₁,
      Finset.sum_range_succ]
    congr 1
    ring

/-! ### Item 2: the binary outcome of a seeded event under the product seed law -/

theorem pickByWeight_mem {α : Type*} (d : α) (w : α → ℝ) :
    ∀ (L : List α) (t : ℝ), pickByWeight d w L t = d ∨ pickByWeight d w L t ∈ L
  | [], _ => Or.inl rfl
  | a :: L, t => by
    rw [pickByWeight]
    split_ifs
    · exact Or.inr (by simp)
    · rcases pickByWeight_mem d w L (t - w a) with hd | hd
      · exact Or.inl hd
      · exact Or.inr (by simp [hd])

theorem length_of_mem_higherCandidates {m k : ℕ} {L : List ℕ} (hL : L ∈ higherCandidates m k) :
    3 ≤ L.length := by
  unfold higherCandidates at hL
  rw [List.mem_flatMap] at hL
  obtain ⟨r, -, hr⟩ := hL
  split_ifs at hr with h3
  · rw [Finset.mem_toList, Finset.mem_image] at hr
    obtain ⟨u, -, rfl⟩ := hr
    simpa using h3
  · simp at hr

/-- The higher-arity branch never produces exactly two daughters. -/
theorem higherDaughters_length (F : LocalLimitFamily m h f) (q l k : ℕ) (U : ℝ) :
    higherDaughters F q l k U = [] ∨ 3 ≤ (higherDaughters F q l k U).length := by
  have key : ∀ (w : List ℕ → ℝ) (t : ℝ), pickByWeight [] w (higherCandidates m k) t = [] ∨
      3 ≤ (pickByWeight [] w (higherCandidates m k) t).length := by
    intro w t
    rcases pickByWeight_mem ([] : List ℕ) w (higherCandidates m k) t with hd | hd
    · exact Or.inl hd
    · exact Or.inr (length_of_mem_higherCandidates hd)
  exact key _ _

theorem higherDaughters_ne_pair {F : LocalLimitFamily m h f} {q l k : ℕ} {U : ℝ} {a b : ℕ} :
    higherDaughters F q l k U ≠ [a, b] := by
  intro hd
  rcases higherDaughters_length F q l k U with h0 | h3
  · rw [h0] at hd
    simp at hd
  · rw [hd] at h3
    simp at h3

/-- A seeded event is a binary division at depth `l` with daughters `(i, k̂ + 1 - i)` exactly when
the clock branches at `l`, the threshold selects the binary branch and the split seed gives `i`. -/
theorem seededEvent_eq_binary_iff {F : LocalLimitFamily m h f} {T : ℝ} {q j₀ k₀ l i : ℕ}
    {U₁ U₂ U₃ U₄ : ℝ} :
    seededEvent F T q j₀ k₀ U₁ U₂ U₃ U₄ = some (l, [i, k₀ + l - j₀ + 1 - i]) ↔
      seededBranch F T q j₀ k₀ U₁ = some l ∧
      divisionHigher F q l (k₀ + l - j₀) / divisionSigma F q l (k₀ + l - j₀) ≤ U₂ ∧
      seededFirstMass F q l (k₀ + l - j₀) U₃ = i := by
  unfold seededEvent
  cases hb : seededBranch F T q j₀ k₀ U₁ with
  | none => simp
  | some l' =>
    show some (l', seededDaughters F q l' (k₀ + l' - j₀) U₂ U₃ U₄) =
      some (l, [i, k₀ + l - j₀ + 1 - i]) ↔ _
    rw [Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨hl, hd⟩
      subst hl
      unfold seededDaughters at hd
      split_ifs at hd with hsel
      · simp only [List.cons.injEq] at hd
        exact ⟨rfl, hsel, hd.1⟩
      · exact (higherDaughters_ne_pair hd).elim
    · rintro ⟨h1, hsel, hi⟩
      cases h1
      refine ⟨rfl, ?_⟩
      unfold seededDaughters
      rw [ite_eq_left hsel, hi]

theorem higherRatio_mem (F : LocalLimitFamily m h f) (q j k : ℕ) :
    0 ≤ divisionHigher F q j k / divisionSigma F q j k ∧
      divisionHigher F q j k / divisionSigma F q j k ≤ 1 := by
  have h0 : 0 ≤ divisionHigher F q j k := ENNReal.toReal_nonneg
  have hs0 : 0 ≤ divisionSigma F q j k := ENNReal.toReal_nonneg
  have hle : divisionHigher F q j k ≤ divisionSigma F q j k := by
    unfold divisionHigher divisionSigma
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono fun x (hx : 3 ≤ childPositiveCount x) => (by omega : 2 ≤ childPositiveCount x))
  exact ⟨div_nonneg h0 hs0, div_le_one_of_le₀ hle hs0⟩

theorem measurableSet_seededBranch_some {F : LocalLimitFamily m h f} {T : ℝ} {q j₀ k₀ l : ℕ}
    (hl₀ : j₀ ≤ l) (hlT : l < ⌊F.scale q * T⌋₊) :
    MeasurableSet {U : unitInterval | seededBranch F T q j₀ k₀ U = some l} := by
  have hset : {U : unitInterval | seededBranch F T q j₀ k₀ U = some l} =
      {U : unitInterval | 1 - unarySurvivalProduct F q j₀ k₀ l ≤ (U : ℝ)} ∩
        {U : unitInterval | (U : ℝ) < 1 - unarySurvivalProduct F q j₀ k₀ (l + 1)} := by
    ext U
    exact seededBranch_eq_some_iff U.2.1 hl₀ hlT
  rw [hset]
  exact (measurableSet_le measurable_const measurable_subtype_coe).inter
    (measurableSet_lt measurable_subtype_coe measurable_const)

theorem measurableSet_seededFirstMass_eq {F : LocalLimitFamily m h f} {q l k : ℕ}
    (hN : 0 < F.scale q) (hθ : ∀ i < k, 0 ≤ divisionTheta F q l (i + 1) k) (hk : 1 ≤ k)
    (htot : 0 < divisionRateCDF F q l k ((k : ℝ) / F.scale q)) {i : ℕ} (hi : 1 ≤ i)
    (hik : i ≤ k) :
    MeasurableSet {U : unitInterval | seededFirstMass F q l k U = i} := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  obtain ⟨c₂, -, hs₂⟩ := seededFirstMass_le_set hN hθ hk htot hi hik
  have hsplit : {U : unitInterval | seededFirstMass F q l k U = i' + 1} =
      {U : unitInterval | seededFirstMass F q l k U ≤ i' + 1} \
        {U : unitInterval | seededFirstMass F q l k U ≤ i'} := by
    ext U
    show seededFirstMass F q l k U = i' + 1 ↔
      seededFirstMass F q l k U ≤ i' + 1 ∧ ¬ seededFirstMass F q l k U ≤ i'
    omega
  rw [hsplit, hs₂]
  rcases Nat.eq_zero_or_pos i' with rfl | hi'
  · have hempty : {U : unitInterval | seededFirstMass F q l k U ≤ 0} = ∅ := by
      ext U
      show seededFirstMass F q l k U ≤ 0 ↔ False
      have := seededFirstMass_pos hN hθ hk U
      constructor
      · intro h0
        omega
      · intro h0
        exact h0.elim
    rw [hempty]
    exact measurableSet_Iic.diff MeasurableSet.empty
  · obtain ⟨c₁, -, hs₁⟩ := seededFirstMass_le_set hN hθ hk htot hi' (by omega)
    rw [hs₁]
    exact measurableSet_Iic.diff measurableSet_Iic

/-- **Item 2, binary outcome (joint law of the four seeds of one word).** Under the product seed
law, the seeded event of a cell with integer birth data `(j₀, k₀)` read from the seeds of `u` is
the binary division at depth `l` with ordered daughter masses `(i, k̂ + 1 - i)`, `k̂ = k₀ + l - j₀`,
with probability `S^N(l) σ_l(k̂) · (ϑ^N_l(i, k̂)/N) / ∑_{i'} (ϑ^N_l(i', k̂)/N) · P(J = 2 | J ≥ 2)`,
where `P(J = 2 | J ≥ 2) = 1 - P(J ≥ 3)/P(J ≥ 2)`. -/
theorem generalSeedMeasure_seededEventAt_binary (F : LocalLimitFamily m h f) {T : ℝ}
    {q j₀ k₀ l i : ℕ} (u : Word) (hl₀ : j₀ ≤ l) (hlT : l < ⌊F.scale q * T⌋₊)
    (hN : 0 < F.scale q)
    (hθ : ∀ i' < k₀ + l - j₀, 0 ≤ divisionTheta F q l (i' + 1) (k₀ + l - j₀))
    (hk : 1 ≤ k₀ + l - j₀)
    (htot : 0 < divisionRateCDF F q l (k₀ + l - j₀) (((k₀ + l - j₀ : ℕ) : ℝ) / F.scale q))
    (hi : 1 ≤ i) (hik : i ≤ k₀ + l - j₀) :
    generalSeedMeasure
        {ω | seededEventAt F T q ω u (j₀, k₀) = some (l, [i, k₀ + l - j₀ + 1 - i])} =
      ENNReal.ofReal (unarySurvivalProduct F q j₀ k₀ l * divisionSigma F q l (k₀ + l - j₀)) *
      ENNReal.ofReal (divisionTheta F q l i (k₀ + l - j₀) / F.scale q /
        divisionRateCDF F q l (k₀ + l - j₀) (((k₀ + l - j₀ : ℕ) : ℝ) / F.scale q)) *
      ENNReal.ofReal (1 - divisionHigher F q l (k₀ + l - j₀) /
        divisionSigma F q l (k₀ + l - j₀)) := by
  have hp3 := higherRatio_mem F q l (k₀ + l - j₀)
  have hset : {ω : GeneralSeeds |
      seededEventAt F T q ω u (j₀, k₀) = some (l, [i, k₀ + l - j₀ + 1 - i])} =
      {s : Seeds | s (u, false) ∈ {U : unitInterval | seededBranch F T q j₀ k₀ U = some l} ∧
        s (u, true) ∈ {U : unitInterval | seededFirstMass F q l (k₀ + l - j₀) U = i}} ×ˢ
      {s : Seeds | s (u, false) ∈ {U : unitInterval | divisionHigher F q l (k₀ + l - j₀) /
        divisionSigma F q l (k₀ + l - j₀) ≤ (U : ℝ)}} := by
    ext ω
    show seededEvent F T q j₀ k₀ (ω.1 (u, false)) (ω.2 (u, false)) (ω.1 (u, true))
        (ω.2 (u, true)) = some (l, [i, k₀ + l - j₀ + 1 - i]) ↔
      (seededBranch F T q j₀ k₀ (ω.1 (u, false)) = some l ∧
        seededFirstMass F q l (k₀ + l - j₀) (ω.1 (u, true)) = i) ∧
      divisionHigher F q l (k₀ + l - j₀) / divisionSigma F q l (k₀ + l - j₀) ≤ (ω.2 (u, false) : ℝ)
    rw [seededEvent_eq_binary_iff]
    tauto
  have hA := measurableSet_seededBranch_some (k₀ := k₀) hl₀ hlT
  have hC := measurableSet_seededFirstMass_eq hN hθ hk htot hi hik
  have hB : MeasurableSet {U : unitInterval | divisionHigher F q l (k₀ + l - j₀) /
      divisionSigma F q l (k₀ + l - j₀) ≤ (U : ℝ)} :=
    measurableSet_le measurable_const measurable_subtype_coe
  have heval (i₀ : Word × Bool) (S : Set unitInterval) (hS : MeasurableSet S) :
      seedMeasure {s : Seeds | s i₀ ∈ S} = volume S := by
    rw [← seedMeasure_map_eval i₀, Measure.map_apply (by fun_prop) hS]
    rfl
  have hind := (iIndepFun_infinitePi (P := fun _ : Word × Bool => (volume : Measure unitInterval))
    (X := fun _ => id) (fun _ => measurable_id)).indepFun (i := (u, false)) (j := (u, true))
    (by simp)
  have h1 : seedMeasure {s : Seeds |
      s (u, false) ∈ {U : unitInterval | seededBranch F T q j₀ k₀ U = some l} ∧
      s (u, true) ∈ {U : unitInterval | seededFirstMass F q l (k₀ + l - j₀) U = i}} =
      volume {U : unitInterval | seededBranch F T q j₀ k₀ U = some l} *
        volume {U : unitInterval | seededFirstMass F q l (k₀ + l - j₀) U = i} := by
    rw [← heval (u, false) _ hA, ← heval (u, true) _ hC]
    exact hind.measure_inter_preimage_eq_mul _ _ hA hC
  have hBset : {U : unitInterval | divisionHigher F q l (k₀ + l - j₀) /
      divisionSigma F q l (k₀ + l - j₀) ≤ (U : ℝ)} = Ici ⟨_, hp3.1, hp3.2⟩ := by
    ext U
    rfl
  rw [hset]
  unfold TransferProfile.generalSeedMeasure
  rw [Measure.prod_prod, h1, heval (u, false) _ hB, volume_seededBranch_some F hl₀ hlT,
    volume_seededFirstMass_eq hN hθ hk htot hi hik, hBset, unitInterval.volume_Ici]

theorem seededBranch_eq_none_iff_le {F : LocalLimitFamily m h f} {T : ℝ} {q j₀ k₀ : ℕ} {U : ℝ}
    (hU : 0 ≤ U) (hj : j₀ ≤ ⌊F.scale q * T⌋₊) :
    seededBranch F T q j₀ k₀ U = none ↔
      1 - unarySurvivalProduct F q j₀ k₀ ⌊F.scale q * T⌋₊ ≤ U := by
  rw [seededBranch_eq_none_iff]
  constructor
  · intro H
    rcases hj.eq_or_lt with heq | hlt
    · rw [← heq, unarySurvivalProduct_self]
      linarith
    · have := H (⌊F.scale q * T⌋₊ - 1) (by omega) (by omega)
      rwa [show ⌊F.scale q * T⌋₊ - 1 + 1 = ⌊F.scale q * T⌋₊ by omega] at this
  · intro H l hl0 hlT
    have := unarySurvivalProduct_anti F (q := q) (k₀ := k₀) (Nat.le_succ_of_le hl0)
      (show l + 1 ≤ ⌊F.scale q * T⌋₊ from hlT)
    linarith

/-- **Item 2, no-division outcome (joint law).** Under the product seed law, the seeded cell with
integer birth data `(j₀, k₀)` read from the seeds of `u` does not divide before `j_T` with
probability `S^N_{j₀,k₀}(j_T)`. -/
theorem generalSeedMeasure_seededEventAt_none (F : LocalLimitFamily m h f) {T : ℝ}
    {q j₀ k₀ : ℕ} (u : Word) (hj : j₀ ≤ ⌊F.scale q * T⌋₊) :
    generalSeedMeasure {ω | seededEventAt F T q ω u (j₀, k₀) = none} =
      ENNReal.ofReal (unarySurvivalProduct F q j₀ k₀ ⌊F.scale q * T⌋₊) := by
  have hset : {ω : GeneralSeeds | seededEventAt F T q ω u (j₀, k₀) = none} =
      (fun ω : GeneralSeeds => ω.1 (u, false)) ⁻¹'
        {U : unitInterval | seededBranch F T q j₀ k₀ U = none} := by
    ext ω
    show seededEvent F T q j₀ k₀ (ω.1 (u, false)) (ω.2 (u, false)) (ω.1 (u, true))
        (ω.2 (u, true)) = none ↔ seededBranch F T q j₀ k₀ (ω.1 (u, false)) = none
    simp [seededEvent]
  have hmeas : MeasurableSet {U : unitInterval | seededBranch F T q j₀ k₀ U = none} := by
    have he : {U : unitInterval | seededBranch F T q j₀ k₀ U = none} =
        {U : unitInterval | 1 - unarySurvivalProduct F q j₀ k₀ ⌊F.scale q * T⌋₊ ≤ (U : ℝ)} := by
      ext U
      exact seededBranch_eq_none_iff_le U.2.1 hj
    rw [he]
    exact measurableSet_le measurable_const measurable_subtype_coe
  rw [hset, ← Measure.map_apply (by fun_prop) hmeas, generalSeedMeasure_map_eval,
    volume_seededBranch_none F hj]

end DerridaRetaux.Genealogy

end
