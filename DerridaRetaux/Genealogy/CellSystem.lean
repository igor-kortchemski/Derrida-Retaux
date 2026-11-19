module

public import DerridaRetaux.Defs
public import DerridaRetaux.Analysis.SignedSine
public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.TietzeExtension

/-!
# The general limiting cell system

This module implements the construction in `prop:tree-construction` for an arbitrary
positive continuous transfer profile.  The two public uniforms are the lifetime and
split seeds; a second, independent copy of `Seeds` supplies auxiliary uniforms for the
later discrete coupling.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal lp unitInterval

namespace DerridaRetaux.Genealogy

/-- Extra independent uniforms reserved for the finite-N coupling. -/
abbrev Aux := Seeds

/-- The general construction is carried out on the public seeds times an auxiliary factor. -/
abbrev GeneralSeeds := Seeds × Aux

/-- The profile hypothesis of `thm:tree-transfer`, without the discrete local-limit data. -/
structure TransferProfile (h : ℝ) (f : ℝ → ℝ → ℝ) : Prop where
  h_pos : 0 < h
  pos : ∀ t ∈ Ioc 0 h, ∀ y, 0 ≤ y → 0 < f t y
  continuousOn : ContinuousOn (Function.uncurry f) (Ioc 0 h ×ˢ Ici 0)

namespace TransferProfile

variable {h : ℝ} {f : ℝ → ℝ → ℝ}

/-- The ordered split density, continuously extended to the two endpoints `z = 0, y`. -/
def theta (h : ℝ) (f : ℝ → ℝ → ℝ) (s z y : ℝ) : ℝ :=
  f (h - s) z * f (h - s) (y - z) / (2 * f (h - s) y)

/-- The total division rate.  The integral is zero at `y = 0`. -/
def rate (h : ℝ) (f : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ :=
  ∫ z in 0..y, theta h f s z y

/-- Integrated hazard along a cell born at `(b,y)`. -/
def hazard (h : ℝ) (f : ℝ → ℝ → ℝ) (b y t : ℝ) : ℝ :=
  ∫ r in b..t, rate h f r (y + r - b)

/-- The lifetime survival function, set to one before birth. -/
def survival (h : ℝ) (f : ℝ → ℝ → ℝ) (b y t : ℝ) : ℝ :=
  if b ≤ t then Real.exp (-hazard h f b y t) else 1

/-- The normalized first-daughter distribution function. -/
def splitCDF (h : ℝ) (f : ℝ → ℝ → ℝ) (τ y z : ℝ) : ℝ :=
  (∫ v in 0..min z y, theta h f τ v y) / rate h f τ y

/-- A quantile of the first-daughter CDF, written as a countable infimum so that joint
measurability follows from measurability of the CDF.  At a zero parent mass it returns zero. -/
def splitQuantile (h : ℝ) (f : ℝ → ℝ → ℝ) (τ y : ℝ) (U : ℝ) : ℝ :=
  if 0 < y then
    ⨅ q : ℚ, if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ y ∧ U ≤ splitCDF h f τ y q then (q : ℝ) else y
  else 0

/-- The hitting times of `U` by `1-S`, in `WithTop ℝ`; `⊤` means no division before `h`.
The rational formulation is equal to the infimum of the real hitting set for the continuous
survival functions used below, and makes joint measurability immediate. -/
def divisionTimeTop (h : ℝ) (f : ℝ → ℝ → ℝ) (b y : ℝ) (U : ℝ) : WithTop ℝ :=
  ⨅ q : ℚ, if b < (q : ℝ) ∧ (q : ℝ) < h ∧ U ≤ 1 - survival h f b y q then
    ((q : ℝ) : WithTop ℝ) else ⊤

/-- The real hitting-set presentation of the inverse-hazard division time. -/
def divisionTimeReal (h : ℝ) (f : ℝ → ℝ → ℝ) (b y : ℝ) (U : unitInterval) : Option ℝ :=
  let hits := {t : ℝ | b < t ∧ t < h ∧ (U : ℝ) ≤ 1 - TransferProfile.survival h f b y t}
  letI : Decidable hits.Nonempty := Classical.propDecidable _
  if hits.Nonempty then some (sInf hits) else none

/-- Inverse-hazard division time, with `none` for no division before `h`. -/
def divisionTimeGeneral (h : ℝ) (f : ℝ → ℝ → ℝ) (b y : ℝ) (U : unitInterval) : Option ℝ :=
  divisionTimeReal h f b y U

/-- The general ordered binary cell system.  Only the public factor is read. -/
def generalCells (h : ℝ) (f : ℝ → ℝ → ℝ) (x : ℝ) (ω : GeneralSeeds) : Word → Option Cell
  | [] => some ⟨0, x, divisionTimeGeneral h f 0 x (ω.1 ([], false))⟩
  | i :: u => do
    if 2 ≤ i then none else
      let v ← generalCells h f x ω u
      let t ← v.division
      let z := splitQuantile h f t (v.mass + t - v.birth) (ω.1 (u, true))
      let y := if i = 0 then z else v.mass + t - v.birth - z
      return ⟨t, y, divisionTimeGeneral h f t y (ω.1 (i :: u, false))⟩

/-- Product-uniform seed law on `Seeds`. -/
def seedMeasure : Measure Seeds := Measure.infinitePi fun _ => (volume : Measure unitInterval)

instance : IsProbabilityMeasure seedMeasure := by
  unfold seedMeasure
  infer_instance

/-- Product law on `Seeds × Aux`; the two factors are independent. -/
def generalSeedMeasure : Measure GeneralSeeds := seedMeasure.prod seedMeasure

instance : IsProbabilityMeasure generalSeedMeasure := by
  unfold generalSeedMeasure
  infer_instance

/-- The general cell system as an experiment on the enlarged seed space. -/
def generalExperiment (h : ℝ) (f : ℝ → ℝ → ℝ) (x : ℝ) : Experiment where
  Ω := GeneralSeeds
  measure := generalSeedMeasure
  sample := fun ω => ⟨generalCells h f x ω, none⟩

lemma profile_time_mem (_P : TransferProfile h f) {s T : ℝ}
    (hs : 0 ≤ s) (hsT : s ≤ T) (hT : T < h) : h - s ∈ Ioc 0 h := by
  constructor <;> linarith

lemma theta_pos (P : TransferProfile h f) {s z y T : ℝ}
    (hs : 0 ≤ s) (hsT : s ≤ T) (hT : T < h) (hz : 0 ≤ z) (hzy : z ≤ y) :
    0 < theta h f s z y := by
  have ht := profile_time_mem P hs hsT hT
  have hpz := P.pos _ ht _ hz
  have hpyz := P.pos _ ht _ (sub_nonneg.mpr hzy)
  have hpy := P.pos _ ht _ (hz.trans hzy)
  exact div_pos (mul_pos hpz hpyz) (mul_pos (by norm_num) hpy)

lemma theta_nonneg (P : TransferProfile h f) {s z y T : ℝ}
    (hs : 0 ≤ s) (hsT : s ≤ T) (hT : T < h) (hz : 0 ≤ z) (hzy : z ≤ y) :
    0 ≤ theta h f s z y := (theta_pos P hs hsT hT hz hzy).le

/-- The compact triangular parameter set used for the kernel bounds. -/
def triangle (T R : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Icc 0 T ∧ p.2.1 ∈ Icc 0 R ∧ p.2.2 ∈ Icc 0 R ∧ p.2.1 ≤ p.2.2}

lemma isCompact_triangle (T R : ℝ) : IsCompact (triangle T R) := by
  rw [show triangle T R = (Icc 0 T ×ˢ (Icc 0 R ×ˢ Icc 0 R)) ∩
    {p | p.2.1 ≤ p.2.2} by
      ext p
      simp only [triangle, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_Icc]
      tauto]
  exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
    (isClosed_le (by fun_prop) (by fun_prop))

lemma theta_continuousOn_triangle (P : TransferProfile h f) {T : ℝ} (hT : T < h) (R : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => theta h f p.1 p.2.1 p.2.2) (triangle T R) := by
  have time_map : MapsTo (fun p : ℝ × ℝ × ℝ => h - p.1) (triangle T R) (Ioc 0 h) := by
    intro p hp
    exact profile_time_mem P hp.1.1 hp.1.2 hT
  have left_map : MapsTo (fun p : ℝ × ℝ × ℝ => (h - p.1, p.2.1))
      (triangle T R) (Ioc 0 h ×ˢ Ici 0) := by
    intro p hp
    exact ⟨time_map hp, hp.2.1.1⟩
  have right_map : MapsTo (fun p : ℝ × ℝ × ℝ => (h - p.1, p.2.2 - p.2.1))
      (triangle T R) (Ioc 0 h ×ˢ Ici 0) := by
    intro p hp
    exact ⟨time_map hp, sub_nonneg.mpr hp.2.2.2⟩
  have parent_map : MapsTo (fun p : ℝ × ℝ × ℝ => (h - p.1, p.2.2))
      (triangle T R) (Ioc 0 h ×ˢ Ici 0) := by
    intro p hp
    exact ⟨time_map hp, hp.2.2.1.1⟩
  have hl : ContinuousOn (fun p : ℝ × ℝ × ℝ => f (h - p.1) p.2.1) (triangle T R) :=
    P.continuousOn.comp (by fun_prop) left_map
  have hr : ContinuousOn (fun p : ℝ × ℝ × ℝ => f (h - p.1) (p.2.2 - p.2.1))
      (triangle T R) := P.continuousOn.comp (by fun_prop) right_map
  have hp : ContinuousOn (fun p : ℝ × ℝ × ℝ => f (h - p.1) p.2.2) (triangle T R) :=
    P.continuousOn.comp (by fun_prop) parent_map
  apply (hl.mul hr).div (continuousOn_const.mul hp)
  intro p hp
  exact ne_of_gt (mul_pos (by norm_num)
    (P.pos _ (time_map hp) _ (hp.2.2.1.1)))

/-- Bilateral compact bounds for `theta`. -/
lemma theta_compact_bounds (P : TransferProfile h f) {T R : ℝ}
    (hT0 : 0 ≤ T) (hR0 : 0 ≤ R) (hT : T < h) :
    ∃ a A : ℝ, 0 < a ∧ a ≤ A ∧ ∀ s z y,
      0 ≤ s → s ≤ T → 0 ≤ z → z ≤ y → y ≤ R →
      a ≤ theta h f s z y ∧ theta h f s z y ≤ A := by
  let K := triangle T R
  have hK : IsCompact K := isCompact_triangle T R
  have hne : K.Nonempty := by
    refine ⟨(0, 0, 0), ?_⟩
    simp [K, triangle, hT0, hR0]
  have hc := theta_continuousOn_triangle P hT R
  obtain ⟨p, hpK, hpmin⟩ := hK.exists_isMinOn hne hc
  obtain ⟨q, hqK, hqmax⟩ := hK.exists_isMaxOn hne hc
  let a := theta h f p.1 p.2.1 p.2.2
  let A := theta h f q.1 q.2.1 q.2.2
  have ha : 0 < a := theta_pos P hpK.1.1 hpK.1.2 hT hpK.2.1.1 hpK.2.2.2
  refine ⟨a, A, ha, hpmin hqK, ?_⟩
  intro s z y hs hsT hz hzy hyR
  have hzR : z ≤ R := hzy.trans hyR
  have hm : (s, z, y) ∈ K := ⟨⟨hs, hsT⟩, ⟨⟨hz, hzR⟩, ⟨⟨hz.trans hzy, hyR⟩, hzy⟩⟩⟩
  exact ⟨hpmin hm, hqmax hm⟩

/-- A real-valued continuous function on a closed subset of a metric space has a global
continuous extension. -/
lemma exists_continuous_extension {X : Type*} [MetricSpace X] {K : Set X}
    (hK : IsClosed K) {g : X → ℝ} (hg : ContinuousOn g K) :
    ∃ G : X → ℝ, Continuous G ∧ EqOn G g K := by
  let g' : C(K, ℝ) := ⟨fun x => g x, hg.domRestrict⟩
  obtain ⟨G, hG⟩ := g'.exists_restrict_eq hK
  refine ⟨G, G.continuous, fun x hx => ?_⟩
  exact congrArg (fun H : C(K, ℝ) => H ⟨x, hx⟩) hG

lemma theta_continuousOn_interval (P : TransferProfile h f) {s y T : ℝ}
    (hs : 0 ≤ s) (hsT : s ≤ T) (hT : T < h) (hy : 0 ≤ y) :
    ContinuousOn (fun z => theta h f s z y) (Icc 0 y) := by
  have hc := (theta_continuousOn_triangle P hT y).comp
    (show ContinuousOn (fun z : ℝ => (s, z, y)) (Icc 0 y) by fun_prop) (by
      intro z hz
      exact ⟨⟨hs, hsT⟩, hz, ⟨hy, le_rfl⟩, hz.2⟩)
  simpa only [Function.comp_def] using hc

lemma theta_intervalIntegrable (P : TransferProfile h f) {s y T : ℝ}
    (hs : 0 ≤ s) (hsT : s ≤ T) (hT : T < h) (hy : 0 ≤ y) :
    IntervalIntegrable (fun z => theta h f s z y) volume 0 y :=
  (theta_continuousOn_interval P hs hsT hT hy).intervalIntegrable_of_Icc hy

/-- Integrated form: `a*y ≤ rate s y ≤ A*y` on compact ranges. -/
lemma rate_compact_bounds (P : TransferProfile h f) {T R : ℝ}
    (hT0 : 0 ≤ T) (hR0 : 0 ≤ R) (hT : T < h) :
    ∃ a A : ℝ, 0 < a ∧ a ≤ A ∧ ∀ s y,
      0 ≤ s → s ≤ T → 0 ≤ y → y ≤ R →
      a * y ≤ rate h f s y ∧ rate h f s y ≤ A * y := by
  obtain ⟨a, A, ha, haA, hbound⟩ := theta_compact_bounds P hT0 hR0 hT
  refine ⟨a, A, ha, haA, fun s y hs hsT hy hyR => ?_⟩
  have hi := theta_intervalIntegrable P hs hsT hT hy
  have hb (z : ℝ) (hz : z ∈ Icc 0 y) := hbound s z y hs hsT hz.1 hz.2 hyR
  constructor
  · have := intervalIntegral.integral_mono_on hy intervalIntegrable_const hi
      (fun z hz => (hb z hz).1)
    simpa [rate, intervalIntegral.integral_const, mul_comm] using this
  · have := intervalIntegral.integral_mono_on hy hi intervalIntegrable_const
      (fun z hz => (hb z hz).2)
    simpa [rate, intervalIntegral.integral_const, mul_comm] using this

lemma rate_pos (P : TransferProfile h f) {s y T : ℝ}
    (hs : 0 ≤ s) (hsT : s ≤ T) (hT : T < h) (hy : 0 < y) : 0 < rate h f s y := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on (theta_intervalIntegrable P hs hsT hT hy.le) _ hy
  intro z hz
  exact theta_pos P hs hsT hT hz.1.le hz.2.le

lemma rate_nonneg (P : TransferProfile h f) {s y T : ℝ}
    (hs : 0 ≤ s) (hsT : s ≤ T) (hT : T < h) (hy : 0 ≤ y) : 0 ≤ rate h f s y := by
  rcases hy.eq_or_lt with rfl | hy
  · simp [rate]
  · exact (rate_pos P hs hsT hT hy).le

/-- On every compact birth rectangle the total rate is jointly continuous. -/
lemma rate_continuousOn (P : TransferProfile h f) {T R : ℝ} (hT : T < h) :
    ContinuousOn (fun p : ℝ × ℝ => rate h f p.1 p.2) (Icc 0 T ×ˢ Icc 0 R) := by
  let K : Set ((ℝ × ℝ) × ℝ) := {p | (p.1.1, p.2, p.1.2) ∈ triangle T R}
  let g : ((ℝ × ℝ) × ℝ) → ℝ := fun p => theta h f p.1.1 p.2 p.1.2
  have hK : IsClosed K := (isCompact_triangle T R).isClosed.preimage (by fun_prop)
  have hg : ContinuousOn g K := by
    have hc := (theta_continuousOn_triangle P hT R).comp
      (show ContinuousOn (fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.2, p.1.2)) K by fun_prop)
      (fun p hp => hp)
    simpa only [g, Function.comp_def] using hc
  obtain ⟨G, hGcont, hG⟩ := exists_continuous_extension hK hg
  have hparam : Continuous (Function.uncurry fun (p : ℝ × ℝ) (z : ℝ) => G (p, z)) := hGcont
  have hc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0) (f := fun (p : ℝ × ℝ) (z : ℝ) => G (p, z))
    (s := fun p : ℝ × ℝ => p.2) hparam (by fun_prop)
  apply hc.continuousOn.congr
  intro p hp
  unfold rate
  apply intervalIntegral.integral_congr
  intro z hz
  rw [uIcc_of_le hp.2.1] at hz
  symm
  apply hG
  exact ⟨hp.1, ⟨hz.1, hz.2.trans hp.2.2⟩, hp.2, hz.2⟩

lemma lineRate_continuousOn (P : TransferProfile h f) {b y T R : ℝ}
    (hb : 0 ≤ b) (hbT : b ≤ T) (hT : T < h) (hy : 0 ≤ y) (hR : y + T - b ≤ R) :
    ContinuousOn (fun r => rate h f r (y + r - b)) (Icc b T) := by
  apply (rate_continuousOn P hT (R := R)).comp
    (show ContinuousOn (fun r : ℝ => (r, y + r - b)) (Icc b T) by fun_prop)
  intro r hr
  exact ⟨⟨hb.trans hr.1, hr.2⟩, ⟨by linarith [hy, hr.1], by linarith [hr.2]⟩⟩

lemma hazard_add_interval (P : TransferProfile h f) {b y t₁ t₂ T : ℝ}
    (hb : 0 ≤ b) (hbT : b ≤ T) (hT : T < h) (hy : 0 ≤ y)
    (ht₁ : b ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂T : t₂ ≤ T) :
    hazard h f b y t₁ + (∫ r in t₁..t₂, rate h f r (y + r - b)) = hazard h f b y t₂ := by
  have hcont := lineRate_continuousOn P hb hbT hT hy (R := y + T - b) le_rfl
  have hint (a c : ℝ) (ha : a ∈ Icc b T) (hc : c ∈ Icc b T) :
      IntervalIntegrable (fun r => rate h f r (y + r - b)) volume a c :=
    (hcont.mono (ordConnected_Icc.uIcc_subset ha hc)).intervalIntegrable
  exact intervalIntegral.integral_add_adjacent_intervals
    (hint b t₁ ⟨le_rfl, hbT⟩ ⟨ht₁, ht₁₂.trans ht₂T⟩)
    (hint t₁ t₂ ⟨ht₁, ht₁₂.trans ht₂T⟩ ⟨ht₁.trans ht₁₂, ht₂T⟩)

/-- The integrated hazard is strictly increasing after birth, including at `y=0`. -/
lemma hazard_strict (P : TransferProfile h f) {b y t₁ t₂ T : ℝ}
    (hb : 0 ≤ b) (hbT : b ≤ T) (hT : T < h) (hy : 0 ≤ y)
    (ht₁ : b ≤ t₁) (ht₁₂ : t₁ < t₂) (ht₂T : t₂ ≤ T) :
    hazard h f b y t₁ < hazard h f b y t₂ := by
  have hcont := lineRate_continuousOn P hb hbT hT hy (R := y + T - b) le_rfl
  have hint (a c : ℝ) (ha : a ∈ Icc b T) (hc : c ∈ Icc b T) :
      IntervalIntegrable (fun r => rate h f r (y + r - b)) volume a c :=
    (hcont.mono (ordConnected_Icc.uIcc_subset ha hc)).intervalIntegrable
  have ht₁T : t₁ ≤ T := ht₁₂.le.trans ht₂T
  have hi := hint t₁ t₂ ⟨ht₁, ht₁T⟩ ⟨ht₁.trans ht₁₂.le, ht₂T⟩
  have hp : 0 < ∫ r in t₁..t₂, rate h f r (y + r - b) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on hi _ ht₁₂
    intro r hr
    apply rate_pos P (hb.trans (ht₁.trans hr.1.le)) (hr.2.le.trans ht₂T) hT
    linarith [hy, hr.1, ht₁]
  have hadd := hazard_add_interval P hb hbT hT hy ht₁ ht₁₂.le ht₂T
  unfold hazard at hadd ⊢
  exact lt_of_lt_of_le (lt_add_of_pos_right _ hp) hadd.le

/-- Survival is strictly decreasing after birth. -/
lemma survival_strict (P : TransferProfile h f) {b y t₁ t₂ T : ℝ}
    (hb : 0 ≤ b) (hbT : b ≤ T) (hT : T < h) (hy : 0 ≤ y)
    (ht₁ : b ≤ t₁) (ht₁₂ : t₁ < t₂) (ht₂T : t₂ ≤ T) :
    survival h f b y t₂ < survival h f b y t₁ := by
  have hh := hazard_strict P hb hbT hT hy ht₁ ht₁₂ ht₂T
  have he : Real.exp (-hazard h f b y t₂) < Real.exp (-hazard h f b y t₁) :=
    Real.exp_lt_exp.mpr (neg_lt_neg hh)
  simpa only [survival, if_pos (ht₁.trans ht₁₂.le), if_pos ht₁] using he

lemma one_sub_survival_strict (P : TransferProfile h f) {b y t₁ t₂ T : ℝ}
    (hb : 0 ≤ b) (hbT : b ≤ T) (hT : T < h) (hy : 0 ≤ y)
    (ht₁ : b ≤ t₁) (ht₁₂ : t₁ < t₂) (ht₂T : t₂ ≤ T) :
    1 - survival h f b y t₁ < 1 - survival h f b y t₂ := by
  exact sub_lt_sub_left (survival_strict P hb hbT hT hy ht₁ ht₁₂ ht₂T) 1

/-- The real hitting set used by the inverse-hazard construction. -/
def divisionHits (h : ℝ) (f : ℝ → ℝ → ℝ) (b y : ℝ) (U : unitInterval) : Set ℝ :=
  {t | b < t ∧ t < h ∧ (U : ℝ) ≤ 1 - survival h f b y t}

lemma divisionHits_upward (P : TransferProfile h f) {b y : ℝ}
    (hb : 0 ≤ b) (hy : 0 ≤ y) (U : unitInterval) {t u : ℝ}
    (ht : t ∈ divisionHits h f b y U) (htu : t < u) (hu : u < h) :
    u ∈ divisionHits h f b y U := by
  refine ⟨ht.1.trans htu, hu, ?_⟩
  exact ht.2.2.trans (one_sub_survival_strict P hb (ht.1.le.trans htu.le) hu hy
    ht.1.le htu le_rfl).le

lemma divisionHits_inf_eq_rational (P : TransferProfile h f) {b y : ℝ}
    (hb : 0 ≤ b) (hy : 0 ≤ y) (U : unitInterval)
    (H : (divisionHits h f b y U).Nonempty) :
    sInf (divisionHits h f b y U) =
      sInf {x | ∃ q : ℚ, (q : ℝ) = x ∧ x ∈ divisionHits h f b y U} := by
  let Hset := divisionHits h f b y U
  let Q := {x | ∃ q : ℚ, (q : ℝ) = x ∧ x ∈ Hset}
  have hbddH : BddBelow Hset := ⟨b, fun _ ht => ht.1.le⟩
  have hbddQ : BddBelow Q := by
    refine ⟨b, ?_⟩
    rintro x ⟨q, rfl, hq⟩
    exact hq.1.le
  have hInf_lt : sInf Hset < h := by
    obtain ⟨t, ht⟩ := H
    exact (csInf_le hbddH ht).trans_lt ht.2.1
  have hQ_nonempty : Q.Nonempty := by
    obtain ⟨t, ht⟩ := H
    obtain ⟨q, htq, hq⟩ := exists_rat_btwn (show t < (t + h) / 2 by linarith [ht.2.1])
    have hq'h : (q : ℝ) < h := by linarith [hq]
    refine ⟨(q : ℝ), q, rfl, divisionHits_upward P hb hy U ht htq hq'h⟩
  apply le_antisymm
  · exact csInf_le_csInf hbddH hQ_nonempty (by rintro x ⟨q, rfl, hq⟩; exact hq)
  · apply le_of_forall_gt_imp_ge_of_dense
    intro w hw
    have hw' : sInf Hset < min w h := lt_min hw hInf_lt
    obtain ⟨t, htH, htw⟩ := exists_lt_of_csInf_lt H hw'
    obtain ⟨q, htq, hqw⟩ := exists_rat_btwn htw
    have hqH : (q : ℝ) ∈ Hset := divisionHits_upward P hb hy U htH htq
      (hqw.trans_le (min_le_right _ _))
    have hqQ : (q : ℝ) ∈ Q := ⟨q, rfl, hqH⟩
    exact (csInf_le hbddQ hqQ).trans (hqw.le.trans (min_le_left _ _))

/-- Convert the `WithTop` no-hit value to `Option.none`. -/
def withTopOption (t : WithTop ℝ) : Option ℝ := WithTop.recTopCoe none some t

/-- The rational `WithTop` inverse hazard agrees with the real hitting-set definition,
including the empty-hitting-set case. -/
lemma divisionTimeTop_eq_real (P : TransferProfile h f) {b y : ℝ}
    (hb : 0 ≤ b) (hy : 0 ≤ y) (U : unitInterval) :
    withTopOption (divisionTimeTop h f b y U) = divisionTimeReal h f b y U := by
  classical
  let Hset := divisionHits h f b y U
  let Q := {x | ∃ q : ℚ, (q : ℝ) = x ∧ x ∈ Hset}
  let g : ℚ → WithTop ℝ := fun q =>
    if b < (q : ℝ) ∧ (q : ℝ) < h ∧ (U : ℝ) ≤ 1 - survival h f b y q then
      ((q : ℝ) : WithTop ℝ) else ⊤
  unfold divisionTimeTop
  by_cases H : Hset.Nonempty
  · have hQ_nonempty : Q.Nonempty := by
      obtain ⟨t, ht⟩ := H
      obtain ⟨q, htq, hq⟩ := exists_rat_btwn (show t < (t + h) / 2 by linarith [ht.2.1])
      have hq'h : (q : ℝ) < h := by linarith [hq]
      exact ⟨(q : ℝ), q, rfl, divisionHits_upward P hb hy U ht htq hq'h⟩
    have hbddQ : BddBelow Q := by
      refine ⟨b, ?_⟩
      rintro x ⟨q, rfl, hq⟩
      exact hq.1.le
    have hInf := divisionHits_inf_eq_rational P hb hy U H
    have hbddg : BddBelow (range g) := by
      refine ⟨(b : WithTop ℝ), ?_⟩
      rintro _ ⟨q, rfl⟩
      dsimp [g]
      split_ifs with hq
      · exact WithTop.coe_le_coe.mpr hq.1.le
      · exact le_top
    have heq : ((sInf Hset : ℝ) : WithTop ℝ) = ⨅ q, g q := by
      apply le_antisymm
      · apply le_ciInf
        intro q
        dsimp [g]
        split_ifs with hq
        · exact WithTop.coe_le_coe.mpr (csInf_le (⟨b, fun _ ht => ht.1.le⟩ : BddBelow Hset) hq)
        · exact le_top
      · rw [hInf, WithTop.coe_sInf' hQ_nonempty hbddQ]
        apply le_csInf (hQ_nonempty.image _)
        rintro _ ⟨x, hxQ, rfl⟩
        obtain ⟨q, rfl, hq⟩ := hxQ
        change b < (q : ℝ) ∧ (q : ℝ) < h ∧
          (U : ℝ) ≤ 1 - survival h f b y q at hq
        apply ciInf_le_of_le hbddg q
        dsimp [g]
        rw [if_pos hq]
    change WithTop.recTopCoe none some (⨅ q, g q) =
      if Hset.Nonempty then some (sInf Hset) else none
    have hh := congrArg withTopOption heq.symm
    change WithTop.recTopCoe none some (⨅ q, g q) = some (sInf Hset) at hh
    simpa only [if_pos H] using hh
  · have hg : ∀ q, g q = ⊤ := by
      intro q
      simp only [g]
      split_ifs with hq
      · exact False.elim (H ⟨q, hq⟩)
      · rfl
    have hi : (⨅ q, g q) = ⊤ := by
      apply le_antisymm le_top
      exact le_ciInf (fun q => (hg q).ge)
    change withTopOption (⨅ q, g q) =
      if Hset.Nonempty then some (sInf Hset) else none
    simp only [hi, H, if_false]
    rfl

/-- Compact parameters for a cell lifetime and its observation time. -/
def hazardDomain (T R : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {p | p.1.1 ∈ Icc 0 T ∧ p.1.2 ∈ Icc 0 R ∧ p.2 ∈ Icc 0 T ∧ p.1.1 ≤ p.2}

/-- Joint continuity of the integrated hazard on compact birth-data ranges. -/
lemma hazard_continuousOn (P : TransferProfile h f) {T R : ℝ} (hT : T < h) :
    ContinuousOn (fun p : (ℝ × ℝ) × ℝ => hazard h f p.1.1 p.1.2 p.2)
      (hazardDomain T R) := by
  let K := Icc 0 T ×ˢ Icc 0 (R + T)
  have hK : IsClosed K := isClosed_Icc.prod isClosed_Icc
  have hrc : ContinuousOn (fun p : ℝ × ℝ => rate h f p.1 p.2) K :=
    rate_continuousOn P hT (R := R + T)
  obtain ⟨G, hGc, hG⟩ := exists_continuous_extension hK hrc
  let F : ((ℝ × ℝ) × ℝ) → ℝ → ℝ := fun p r => G (r, p.1.2 + r - p.1.1)
  have hp : Continuous (Function.uncurry F) := by
    have hc := hGc.comp (show Continuous
      (fun q : ((ℝ × ℝ) × ℝ) × ℝ => (q.2, q.1.1.2 + q.2 - q.1.1.1)) by fun_prop)
    exact hc.congr (fun q => rfl)
  have hct := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0) (f := F) (s := fun p : (ℝ × ℝ) × ℝ => p.2) hp (by fun_prop)
  have hcb := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0) (f := F) (s := fun p : (ℝ × ℝ) × ℝ => p.1.1) hp (by fun_prop)
  apply (hct.sub hcb).continuousOn.congr
  intro p hp'
  have hc : Continuous (F p) := hp.comp
    (show Continuous (fun r : ℝ => (p, r)) by fun_prop)
  unfold hazard
  dsimp only
  symm
  change (∫ r in 0..p.2, F p r) - (∫ r in 0..p.1.1, F p r) = _
  rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) 
    (hc.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hp'.2.2.2] at hr
  dsimp only [F]
  have hr0 : 0 ≤ r := hp'.1.1.trans hr.1
  have hrT : r ≤ T := hr.2.trans hp'.2.2.1.2
  have hm0 : 0 ≤ p.1.2 + r - p.1.1 := by linarith [hp'.2.1.1, hr.1]
  have hmR : p.1.2 + r - p.1.1 ≤ R + T := by linarith [hrT, hp'.2.1.2, hp'.1.1]
  have hm : (r, p.1.2 + r - p.1.1) ∈ K := by
    change (r, p.1.2 + r - p.1.1) ∈ Icc 0 T ×ˢ Icc 0 (R + T)
    exact ⟨⟨hr0, hrT⟩, ⟨hm0, hmR⟩⟩
  simpa only using hG hm

/-- Joint continuity of survival on compact birth-data ranges. -/
lemma survival_continuousOn (P : TransferProfile h f) {T R : ℝ} (hT : T < h) :
    ContinuousOn (fun p : (ℝ × ℝ) × ℝ =>
      if p.1.1 ≤ p.2 then survival h f p.1.1 p.1.2 p.2 else 1) (hazardDomain T R) := by
  apply (hazard_continuousOn P hT).neg.rexp.congr
  intro p hp
  simp only [survival, if_pos hp.2.2.2, Pi.neg_apply]

lemma splitCDF_continuousOn (P : TransferProfile h f) {τ y T : ℝ}
    (hτ : 0 ≤ τ) (hτT : τ ≤ T) (hT : T < h) (hy : 0 < y) :
    ContinuousOn (fun z => splitCDF h f τ y z) (Icc 0 y) := by
  have hcont := theta_continuousOn_interval P hτ hτT hT hy.le
  obtain ⟨G, hGc, hG⟩ := exists_continuous_extension isClosed_Icc hcont
  have hp : Continuous (Function.uncurry fun (_ : ℝ) (z : ℝ) => G z) := hGc.comp continuous_snd
  have hc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0) (f := fun (_ : ℝ) (z : ℝ) => G z)
    (s := fun z : ℝ => min z y) hp (by fun_prop)
  apply (hc.div_const (rate h f τ y)).continuousOn.congr
  intro z hz
  unfold splitCDF
  change (∫ v in 0..min z y, theta h f τ v y) / rate h f τ y =
    (∫ v in 0..min z y, G v) / rate h f τ y
  congr 1
  apply intervalIntegral.integral_congr
  intro v hv
  have hv' : v ∈ Icc 0 y := by
    rw [uIcc_of_le (le_min hz.1 hy.le)] at hv
    exact ⟨hv.1, hv.2.trans (min_le_right _ _)⟩
  exact (hG hv').symm

/-- The normalized split CDF is strictly increasing at positive parent mass. -/
lemma splitCDF_strictMonoOn (P : TransferProfile h f) {τ y T : ℝ}
    (hτ : 0 ≤ τ) (hτT : τ ≤ T) (hT : T < h) (hy : 0 < y) :
    StrictMonoOn (fun z => splitCDF h f τ y z) (Icc 0 y) := by
  intro z₁ hz₁ z₂ hz₂ hz
  have hcont := theta_continuousOn_interval P hτ hτT hT hy.le
  have hint (a c : ℝ) (ha : a ∈ Icc 0 y) (hc : c ∈ Icc 0 y) :
      IntervalIntegrable (fun z => theta h f τ z y) volume a c :=
    (hcont.mono (ordConnected_Icc.uIcc_subset ha hc)).intervalIntegrable
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hint 0 z₁ ⟨le_rfl, hy.le⟩ hz₁) (hint z₁ z₂ hz₁ hz₂)
  have hp : 0 < ∫ z in z₁..z₂, theta h f τ z y := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (hint z₁ z₂ hz₁ hz₂) _ hz
    intro z hzz
    exact theta_pos P hτ hτT hT (hz₁.1.trans hzz.1.le) (hzz.2.le.trans hz₂.2)
  unfold splitCDF
  dsimp only
  rw [min_eq_left hz₁.2, min_eq_left hz₂.2]
  apply div_lt_div_of_pos_right _ (rate_pos P hτ hτT hT hy)
  linarith

/-- Parameters for the joint split CDF: time and parent mass, followed by daughter mass. -/
def splitInputDomain (T R : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {p | p.1.1 ∈ Icc 0 T ∧ p.1.2 ∈ Ioc 0 R ∧ p.2 ∈ Icc 0 R}

lemma splitCDF_continuousOn_joint (P : TransferProfile h f) {T R : ℝ} (hT : T < h) :
    ContinuousOn (fun p : (ℝ × ℝ) × ℝ => splitCDF h f p.1.1 p.1.2 p.2)
      (splitInputDomain T R) := by
  let K : Set ((ℝ × ℝ) × ℝ) := {p | (p.1.1, p.2, p.1.2) ∈ triangle T R}
  let g : ((ℝ × ℝ) × ℝ) → ℝ := fun p => theta h f p.1.1 p.2 p.1.2
  have hK : IsClosed K := (isCompact_triangle T R).isClosed.preimage (by fun_prop)
  have hg : ContinuousOn g K := by
    have hc := (theta_continuousOn_triangle P hT R).comp
      (show ContinuousOn (fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.2, p.1.2)) K by fun_prop)
      (fun p hp => hp)
    simpa only [g, Function.comp_def] using hc
  obtain ⟨G, hGc, hG⟩ := exists_continuous_extension hK hg
  let F : ((ℝ × ℝ) × ℝ) → ℝ → ℝ := fun p v => G (p.1, v)
  have hp : Continuous (Function.uncurry F) := by
    have hc := hGc.comp (show Continuous
      (fun q : ((ℝ × ℝ) × ℝ) × ℝ => (q.1.1, q.2)) by fun_prop)
    exact hc.congr (fun q => rfl)
  have hnum := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0) (f := F) (s := fun p : (ℝ × ℝ) × ℝ => min p.2 p.1.2)
    hp (by fun_prop)
  have hden : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => rate h f p.1.1 p.1.2)
      (splitInputDomain T R) := by
    apply (rate_continuousOn P hT (R := R)).comp continuousOn_fst
    intro p hp'
    exact ⟨hp'.1, ⟨hp'.2.1.1.le, hp'.2.1.2⟩⟩
  have hn0 : ∀ p ∈ splitInputDomain T R, rate h f p.1.1 p.1.2 ≠ 0 := by
    intro p hp
    exact (rate_pos P hp.1.1 hp.1.2 hT hp.2.1.1).ne'
  apply (hnum.continuousOn.div hden hn0).congr
  intro p hp'
  change (∫ v in 0..min p.2 p.1.2, theta h f p.1.1 v p.1.2) / rate h f p.1.1 p.1.2 =
    (∫ v in 0..min p.2 p.1.2, G (p.1, v)) / rate h f p.1.1 p.1.2
  congr 1
  apply intervalIntegral.integral_congr
  intro v hv
  have hm0 : 0 ≤ min p.2 p.1.2 := le_min hp'.2.2.1 hp'.2.1.1.le
  rw [uIcc_of_le hm0] at hv
  have hv' : v ∈ Icc 0 p.2 := ⟨hv.1, hv.2.trans (min_le_left _ _)⟩
  have hm : (p.1, v) ∈ K := by
    change (p.1.1, v, p.1.2) ∈ triangle T R
    exact ⟨hp'.1, ⟨hv'.1, hv'.2.trans hp'.2.2.2⟩,
      ⟨hp'.2.1.1.le, hp'.2.1.2⟩, hv.2.trans (min_le_right _ _)⟩
  exact (hG hm).symm



abbrev QuantileInput (T R : ℝ) :=
  {p : (ℝ × ℝ) × unitInterval // p.1.1 ∈ Icc 0 T ∧ p.1.2 ∈ Ioc 0 R}

/-- Inverse-CDF evaluation is jointly measurable at positive parent mass. -/
lemma measurable_splitQuantile (P : TransferProfile h f) {T R : ℝ} (hT : T < h) :
    Measurable (fun p : QuantileInput T R =>
      splitQuantile h f p.1.fst.fst p.1.fst.snd (p.1.2 : ℝ)) := by
  classical
  let F : QuantileInput T R → ℚ → ℝ := fun p q =>
    if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ p.1.fst.snd ∧
      (p.1.2 : ℝ) ≤ splitCDF h f p.1.fst.fst p.1.fst.snd q then (q : ℝ) else p.1.fst.snd
  have heq : (fun p : QuantileInput T R => splitQuantile h f p.1.fst.fst p.1.fst.snd (p.1.2 : ℝ)) =
      fun p => ⨅ q, F p q := by
    funext p
    rw [splitQuantile, if_pos p.property.2.1]
  rw [heq]
  apply Measurable.iInf
  intro q
  by_cases hq : (q : ℝ) ∈ Icc 0 R
  · have hval : Continuous (fun p : QuantileInput T R => (p : (ℝ × ℝ) × unitInterval)) :=
      continuous_subtype_val
    have ht : Continuous (fun p : QuantileInput T R => p.1.fst.fst) := continuous_fst.comp hval.fst
    have hy : Continuous (fun p : QuantileInput T R => p.1.fst.snd) := continuous_snd.comp hval.fst
    have hmap : Continuous (fun p : QuantileInput T R =>
        ((p.1.fst.fst, p.1.fst.snd), (q : ℝ))) := (ht.prodMk hy).prodMk continuous_const
    have hD : MeasurableSet (splitInputDomain T R) := by
      rw [show splitInputDomain T R = (Icc 0 T ×ˢ Ioc 0 R) ×ˢ Icc 0 R by
        ext p
        simp only [splitInputDomain, mem_ofPred_eq, mem_prod]
        tauto]
      exact (measurableSet_Icc.prod measurableSet_Ioc).prod measurableSet_Icc
    have hpiece : Measurable ((splitInputDomain T R).piecewise
        (fun p : (ℝ × ℝ) × ℝ => splitCDF h f p.1.1 p.1.2 p.2) (fun _ => 0)) :=
      (splitCDF_continuousOn_joint P hT).measurable_piecewise continuousOn_const hD
    have hm : Measurable (fun p : QuantileInput T R =>
        splitCDF h f p.1.fst.fst p.1.fst.snd (q : ℝ)) := by
      have hcomp : Measurable ((splitInputDomain T R).piecewise
          (fun p : (ℝ × ℝ) × ℝ => splitCDF h f p.1.1 p.1.2 p.2) (fun _ => 0) ∘
          (fun p : QuantileInput T R => ((p.1.fst.fst, p.1.fst.snd), (q : ℝ)))) :=
        hpiece.comp hmap.measurable
      convert hcomp using 1
      ext p
      simp only [Function.comp_apply, Set.piecewise]
      rw [if_pos ⟨p.property.1, p.property.2, hq⟩]
    have hseed0 : Measurable (fun p : QuantileInput T R => (p.1.2 : unitInterval)) :=
      measurable_snd.comp measurable_subtype_coe
    have hseed : Measurable (fun p : QuantileInput T R => (p.1.2 : ℝ)) :=
      measurable_subtype_coe.comp hseed0
    have hset : MeasurableSet {p : QuantileInput T R | 0 ≤ (q : ℝ) ∧
        (q : ℝ) ≤ p.1.fst.snd ∧
        (p.1.2 : ℝ) ≤ splitCDF h f p.1.fst.fst p.1.fst.snd q} := by
      apply MeasurableSet.inter
      · exact MeasurableSet.const _
      · exact (measurableSet_le measurable_const hy.measurable).inter
          (measurableSet_le hseed hm)
    exact Measurable.ite hset measurable_const hy.measurable
  · have hn : ∀ p : QuantileInput T R, ¬(0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ p.1.fst.snd ∧
        (p.1.2 : ℝ) ≤ splitCDF h f p.1.fst.fst p.1.fst.snd q) := by
      intro p hp
      apply hq
      exact ⟨hp.1, hp.2.1.trans p.property.2.2⟩
    have hy : Continuous (fun p : QuantileInput T R => p.1.fst.snd) :=
      continuous_snd.comp (continuous_fst.comp continuous_subtype_val)
    simpa only [F, hn, if_false] using hy.measurable

/-- Birth data and a lifetime seed in a compact time-mass range. -/
abbrev ClockInput (T R : ℝ) :=
  {p : (ℝ × ℝ) × unitInterval // p.1.1 ∈ Icc 0 T ∧ p.1.2 ∈ Icc 0 R}

/-- The rational infimum presentation of the inverse-hazard time is jointly measurable in the
birth time, birth mass (including zero), and lifetime seed on compact ranges. -/
lemma measurable_divisionTimeTop (P : TransferProfile h f) {T R : ℝ} :
    Measurable (fun p : ClockInput T R =>
      divisionTimeTop h f p.1.1.1 p.1.1.2 (p.1.2 : ℝ)) := by
  classical
  let F : ClockInput T R → ℚ → WithTop ℝ := fun p q =>
    if p.1.1.1 < (q : ℝ) ∧ (q : ℝ) < h ∧
        (p.1.2 : ℝ) ≤ 1 - survival h f p.1.1.1 p.1.1.2 (q : ℝ) then
      (q : ℝ) else ⊤
  have heq : (fun p : ClockInput T R =>
      divisionTimeTop h f p.1.1.1 p.1.1.2 (p.1.2 : ℝ)) = fun p => ⨅ q, F p q := by
    funext p
    rfl
  rw [heq]
  apply Measurable.iInf
  intro q
  by_cases hq : 0 < (q : ℝ) ∧ (q : ℝ) < h
  · let Tq := ((q : ℝ) + h) / 2
    have hTq0 : 0 ≤ Tq := by dsimp [Tq]; linarith [hq.1]
    have hqTq : (q : ℝ) ≤ Tq := by dsimp [Tq]; linarith [hq.2]
    have hTqh : Tq < h := by dsimp [Tq]; linarith [hq.2]
    let D : Set ((ℝ × ℝ) × ℝ) := hazardDomain Tq R
    let sf : ((ℝ × ℝ) × ℝ) → ℝ := fun p =>
      if p.1.1 ≤ p.2 then survival h f p.1.1 p.1.2 p.2 else 1
    have hD : MeasurableSet D := by
      rw [show D = ((Icc 0 Tq ×ˢ Icc 0 R) ×ˢ Icc 0 Tq) ∩
          {p : (ℝ × ℝ) × ℝ | p.1.1 ≤ p.2} by
        ext p
        simp only [D, hazardDomain, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_Icc]
        tauto]
      exact ((measurableSet_Icc.prod measurableSet_Icc).prod measurableSet_Icc).inter
        (measurableSet_le (by fun_prop) (by fun_prop))
    have hpiece : Measurable (D.piecewise sf (fun _ => 1)) := by
      exact (survival_continuousOn P hTqh).measurable_piecewise continuousOn_const hD
    let φ : ClockInput T R → (ℝ × ℝ) × ℝ := fun p =>
      ((p.1.1.1, p.1.1.2), (q : ℝ))
    have hφ : Measurable φ := by fun_prop
    let S : ClockInput T R → ℝ := fun p => D.piecewise sf (fun _ => 1) (φ p)
    have hS : Measurable S := hpiece.comp hφ
    have hb : Measurable (fun p : ClockInput T R => p.1.1.1) := by fun_prop
    have hU : Measurable (fun p : ClockInput T R => (p.1.2 : ℝ)) := by fun_prop
    let A : Set (ClockInput T R) :=
      {p | p.1.1.1 < (q : ℝ) ∧ (p.1.2 : ℝ) ≤ 1 - S p}
    have hA : MeasurableSet A := by
      exact (measurableSet_lt hb measurable_const).inter
        (measurableSet_le hU (measurable_const.sub hS))
    have hS_eq (p : ClockInput T R) (hp : p.1.1.1 < (q : ℝ)) :
        S p = survival h f p.1.1.1 p.1.1.2 (q : ℝ) := by
      have hbt : p.1.1.1 ≤ (q : ℝ) := hp.le
      have hpD : φ p ∈ D := by
        simp only [D, hazardDomain, Set.mem_setOf_eq, φ]
        exact ⟨⟨p.property.1.1, hbt.trans hqTq⟩, p.property.2,
          ⟨hq.1.le, hqTq⟩, hbt⟩
      simp [S, φ, D, sf, Set.piecewise, hpD, hbt]
    have hterm : Measurable (fun p : ClockInput T R =>
        if p ∈ A then ((q : ℝ) : WithTop ℝ) else ⊤) :=
      Measurable.ite hA measurable_const measurable_const
    have hterm_eq : (fun p : ClockInput T R => F p q) = fun p =>
        if p ∈ A then ((q : ℝ) : WithTop ℝ) else ⊤ := by
      funext p
      by_cases hp : p.1.1.1 < (q : ℝ)
      · simp [F, A, hq.2, hp, hS_eq p hp]
      · simp [F, A, hp, hq.2]
    rw [hterm_eq]
    exact hterm
  · have hfalse (p : ClockInput T R) :
        ¬ (p.1.1.1 < (q : ℝ) ∧ (q : ℝ) < h ∧
          (p.1.2 : ℝ) ≤ 1 - survival h f p.1.1.1 p.1.1.2 (q : ℝ)) := by
      rintro ⟨hbq, hqh, _⟩
      exact hq ⟨lt_of_le_of_lt p.property.1.1 hbq, hqh⟩
    simpa [F, hfalse] using (measurable_const : Measurable fun _ : ClockInput T R => (⊤ : WithTop ℝ))

lemma splitCDF_zero (P : TransferProfile h f) {τ y T : ℝ}
    (hτ : 0 ≤ τ) (hτT : τ ≤ T) (hT : T < h) (hy : 0 < y) :
    splitCDF h f τ y 0 = 0 := by
  simp [splitCDF, min_eq_left hy.le]

lemma splitCDF_self (P : TransferProfile h f) {τ y T : ℝ}
    (hτ : 0 ≤ τ) (hτT : τ ≤ T) (hT : T < h) (hy : 0 < y) :
    splitCDF h f τ y y = 1 := by
  rw [splitCDF, min_self]
  exact div_self (rate_pos P hτ hτT hT hy).ne'

@[simp]
lemma survival_self (b y : ℝ) : survival h f b y b = 1 := by
  simp [survival, hazard]

end TransferProfile

open TransferProfile

lemma admissible_of_mem_Ioc {c h t : ℝ} (hc : Admissible c h) (ht : t ∈ Ioc 0 h) :
    Admissible c t := by
  refine ⟨ht.1, hc.2.elim Or.inl fun hlim => Or.inr ?_⟩
  exact (mul_le_mul_of_nonneg_left ht.2 (Real.sqrt_nonneg _)).trans_lt hlim

/-- The signed exponential profile satisfies the general profile hypothesis before its pole. -/
lemma transferProfile_signed {c h : ℝ} (hc : Admissible c h) : TransferProfile h (profile c) where
  h_pos := hc.1
  pos := fun t ht y _ => profile_pos_of_admissible (admissible_of_mem_Ioc hc ht) y
  continuousOn := by
    let D : Set (ℝ × ℝ) := Ioc 0 h ×ˢ Ici 0
    have hu : ContinuousOn (fun p : ℝ × ℝ => signedSine c p.1) D :=
      continuous_signedSine.comp_continuousOn
        (show ContinuousOn (fun p : ℝ × ℝ => (c, p.1)) D by fun_prop)
    have hv : ContinuousOn (fun p : ℝ × ℝ => signedCos c p.1) D :=
      continuous_signedCos.comp_continuousOn
        (show ContinuousOn (fun p : ℝ × ℝ => (c, p.1)) D by fun_prop)
    have hu0 : ∀ p ∈ D, signedSine c p.1 ≠ 0 := fun p hp =>
      (signedSine_pos_of_admissible (admissible_of_mem_Ioc hc hp.1)).ne'
    change ContinuousOn (fun p : ℝ × ℝ => profile c p.1 p.2) D
    simp_rw [profile_eq]
    apply ContinuousOn.mul
    · exact continuousOn_const.div (hu.pow 2) (fun p hp => pow_ne_zero 2 (hu0 p hp))
    · have hi : ContinuousOn
          (fun p : ℝ × ℝ => (-2 : ℝ) * (signedCos c p.1 / signedSine c p.1)) D :=
        continuousOn_const.mul (hv.div hu hu0)
      exact (hi.mul continuousOn_snd).rexp

lemma splitQuantile_mem_Icc (h τ y U : ℝ) (f : ℝ → ℝ → ℝ) (hy : 0 ≤ y) :
    splitQuantile h f τ y U ∈ Icc 0 y := by
  rcases hy.eq_or_lt with rfl | hy
  · simp [splitQuantile]
  rw [splitQuantile, if_pos hy]
  let F : ℚ → ℝ := fun q => if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ y ∧
    U ≤ splitCDF h f τ y q then (q : ℝ) else y
  change (⨅ q, F q) ∈ Icc 0 y
  have hbdd : BddBelow (range F) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨q, rfl⟩
    dsimp [F]
    split_ifs with hq
    · exact hq.1
    · exact hy.le
  constructor
  · apply le_ciInf
    intro q
    dsimp [F]
    split_ifs with hq
    · exact hq.1
    · exact hy.le
  · have hi := ciInf_le hbdd 0
    have hF0 : F 0 ≤ y := by dsimp [F]; split_ifs <;> simp [hy.le]
    exact hi.trans hF0

lemma divisionTimeReal_bounds {h : ℝ} {f : ℝ → ℝ → ℝ} {b y t : ℝ} (U : unitInterval)
    (ht : divisionTimeReal h f b y U = some t) : b ≤ t ∧ t < h := by
  let hits := {t : ℝ | b < t ∧ t < h ∧ (U : ℝ) ≤ 1 - TransferProfile.survival h f b y t}
  letI : Decidable hits.Nonempty := Classical.propDecidable _
  change (if hits.Nonempty then some (sInf hits) else none) = some t at ht
  by_cases H : hits.Nonempty
  · simp only [H, if_true] at ht
    have heq : t = sInf hits := (Option.some.inj ht).symm
    subst t
    constructor
    · apply le_csInf H
      intro t ht
      exact ht.1.le
    · obtain ⟨t, ht⟩ := H
      exact (csInf_le (by exact ⟨b, fun t ht => ht.1.le⟩) ht).trans_lt ht.2.1
  · simp [H] at ht

/-- An interior lifetime seed cannot produce a division at the birth time.  This also
covers zero birth mass: the mass grows linearly immediately after birth. -/
lemma divisionTimeReal_gt_birth {h : ℝ} {f : ℝ → ℝ → ℝ}
    (P : TransferProfile h f) {b y t : ℝ}
    (hb : 0 ≤ b) (hy : 0 ≤ y) (U : unitInterval) (hU : 0 < (U : ℝ))
    (ht : divisionTimeReal h f b y U = some t) : b < t := by
  classical
  obtain ⟨hbt, hth⟩ := divisionTimeReal_bounds U ht
  apply lt_of_le_of_ne hbt
  intro htb
  subst t
  let T := (b + h) / 2
  have hbT : b < T := by dsimp [T]; linarith
  have hTh : T < h := by dsimp [T]; linarith
  let D := hazardDomain T y
  let S : ((ℝ × ℝ) × ℝ) → ℝ := fun p =>
    if p.1.1 ≤ p.2 then TransferProfile.survival h f p.1.1 p.1.2 p.2 else 1
  have hc : ContinuousOn S D := survival_continuousOn P hTh
  let p₀ : (ℝ × ℝ) × ℝ := ((b, y), b)
  have hp₀ : p₀ ∈ D := by
    exact ⟨⟨hb, hbT.le⟩, ⟨hy, le_rfl⟩, ⟨hb, hbT.le⟩, le_rfl⟩
  obtain ⟨δ, hδ, hcont⟩ := (Metric.continuousOn_iff.mp hc) p₀ hp₀ (U : ℝ) hU
  let H := divisionHits h f b y U
  have hH : H.Nonempty := by
    by_contra hn
    change (if H.Nonempty then some (sInf H) else none) = some b at ht
    simp [hn] at ht
  have hbdd : BddBelow H := ⟨b, fun _ hr => hr.1.le⟩
  have hInf : sInf H = b := by
    change (if H.Nonempty then some (sInf H) else none) = some b at ht
    rw [if_pos hH] at ht
    exact Option.some.inj ht
  have hbT0 : 0 < T - b := sub_pos.mpr hbT
  let ε := min δ (T - b)
  have hε : 0 < ε := lt_min hδ hbT0
  obtain ⟨r, hr, hrb⟩ := (csInf_lt_iff hbdd hH).mp (show sInf H < b + ε by
    rw [hInf]
    linarith)
  have hrT : r ≤ T := by
    have hεT : ε ≤ T - b := min_le_right _ _
    linarith
  have hq : ((b, y), r) ∈ D := by
    exact ⟨⟨hb, hbT.le⟩, ⟨hy, le_rfl⟩, ⟨hb.trans hr.1.le, hrT⟩, hr.1.le⟩
  have hdist : dist ((b, y), r) p₀ < δ := by
    have hεδ : ε ≤ δ := min_le_left _ _
    simp only [Prod.dist_eq, dist_self, Real.dist_eq, sub_self, abs_zero, p₀]
    rw [max_eq_right (abs_nonneg _), abs_of_nonneg (by linarith [hr.1.le] : 0 ≤ r - b)]
    linarith
  have hsmall := hcont ((b, y), r) hq hdist
  have hS₀ : S p₀ = 1 := by simp [S, p₀, survival_self]
  have hSr : S ((b, y), r) = TransferProfile.survival h f b y r := by simp [S, hr.1.le]
  rw [hS₀, hSr, Real.dist_eq, abs_of_nonpos (by linarith [hr.2.2] :
    TransferProfile.survival h f b y r - 1 ≤ 0)] at hsmall
  linarith [hr.2.2]


/-- For fixed birth data, the `WithTop` inverse-hazard clock is measurable in its uniform
seed. -/
lemma measurable_divisionTimeTop_const {h : ℝ} {f : ℝ → ℝ → ℝ}
    (P : TransferProfile h f) {b y : ℝ} (hb : 0 ≤ b) (hy : 0 ≤ y) :
    Measurable (fun U : unitInterval => divisionTimeTop h f b y (U : ℝ)) := by
  let T := max b 0
  let R := max y 0
  let e : unitInterval → ClockInput T R := fun U =>
    ⟨((b, y), U), ⟨hb, le_max_left _ _⟩, ⟨hy, le_max_left _ _⟩⟩
  have he : Measurable e := by
    apply Measurable.subtype_mk
    fun_prop
  exact (measurable_divisionTimeTop P (T := T) (R := R)).comp he

/-- A finite inverse-hazard time is exactly the first level-crossing time.
Consequently, a prescribed finite time determines the lifetime seed. -/
lemma divisionTimeReal_threshold {h : ℝ} {f : ℝ → ℝ → ℝ}
    (P : TransferProfile h f) {b y t : ℝ}
    (hb : 0 ≤ b) (hy : 0 ≤ y) (U : unitInterval)
    (ht : divisionTimeReal h f b y U = some t) :
    (U : ℝ) = 1 - TransferProfile.survival h f b y t := by
  classical
  obtain ⟨hbt, hth⟩ := divisionTimeReal_bounds U ht
  let T := (t + h) / 2
  have htT : t < T := by dsimp [T]; linarith
  have hTh : T < h := by dsimp [T]; linarith
  let D := hazardDomain T y
  let S : ((ℝ × ℝ) × ℝ) → ℝ := fun p =>
    if p.1.1 ≤ p.2 then TransferProfile.survival h f p.1.1 p.1.2 p.2 else 1
  have hc : ContinuousOn S D := survival_continuousOn P hTh
  let p : (ℝ × ℝ) × ℝ := ((b, y), t)
  have hp : p ∈ D := by
    exact ⟨⟨hb, hbt.trans htT.le⟩, ⟨hy, le_rfl⟩,
      ⟨hb.trans hbt, htT.le⟩, hbt⟩
  have hSp : S p = TransferProfile.survival h f b y t := by simp [S, p, hbt]
  let H := divisionHits h f b y U
  have hH : H.Nonempty := by
    by_contra hn
    change (if H.Nonempty then some (sInf H) else none) = some t at ht
    simp [hn] at ht
  have hbdd : BddBelow H := ⟨b, fun _ hr => hr.1.le⟩
  have hInf : sInf H = t := by
    change (if H.Nonempty then some (sInf H) else none) = some t at ht
    rw [if_pos hH] at ht
    exact Option.some.inj ht
  rw [← hSp]
  apply le_antisymm
  · by_contra huc
    have hε : 0 < (U : ℝ) - (1 - S p) := sub_pos.mpr (lt_of_not_ge huc)
    obtain ⟨δ, hδ, hcont⟩ := (Metric.continuousOn_iff.mp hc) p hp _ hε
    have hcl : t ∈ closure H := by
      rw [← hInf]
      exact csInf_mem_closure hH hbdd
    let ε := min δ (T - t)
    have hεδ : 0 < ε := lt_min hδ (sub_pos.mpr htT)
    obtain ⟨r, hr, hrt⟩ := (Metric.mem_closure_iff.mp hcl) ε hεδ
    have hrT : r ≤ T := by
      rw [Real.dist_eq, abs_lt] at hrt
      have hεT : ε ≤ T - t := min_le_right _ _
      linarith [hrt.1]
    have hq : ((b, y), r) ∈ D := by
      exact ⟨⟨hb, hbt.trans htT.le⟩, ⟨hy, le_rfl⟩,
        ⟨hb.trans hr.1.le, hrT⟩, hr.1.le⟩
    have hdist : dist ((b, y), r) p < δ := by
      have hεle : ε ≤ δ := min_le_left _ _
      rw [Real.dist_eq, abs_lt] at hrt
      simp only [Prod.dist_eq, dist_self, Real.dist_eq, p]
      rw [max_eq_right (abs_nonneg _)]
      have hcomm : |r - t| = |t - r| := abs_sub_comm _ _
      rw [hcomm, abs_lt]
      exact ⟨by linarith [hrt.1], by linarith [hrt.2]⟩
    have hsmall := hcont ((b, y), r) hq hdist
    have hSr : S ((b, y), r) = TransferProfile.survival h f b y r := by
      simp [S, hr.1.le]
    rw [hSr, Real.dist_eq] at hsmall
    have habs := neg_le_abs
      (TransferProfile.survival h f b y r - S p)
    linarith [hr.2.2]
  · by_contra hcu
    have hε : 0 < (1 - S p) - (U : ℝ) := sub_pos.mpr (lt_of_not_ge hcu)
    obtain ⟨δ, hδ, hcont⟩ := (Metric.continuousOn_iff.mp hc) p hp _ hε
    have hbt' : b < t := by
      rcases hbt.eq_or_lt with heq | hlt
      · exfalso
        have hSone : S p = 1 := by
          rw [show S p = TransferProfile.survival h f b y t by simp [S, p, hbt]]
          rw [← heq]
          exact TransferProfile.survival_self _ _
        rw [hSone] at hε
        have : (U : ℝ) < 0 := by linarith
        exact (not_lt_of_ge U.2.1) this
      · exact hlt
    let r := (max b (t - δ / 2) + t) / 2
    have hmax : max b (t - δ / 2) < t := max_lt hbt' (by linarith)
    have hrt : r < t := by dsimp [r]; linarith
    have hbr : b < r := by
      have hm : b ≤ max b (t - δ / 2) := le_max_left _ _
      dsimp [r]
      linarith
    have hnear : dist r t < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hrt)]
      have hm : t - δ / 2 ≤ max b (t - δ / 2) := le_max_right _ _
      dsimp [r]
      linarith
    have hq : ((b, y), r) ∈ D := by
      exact ⟨⟨hb, hbt.trans htT.le⟩, ⟨hy, le_rfl⟩,
        ⟨hb.trans hbr.le, hrt.le.trans htT.le⟩, hbr.le⟩
    have hdist : dist ((b, y), r) p < δ := by
      change max (dist (b, y) (b, y)) (dist r t) < δ
      rwa [dist_self, max_eq_right dist_nonneg]
    have hrnot : r ∉ H := by
      intro hr
      have hle := csInf_le hbdd hr
      rw [hInf] at hle
      exact (not_le_of_gt hrt) hle
    have hu : ¬(U : ℝ) ≤ 1 - TransferProfile.survival h f b y r := by
      intro hu
      exact hrnot ⟨hbr, hrt.trans hth, hu⟩
    have hsmall := hcont ((b, y), r) hq hdist
    have hSr : S ((b, y), r) = TransferProfile.survival h f b y r := by
      simp [S, hbr.le]
    rw [Real.dist_eq] at hsmall
    have hlevel : 1 - S ((b, y), r) < (U : ℝ) := by
      rw [hSr]
      exact lt_of_not_ge hu
    have habs := le_abs_self (S ((b, y), r) - S p)
    linarith

/-- Validity invariants used by the deterministic recursion and by the public bridge. -/
def ValidCell (h : ℝ) (v : Cell) : Prop :=
  0 ≤ v.birth ∧ v.birth < h ∧ 0 ≤ v.mass ∧
    ∀ t, v.division = some t → v.birth ≤ t ∧ t < h

lemma generalCells_valid {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x) (f : ℝ → ℝ → ℝ) (ω : GeneralSeeds) :
    ∀ u v, generalCells h f x ω u = some v → ValidCell h v := by
  intro u
  induction u with
  | nil =>
      intro v hv
      simp only [generalCells, Option.some.injEq] at hv
      subst v
      exact ⟨le_rfl, hh, hx, fun t ht => divisionTimeReal_bounds _ ht⟩
  | cons i u ih =>
      intro w hw
      simp only [generalCells] at hw
      by_cases hi : 2 ≤ i
      · simp [hi] at hw
      cases hp : generalCells h f x ω u with
      | none => simp [hi, hp] at hw
      | some v =>
          have hv := ih v hp
          cases hd : v.division with
          | none => simp [hi, hp, hd] at hw
          | some t =>
              simp [hi, hp, hd] at hw
              subst w
              have ht := hv.2.2.2 t hd
              have hym : 0 ≤ v.mass + t - v.birth := by linarith [hv.2.2.1]
              have hz := splitQuantile_mem_Icc h t (v.mass + t - v.birth)
                (ω.1 (u, true) : ℝ) f hym
              refine ⟨hv.1.trans ht.1, ht.2, ?_, fun r hr => divisionTimeReal_bounds _ hr⟩
              by_cases hi0 : i = 0
              · simp [hi0, hz.1]
              · simp only [hi0, ↓reduceIte]
                exact sub_nonneg.mpr hz.2

/-- With an interior lifetime seed, every realized cell has strictly positive
lifetime whenever its division time is finite. -/
lemma generalCells_division_gt_birth {h x : ℝ} {f : ℝ → ℝ → ℝ}
    (P : TransferProfile h f) (hx : 0 ≤ x) (ω : GeneralSeeds)
    (hω : ∀ u, 0 < (ω.1 (u, false) : ℝ)) :
    ∀ u v t, generalCells h f x ω u = some v → v.division = some t → v.birth < t := by
  intro u
  induction u with
  | nil =>
      intro v t hv hd
      simp only [generalCells, Option.some.injEq] at hv
      subst v
      exact divisionTimeReal_gt_birth P le_rfl hx _ (hω []) hd
  | cons i u _ =>
      intro w r hw hd
      simp only [generalCells] at hw
      by_cases hi : 2 ≤ i
      · simp [hi] at hw
      cases hp : generalCells h f x ω u with
      | none => simp [hi, hp] at hw
      | some v =>
          cases ht : v.division with
          | none => simp [hi, hp, ht] at hw
          | some t =>
              simp [hi, hp, ht] at hw
              subst w
              have hv := generalCells_valid P.h_pos hx f ω u v hp
              have hvt := hv.2.2.2 t ht
              have hym : 0 ≤ v.mass + t - v.birth := by
                linarith [hv.2.2.1, hvt.1]
              have hz := splitQuantile_mem_Icc h t (v.mass + t - v.birth)
                (ω.1 (u, true) : ℝ) f hym
              have hy : 0 ≤ if i = 0 then splitQuantile h f t (v.mass + t - v.birth)
                  (ω.1 (u, true) : ℝ)
                else v.mass + t - v.birth - splitQuantile h f t (v.mass + t - v.birth)
                  (ω.1 (u, true) : ℝ) := by
                by_cases hi0 : i = 0
                · simp [hi0, hz.1]
                · simp only [hi0, ↓reduceIte]
                  exact sub_nonneg.mpr hz.2
              exact divisionTimeReal_gt_birth P (hv.1.trans hvt.1) hy _
                (hω (i :: u)) hd

/-- Comparable cells: a parent's division precedes every realized child's
division. -/
lemma generalCells_parent_division_lt {h x : ℝ} {f : ℝ → ℝ → ℝ}
    (P : TransferProfile h f) (hx : 0 ≤ x) (ω : GeneralSeeds)
    (hω : ∀ u, 0 < (ω.1 (u, false) : ℝ)) {u : Word} {v w : Cell} {t r : ℝ}
    (i : ℕ) (hv : generalCells h f x ω u = some v)
    (hw : generalCells h f x ω (i :: u) = some w)
    (ht : v.division = some t) (hr : w.division = some r) : t < r := by
  have hwr := generalCells_division_gt_birth P hx ω hω (i :: u) w r hw hr
  have hbw : w.birth = t := by
    simp only [generalCells] at hw
    by_cases hi : 2 ≤ i
    · simp [hi] at hw
    simp [hi, hv, ht] at hw
    rw [← hw]
  rwa [hbw] at hwr

/-- Birth-time form: every birth mass is at most `x` plus its birth time. -/
lemma generalCells_birth_mass_le {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x) (f : ℝ → ℝ → ℝ)
    (ω : GeneralSeeds) : ∀ u v, generalCells h f x ω u = some v → v.mass ≤ x + v.birth := by
  intro u
  induction u with
  | nil =>
      intro v hv
      simp only [generalCells, Option.some.injEq] at hv
      subst v
      simp
  | cons i u ih =>
      intro w hw
      simp only [generalCells] at hw
      by_cases hi : 2 ≤ i
      · simp [hi] at hw
      cases hp : generalCells h f x ω u with
      | none => simp [hi, hp] at hw
      | some v =>
          have hparent := ih v hp
          cases hd : v.division with
          | none => simp [hi, hp, hd] at hw
          | some t =>
              simp [hi, hp, hd] at hw
              subst w
              have hv := generalCells_valid hh hx f ω u v hp
              have ht := hv.2.2.2 t hd
              have hym : 0 ≤ v.mass + t - v.birth := by
                linarith [hv.2.2.1, ht.1]
              have hz := splitQuantile_mem_Icc h t (v.mass + t - v.birth)
                (ω.1 (u, true) : ℝ) f hym
              have hm : v.mass + t - v.birth ≤ x + t := by linarith
              by_cases hi0 : i = 0
              · simp only [hi0, ↓reduceIte]
                exact hz.2.trans hm
              · simp only [hi0, ↓reduceIte]
                exact (sub_le_self _ hz.1).trans hm

/-- A living cell's mass is nonnegative and at most `x+s`. -/
lemma generalCells_living_mass_bounds {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x)
    (f : ℝ → ℝ → ℝ) (ω : GeneralSeeds) {u : Word} {v : Cell} {s : ℝ}
    (hv : generalCells h f x ω u = some v) (hs : alive v s) :
    0 ≤ v.mass + s - v.birth ∧ v.mass + s - v.birth ≤ x + s := by
  have hv' := generalCells_valid hh hx f ω u v hv
  have hb := generalCells_birth_mass_le hh hx f ω u v hv
  exact ⟨by linarith [hv'.2.2.1, hs.1], by linarith⟩

lemma theta_signed {c h s z y : ℝ} (hc : Admissible c (h - s)) :
    theta h (profile c) s z y = 2 / signedSine c (h - s) ^ 2 := by
  have hu := signedSine_pos_of_admissible hc
  rw [theta, profile_eq, profile_eq, profile_eq]
  field_simp [hu.ne', Real.exp_ne_zero]
  have he : -(2 * signedCos c (h - s) * z / signedSine c (h - s)) +
      -(2 * signedCos c (h - s) * (y - z) / signedSine c (h - s)) =
      -(2 * signedCos c (h - s) * y / signedSine c (h - s)) := by ring
  rw [show 4 * Real.exp (-(2 * signedCos c (h - s) * z / signedSine c (h - s))) *
      Real.exp (-(2 * signedCos c (h - s) * (y - z) / signedSine c (h - s))) =
      4 * (Real.exp (-(2 * signedCos c (h - s) * z / signedSine c (h - s))) *
      Real.exp (-(2 * signedCos c (h - s) * (y - z) / signedSine c (h - s)))) by ring,
    ← Real.exp_add, he]
  norm_num

lemma rate_signed {c h s y : ℝ} (hc : Admissible c (h - s)) :
    rate h (profile c) s y = 2 * y / signedSine c (h - s) ^ 2 := by
  simp_rw [rate, theta_signed hc]
  rw [intervalIntegral.integral_const]
  ring

lemma splitCDF_signed {c h τ y z : ℝ} (hc : Admissible c (h - τ))
    (hy : 0 < y) (hz : 0 ≤ z) (hzy : z ≤ y) :
    splitCDF h (profile c) τ y z = z / y := by
  rw [splitCDF, min_eq_left hzy, rate_signed hc]
  simp_rw [theta_signed hc]
  rw [intervalIntegral.integral_const]
  have hu := signedSine_pos_of_admissible hc
  rw [sub_zero, smul_eq_mul]
  field_simp [hu.ne', hy.ne']

/-- The signed CDF quantile is exactly `U*y` for an interior uniform seed. -/
lemma splitQuantile_signed {c h τ y U : ℝ} (hc : Admissible c (h - τ))
    (hy : 0 < y) (hU0 : 0 < U) (hU1 : U < 1) :
    splitQuantile h (profile c) τ y U = U * y := by
  rw [splitQuantile, if_pos hy]
  let F : ℚ → ℝ := fun q => if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ y ∧
    U ≤ splitCDF h (profile c) τ y q then (q : ℝ) else y
  change (⨅ q, F q) = U * y
  have hbdd : BddBelow (range F) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨q, rfl⟩
    dsimp [F]
    split_ifs with hq
    · exact hq.1
    · exact hy.le
  have hUy : U * y < y := by nlinarith
  apply le_antisymm
  · apply le_of_forall_gt_imp_ge_of_dense
    intro w hw
    have hlo : U * y < min w y := lt_min hw hUy
    obtain ⟨q, hUq, hqb⟩ := exists_rat_btwn hlo
    have hq0 : 0 ≤ (q : ℝ) := (mul_nonneg hU0.le hy.le).trans hUq.le
    have hqy : (q : ℝ) ≤ y := hqb.le.trans (min_le_right _ _)
    have hqc : U ≤ splitCDF h (profile c) τ y q := by
      rw [splitCDF_signed hc hy hq0 hqy, le_div_iff₀ hy]
      exact hUq.le
    have hi := ciInf_le hbdd q
    dsimp [F] at hi
    rw [if_pos ⟨hq0, hqy, hqc⟩] at hi
    exact hi.trans (hqb.le.trans (min_le_left _ _))
  · apply le_ciInf
    intro q
    dsimp [F]
    split_ifs with hq
    · rw [splitCDF_signed hc hy hq.1 hq.2.1, le_div_iff₀ hy] at hq
      exact hq.2.2
    · exact (mul_le_of_le_one_left hy.le hU1.le)

lemma survival_signed {c h b y t : ℝ} (hc : Admissible c h)
    (hb : 0 ≤ b) (ht : t < h) (hbt : b < t) :
    TransferProfile.survival h (profile c) b y t =
      Real.exp (-(∫ r in b..t, 2 * (y + r - b) / signedSine c (h - r) ^ 2)) := by
  rw [TransferProfile.survival, TransferProfile.hazard, if_pos hbt.le]
  congr 2
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hbt.le] at hr
  have hrh : r < h := hr.2.trans_lt ht
  have htime : h - r ∈ Ioc 0 h := ⟨by linarith, by linarith [hr.1, hb]⟩
  exact rate_signed (admissible_of_mem_Ioc hc htime)

/-- On the signed profile the general inverse-hazard clock is definitionally the public
hitting set, after the rate identity is applied. -/
lemma divisionTimeGeneral_signed {c h : ℝ} (hc : Admissible c h)
    {b y : ℝ} (hb : 0 ≤ b) (U : unitInterval) :
    divisionTimeGeneral h (profile c) b y U = divisionTime c h b y U := by
  let H₁ := {t : ℝ | b < t ∧ t < h ∧ (U : ℝ) ≤ 1 - TransferProfile.survival h (profile c) b y t}
  let H₂ := {t : ℝ | b < t ∧ t < h ∧ (U : ℝ) ≤
    1 - Real.exp (-(∫ r in b..t, 2 * (y + r - b) / signedSine c (h - r) ^ 2))}
  letI : Decidable H₁.Nonempty := Classical.propDecidable _
  letI : Decidable H₂.Nonempty := Classical.propDecidable _
  change (if H₁.Nonempty then some (sInf H₁) else none) =
    (if H₂.Nonempty then some (sInf H₂) else none)
  have hset : H₁ = H₂ := by
    ext t
    by_cases ht : t < h
    · by_cases hbt : b < t
      · simp only [H₁, H₂, mem_ofPred_eq]
        rw [survival_signed hc hb ht hbt]
      · simp [H₁, H₂, hbt]
    · simp [H₁, H₂, ht]
  simp only [hset]

lemma splitQuantile_signed_nonneg {c h τ y U : ℝ} (hc : Admissible c (h - τ))
    (hy : 0 ≤ y) (hU0 : 0 < U) (hU1 : U < 1) :
    splitQuantile h (profile c) τ y U = U * y := by
  rcases hy.eq_or_lt with rfl | hy
  · simp [splitQuantile]
  · exact splitQuantile_signed hc hy hU0 hU1

/-- M1, pathwise form: on interior uniform seeds the general construction on the public
coordinate is exactly the approved `limitCells` recursion. -/
lemma generalCells_eq_limitCells {c h x : ℝ} (hc : Admissible c h) (hx : 0 ≤ x)
    (ω : GeneralSeeds)
    (hω : ∀ u b, 0 < (ω.1 (u, b) : ℝ) ∧ (ω.1 (u, b) : ℝ) < 1) :
    ∀ u, generalCells h (profile c) x ω u = limitCells c h x ω.1 u := by
  intro u
  induction u with
  | nil => simp [generalCells, limitCells, divisionTimeGeneral_signed hc (le_refl 0)]
  | cons i u ih =>
      simp only [generalCells, limitCells]
      rw [ih]
      by_cases hi : 2 ≤ i
      · simp [hi]
      cases hp : limitCells c h x ω.1 u with
      | none => simp [hp]
      | some v =>
          have hpG : generalCells h (profile c) x ω u = some v := ih.trans hp
          have hv := generalCells_valid hc.1 hx (profile c) ω u v hpG
          cases hd : v.division with
          | none => simp [hp, hd]
          | some t =>
              have ht := hv.2.2.2 t hd
              have hym : 0 ≤ v.mass + t - v.birth := by linarith [hv.2.2.1]
              have htime : h - t ∈ Ioc 0 h := ⟨sub_pos.mpr ht.2, by linarith [hv.1, ht.1]⟩
              have hq := splitQuantile_signed_nonneg (admissible_of_mem_Ioc hc htime)
                hym (hω u true).1 (hω u true).2
              by_cases hi0 : i = 0
              · subst i
                simp [hp, hd, hq]
                exact divisionTimeGeneral_signed hc (hv.1.trans ht.1) (ω.1 (0 :: u, false))
              · have hi1 : i = 1 := by omega
                subst i
                simp [hp, hd, hq]
                have hmass : v.mass + t - v.birth - (ω.1 (u, true) : ℝ) *
                    (v.mass + t - v.birth) =
                    (1 - (ω.1 (u, true) : ℝ)) * (v.mass + t - v.birth) := by ring
                rw [hmass]
                refine ⟨rfl, ?_⟩
                exact divisionTimeGeneral_signed hc (hv.1.trans ht.1) (ω.1 (1 :: u, false))

/-- Every coordinate of the public seed array is almost surely in the open interval. -/
lemma ae_interior_seeds : ∀ᵐ ω ∂seedMeasure,
    ∀ i, 0 < (ω i : ℝ) ∧ (ω i : ℝ) < 1 := by
  have heval (i : Word × Bool) : seedMeasure.map (fun ω => ω i) = volume := by
    unfold seedMeasure
    exact Measure.infinitePi_map_eval (fun _ : Word × Bool => (volume : Measure unitInterval)) i
  have hne (i : Word × Bool) (a : unitInterval) : ∀ᵐ ω ∂seedMeasure, ω i ≠ a := by
    have hz : seedMeasure ((fun ω => ω i) ⁻¹' {a}) = 0 := by
      rw [← Measure.map_apply (by fun_prop) (measurableSet_singleton a), heval]
      exact measure_singleton a
    have hae := measure_eq_zero_iff_ae_notMem.mp hz
    filter_upwards [hae] with ω hω
    simpa only [mem_preimage, mem_singleton_iff] using hω
  apply ae_all_iff.2
  intro i
  filter_upwards [hne i 0, hne i 1] with ω h0 h1
  exact ⟨lt_of_le_of_ne (ω i).2.1 (Subtype.coe_ne_coe.mpr (Ne.symm h0)),
    lt_of_le_of_ne (ω i).2.2 (Subtype.coe_ne_coe.mpr h1)⟩

/-- Every public seed coordinate has the uniform law. -/
lemma seedMeasure_map_eval (i : Word × Bool) :
    seedMeasure.map (fun ω => ω i) = volume := by
  unfold seedMeasure
  exact Measure.infinitePi_map_eval (fun _ : Word × Bool => (volume : Measure unitInterval)) i

/-- Projection onto the public factor preserves the enlarged product seed law. -/
lemma map_fst_generalSeedMeasure : generalSeedMeasure.map Prod.fst = seedMeasure := by
  exact measurePreserving_fst.map_eq

/-- The same uniform evaluation law holds on the enlarged seed space. -/
lemma generalSeedMeasure_map_eval (i : Word × Bool) :
    generalSeedMeasure.map (fun ω => ω.1 i) = volume := by
  have hev' : AEMeasurable (fun ω : Seeds => ω i) (generalSeedMeasure.map Prod.fst) := by
    rw [map_fst_generalSeedMeasure]
    exact (by fun_prop : Measurable (fun ω : Seeds => ω i)).aemeasurable
  calc
    generalSeedMeasure.map (fun ω => ω.1 i) =
        (generalSeedMeasure.map Prod.fst).map (fun ω => ω i) :=
      (hev'.map_map_of_aemeasurable measurePreserving_fst.aemeasurable).symm
    _ = seedMeasure.map (fun ω => ω i) := by rw [map_fst_generalSeedMeasure]
    _ = volume := seedMeasure_map_eval i

lemma ae_general_interior : ∀ᵐ ω ∂generalSeedMeasure,
    ∀ u b, 0 < (ω.1 (u, b) : ℝ) ∧ (ω.1 (u, b) : ℝ) < 1 := by
  let E := {ω : Seeds | ∀ i, 0 < (ω i : ℝ) ∧ (ω i : ℝ) < 1}
  have hEc : seedMeasure Eᶜ = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ae_interior_seeds] with ω hω
    simp only [E, mem_compl_iff, mem_ofPred_eq, not_not]
    exact hω
  have hz : generalSeedMeasure (Prod.fst ⁻¹' Eᶜ) = 0 := by
    exact measurePreserving_fst.preimage_null hEc
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with ω hω
  simp only [mem_preimage, mem_compl_iff, E, mem_ofPred_eq, not_not] at hω
  intro u b
  exact hω (u, b)

/-- A uniform coordinate has zero probability of producing a division at a prescribed
finite time.  The statement is formulated for an arbitrary uniform pushforward, so it can
also be used for conditional seed laws. -/
lemma ae_divisionTimeReal_ne_of_map {Ω : Type*} [MeasurableSpace Ω]
    {h : ℝ} {f : ℝ → ℝ → ℝ} (P : TransferProfile h f) {b y t : ℝ}
    (hb : 0 ≤ b) (hy : 0 ≤ y) (μ : Measure Ω) (e : Ω → unitInterval)
    (he : Measurable e) (hmap : μ.map e = volume) :
    ∀ᵐ z ∂μ, divisionTimeReal h f b y (e z) ≠ some t := by
  classical
  let C := 1 - TransferProfile.survival h f b y t
  by_cases hC : C ∈ Icc 0 1
  · let a : unitInterval := ⟨C, hC.1, hC.2⟩
    have hz : μ (e ⁻¹' {a}) = 0 := by
      rw [← Measure.map_apply he (measurableSet_singleton a), hmap]
      exact measure_singleton a
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with z hz hzt
    apply hz
    simp only [mem_preimage, mem_singleton_iff]
    apply Subtype.ext
    exact divisionTimeReal_threshold P hb hy (e z) hzt
  · filter_upwards [] with z hzt
    have heq := divisionTimeReal_threshold P hb hy (e z) hzt
    apply hC
    change (e z : ℝ) = C at heq
    exact ⟨by rw [← heq]; exact (e z).2.1, by rw [← heq]; exact (e z).2.2⟩

/-- Two clocks with deterministic birth data and independent uniform pushforwards almost
surely do not have the same finite value. -/
lemma ae_divisionTimeTop_ne_prod {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SFinite μ₁] [SFinite μ₂] {h : ℝ} {f : ℝ → ℝ → ℝ}
    (P : TransferProfile h f) {b₁ y₁ b₂ y₂ : ℝ}
    (hb₁ : 0 ≤ b₁) (hy₁ : 0 ≤ y₁) (hb₂ : 0 ≤ b₂) (hy₂ : 0 ≤ y₂)
    (e₁ : Ω₁ → unitInterval) (e₂ : Ω₂ → unitInterval)
    (he₁ : Measurable e₁) (he₂ : Measurable e₂)
    (hmap₁ : μ₁.map e₁ = volume) (hmap₂ : μ₂.map e₂ = volume) :
    ∀ᵐ z ∂μ₁.prod μ₂,
      divisionTimeTop h f b₁ y₁ (e₁ z.1 : ℝ) ≠
        divisionTimeTop h f b₂ y₂ (e₂ z.2 : ℝ) ∨
      divisionTimeTop h f b₁ y₁ (e₁ z.1 : ℝ) = ⊤ := by
  have hm₁ : Measurable (fun z : Ω₁ × Ω₂ => divisionTimeTop h f b₁ y₁ (e₁ z.1 : ℝ)) :=
    ((measurable_divisionTimeTop_const P hb₁ hy₁).comp he₁).comp measurable_fst
  have hm₂ : Measurable (fun z : Ω₁ × Ω₂ => divisionTimeTop h f b₂ y₂ (e₂ z.2 : ℝ)) :=
    ((measurable_divisionTimeTop_const P hb₂ hy₂).comp he₂).comp measurable_snd
  apply (MeasureTheory.Measure.ae_prod_iff_ae_ae
    ((measurableSet_eq_fun hm₁ hm₂).compl.union
      (measurableSet_eq_fun hm₁ measurable_const))).2
  filter_upwards [] with z₁
  cases hc : divisionTimeTop h f b₁ y₁ (e₁ z₁ : ℝ) using WithTop.recTopCoe with
  | top =>
      filter_upwards [] with z₂
      exact Or.inr hc
  | coe t =>
      filter_upwards [ae_divisionTimeReal_ne_of_map P hb₂ hy₂ μ₂ e₂ he₂ hmap₂ (t := t)]
        with z₂ hz
      refine Or.inl ?_
      intro heq
      apply hz
      have hc₂ : divisionTimeTop h f b₂ y₂ (e₂ z₂ : ℝ) = (t : WithTop ℝ) := by
        rw [← heq]
        exact hc
      have hh := congrArg withTopOption hc₂
      rw [divisionTimeTop_eq_real P hb₂ hy₂ (e₂ z₂)] at hh
      exact hh

/-- Public-seed form of the fixed-time null event. -/
lemma ae_seed_divisionTimeReal_ne {h : ℝ} {f : ℝ → ℝ → ℝ}
    (P : TransferProfile h f) {b y t : ℝ} (hb : 0 ≤ b) (hy : 0 ≤ y)
    (i : Word × Bool) :
    ∀ᵐ ω ∂seedMeasure, divisionTimeReal h f b y (ω i) ≠ some t :=
  ae_divisionTimeReal_ne_of_map P hb hy seedMeasure (fun ω => ω i)
    (by fun_prop) (seedMeasure_map_eval i)

/-- Enlarged-seed form of the fixed-time null event. -/
lemma ae_generalSeed_divisionTimeReal_ne {h : ℝ} {f : ℝ → ℝ → ℝ}
    (P : TransferProfile h f) {b y t : ℝ} (hb : 0 ≤ b) (hy : 0 ≤ y)
    (i : Word × Bool) :
    ∀ᵐ ω ∂generalSeedMeasure, divisionTimeReal h f b y (ω.1 i) ≠ some t :=
  ae_divisionTimeReal_ne_of_map P hb hy generalSeedMeasure (fun ω => ω.1 i)
    (by fun_prop) (generalSeedMeasure_map_eval i)

/-- Almost surely the root has no division at a prescribed time. -/
lemma ae_generalCells_root_division_ne {h x : ℝ} {f : ℝ → ℝ → ℝ}
    (P : TransferProfile h f) (hx : 0 ≤ x) (T : ℝ) :
    ∀ᵐ ω ∂generalSeedMeasure, ∀ v, generalCells h f x ω [] = some v →
      v.division ≠ some T := by
  filter_upwards [ae_generalSeed_divisionTimeReal_ne P le_rfl hx (t := T) ([], false)] with ω hω
  intro v hv
  simp only [generalCells, Option.some.injEq] at hv
  subst v
  exact hω

/-- Almost surely all finite divisions have strictly positive lifetimes. -/
lemma ae_generalCells_division_gt_birth {h x : ℝ} {f : ℝ → ℝ → ℝ}
    (P : TransferProfile h f) (hx : 0 ≤ x) :
    ∀ᵐ ω ∂generalSeedMeasure, ∀ u v t, generalCells h f x ω u = some v →
      v.division = some t → v.birth < t := by
  filter_upwards [ae_general_interior] with ω hω
  exact generalCells_division_gt_birth P hx ω (fun u => (hω u false).1)

/-- Almost surely every parent's finite division time is strictly smaller than each of
its children's finite division times. -/
lemma ae_generalCells_parent_division_lt {h x : ℝ} {f : ℝ → ℝ → ℝ}
    (P : TransferProfile h f) (hx : 0 ≤ x) :
    ∀ᵐ ω ∂generalSeedMeasure, ∀ u v w t r i, generalCells h f x ω u = some v →
      generalCells h f x ω (i :: u) = some w → v.division = some t →
      w.division = some r → t < r := by
  filter_upwards [ae_general_interior] with ω hω
  intro u v w t r i hv hw ht hr
  exact generalCells_parent_division_lt P hx ω (fun u => (hω u false).1)
    i hv hw ht hr

/-- The general sample agrees almost surely with the public sample read through `Prod.fst`. -/
lemma generalCells_ae_eq_limitCells {c h x : ℝ} (hc : Admissible c h) (hx : 0 ≤ x) :
    ∀ᵐ ω ∂generalSeedMeasure, generalCells h (profile c) x ω = limitCells c h x ω.1 := by
  filter_upwards [ae_general_interior] with ω hω
  funext u
  exact generalCells_eq_limitCells hc hx ω hω u

/-- Every observation law realized by the public continuum experiment is realized by the
general construction after adjoining the independent auxiliary seeds. -/
theorem lawOf_generalExperiment_of_continuum {c h x : ℝ} {B : Type*}
    [TopologicalSpace B] (R : SampleTree → B → Prop)
    (ν : @ProbabilityMeasure B (borel B))
    (hc : Admissible c h) (hx : 0 ≤ x)
    (hLaw : LawOf (continuum c h x) R ν) :
    LawOf (generalExperiment h (profile c) x) R ν := by
  letI : MeasurableSpace B := borel B
  change ∃ g : Seeds → B, AEMeasurable g seedMeasure ∧
    (∀ᵐ ω ∂seedMeasure, R ((continuum c h x).sample ω) (g ω)) ∧
      seedMeasure.map g = ν.toMeasure at hLaw
  rcases hLaw with ⟨g, hg, hR, hmap⟩
  have hg' : AEMeasurable g (generalSeedMeasure.map Prod.fst) := by
    rw [map_fst_generalSeedMeasure]
    exact hg
  have hcomp : AEMeasurable (fun ω : GeneralSeeds => g ω.1) generalSeedMeasure := by
    exact hg'.comp_aemeasurable measurePreserving_fst.aemeasurable
  have hR' : ∀ᵐ ω ∂generalSeedMeasure,
      R ((continuum c h x).sample ω.1) (g ω.1) := by
    change ∀ᵐ ω : Seeds × Aux ∂seedMeasure.prod seedMeasure,
      R ((continuum c h x).sample ω.1) (g ω.1)
    exact measurePreserving_fst.quasiMeasurePreserving.ae hR
  have hsample : ∀ᵐ ω ∂generalSeedMeasure,
      (generalExperiment h (profile c) x).sample ω = (continuum c h x).sample ω.1 := by
    filter_upwards [generalCells_ae_eq_limitCells hc hx] with ω hω
    exact congrArg (fun cells : Word → Option Cell =>
      ({ cells := cells, scale := (none : Option ℝ) } : SampleTree)) hω
  have hRgen : ∀ᵐ ω ∂generalSeedMeasure,
      R ((generalExperiment h (profile c) x).sample ω) (g ω.1) := by
    filter_upwards [hR', hsample] with ω hω hs
    rw [hs]
    exact hω
  have hmapcomp :
      generalSeedMeasure.map (fun ω : GeneralSeeds => g ω.1) = ν.toMeasure := by
    calc
      generalSeedMeasure.map (fun ω : GeneralSeeds => g ω.1) =
          (generalSeedMeasure.map Prod.fst).map g :=
        (hg'.map_map_of_aemeasurable measurePreserving_fst.aemeasurable).symm
      _ = seedMeasure.map g := by rw [map_fst_generalSeedMeasure]
      _ = ν.toMeasure := hmap
  exact ⟨fun ω => g ω.1, hcomp, hRgen, hmapcomp⟩

/-- A product-space observation whose realization reads only `Prod.fst` transfers back to the
public continuum experiment. The measurability hypothesis on the defining event lets the
measure-preserving projection transfer its almost-everywhere property as well as its law. -/
theorem lawOf_continuum_of_generalExperiment_fst {c h x : ℝ} {B : Type*}
    [TopologicalSpace B] (R : SampleTree → B → Prop)
    (ν : @ProbabilityMeasure B (borel B))
    (hc : Admissible c h) (hx : 0 ≤ x) (g : Seeds → B)
    (hg : letI : MeasurableSpace B := borel B; AEMeasurable g seedMeasure)
    (hR : ∀ᵐ ω ∂generalSeedMeasure,
      R ((generalExperiment h (profile c) x).sample ω) (g ω.1))
    (hRmeas : MeasurableSet {ω : Seeds | R ((continuum c h x).sample ω) (g ω)})
    (hmap : letI : MeasurableSpace B := borel B;
      generalSeedMeasure.map (fun ω : GeneralSeeds => g ω.1) = ν.toMeasure) :
    LawOf (continuum c h x) R ν := by
  letI : MeasurableSpace B := borel B
  have hsample : ∀ᵐ ω ∂generalSeedMeasure,
      (generalExperiment h (profile c) x).sample ω = (continuum c h x).sample ω.1 := by
    filter_upwards [generalCells_ae_eq_limitCells hc hx] with ω hω
    exact congrArg (fun cells : Word → Option Cell =>
      ({ cells := cells, scale := (none : Option ℝ) } : SampleTree)) hω
  have hR' : ∀ᵐ ω ∂generalSeedMeasure,
      R ((continuum c h x).sample ω.1) (g ω.1) := by
    filter_upwards [hR, hsample] with ω hω hs
    rw [← hs]
    exact hω
  have hRpub : ∀ᵐ ω ∂seedMeasure,
      R ((continuum c h x).sample ω) (g ω) := by
    rw [← map_fst_generalSeedMeasure]
    exact (ae_map_iff measurePreserving_fst.aemeasurable hRmeas).2 hR'
  have hg' : AEMeasurable g (generalSeedMeasure.map Prod.fst) := by
    rw [map_fst_generalSeedMeasure]
    exact hg
  have hmapPub : seedMeasure.map g = ν.toMeasure := by
    calc
      seedMeasure.map g = (generalSeedMeasure.map Prod.fst).map g := by
        rw [map_fst_generalSeedMeasure]
      _ = generalSeedMeasure.map (fun ω : GeneralSeeds => g ω.1) :=
        hg'.map_map_of_aemeasurable measurePreserving_fst.aemeasurable
      _ = ν.toMeasure := hmap
  change ∃ F : Seeds → B, AEMeasurable F seedMeasure ∧
    (∀ᵐ ω ∂seedMeasure, R ((continuum c h x).sample ω) (F ω)) ∧
      seedMeasure.map F = ν.toMeasure
  exact ⟨g, hg, hRpub, hmapPub⟩


/-! ### Exponential-clock domination

The factorial estimate is reduced to independent exponential clocks.  This is a pathwise
comparison, so no conditioning on the (random) birth masses is needed in the comparison itself. -/

variable {h : ℝ} {f : ℝ → ℝ → ℝ}

/-- On a fixed compact horizon there is one finite rate bound for every cell which can occur in
the construction. -/
lemma exists_generalCell_rate_bound (P : TransferProfile h f) {x T : ℝ}
    (hx : 0 ≤ x) (hT0 : 0 ≤ T) (hT : T < h) :
    ∃ L : ℝ, 0 < L ∧ ∀ b y r,
      0 ≤ b → b ≤ r → r ≤ T → 0 ≤ y → y ≤ x + b →
      rate h f r (y + r - b) ≤ L := by
  obtain ⟨a, A, ha, haA, hbound⟩ := rate_compact_bounds P hT0 (add_nonneg hx hT0) hT
  have hA : 0 < A := ha.trans_le haA
  refine ⟨A * (x + T) + 1, by positivity, ?_⟩
  intro b y r hb hbr hrT hy hyb
  have hr0 : 0 ≤ r := hb.trans hbr
  have hym0 : 0 ≤ y + r - b := by linarith
  have hymR : y + r - b ≤ x + T := by linarith
  exact (hbound r (y + r - b) hr0 hrT hym0 hymR).2.trans (by nlinarith)

/-- A realized cell's optional division is the inverse-hazard clock of its own birth data
and lifetime seed. -/
lemma generalCells_division_eq {x : ℝ} (ω : GeneralSeeds) :
    ∀ u v, generalCells h f x ω u = some v →
      v.division = divisionTimeGeneral h f v.birth v.mass (ω.1 (u, false)) := by
  intro u
  induction u with
  | nil =>
      intro v hv
      simp only [generalCells, Option.some.injEq] at hv
      subst v
      rfl
  | cons i u _ =>
      intro w hw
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
              subst w
              rfl

/-- The duration of a rate-`L` exponential clock encoded by a uniform variable. -/
noncomputable def exponentialDuration (L : ℝ) (U : unitInterval) : ℝ :=
  -Real.log (1 - (U : ℝ)) / L

lemma exponentialDuration_nonneg {L : ℝ} (hL : 0 < L) (U : unitInterval) :
    0 ≤ exponentialDuration L U := by
  unfold exponentialDuration
  apply div_nonneg _ hL.le
  simp only [neg_nonneg]
  apply Real.log_nonpos
  · linarith [U.2.2]
  · linarith [U.2.1]

/-- A birth-time process with independent exponential waiting times along every lineage. -/
noncomputable def dominatingBirth (L : ℝ) (ω : GeneralSeeds) : Word → ℝ
  | [] => 0
  | _ :: u => dominatingBirth L ω u + exponentialDuration L (ω.1 (u, false))

lemma dominatingBirth_nonneg {L : ℝ} (hL : 0 < L) (ω : GeneralSeeds) (u : Word) :
    0 ≤ dominatingBirth L ω u := by
  induction u with
  | nil => simp [dominatingBirth]
  | cons i u ih =>
      exact add_nonneg ih (exponentialDuration_nonneg hL _)

lemma exponentialDuration_le_divisionTimeReal (P : TransferProfile h f) {x T L b y t : ℝ}
    (hx : 0 ≤ x) (hT0 : 0 ≤ T) (hT : T < h) (hL : 0 < L)
    (hLrate : ∀ b y r, 0 ≤ b → b ≤ r → r ≤ T → 0 ≤ y → y ≤ x + b →
      rate h f r (y + r - b) ≤ L)
    (hb : 0 ≤ b) (hy : 0 ≤ y) (hyb : y ≤ x + b) (U : unitInterval)
    (hU : (U : ℝ) < 1) (ht : divisionTimeReal h f b y U = some t) (htT : t ≤ T) :
    exponentialDuration L U ≤ t - b := by
  obtain ⟨hbt, hth⟩ := divisionTimeReal_bounds U ht
  have hcont : ContinuousOn (fun r => rate h f r (y + r - b)) (Icc b T) :=
    lineRate_continuousOn P hb (hbt.trans htT) hT hy (R := x + T) (by linarith)
  have hint : IntervalIntegrable (fun r => rate h f r (y + r - b)) volume b t :=
    (hcont.mono (Icc_subset_Icc_right htT)).intervalIntegrable_of_Icc hbt
  have hrate : ∀ r ∈ Icc b t, rate h f r (y + r - b) ≤ L := by
    intro r hr
    exact hLrate b y r hb hr.1 (hr.2.trans htT) hy hyb
  have hhaz : hazard h f b y t ≤ L * (t - b) := by
    have hi := intervalIntegral.integral_mono_on hbt hint intervalIntegrable_const hrate
    simpa only [hazard, intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hi
  have hseed := divisionTimeReal_threshold P hb hy U ht
  have hsurvival : TransferProfile.survival h f b y t =
      Real.exp (-hazard h f b y t) := by
    simp [TransferProfile.survival, hbt]
  have hexp : Real.exp (-(L * (t - b))) ≤ 1 - (U : ℝ) := by
    rw [hseed, hsurvival]
    convert Real.exp_le_exp.mpr (neg_le_neg hhaz) using 1 <;> ring
  have hlog : -(L * (t - b)) ≤ Real.log (1 - (U : ℝ)) := by
    have := Real.log_le_log (Real.exp_pos (-(L * (t - b)))) hexp
    simpa only [Real.log_exp] using this
  unfold exponentialDuration
  apply (div_le_iff₀ hL).2
  nlinarith

/-- Up to a fixed horizon, every realized birth is bounded below by the corresponding birth in
the exponential-clock process. -/
lemma dominatingBirth_le_generalCells_birth (P : TransferProfile h f) {x T L : ℝ}
    (hx : 0 ≤ x) (hT0 : 0 ≤ T) (hT : T < h) (hL : 0 < L)
    (hLrate : ∀ b y r, 0 ≤ b → b ≤ r → r ≤ T → 0 ≤ y → y ≤ x + b →
      rate h f r (y + r - b) ≤ L)
    (ω : GeneralSeeds) (hω : ∀ u, (ω.1 (u, false) : ℝ) < 1) :
    ∀ u v, generalCells h f x ω u = some v → v.birth ≤ T →
      dominatingBirth L ω u ≤ v.birth := by
  intro u
  induction u with
  | nil =>
      intro v hv _
      simp only [generalCells, Option.some.injEq] at hv
      subst v
      simp [dominatingBirth]
  | cons i u ih =>
      intro w hw hwT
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
              subst w
              have hvdata := generalCells_valid P.h_pos hx f ω u v hp
              have htdata := hvdata.2.2.2 t hd
              have hyb := generalCells_birth_mass_le P.h_pos hx f ω u v hp
              have hparent := ih v hp (htdata.1.trans hwT)
              have hd' : divisionTimeReal h f v.birth v.mass (ω.1 (u, false)) = some t := by
                change divisionTimeGeneral h f v.birth v.mass (ω.1 (u, false)) = some t
                rw [← generalCells_division_eq ω u v hp]
                exact hd
              have hclock := exponentialDuration_le_divisionTimeReal P hx hT0 hT hL hLrate
                hvdata.1 hvdata.2.2.1 hyb (ω.1 (u, false)) (hω u) hd' hwT
              simp only [dominatingBirth]
              linarith

open ProbabilityTheory

/-- Fubini for the distribution function of a sum when the second summand has law `ν`. -/
lemma measureReal_add_le_eq_integral_cdf {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hX : Measurable X) (hY : Measurable Y)
    (hXY : IndepFun X Y μ) (hYlaw : μ.map Y = ν) (T : ℝ) :
    μ.real {ω | X ω + Y ω ≤ T} = ∫ x, cdf ν (T - x) ∂(μ.map X) := by
  let g : (ℝ × ℝ) → ℝ := Prod.fst + Prod.snd
  let S : Set (ℝ × ℝ) := {z | g z ≤ T}
  have hg : Measurable g := measurable_fst.add measurable_snd
  have hgc : Continuous g := continuous_fst.add continuous_snd
  have hS : MeasurableSet S := (isClosed_le hgc continuous_const).measurableSet
  have hpair : μ.map (fun ω => (X ω, Y ω)) = (μ.map X).prod ν := by
    rw [← hYlaw]
    exact hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  have hsum : Measurable (fun ω => X ω + Y ω) := hX.add hY
  have haddmap : μ.map (fun ω => X ω + Y ω) =
      ((μ.map X).prod ν).map g := by
    rw [← hpair]
    symm
    simpa only [Function.comp_def, g, Pi.add_apply] using
      (Measure.map_map (μ := μ) hg (hX.prodMk hY))
  change (μ ((fun ω => X ω + Y ω) ⁻¹' Iic T)).toReal = _
  have hrewrite : g ⁻¹' Iic T = S := rfl
  rw [← Measure.map_apply hsum measurableSet_Iic, haddmap,
    Measure.map_apply hg measurableSet_Iic, hrewrite, Measure.prod_apply hS]
  have hsection (x : ℝ) : Prod.mk x ⁻¹' S = Iic (T - x) := by
    ext y
    simp [S, g, le_sub_iff_add_le, add_comm]
  simp_rw [hsection, ← ofReal_cdf]
  exact (integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x => cdf_nonneg ν (T - x))
    (((monotone_cdf ν).measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)).symm

/-- The exponential CDF is at most `L` times the positive part of its argument. -/
lemma cdf_expMeasure_le_mul_max {L z : ℝ} (hL : 0 < L) :
    cdf (expMeasure L) z ≤ L * max z 0 := by
  rw [cdf_expMeasure_eq hL]
  by_cases hz : 0 ≤ z
  · simp only [hz, if_true, max_eq_left]
    nlinarith [Real.add_one_le_exp (-(L * z))]
  · simp [hz, max_eq_right (le_of_not_ge hz)]

/-- The real-valued transform `-log(1-U)/L` has the exponential law.  The endpoint `U=1`
is harmless and is separated explicitly in the CDF calculation. -/
lemma map_exponentialDuration {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (e : Ω → unitInterval)
    (he : Measurable e) (hmap : μ.map e = volume) {L : ℝ} (hL : 0 < L) :
    μ.map (fun z => exponentialDuration L (e z)) = expMeasure L := by
  letI : IsProbabilityMeasure (expMeasure L) := isProbabilityMeasure_expMeasure hL
  have hdur : Measurable (exponentialDuration L : unitInterval → ℝ) := by
    unfold exponentialDuration
    fun_prop
  have hmapdur : μ.map (fun z => exponentialDuration L (e z)) =
      (volume : Measure unitInterval).map (exponentialDuration L) := by
    rw [← hmap, Measure.map_map hdur he]
    rfl
  rw [hmapdur]
  refine Measure.ext_of_Iic _ _ (fun T => ?_)
  rw [Measure.map_apply hdur measurableSet_Iic, ← ofReal_cdf (expMeasure L) T,
    cdf_expMeasure_eq hL]
  by_cases hT : 0 ≤ T
  · let a : unitInterval := ⟨1 - Real.exp (-(L * T)),
      ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hL, hT])),
        by linarith [Real.exp_pos (-(L * T))]⟩⟩
    have ha1 : (a : ℝ) < 1 := by
      dsimp [a]
      linarith [Real.exp_pos (-(L * T))]
    have hdiff (U : unitInterval) (hU : (U : ℝ) ≠ 1) :
        exponentialDuration L U ≤ T ↔ (U : ℝ) ≤ (a : ℝ) := by
      have hU1 : (U : ℝ) < 1 := lt_of_le_of_ne U.2.2 hU
      have hpos : 0 < 1 - (U : ℝ) := sub_pos.mpr hU1
      constructor
      · intro ht
        unfold exponentialDuration at ht
        have ht' := (div_le_iff₀ hL).1 ht
        have hlog : -(L * T) ≤ Real.log (1 - (U : ℝ)) := by nlinarith
        have he := Real.exp_le_exp.mpr hlog
        rw [Real.exp_log hpos] at he
        dsimp [a]
        linarith
      · intro ha
        have ha' : Real.exp (-(L * T)) ≤ 1 - (U : ℝ) := by
          dsimp [a] at ha
          linarith
        have hlog := Real.log_le_log (Real.exp_pos (-(L * T))) ha'
        rw [Real.log_exp] at hlog
        unfold exponentialDuration
        apply (div_le_iff₀ hL).2
        nlinarith
    have hset : (exponentialDuration L) ⁻¹' Iic T = Iic a ∪ {1} := by
      ext U
      by_cases hU : U = 1
      · subst U
        simp [exponentialDuration, hT]
      · have hUne : (U : ℝ) ≠ 1 := by
          intro h
          apply hU
          exact Subtype.ext h
        simp only [mem_preimage, mem_Iic, mem_union, mem_singleton_iff, hU, or_false]
        exact hdiff U hUne
    have hdisj : Disjoint (Iic a) ({1} : Set unitInterval) := by
      simp only [Set.disjoint_left, mem_Iic, mem_singleton_iff]
      intro x hx rfl
      change (1 : ℝ) ≤ (a : ℝ) at hx
      linarith
    rw [hset, measure_union hdisj (measurableSet_singleton _), measure_singleton, add_zero,
      unitInterval.volume_Iic, if_pos hT]
  · have hset : (exponentialDuration L) ⁻¹' Iic T = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro U hU
      change exponentialDuration L U ≤ T at hU
      have hn := exponentialDuration_nonneg hL U
      linarith
    rw [hset, measure_empty, if_neg hT, ENNReal.ofReal_zero]

/-- One inductive step of the ordered-simplex estimate.  The sharp factorial comes from
integrating the induction hypothesis against the truncated remaining time. -/
lemma measureReal_add_exp_le_factorial {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {L T : ℝ}
    (q : ℕ) (hL : 0 < L) (hT : 0 ≤ T) (hX : Measurable X) (hY : Measurable Y)
    (hXY : IndepFun X Y μ) (hYlaw : μ.map Y = expMeasure L)
    (hXnn : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    (hind : ∀ t, 0 ≤ t → μ.real {ω | X ω ≤ t} ≤ (L * t) ^ q / Nat.factorial q) :
    μ.real {ω | X ω + Y ω ≤ T} ≤ (L * T) ^ (q + 1) / Nat.factorial (q + 1) := by
  letI : IsProbabilityMeasure (expMeasure L) := isProbabilityMeasure_expMeasure hL
  letI : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  let ν := μ.map X
  have hXnnν : ∀ᵐ x ∂ν, 0 ≤ x := by
    exact (ae_map_iff hX.aemeasurable measurableSet_Ici).2 hXnn
  have htailν (t : ℝ) : ν.real (Iic t) = μ.real {ω | X ω ≤ t} := by
    rw [measureReal_def, measureReal_def, Measure.map_apply hX measurableSet_Iic]
    rfl
  have hcdf_meas : Measurable (fun x => cdf (expMeasure L) (T - x)) :=
    (monotone_cdf (expMeasure L)).measurable.comp (measurable_const.sub measurable_id)
  have hcdf_int : Integrable (fun x => cdf (expMeasure L) (T - x)) ν := by
    apply (integrable_const (1 : ℝ)).mono' hcdf_meas.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg _ _)]
    exact cdf_le_one _ _
  have hgmeas : Measurable (fun x => max (T - x) 0) := by fun_prop
  have hgnn : 0 ≤ᵐ[ν] (fun x => max (T - x) 0) :=
    ae_of_all _ fun x => le_max_right _ _
  have hgbdd : (fun x => max (T - x) 0) ≤ᵐ[ν] (fun _ => T) := by
    filter_upwards [hXnnν] with x hx
    exact max_le (by linarith) hT
  have hgint : Integrable (fun x => max (T - x) 0) ν := by
    apply (integrable_const T).mono' hgmeas.aestronglyMeasurable
    filter_upwards [hgnn, hgbdd] with x hx hxT
    simpa [Real.norm_eq_abs, abs_of_nonneg hx] using hxT
  have hstep : ∫ x, cdf (expMeasure L) (T - x) ∂ν ≤
      L * ∫ x, max (T - x) 0 ∂ν := by
    rw [← integral_const_mul]
    exact integral_mono_ae hcdf_int (hgint.const_mul L)
      (ae_of_all _ fun x => cdf_expMeasure_le_mul_max hL)
  have htail (t : ℝ) (ht : 0 < t) : {x | t ≤ max (T - x) 0} = Iic (T - t) := by
    ext x
    constructor
    · intro hx
      change t ≤ max (T - x) 0 at hx
      have hx' := (le_max_iff.mp hx)
      simp only [mem_Iic]
      rcases hx' with hx' | hx'
      · linarith
      · linarith
    · intro hx
      change x ≤ T - t at hx
      have hx' : t ≤ T - x := by linarith
      exact hx'.trans (le_max_left _ _)
  have htrunc : ∫ x, max (T - x) 0 ∂ν =
      ∫ t in Ioc 0 T, ν.real (Iic (T - t)) := by
    rw [hgint.integral_eq_integral_Ioc_meas_le hgnn hgbdd]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [htail t ht.1]
  have hleftmeas : Measurable (fun t => ν.real (Iic (T - t))) := by
    simp_rw [← cdf_eq_real]
    exact (monotone_cdf ν).measurable.comp (measurable_const.sub measurable_id)
  have hleftint : IntegrableOn (fun t => ν.real (Iic (T - t))) (Ioc 0 T) volume := by
    apply (integrable_const (1 : ℝ)).mono' hleftmeas.aestronglyMeasurable
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hpcont : Continuous (fun t : ℝ => (L * (T - t)) ^ q / Nat.factorial q) := by fun_prop
  have hpint : IntegrableOn (fun t : ℝ => (L * (T - t)) ^ q / Nat.factorial q) (Ioc 0 T) volume :=
    (hpcont.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have htrunc_le : ∫ t in Ioc 0 T, ν.real (Iic (T - t)) ≤
      ∫ t in Ioc 0 T, (L * (T - t)) ^ q / Nat.factorial q := by
    apply setIntegral_mono_on hleftint hpint measurableSet_Ioc
    intro t ht
    rw [htailν]
    exact hind (T - t) (by linarith [ht.2])
  calc
    μ.real {ω | X ω + Y ω ≤ T} = ∫ x, cdf (expMeasure L) (T - x) ∂ν :=
      measureReal_add_le_eq_integral_cdf hX hY hXY hYlaw T
    _ ≤ L * ∫ x, max (T - x) 0 ∂ν := hstep
    _ = L * ∫ t in Ioc 0 T, ν.real (Iic (T - t)) := by rw [htrunc]
    _ ≤ L * ∫ t in Ioc 0 T, (L * (T - t)) ^ q / Nat.factorial q :=
      mul_le_mul_of_nonneg_left htrunc_le hL.le
    _ = (L * T) ^ (q + 1) / Nat.factorial (q + 1) := by
      rw [← intervalIntegral.integral_of_le hT]
      change L * (∫ t in 0..T, (fun u => (L * u) ^ q / Nat.factorial q) (T - t)) = _
      rw [intervalIntegral.integral_comp_sub_left
        (fun u : ℝ => (L * u) ^ q / Nat.factorial q) (a := 0) (b := T) T]
      simp only [sub_self, sub_zero]
      simp_rw [mul_pow]
      rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
        integral_pow]
      simp only [sub_zero, zero_pow (by omega : q + 1 ≠ 0), Nat.cast_add, Nat.cast_one]
      field_simp [Nat.factorial_ne_zero, Nat.factorial_succ]
      <;> simp [Nat.factorial_succ, Nat.cast_add, Nat.cast_one, Nat.add_comm]
      <;> ring

/-- Strict-ancestor lifetime seed indices used by a lineage before reaching `u`. -/
def ancestorSeeds : Word → Finset (Word × Bool)
  | [] => ∅
  | _ :: u => insert (u, false) (ancestorSeeds u)

lemma mem_ancestorSeeds_length {u v : Word} {b : Bool}
    (hv : (v, b) ∈ ancestorSeeds u) : v.length < u.length := by
  induction u with
  | nil => simp [ancestorSeeds] at hv
  | cons i u ih =>
      simp only [ancestorSeeds, Finset.mem_insert] at hv
      rcases hv with hv | hv
      · cases hv
        simp
      · exact (ih hv).trans (by simp)

lemma not_mem_ancestorSeeds (u : Word) : (u, false) ∉ ancestorSeeds u := by
  intro hu
  exact (Nat.lt_irrefl _ (mem_ancestorSeeds_length hu))

/-- The public lifetime coordinates are independent under the enlarged product law. -/
lemma iIndepFun_generalSeeds :
    iIndepFun (fun i (ω : GeneralSeeds) => ω.1 i) generalSeedMeasure := by
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => by fun_prop)).2
  calc
    generalSeedMeasure.map (fun ω i => ω.1 i) = seedMeasure := map_fst_generalSeedMeasure
    _ = Measure.infinitePi (fun i => generalSeedMeasure.map (fun ω => ω.1 i)) := by
      unfold seedMeasure
      congr 1
      funext i
      rw [generalSeedMeasure_map_eval]

lemma iIndepFun_exponentialDuration {L : ℝ} :
    iIndepFun (fun i (ω : GeneralSeeds) => exponentialDuration L (ω.1 i))
      generalSeedMeasure := by
  apply iIndepFun_generalSeeds.comp (fun _ => exponentialDuration L)
  intro i
  unfold exponentialDuration
  fun_prop

lemma dominatingBirth_eq_sum (L : ℝ) (ω : GeneralSeeds) (u : Word) :
    dominatingBirth L ω u =
      ∑ i ∈ ancestorSeeds u, exponentialDuration L (ω.1 i) := by
  induction u with
  | nil => simp [dominatingBirth, ancestorSeeds]
  | cons j u ih =>
      rw [dominatingBirth, ih, ancestorSeeds, Finset.sum_insert (not_mem_ancestorSeeds u)]
      exact add_comm _ _

lemma measurable_dominatingBirth (L : ℝ) (u : Word) :
    Measurable (fun ω => dominatingBirth L ω u) := by
  induction u with
  | nil => simp [dominatingBirth]
  | cons i u ih =>
      simp only [dominatingBirth]
      exact ih.add (by unfold exponentialDuration; fun_prop)

/-- `eq:tree-generation-bound` for one fixed ordered lineage: the probability that its
exponential dominating birth is at most `T` is bounded by `(L*T)^q/q!`. -/
lemma measureReal_dominatingBirth_le_factorial {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    (u : Word) :
    generalSeedMeasure.real {ω | dominatingBirth L ω u ≤ T} ≤
      (L * T) ^ u.length / Nat.factorial u.length := by
  induction u generalizing T with
  | nil => simp [dominatingBirth, hT]
  | cons i u ih =>
      have hXY : IndepFun (fun ω => dominatingBirth L ω u)
          (fun ω => exponentialDuration L (ω.1 (u, false))) generalSeedMeasure := by
        have h := iIndepFun_exponentialDuration (L := L) |>.indepFun_finsetSum_of_notMem
          (fun j => by unfold exponentialDuration; fun_prop) (not_mem_ancestorSeeds u)
        have heq : (fun ω => dominatingBirth L ω u) =
            ∑ j ∈ ancestorSeeds u, fun ω => exponentialDuration L (ω.1 j) := by
          funext ω
          rw [dominatingBirth_eq_sum]
          simp only [Finset.sum_apply]
        rw [heq]
        exact h
      have hYlaw : generalSeedMeasure.map
          (fun ω => exponentialDuration L (ω.1 (u, false))) = expMeasure L :=
        map_exponentialDuration generalSeedMeasure (fun ω => ω.1 (u, false)) (by fun_prop)
          (generalSeedMeasure_map_eval (u, false)) hL
      have hstep := measureReal_add_exp_le_factorial (μ := generalSeedMeasure)
        (X := fun ω => dominatingBirth L ω u)
        (Y := fun ω => exponentialDuration L (ω.1 (u, false)))
        u.length hL hT (measurable_dominatingBirth L u) (by unfold exponentialDuration; fun_prop)
        hXY hYlaw (ae_of_all _ fun ω => dominatingBirth_nonneg hL ω u) (fun t ht => by
          simpa using ih ht)
      simpa only [dominatingBirth, List.length_cons] using hstep

/-- The `2^q` binary labels of generation `q`. -/
def binaryWords : ℕ → List Word
  | 0 => [[]]
  | q + 1 => (binaryWords q).flatMap fun u => [0 :: u, 1 :: u]

lemma mem_binaryWords {q : ℕ} {u : Word} (hu : u ∈ binaryWords q) :
    u.length = q ∧ ∀ i ∈ u, i < 2 := by
  induction q generalizing u with
  | zero => simp [binaryWords] at hu; subst u; simp
  | succ q ih =>
      simp only [binaryWords, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
        or_false] at hu
      obtain ⟨v, hv, hu | hu⟩ := hu
      · subst u
        obtain ⟨hl, hb⟩ := ih hv
        exact ⟨by simp [hl], by simpa [List.forall_mem_cons] using hb⟩
      · subst u
        obtain ⟨hl, hb⟩ := ih hv
        exact ⟨by simp [hl], by simpa [List.forall_mem_cons] using hb⟩

lemma binaryWords_nodup (q : ℕ) : (binaryWords q).Nodup := by
  induction q with
  | zero => simp [binaryWords]
  | succ q ih =>
      rw [binaryWords, List.nodup_flatMap]
      refine ⟨fun u hu => by simp, ih.imp fun {v w} hne => ?_⟩
      simp only [Function.onFun, List.disjoint_left, List.mem_cons, List.not_mem_nil,
        or_false]
      intro x hx hy
      rcases hx with rfl | rfl <;> rcases hy with hy | hy <;> simp_all

lemma binaryWords_length (q : ℕ) : (binaryWords q).length = 2 ^ q := by
  induction q with
  | zero => rfl
  | succ q ih =>
      simp [binaryWords, List.length_flatMap, ih, Nat.pow_succ, Nat.mul_comm]

lemma measureReal_generalCells_birth_le_dominating (P : TransferProfile h f)
    {x T L : ℝ} (hx : 0 ≤ x) (hT0 : 0 ≤ T) (hT : T < h) (hL : 0 < L)
    (hLrate : ∀ b y r, 0 ≤ b → b ≤ r → r ≤ T → 0 ≤ y → y ≤ x + b →
      rate h f r (y + r - b) ≤ L) (u : Word) :
    generalSeedMeasure.real {ω | ∃ v, generalCells h f x ω u = some v ∧ v.birth ≤ T} ≤
      generalSeedMeasure.real {ω | dominatingBirth L ω u ≤ T} := by
  rw [measureReal_def, measureReal_def]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [ae_general_interior] with ω hω
  rintro ⟨v, hv, hvT⟩
  exact (dominatingBirth_le_generalCells_birth P hx hT0 hT hL hLrate ω
    (fun u => (hω u false).2) u v hv hvT).trans hvT

lemma mem_binaryWords_of_length {q : ℕ} {u : Word}
    (hu : u.length = q) (hb : ∀ i ∈ u, i < 2) : u ∈ binaryWords q := by
  induction q generalizing u with
  | zero => exact List.eq_nil_of_length_eq_zero hu ▸ by simp [binaryWords]
  | succ q ih =>
      have hulen : u.length = q + 1 := hu
      obtain ⟨i, v, rfl⟩ := List.exists_of_length_succ u hulen
      have hv : v.length = q := by simpa using hu
      have hbv : ∀ j ∈ v, j < 2 := fun j hj => hb j (by simp [hj])
      have hi : i < 2 := hb i (by simp)
      simp only [binaryWords, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨v, ih hv hbv, ?_⟩
      have hi' : i = 0 ∨ i = 1 := by omega
      rcases hi' with rfl | rfl <;> simp

lemma measureReal_dominating_generation_le {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T) (q : ℕ) :
    generalSeedMeasure.real {ω | ∃ u ∈ binaryWords q, dominatingBirth L ω u ≤ T} ≤
      (2 * L * T) ^ q / Nat.factorial q := by
  let E := {ω | ∃ u ∈ binaryWords q, dominatingBirth L ω u ≤ T}
  have hE : E = ⋃ u ∈ (binaryWords q).toFinset, {ω | dominatingBirth L ω u ≤ T} := by
    ext ω
    simp [E]
  rw [measureReal_def, ← ENNReal.toReal_ofReal (show 0 ≤ (2 * L * T) ^ q / Nat.factorial q by positivity)]
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  calc
    generalSeedMeasure E ≤ ∑ u ∈ (binaryWords q).toFinset,
        generalSeedMeasure {ω | dominatingBirth L ω u ≤ T} := by
      rw [hE]
      exact measure_biUnion_finset_le (binaryWords q).toFinset _
    _ ≤ ∑ _u ∈ (binaryWords q).toFinset,
        ENNReal.ofReal ((L * T) ^ q / Nat.factorial q) := by
      apply Finset.sum_le_sum
      intro u hu
      have hu' := List.mem_toFinset.mp hu
      rw [← ofReal_measureReal (measure_ne_top generalSeedMeasure _)]
      apply ENNReal.ofReal_le_ofReal
      have hlen := (mem_binaryWords hu').1
      rw [← hlen]
      exact measureReal_dominatingBirth_le_factorial hL hT u
    _ = ENNReal.ofReal ((2 * L * T) ^ q / Nat.factorial q) := by
      rw [Finset.sum_const, List.toFinset_card_of_nodup (binaryWords_nodup q),
        binaryWords_length, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul]
      · congr 1
        rw [mul_pow, mul_pow]
        push_cast
        ring
      · positivity

lemma dominatingBirth_drop_le {L : ℝ} (hL : 0 < L) (ω : GeneralSeeds)
    (u : Word) (k : ℕ) : dominatingBirth L ω (u.drop k) ≤ dominatingBirth L ω u := by
  induction u generalizing k with
  | nil => simp [dominatingBirth]
  | cons i u ih =>
      cases k with
      | zero => simp
      | succ k =>
          simp only [List.drop, ih]
          exact (ih k).trans (by
            simp only [dominatingBirth]
            exact le_add_of_nonneg_right (exponentialDuration_nonneg hL _))

lemma finite_dominating_generations {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T) :
    ∀ᵐ ω ∂generalSeedMeasure, {q | ∃ u ∈ binaryWords q, dominatingBirth L ω u ≤ T}.Finite := by
  let a : ℕ → ℝ := fun q => (2 * L * T) ^ q / Nat.factorial q
  have ha : Summable a := Real.summable_pow_div_factorial (2 * L * T)
  have hs : (∑' q, generalSeedMeasure
      {ω | ∃ u ∈ binaryWords q, dominatingBirth L ω u ≤ T}) < ∞ := by
    calc
      (∑' q, generalSeedMeasure
        {ω | ∃ u ∈ binaryWords q, dominatingBirth L ω u ≤ T}) ≤ ∑' q, ENNReal.ofReal (a q) := by
        apply ENNReal.tsum_le_tsum
        intro q
        rw [← ofReal_measureReal (measure_ne_top generalSeedMeasure _)]
        exact ENNReal.ofReal_le_ofReal (measureReal_dominating_generation_le hL hT q)
      _ = ENNReal.ofReal (∑' q, a q) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun q => by dsimp [a]; positivity) ha).symm
      _ = ENNReal.ofReal (Real.exp (2 * L * T)) := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      _ < ∞ := ENNReal.ofReal_lt_top
  exact ae_finite_setOfPred_mem hs.ne

lemma generalCells_some_binary {x : ℝ} (ω : GeneralSeeds) :
    ∀ u v, generalCells h f x ω u = some v → ∀ i ∈ u, i < 2 := by
  intro u
  induction u with
  | nil => simp
  | cons i u ih =>
      intro v hv j hj
      simp only [generalCells] at hv
      by_cases hi : 2 ≤ i
      · simp [hi] at hv
      cases hp : generalCells h f x ω u with
      | none => simp [hi, hp] at hv
      | some w =>
          cases hd : w.division with
          | none => simp [hi, hp, hd] at hv
          | some t =>
              have hb := ih w hp
              simp only [List.mem_cons] at hj
              rcases hj with rfl | hj
              · omega
              · exact hb j hj

/-- Finite-time nonexplosion for the general construction. -/
lemma ae_generalCells_finite_births (P : TransferProfile h f) {x T : ℝ}
    (hx : 0 ≤ x) (hT0 : 0 ≤ T) (hT : T < h) :
    ∀ᵐ ω ∂generalSeedMeasure, {u | ∃ v, generalCells h f x ω u = some v ∧ v.birth ≤ T}.Finite := by
  obtain ⟨L, hL, hLrate⟩ := exists_generalCell_rate_bound P hx hT0 hT
  let D : GeneralSeeds → Set Word := fun ω =>
    {u | (∀ i ∈ u, i < 2) ∧ dominatingBirth L ω u ≤ T}
  have hfinite_gen := finite_dominating_generations (L := L) (T := T) hL hT0
  filter_upwards [hfinite_gen, ae_general_interior] with ω hgen hω
  have hD : (D ω).Finite := by
    by_contra hinf
    have hall : ∀ q, ∃ u ∈ binaryWords q, dominatingBirth L ω u ≤ T := by
      intro q
      by_contra hn
      have hlt : ∀ u ∈ D ω, u.length < q := by
        intro u hu
        by_contra hlen
        have hqu : q ≤ u.length := by omega
        let v := u.drop (u.length - q)
        have hvlen : v.length = q := by
          simp only [v, List.length_drop]
          omega
        have hvb : ∀ i ∈ v, i < 2 := by
          intro i hi
          exact hu.1 i (List.mem_of_mem_drop hi)
        have hvbirth : dominatingBirth L ω v ≤ T :=
          (dominatingBirth_drop_le hL ω u (u.length - q)).trans hu.2
        exact hn ⟨v, mem_binaryWords_of_length hvlen hvb, hvbirth⟩
      have hsub : D ω ⊆ (fun l : List {i : ℕ // i < 2} => l.map Subtype.val) ''
          {l | l.length < q} := by
        intro u hu
        let l : List {i : ℕ // i < 2} := u.attach.map fun j => ⟨j.1, hu.1 j.1 j.2⟩
        have hl : l.map Subtype.val = u := by simp [l, List.map_map]
        refine ⟨l, ?_, hl⟩
        simpa [l] using hlt u hu
      exact hinf ((List.finite_length_lt {i : ℕ // i < 2} q).image
        (fun l => l.map Subtype.val) |>.subset hsub)
    have huniv : {q | ∃ u ∈ binaryWords q, dominatingBirth L ω u ≤ T} = Set.univ :=
      Set.eq_univ_of_forall hall
    rw [huniv] at hgen
    exact Set.infinite_univ hgen
  apply hD.subset
  intro u hu
  obtain ⟨v, hv, hvT⟩ := hu
  exact ⟨generalCells_some_binary ω u v hv,
    (dominatingBirth_le_generalCells_birth P hx hT0 hT hL hLrate ω
      (fun u => (hω u false).2) u v hv hvT).trans hvT⟩

/-- `eq:tree-generation-bound`, written as the finite sum of birth probabilities over all
binary labels.  This sum is precisely the expectation of the number of generation-`q` cells
born by `T`. -/
lemma generation_expectation_bound (P : TransferProfile h f) {x T L : ℝ} (q : ℕ)
    (hx : 0 ≤ x) (hT0 : 0 ≤ T) (hT : T < h) (hL : 0 < L)
    (hLrate : ∀ b y r, 0 ≤ b → b ≤ r → r ≤ T → 0 ≤ y → y ≤ x + b →
      rate h f r (y + r - b) ≤ L) :
    (∑ u ∈ (binaryWords q).toFinset,
      generalSeedMeasure.real {ω | ∃ v, generalCells h f x ω u = some v ∧ v.birth ≤ T}) ≤
      (2 * L * T) ^ q / Nat.factorial q := by
  calc
    _ ≤ ∑ u ∈ (binaryWords q).toFinset,
        generalSeedMeasure.real {ω | dominatingBirth L ω u ≤ T} := by
      apply Finset.sum_le_sum
      intro u hu
      exact measureReal_generalCells_birth_le_dominating P hx hT0 hT hL hLrate u
    _ ≤ ∑ u ∈ (binaryWords q).toFinset, (L * T) ^ q / Nat.factorial q := by
      apply Finset.sum_le_sum
      intro u hu
      have hu' : u ∈ binaryWords q := List.mem_toFinset.mp hu
      have hlen := (mem_binaryWords hu').1
      rw [← hlen]
      exact measureReal_dominatingBirth_le_factorial hL hT0 u
    _ = (2 * L * T) ^ q / Nat.factorial q := by
      rw [Finset.sum_const, List.toFinset_card_of_nodup (binaryWords_nodup q),
        binaryWords_length, nsmul_eq_mul]
      rw [mul_pow, mul_pow]
      field_simp [Nat.factorial_ne_zero]
      <;> push_cast <;> ring

/-- The event that a fixed generation label is born by `T` is contained in the explicit event
that its exponential lineage has been born by `T`. -/
lemma generalCells_birth_le_T_imp_dominatingBirth_le (P : TransferProfile h f) {x T L : ℝ}
    (hx : 0 ≤ x) (hT0 : 0 ≤ T) (hT : T < h) (hL : 0 < L)
    (hLrate : ∀ b y r, 0 ≤ b → b ≤ r → r ≤ T → 0 ≤ y → y ≤ x + b →
      rate h f r (y + r - b) ≤ L)
    (ω : GeneralSeeds) (hω : ∀ u, (ω.1 (u, false) : ℝ) < 1)
    {u : Word} {v : Cell} (hv : generalCells h f x ω u = some v) (hvT : v.birth ≤ T) :
    dominatingBirth L ω u ≤ T :=
  (dominatingBirth_le_generalCells_birth P hx hT0 hT hL hLrate ω hω u v hv hvT).trans hvT

/-! ### Reading the construction from restricted seed families -/

private local instance optionMeasurableSpace {α : Type*} [MeasurableSpace α] :
    MeasurableSpace (Option α) :=
  MeasurableSpace.comap (Equiv.optionEquivSumPUnit.{0, _} α) inferInstance

private lemma measurable_some {α : Type*} [MeasurableSpace α] :
    Measurable (some : α → Option α) :=
  measurable_comap_iff.mpr measurable_inl

private lemma measurable_optionElim {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {g : α → β} (hg : Measurable g) (d : β) :
    Measurable (fun a : Option α => a.elim d g) := by
  have he := (hg.sumElim (measurable_const : Measurable (fun _ : PUnit => d))).comp
    (comap_measurable (Equiv.optionEquivSumPUnit.{0, _} α))
  have hfun : (fun a : Option α => a.elim d g) =
      (Sum.elim g (fun _ : PUnit => d)) ∘ Equiv.optionEquivSumPUnit.{0, _} α := by
    funext a
    cases a <;> rfl
  rw [hfun]
  exact he

private def cellCoords (v : Cell) : ℝ × ℝ × Option ℝ := (v.birth, v.mass, v.division)

private local instance cellMeasurableSpace : MeasurableSpace Cell :=
  MeasurableSpace.comap cellCoords inferInstance

private lemma measurable_cellCoords : Measurable cellCoords := comap_measurable _

private lemma measurable_withTopOption : Measurable (withTopOption : WithTop ℝ → Option ℝ) :=
  WithTop.measurable_of_measurable_comp_coe measurable_some

private abbrev BirthSeedDomain := {p : (ℝ × ℝ) × unitInterval //
  0 ≤ p.1.1 ∧ p.1.1 < h ∧ 0 ≤ p.1.2}

set_option maxHeartbeats 400000 in
private lemma measurable_clockOnBirth (P : TransferProfile h f) :
    Measurable (fun p : BirthSeedDomain (h := h) =>
      divisionTimeGeneral h f p.1.1.1 p.1.1.2 p.1.2) := by
  let D : ℕ → Set ((ℝ × ℝ) × unitInterval) :=
    fun n => (Icc 0 h ×ˢ Icc 0 (n : ℝ)) ×ˢ univ
  have hcover : {p : (ℝ × ℝ) × unitInterval | 0 ≤ p.1.1 ∧ p.1.1 < h ∧ 0 ≤ p.1.2}
      ⊆ ⋃ n, D n := by
    intro p hp
    obtain ⟨n, hn⟩ := exists_nat_ge p.1.2
    exact mem_iUnion.mpr ⟨n, ⟨⟨⟨hp.1, hp.2.1.le⟩, ⟨hp.2.2, hn⟩⟩, mem_univ _⟩⟩
  let G (n : ℕ) (p : D n) := divisionTimeTop h f p.1.1.1 p.1.1.2 p.1.2
  have hG (n : ℕ) : Measurable (G n) :=
    (measurable_divisionTimeTop P (T := h) (R := (n : ℝ))).comp
      (measurable_subtype_coe.subtype_mk (h := fun p => p.2.1))
  have hm := measurable_iUnionLift (f := G) (fun _ _ _ _ _ => rfl) hcover
    (fun _ => (measurableSet_Icc.prod measurableSet_Icc).prod MeasurableSet.univ) hG
  have hfun : (fun p : BirthSeedDomain (h := h) =>
        divisionTimeGeneral h f p.1.1.1 p.1.1.2 p.1.2) =
      withTopOption ∘ (iUnionLift D G (fun _ _ _ _ _ => rfl) _ hcover) := by
    funext p
    exact (divisionTimeTop_eq_real P p.2.1 p.2.2.2 _).symm
  rw [hfun]
  exact measurable_withTopOption.comp hm

set_option maxHeartbeats 400000 in
private lemma measurable_splitOnBirth (P : TransferProfile h f) :
    Measurable (fun p : BirthSeedDomain (h := h) =>
      splitQuantile h f p.1.1.1 p.1.1.2 p.1.2) := by
  let T (n : ℕ) := h - 1 / ((n : ℝ) + 1)
  let D : ℕ → Set ((ℝ × ℝ) × unitInterval) :=
    fun n => (Icc 0 (T n) ×ˢ Ioc 0 (n : ℝ)) ×ˢ univ
  let E : Set (BirthSeedDomain (h := h)) := {p | 0 < p.1.1.2}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (by fun_prop)
  have hcover : {p : (ℝ × ℝ) × unitInterval |
      (0 ≤ p.1.1 ∧ p.1.1 < h ∧ 0 ≤ p.1.2) ∧ 0 < p.1.2} ⊆ ⋃ n, D n := by
    intro p hp
    obtain ⟨n, hn⟩ := exists_nat_ge (max p.1.2 (1 / (h - p.1.1)))
    have hpos : 0 < h - p.1.1 := sub_pos.mpr hp.1.2.1
    have hfrac : 1 / ((n : ℝ) + 1) ≤ h - p.1.1 := by
      have hn' := (le_max_right p.1.2 (1 / (h - p.1.1))).trans hn
      have hp' := (div_le_iff₀ hpos).mp hn'
      apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
      nlinarith
    exact mem_iUnion.mpr ⟨n, ⟨⟨⟨hp.1.1, by dsimp [T]; linarith⟩,
      ⟨hp.2, (le_max_left _ _).trans hn⟩⟩, mem_univ _⟩⟩
  let G (n : ℕ) (p : D n) := splitQuantile h f p.1.1.1 p.1.1.2 p.1.2
  have hG (n : ℕ) : Measurable (G n) :=
    (measurable_splitQuantile P (show T n < h from sub_lt_self _ (by positivity))
      (R := (n : ℝ))).comp (measurable_subtype_coe.subtype_mk (h := fun p => p.2.1))
  have hm := measurable_iUnionLift (f := G) (fun _ _ _ _ _ => rfl) hcover
    (fun _ => (measurableSet_Icc.prod measurableSet_Ioc).prod MeasurableSet.univ) hG
  apply measurable_of_measurable_union_cover E Eᶜ hE hE.compl (union_compl_self E).ge
  · let e (p : E) : {p : (ℝ × ℝ) × unitInterval |
        (0 ≤ p.1.1 ∧ p.1.1 < h ∧ 0 ≤ p.1.2) ∧ 0 < p.1.2} :=
      ⟨p.1.1, p.1.2, p.2⟩
    have he : Measurable e :=
      (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
    have hfun : (fun p : E => splitQuantile h f p.1.1.1.1 p.1.1.1.2 p.1.1.2) =
        (iUnionLift D G (fun _ _ _ _ _ => rfl) _ hcover) ∘ e := by
      funext p
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hcover (e p).2)
      simp only [Function.comp_apply, iUnionLift_of_mem (e p) hn, G, e]
    change Measurable (fun p : E => splitQuantile h f p.1.1.1.1 p.1.1.1.2 p.1.1.2)
    rw [hfun]
    exact hm.comp he
  · have hfun : (fun p : ↥(Eᶜ : Set (BirthSeedDomain (h := h))) => splitQuantile h f p.1.1.1.1 p.1.1.1.2 p.1.1.2) =
        fun _ => 0 := by
      funext p
      exact ite_eq_right (show ¬ 0 < p.1.1.1.2 from p.2)
    change Measurable (fun p : ↥(Eᶜ : Set (BirthSeedDomain (h := h))) => splitQuantile h f p.1.1.1.1 p.1.1.1.2 p.1.1.2)
    rw [hfun]
    exact measurable_const

private lemma measurable_clock (P : TransferProfile h f) {Ω : Type*} [MeasurableSpace Ω]
    {b y : Ω → ℝ} {U : Ω → unitInterval}
    (hb : Measurable b) (hy : Measurable y) (hU : Measurable U)
    (hp : ∀ ω, 0 ≤ b ω ∧ b ω < h ∧ 0 ≤ y ω) :
    Measurable (fun ω => divisionTimeGeneral h f (b ω) (y ω) (U ω)) :=
  (measurable_clockOnBirth P).comp (((hb.prodMk hy).prodMk hU).subtype_mk (h := hp))

private lemma measurable_split (P : TransferProfile h f) {Ω : Type*} [MeasurableSpace Ω]
    {t y : Ω → ℝ} {U : Ω → unitInterval}
    (ht : Measurable t) (hy : Measurable y) (hU : Measurable U)
    (hp : ∀ ω, 0 ≤ t ω ∧ t ω < h ∧ 0 ≤ y ω) :
    Measurable (fun ω => splitQuantile h f (t ω) (y ω) (U ω)) :=
  (measurable_splitOnBirth P).comp (((ht.prodMk hy).prodMk hU).subtype_mk (h := hp))

private lemma measurable_generalCells (P : TransferProfile h f) {x : ℝ} (hx : 0 ≤ x)
    {Ω : Type*} [MeasurableSpace Ω] {S : Ω → Seeds} (hS : Measurable S) (u : Word) :
    Measurable (fun ω => generalCells h f x (S ω, S ω) u) := by
  classical
  have hseed (i : Word × Bool) : Measurable (fun ω => S ω i) := (measurable_pi_apply i).comp hS
  induction u with
  | nil =>
    apply measurable_some.comp
    apply measurable_comap_iff.mpr
    exact (measurable_const (a := (0 : ℝ))).prodMk
      ((measurable_const (a := x)).prodMk
        (measurable_clock P measurable_const measurable_const (hseed ([], false))
          (fun _ => ⟨le_rfl, P.h_pos, hx⟩)))
  | cons i u ih =>
    by_cases hi : 2 ≤ i
    · simp [generalCells, hi]
    let c (ω : Ω) := generalCells h f x (S ω, S ω) u
    let d (ω : Ω) := (c ω).elim none Cell.division
    have hd : Measurable d :=
      (measurable_optionElim (measurable_snd.comp
        (measurable_snd.comp measurable_cellCoords)) none).comp ih
    let E : Set Ω := {ω | d ω ≠ none}
    have hE : MeasurableSet E := by
      apply MeasurableSet.compl
      have hn : MeasurableSet ({none} : Set (Option ℝ)) := by
        refine ⟨{Sum.inr PUnit.unit}, ?_, ?_⟩
        · rw [measurableSet_sum_iff]
          have hl : (Sum.inl : ℝ → ℝ ⊕ PUnit) ⁻¹' {Sum.inr PUnit.unit} = ∅ := by
            ext a
            simp
          rw [hl]
          simp
        · ext a
          cases a <;> simp
      exact hd hn
    let v (ω : E) := (c ω).elim ⟨0, 0, none⟩ id
    let t (ω : E) := (d ω).elim 0 id
    have hv : Measurable v :=
      ((measurable_optionElim measurable_id (⟨0, 0, none⟩ : Cell)).comp ih).comp
        measurable_subtype_coe
    have ht : Measurable t :=
      ((measurable_optionElim measurable_id (0 : ℝ)).comp hd).comp measurable_subtype_coe
    have hreal (ω : E) : c ω = some (v ω) ∧ (v ω).division = some (t ω) := by
      have hw := ω.2
      change d ω ≠ none at hw
      rcases hc : c ω with _ | w
      · simp [d, hc] at hw
      rcases hdiv : w.division with _ | r
      · simp [d, hc, hdiv] at hw
      · simp [v, t, d, hc, hdiv]
    let m (ω : E) := (v ω).mass + t ω - (v ω).birth
    have hm : Measurable m :=
      ((measurable_fst.comp (measurable_snd.comp (measurable_cellCoords.comp hv))).add ht).sub
        (measurable_fst.comp (measurable_cellCoords.comp hv))
    have htm (ω : E) : 0 ≤ t ω ∧ t ω < h ∧ 0 ≤ m ω := by
      have hv' := generalCells_valid P.h_pos hx f (S ω, S ω) u (v ω) (hreal ω).1
      obtain ⟨hle, hlt⟩ := hv'.2.2.2 _ (hreal ω).2
      exact ⟨hv'.1.trans hle, hlt, by dsimp [m]; linarith [hv'.2.2.1]⟩
    let z (ω : E) := splitQuantile h f (t ω) (m ω) (S ω (u, true))
    have hz : Measurable z := measurable_split P ht hm
      ((hseed (u, true)).comp measurable_subtype_coe) htm
    let y (ω : E) := if i = 0 then z ω else m ω - z ω
    have hy : Measurable y := by
      by_cases h0 : i = 0
      · simpa [y, h0] using hz
      · have hy' : y = fun ω => m ω - z ω := funext fun _ => ite_eq_right h0
        rw [hy']
        exact hm.sub hz
    have hy0 (ω : E) : 0 ≤ y ω := by
      have hmem := splitQuantile_mem_Icc h (t ω) (m ω) (S ω (u, true) : ℝ) f (htm ω).2.2
      by_cases h0 : i = 0
      · simpa [y, h0, z] using hmem.1
      · simpa [y, h0, z] using sub_nonneg.mpr hmem.2
    have hclock := measurable_clock P ht hy ((hseed (i :: u, false)).comp measurable_subtype_coe)
      (fun ω => ⟨(htm ω).1, (htm ω).2.1, hy0 ω⟩)
    apply measurable_of_measurable_union_cover E Eᶜ hE hE.compl (union_compl_self E).ge
    · have hcell : Measurable (fun ω : E => (⟨t ω, y ω,
          divisionTimeGeneral h f (t ω) (y ω) (S ω (i :: u, false))⟩ : Cell)) :=
        measurable_comap_iff.mpr (ht.prodMk (hy.prodMk hclock))
      have heq : (fun ω : E => generalCells h f x (S ω, S ω) (i :: u)) =
          fun ω => some ⟨t ω, y ω, divisionTimeGeneral h f (t ω) (y ω) (S ω (i :: u, false))⟩ := by
        funext ω
        simp [generalCells, hi, ← show c ω = generalCells h f x (S ω, S ω) u from rfl,
          (hreal ω).1, (hreal ω).2, y, z, m]
      change Measurable (fun ω : E => generalCells h f x (S ω, S ω) (i :: u))
      rw [heq]
      exact measurable_some.comp hcell
    · have heq : (fun ω : ↥(Eᶜ : Set Ω) => generalCells h f x (S ω, S ω) (i :: u)) = fun _ => none := by
        funext ω
        have hw : d ω = none := not_not.mp ω.2
        cases hc : c ω with
        | none =>
            simp [generalCells, hi, ← show c ω = generalCells h f x (S ω, S ω) u from rfl, hc]
        | some w =>
            have hdiv : w.division = none := by simpa [d, hc] using hw
            simp [generalCells, hi, ← show c ω = generalCells h f x (S ω, S ω) u from rfl, hc, hdiv]
      change Measurable (fun ω : ↥(Eᶜ : Set Ω) => generalCells h f x (S ω, S ω) (i :: u))
      rw [heq]
      exact measurable_const

/-- A cell is determined by the public coordinates on the suffixes of its label. -/
lemma generalCells_eq_of_suffix_seeds {x : ℝ} {ω ω' : GeneralSeeds} (u : Word)
    (hs : ∀ v, v <:+ u → ∀ j, ω.1 (v, j) = ω'.1 (v, j)) :
    generalCells h f x ω u = generalCells h f x ω' u := by
  induction u with
  | nil => rw [generalCells, generalCells, hs [] (List.suffix_refl _) false]
  | cons i u ih =>
      have hp := ih (fun v hv j => hs v (hv.trans (List.suffix_cons i u)) j)
      simp only [generalCells, hp, hs u (List.suffix_cons i u) true,
        hs (i :: u) (List.suffix_refl _) false]

/-- The birth time and mass of a label depend only on its strict ancestors' seeds. -/
lemma generalCells_birth_eq_of_ancestor_seeds {x : ℝ} {ω ω' : GeneralSeeds} (u : Word)
    (hs : ∀ v, v <:+ u → v ≠ u → ∀ j, ω.1 (v, j) = ω'.1 (v, j)) :
    (generalCells h f x ω u).map (fun v => (v.birth, v.mass)) =
      (generalCells h f x ω' u).map (fun v => (v.birth, v.mass)) := by
  cases u with
  | nil => rfl
  | cons i u =>
      have hp : ∀ v, v <:+ u → ∀ j, ω.1 (v, j) = ω'.1 (v, j) := by
        intro v hv j
        exact hs v (hv.trans (List.suffix_cons i u)) (by
          intro he
          have := hv.length_le
          simp [he] at this) j
      have he := generalCells_eq_of_suffix_seeds (h := h) (f := f) (x := x) u hp
      simp only [generalCells, he, hp u (List.suffix_refl _) true]
      split
      · rfl
      · cases hc : generalCells h f x ω' u with
        | none => rfl
        | some v => cases hd : v.division <;> simp [hd]

private def observedDivision (c : Option Cell) : Option ℝ := c.elim none Cell.division

private lemma measurable_observedDivision : Measurable observedDivision :=
  measurable_optionElim (measurable_snd.comp (measurable_snd.comp measurable_cellCoords)) none

private lemma generalCells_public_only {x : ℝ} (ω : GeneralSeeds) (u : Word) :
    generalCells h f x ω u = generalCells h f x (ω.1, ω.1) u :=
  generalCells_eq_of_suffix_seeds u (fun _ _ _ => rfl)

private lemma ae_generalCells_ne_seed_independent_time (P : TransferProfile h f)
    {x : ℝ} (hx : 0 ≤ x) (u : Word) (D : Seeds → Option ℝ)
    (hmD : Measurable D)
    (hD : ∀ s s' : Seeds, (∀ i, i ≠ (u, false) → s i = s' i) → D s = D s') :
    ∀ᵐ ω ∂generalSeedMeasure, ∀ v t, generalCells h f x ω u = some v →
      D ω.1 = some t → v.division ≠ some t := by
  classical
  let i := (u, false)
  let A := ({i} : Set (Word × Bool))ᶜ
  let H := A → unitInterval
  let getH (ω : GeneralSeeds) : H := fun j => ω.1 j
  let getU (ω : GeneralSeeds) : unitInterval := ω.1 i
  let ν := generalSeedMeasure.map getH
  have hmH : Measurable getH := measurable_pi_iff.mpr fun j =>
    (measurable_pi_apply j.1).comp measurable_fst
  have hmU : Measurable getU := (measurable_pi_apply i).comp measurable_fst
  let : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  have hind : IndepFun getH getU generalSeedMeasure := by
    have h := iIndepFun_generalSeeds.indepFun_set A {i}
      (by simp [A]) (fun j => (measurable_pi_apply j).comp measurable_fst)
    exact h.comp measurable_id (measurable_pi_apply ⟨i, mem_singleton i⟩)
  have hmap : generalSeedMeasure.map (fun ω => (getH ω, getU ω)) =
      ν.prod (volume : Measure unitInterval) := by
    rw [hind.map_prod_eq_prod_map_map hmH.aemeasurable hmU.aemeasurable,
      generalSeedMeasure_map_eval i]
  let join (a : H) (U : unitInterval) : Seeds := fun j =>
    if hj : j = i then U else a ⟨j, hj⟩
  have hmjoin : Measurable (fun p : H × unitInterval => join p.1 p.2) := by
    apply measurable_pi_iff.mpr
    intro j
    by_cases hj : j = i
    · simpa [join, hj] using (measurable_snd : Measurable (Prod.snd : H × unitInterval → _))
    · have hπ : Measurable (fun p : H × unitInterval => p.1 (⟨j, hj⟩ : A)) :=
        (measurable_pi_apply _).comp measurable_fst
      simpa [join, hj] using hπ
  let c (p : H × unitInterval) := generalCells h f x (join p.1 p.2, join p.1 p.2) u
  let d (p : H × unitInterval) := D (join p.1 p.2)
  let toTop (a : Option ℝ) : WithTop ℝ := a.elim ⊤ fun z => z
  have hmTop : Measurable toTop := measurable_optionElim WithTop.measurable_coe _
  have hdc : Measurable (fun p => toTop (observedDivision (c p))) :=
    hmTop.comp (measurable_observedDivision.comp (measurable_generalCells P hx hmjoin u))
  have hdd : Measurable (fun p => toTop (d p)) := hmTop.comp (hmD.comp hmjoin)
  let good (p : H × unitInterval) :=
    toTop (observedDivision (c p)) ≠ toTop (d p) ∨ toTop (d p) = ⊤
  have hgood : MeasurableSet {p | good p} :=
    (measurableSet_eq_fun hdc hdd).compl.union (measurableSet_eq_fun hdd measurable_const)
  have hprod : ∀ᵐ p ∂ν.prod (volume : Measure unitInterval), good p := by
    apply (Measure.ae_prod_iff_ae_ae hgood).2
    filter_upwards [] with a
    have he (U : unitInterval) (j : Word × Bool) (hj : j ≠ i) :
        join a U j = join a 0 j := by simp [join, hj]
    have hbirth (U : unitInterval) :
        (c (a, U)).map (fun v => (v.birth, v.mass)) =
          (c (a, 0)).map (fun v => (v.birth, v.mass)) := by
      apply generalCells_birth_eq_of_ancestor_seeds
      intro v _ hv j
      exact he U (v, j) (fun heq => hv (congrArg Prod.fst heq))
    have hd (U : unitInterval) : d (a, U) = d (a, 0) := hD _ _ (he U)
    cases ht : d (a, 0) with
    | none =>
        filter_upwards [] with U
        exact Or.inr (by simp [hd U, ht, toTop])
    | some t =>
        cases hv : c (a, 0) with
        | none =>
            filter_upwards [] with U
            have hc : c (a, U) = none := by
              have hb := hbirth U
              cases hc : c (a, U) <;> simp_all
            exact Or.inl (by simp [hc, hd U, ht, observedDivision, toTop])
        | some v =>
            have hvalid := generalCells_valid P.h_pos hx f (join a 0, join a 0) u v hv
            filter_upwards [ae_divisionTimeReal_ne_of_map P hvalid.1 hvalid.2.2.1
              volume id measurable_id Measure.map_id (t := t)] with U hU
            apply Or.inl
            intro hbad
            cases hw : c (a, U) with
            | none => simp [hw, hd U, ht, observedDivision, toTop] at hbad
            | some w =>
                have hb := hbirth U
                simp only [hw, hv, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
                have hclock := generalCells_division_eq
                  (h := h) (f := f) (join a U, join a U) u w hw
                have hwdiv : w.division = some t := by
                  cases hwdiv : w.division with
                  | none =>
                      simp [hw, hd U, ht, observedDivision, toTop, hwdiv] at hbad
                  | some r =>
                      simpa [hw, hd U, ht, observedDivision, toTop, hwdiv] using hbad
                apply hU
                rw [← hwdiv, hclock, hb.1, hb.2]
                simp [join, i, divisionTimeGeneral]
  have hae : ∀ᵐ ω ∂generalSeedMeasure, good (getH ω, getU ω) := by
    rw [← hmap] at hprod
    exact (ae_map_iff (hmH.prodMk hmU).aemeasurable hgood).mp hprod
  filter_upwards [hae] with ω hω
  intro v t hv ht hvt
  have hj : join (getH ω) (getU ω) = ω.1 := by
    funext j
    by_cases he : j = i
    · simp [join, getU, he]
    · simp [join, getH, he]
  simp [good, c, d, hj, ← generalCells_public_only ω u, hv, ht, hvt,
    observedDivision, toTop] at hω

/-- Almost surely no realized cell divides at the prescribed time, simultaneously over labels. -/
lemma ae_generalCells_division_ne (P : TransferProfile h f) {x : ℝ} (hx : 0 ≤ x) (T : ℝ) :
    ∀ᵐ ω ∂generalSeedMeasure, ∀ u v, generalCells h f x ω u = some v →
      v.division ≠ some T := by
  apply ae_all_iff.mpr
  intro u
  filter_upwards [ae_generalCells_ne_seed_independent_time P hx u (fun _ => some T)
    measurable_const (fun _ _ _ => rfl)] with ω hω
  exact fun v hv => hω v T hv rfl

/-- Almost surely incomparable realized cells have distinct finite division times. -/
lemma ae_generalCells_incomparable_divisions_ne (P : TransferProfile h f) {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ ω ∂generalSeedMeasure, ∀ u w : Word, ¬ u <:+ w → ¬ w <:+ u →
      ∀ v z t, generalCells h f x ω u = some v → generalCells h f x ω w = some z →
        z.division = some t → v.division ≠ some t := by
  apply ae_all_iff.mpr
  intro u
  apply ae_all_iff.mpr
  intro w
  by_cases huw : u <:+ w
  · exact ae_of_all _ fun _ h _ => (h huw).elim
  let D (s : Seeds) := observedDivision (generalCells h f x (s, s) w)
  have hD : Measurable D :=
    measurable_observedDivision.comp (measurable_generalCells P hx measurable_id w)
  have hinv : ∀ s s' : Seeds, (∀ i, i ≠ (u, false) → s i = s' i) → D s = D s' := by
    intro s s' hs
    unfold D
    congr 1
    apply generalCells_eq_of_suffix_seeds
    intro j hj b
    exact hs (j, b) (fun he => by
      have hj' : j = u := congrArg Prod.fst he
      exact huw (hj' ▸ hj))
  filter_upwards [ae_generalCells_ne_seed_independent_time P hx u D hD hinv] with ω hω
  intro _ _ v z t hv hz ht
  apply hω v t hv
  change observedDivision (generalCells h f x (ω.1, ω.1) w) = some t
  rw [← generalCells_public_only ω w, hz]
  exact ht

/-- The expected total number of cells born by `T`, counting every generation. -/
lemma total_cell_expectation_bound (P : TransferProfile h f) {x T L : ℝ}
    (hx : 0 ≤ x) (hT0 : 0 ≤ T) (hT : T < h) (hL : 0 < L)
    (hLrate : ∀ b y r, 0 ≤ b → b ≤ r → r ≤ T → 0 ≤ y → y ≤ x + b →
      rate h f r (y + r - b) ≤ L) :
    (∫⁻ ω, (∑' q : ℕ, ∑ u ∈ (binaryWords q).toFinset,
      ({ω' | ∃ v, generalCells h f x ω' u = some v ∧ v.birth ≤ T} : Set GeneralSeeds).indicator
        (fun _ => (1 : ℝ≥0∞)) ω) ∂generalSeedMeasure) ≤ ENNReal.ofReal (Real.exp (2 * L * T)) := by
  classical
  let E (u : Word) : Set GeneralSeeds :=
    {ω | ∃ v, generalCells h f x ω u = some v ∧ v.birth ≤ T}
  have hm (u : Word) : MeasurableSet (E u) := by
    let B : Option Cell → Prop := fun c => c.elim False (fun v => v.birth ≤ T)
    have hB : Measurable B := measurable_optionElim
      (measurableSet_setOfPred.mp (measurableSet_le
        (measurable_fst.comp measurable_cellCoords) measurable_const)) False
    have hmeasB := hB.comp (measurable_generalCells P hx (S := (Prod.fst : GeneralSeeds → Seeds)) measurable_fst u)
    have hE : E u = {ω : GeneralSeeds | B (generalCells h f x (ω.1, ω.1) u)} := by
      ext ω
      rw [show ω ∈ E u ↔ ∃ v, generalCells h f x ω u = some v ∧ v.birth ≤ T from Iff.rfl]
      rw [generalCells_public_only ω u]
      cases hc : generalCells h f x (ω.1, ω.1) u <;> simp [B, hc]
    exact hE ▸ hmeasB.setOf
  change (∫⁻ ω, (∑' q : ℕ, ∑ u ∈ (binaryWords q).toFinset,
      (E u).indicator (fun _ => (1 : ℝ≥0∞)) ω) ∂generalSeedMeasure) ≤ _
  have hmeas u : Measurable ((E u).indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator (hm u)
  rw [lintegral_tsum (fun q => (Finset.measurable_sum _ fun u _ => hmeas u).aemeasurable)]
  simp_rw [lintegral_finsetSum _ (fun u _ => hmeas u), lintegral_indicator_const (hm _), one_mul]
  let a (q : ℕ) := (2 * L * T) ^ q / Nat.factorial q
  have ha : Summable a := Real.summable_pow_div_factorial (2 * L * T)
  calc
    _ ≤ ∑' q, ENNReal.ofReal (a q) := by
      apply ENNReal.tsum_le_tsum
      intro q
      have he : (∑ u ∈ (binaryWords q).toFinset, generalSeedMeasure (E u)) =
          ENNReal.ofReal (∑ u ∈ (binaryWords q).toFinset, generalSeedMeasure.real (E u)) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)]
        simp only [ofReal_measureReal (measure_ne_top _ _)]
      rw [he]
      exact ENNReal.ofReal_le_ofReal (generation_expectation_bound P q hx hT0 hT hL hLrate)
    _ = ENNReal.ofReal (∑' q, a q) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun q => by dsimp [a]; positivity) ha).symm
    _ = ENNReal.ofReal (Real.exp (2 * L * T)) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- Public seed coordinates from strictly earlier generations. -/
abbrev EarlierSeeds (q : ℕ) := {i : Word × Bool // i.1.length < q} → unitInterval

/-- The binary labels of generation `q`. -/
abbrev GenerationLabel (q : ℕ) := {u : Word // u ∈ binaryWords q}

/-- The lifetime and split seeds of each label of a generation. -/
abbrev GenerationSeeds (q : ℕ) := GenerationLabel q → Bool → unitInterval

/-- Restrict the public uniforms to the generations strictly before `q`. -/
def earlierSeeds (q : ℕ) (ω : GeneralSeeds) : EarlierSeeds q := fun i => ω.1 i

/-- Restrict the public uniforms to the binary labels of generation `q`. -/
def generationSeeds (q : ℕ) (ω : GeneralSeeds) : GenerationSeeds q :=
  fun u j => ω.1 (u, j)

/-- The joint product law of a generation's lifetime and split uniforms. -/
def generationSeedMeasure (q : ℕ) : Measure (GenerationSeeds q) :=
  Measure.infinitePi fun _ => Measure.infinitePi fun _ => (volume : Measure unitInterval)

instance (q : ℕ) : IsProbabilityMeasure (generationSeedMeasure q) := by
  unfold generationSeedMeasure
  infer_instance

lemma measurable_earlierSeeds (q : ℕ) : Measurable (earlierSeeds q) := by
  unfold earlierSeeds
  fun_prop

lemma measurable_generationSeeds (q : ℕ) : Measurable (generationSeeds q) := by
  unfold generationSeeds
  fun_prop

/-- Each generation receives independent uniform seed pairs. -/
lemma map_generationSeeds (q : ℕ) :
    generalSeedMeasure.map (generationSeeds q) = generationSeedMeasure q := by
  let Index := Sigma (fun _ : GenerationLabel q => Bool)
  let g (i : Index) : Word × Bool := (i.1, i.2)
  have hg : Function.Injective g := by
    intro a b hab
    obtain ⟨a, j⟩ := a
    obtain ⟨b, k⟩ := b
    obtain ⟨hab', hjk⟩ := Prod.mk.inj hab
    have he : a = b := Subtype.ext hab'
    subst b
    change j = k at hjk
    subst k
    rfl
  have hm (i : Index) : Measurable (fun ω : GeneralSeeds => ω.1 (g i)) :=
    (measurable_pi_apply (g i)).comp measurable_fst
  have h := (iIndepFun_generalSeeds.precomp hg).map_fun_eq_infinitePi_map hm
  simp_rw [generalSeedMeasure_map_eval] at h
  let e := MeasurableEquiv.piCurry (fun (_ : GenerationLabel q) (_ : Bool) => unitInterval)
  calc
    _ = (generalSeedMeasure.map (fun ω i => ω.1 (g i))).map e := by
      rw [Measure.map_map e.measurable (measurable_pi_iff.mpr hm)]
      rfl
    _ = _ := by
      rw [h]
      exact Measure.infinitePi_map_piCurry
        (fun (_ : GenerationLabel q) (_ : Bool) => (volume : Measure unitInterval))

/-- Earlier seeds and the entire current generation's uniforms have a product joint law. -/
lemma map_earlierSeeds_generationSeeds (q : ℕ) :
    generalSeedMeasure.map (fun ω => (earlierSeeds q ω, generationSeeds q ω)) =
      (generalSeedMeasure.map (earlierSeeds q)).prod (generationSeedMeasure q) := by
  let A : Set (Word × Bool) := {i | i.1.length < q}
  let B : Set (Word × Bool) := {i | i.1.length = q}
  have hd : Disjoint A B := Set.disjoint_left.mpr (by intro i hi hj; exact (Nat.ne_of_lt hi) hj)
  have hind := iIndepFun_generalSeeds.indepFun_set A B hd
    (fun j => (measurable_pi_apply j).comp measurable_fst)
  let get (s : B → unitInterval) : GenerationSeeds q :=
    fun u j => s ⟨(u, j), (mem_binaryWords u.2).1⟩
  have hm : Measurable get := by
    apply measurable_pi_iff.mpr
    intro u
    exact measurable_pi_iff.mpr fun j => measurable_pi_apply (⟨(u, j), (mem_binaryWords u.2).1⟩ : B)
  have hind' : IndepFun (earlierSeeds q) (generationSeeds q) generalSeedMeasure :=
    hind.comp measurable_id hm
  rw [hind'.map_prod_eq_prod_map_map (measurable_earlierSeeds q).aemeasurable
    (measurable_generationSeeds q).aemeasurable, map_generationSeeds]

/-- Fill unused coordinates with zero to read cells from the earlier seed block. -/
def extendEarlierSeeds {q : ℕ} (s : EarlierSeeds q) : Seeds := fun i =>
  if hi : i.1.length < q then s ⟨i, hi⟩ else 0

lemma measurable_extendEarlierSeeds (q : ℕ) :
    Measurable (extendEarlierSeeds (q := q)) := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases hi : i.1.length < q
  · simpa [extendEarlierSeeds, hi] using (measurable_pi_apply (⟨i, hi⟩ :
      {i : Word × Bool // i.1.length < q}))
  · simp [extendEarlierSeeds, hi]

/-- Every earlier cell is a function of the earlier seed block. -/
lemma generalCells_eq_of_earlierSeeds {x : ℝ} (ω : GeneralSeeds) {q : ℕ} {u : Word}
    (hu : u.length < q) :
    generalCells h f x ω u =
      generalCells h f x (extendEarlierSeeds (earlierSeeds q ω), ω.2) u := by
  apply generalCells_eq_of_suffix_seeds
  intro v hv j
  simp [extendEarlierSeeds, earlierSeeds, hv.length_le.trans_lt hu]

/-- The current generation's birth data are a function of the earlier seed block. -/
lemma generalCells_birth_eq_of_earlierSeeds {x : ℝ} (ω : GeneralSeeds) {q : ℕ} {u : Word}
    (hu : u.length ≤ q) :
    (generalCells h f x ω u).map (fun v => (v.birth, v.mass)) =
      (generalCells h f x (extendEarlierSeeds (earlierSeeds q ω), ω.2) u).map
        (fun v => (v.birth, v.mass)) := by
  apply generalCells_birth_eq_of_ancestor_seeds
  intro v hv hne j
  have hlt : v.length < q :=
    (lt_of_le_of_ne hv.length_le (fun hlen => hne (hv.eq_of_length hlen))).trans_le hu
  simp [extendEarlierSeeds, earlierSeeds, hlt]

/-- A division by the truncation time, or the cemetery point when no such event occurs. -/
abbrev ReducedCellEvent := (ℝ × ℝ) ⊕ PUnit.{1}

/-- The observable division and first-daughter mass of a cell, censored at `T`. -/
def cellReducedEvent (h : ℝ) (f : ℝ → ℝ → ℝ) (T : ℝ)
    (c : Option Cell) (V : unitInterval) : ReducedCellEvent :=
  c.elim (.inr PUnit.unit) fun v =>
    v.division.elim (.inr PUnit.unit) fun t =>
      if t ≤ T then .inl (t, splitQuantile h f t (v.mass + t - v.birth) V)
      else .inr PUnit.unit

/-- Recompute a cell's division from the current lifetime seed and its fixed birth data. -/
def revisedCellClock (h : ℝ) (f : ℝ → ℝ → ℝ) (c : Option Cell) (U : unitInterval) :
    Option Cell :=
  c.map fun v => {v with division := divisionTimeGeneral h f v.birth v.mass U}

private lemma measurable_revisedCellClock (P : TransferProfile h f)
    {Ω : Type*} [MeasurableSpace Ω] {c : Ω → Option Cell} {U : Ω → unitInterval}
    (hc : Measurable c) (hU : Measurable U)
    (hv : ∀ ω v, c ω = some v → ValidCell h v) :
    Measurable (fun ω => revisedCellClock h f (c ω) (U ω)) := by
  let B : Option Cell → Prop := fun c => c.elim False (fun _ => True)
  have hB : Measurable B := measurable_optionElim measurable_const False
  let A : Set Ω := {ω | B (c ω)}
  have hA : MeasurableSet A := (hB.comp hc).setOf
  let v (ω : A) := (c ω).elim ⟨0, 0, none⟩ id
  have hm : Measurable (fun ω : A => cellCoords (v ω)) := measurable_cellCoords.comp
    (((measurable_optionElim measurable_id (⟨0, 0, none⟩ : Cell)).comp hc).comp
      measurable_subtype_coe)
  have he (ω : A) : c ω = some (v ω) := by
    have hw := ω.2
    change B (c ω) at hw
    cases h : c ω <;> simp_all [B, v]
  have hb : Measurable (fun ω : A => (v ω).birth) := measurable_fst.comp hm
  have hy : Measurable (fun ω : A => (v ω).mass) := measurable_fst.comp (measurable_snd.comp hm)
  have hd := measurable_clock P hb hy (hU.comp measurable_subtype_coe) (fun ω =>
    let h := hv ω (v ω) (he ω)
    ⟨h.1, h.2.1, h.2.2.1⟩)
  apply measurable_of_measurable_union_cover A Aᶜ hA hA.compl (union_compl_self A).ge
  · have hmeas : Measurable (fun ω : A =>
        ({v ω with division := divisionTimeGeneral h f (v ω).birth (v ω).mass (U ω)} : Cell)) :=
      measurable_comap_iff.mpr (hb.prodMk (hy.prodMk hd))
    have hfun : (fun ω : A => revisedCellClock h f (c ω) (U ω)) =
        (fun ω => some {v ω with division := divisionTimeGeneral h f (v ω).birth (v ω).mass (U ω)}) := by
      funext ω
      simp [revisedCellClock, he ω]
    change Measurable (fun ω : A => revisedCellClock h f (c ω) (U ω))
    rw [hfun]
    exact measurable_some.comp hmeas
  · have hfun : (fun ω : ↥(Aᶜ : Set Ω) => revisedCellClock h f (c ω) (U ω)) = fun _ => none := by
      funext ω
      have hw := ω.2
      change ¬ B (c ω) at hw
      cases h : c ω <;> simp_all [revisedCellClock, B]
    change Measurable (fun ω : ↥(Aᶜ : Set Ω) => revisedCellClock h f (c ω) (U ω))
    rw [hfun]
    exact measurable_const

private lemma revisedCellClock_valid
    {c : Option Cell} (U : unitInterval) (hc : ∀ v, c = some v → ValidCell h v) :
    ∀ v, revisedCellClock h f c U = some v → ValidCell h v := by
  intro v hv
  cases he : c with
  | none => simp [revisedCellClock, he] at hv
  | some w =>
      have hw := hc w he
      simp [revisedCellClock, he] at hv
      subst v
      exact ⟨hw.1, hw.2.1, hw.2.2.1, fun t ht => divisionTimeReal_bounds U ht⟩

private lemma measurable_cellReducedEvent (P : TransferProfile h f) (T : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {c : Ω → Option Cell} {V : Ω → unitInterval}
    (hc : Measurable c) (hV : Measurable V)
    (hvalid : ∀ ω v, c ω = some v → ValidCell h v) :
    Measurable (fun ω => cellReducedEvent h f T (c ω) (V ω)) := by
  let d (ω : Ω) := observedDivision (c ω)
  have hd : Measurable d := measurable_observedDivision.comp hc
  let B : Option ℝ → Prop := fun t => t.elim False (fun t => t ≤ T)
  have hB : Measurable B := measurable_optionElim
    (measurableSet_setOfPred.mp (measurableSet_le measurable_id measurable_const)) False
  let A : Set Ω := {ω | B (d ω)}
  have hA : MeasurableSet A := (hB.comp hd).setOf
  let v (ω : A) := (c ω).elim ⟨0, 0, none⟩ id
  let t (ω : A) := (d ω).elim 0 id
  have hm : Measurable (fun ω : A => cellCoords (v ω)) := measurable_cellCoords.comp
    (((measurable_optionElim measurable_id (⟨0, 0, none⟩ : Cell)).comp hc).comp
      measurable_subtype_coe)
  have ht : Measurable t :=
    (((measurable_optionElim measurable_id (0 : ℝ)).comp hd).comp measurable_subtype_coe)
  have he (ω : A) : c ω = some (v ω) ∧ (v ω).division = some (t ω) ∧ t ω ≤ T := by
    have hw := ω.2
    change B (d ω) at hw
    cases h : c ω with
    | none => simp [d, observedDivision, B, h] at hw
    | some w => cases hdiv : w.division <;> simp_all [d, observedDivision, B, v, t]
  let m (ω : A) := (v ω).mass + t ω - (v ω).birth
  have hmm : Measurable m := ((measurable_fst.comp (measurable_snd.comp hm)).add ht).sub
    (measurable_fst.comp hm)
  have hsplit := measurable_split P ht hmm (hV.comp measurable_subtype_coe) (fun ω => by
    have hv := hvalid ω (v ω) (he ω).1
    obtain ⟨hle, hlt⟩ := hv.2.2.2 _ (he ω).2.1
    exact ⟨hv.1.trans hle, hlt, by dsimp [m]; linarith [hv.2.2.1]⟩)
  apply measurable_of_measurable_union_cover A Aᶜ hA hA.compl (union_compl_self A).ge
  · have hfun : (fun ω : A => cellReducedEvent h f T (c ω) (V ω)) =
        fun ω => Sum.inl (t ω, splitQuantile h f (t ω) (m ω) (V ω)) := by
      funext ω
      simp [cellReducedEvent, (he ω).1, (he ω).2.1, (he ω).2.2, m]
    change Measurable (fun ω : A => cellReducedEvent h f T (c ω) (V ω))
    rw [hfun]
    exact measurable_inl.comp (ht.prodMk hsplit)
  · have hfun : (fun ω : ↥(Aᶜ : Set Ω) => cellReducedEvent h f T (c ω) (V ω)) =
        fun _ => Sum.inr PUnit.unit := by
      funext ω
      have hw := ω.2
      change ¬ B (d ω) at hw
      cases h : c ω with
      | none => simp [cellReducedEvent]
      | some w =>
          cases he : w.division <;>
            simp_all [cellReducedEvent, B, d, observedDivision]
    change Measurable (fun ω : ↥(Aᶜ : Set Ω) => cellReducedEvent h f T (c ω) (V ω))
    rw [hfun]
    exact measurable_const

/-- The event function used after fixing the earlier seed block. -/
def generationEventFromSeeds (h : ℝ) (f : ℝ → ℝ → ℝ) (x T : ℝ) {q : ℕ}
    (a : EarlierSeeds q) (u : GenerationLabel q) (seeds : Bool → unitInterval) : ReducedCellEvent :=
  let s := extendEarlierSeeds a
  let c := generalCells h f x (s, s) u
  cellReducedEvent h f T (revisedCellClock h f c (seeds false)) (seeds true)

private lemma measurable_generationEventFromSeeds (P : TransferProfile h f)
    {x : ℝ} (hx : 0 ≤ x) (T : ℝ) {q : ℕ} (u : GenerationLabel q) :
    Measurable (fun p : EarlierSeeds q × (Bool → unitInterval) =>
      generationEventFromSeeds h f x T p.1 u p.2) := by
  let s (p : EarlierSeeds q × (Bool → unitInterval)) := extendEarlierSeeds p.1
  let c (p : EarlierSeeds q × (Bool → unitInterval)) := generalCells h f x (s p, s p) u
  have hc : Measurable c := measurable_generalCells P hx
    ((measurable_extendEarlierSeeds q).comp measurable_fst) u
  have hv p : ∀ v, c p = some v → ValidCell h v :=
    generalCells_valid P.h_pos hx f (s p, s p) u
  exact measurable_cellReducedEvent P T
    (measurable_revisedCellClock P hc ((measurable_pi_apply false).comp measurable_snd) hv)
    ((measurable_pi_apply true).comp measurable_snd) (fun p => revisedCellClock_valid (f := f) _ (hv p))

private lemma revisedCellClock_eq_generalCells {x : ℝ} (ω : GeneralSeeds)
    {q : ℕ} (u : GenerationLabel q) :
    revisedCellClock h f
      (generalCells h f x (extendEarlierSeeds (earlierSeeds q ω),
        extendEarlierSeeds (earlierSeeds q ω)) u) (ω.1 (u, false)) = generalCells h f x ω u := by
  let s := extendEarlierSeeds (earlierSeeds q ω)
  have he := generalCells_birth_eq_of_earlierSeeds (h := h) (f := f) (x := x) ω
    (mem_binaryWords u.2).1.le
  rw [generalCells_public_only (extendEarlierSeeds (earlierSeeds q ω), ω.2) u] at he
  change (generalCells h f x ω u).map (fun v => (v.birth, v.mass)) =
    (generalCells h f x (s, s) u).map (fun v => (v.birth, v.mass)) at he
  change revisedCellClock h f (generalCells h f x (s, s) u) _ = _
  cases h₁ : generalCells h f x ω u with
  | none =>
      cases h₂ : generalCells h f x (s, s) u <;> simp_all [revisedCellClock]
  | some v =>
      cases h₂ : generalCells h f x (s, s) u with
      | none => simp [h₁, h₂] at he
      | some w =>
          simp only [h₁, h₂, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
          have hd := generalCells_division_eq ω u v h₁
          cases v
          cases w
          simp_all [revisedCellClock]

/-- Given the earlier seed block, the current events have the product of their individual
seed pushforwards. Integrating this product recovers the joint law with the earlier block. -/
lemma generation_conditional_independence (P : TransferProfile h f) {x : ℝ}
    (hx : 0 ≤ x) (T : ℝ) (q : ℕ)
    {E : Set (EarlierSeeds q × (GenerationLabel q → ReducedCellEvent))} (hE : MeasurableSet E) :
    (generalSeedMeasure.map (fun ω =>
      (earlierSeeds q ω, fun u : GenerationLabel q =>
        cellReducedEvent h f T (generalCells h f x ω u) (ω.1 (u, true))))) E =
      ∫⁻ a, (Measure.infinitePi fun u : GenerationLabel q =>
          (Measure.infinitePi fun _ : Bool => (volume : Measure unitInterval)).map
            (generationEventFromSeeds h f x T a u)) (Prod.mk a ⁻¹' E)
        ∂(generalSeedMeasure.map (earlierSeeds q)) := by
  let F (p : EarlierSeeds q × GenerationSeeds q) :=
    (p.1, fun u => generationEventFromSeeds h f x T p.1 u (p.2 u))
  have hF : Measurable F := measurable_fst.prodMk (measurable_pi_iff.mpr fun u =>
    (measurable_generationEventFromSeeds P hx T u).comp
      (measurable_fst.prodMk ((measurable_pi_apply u).comp measurable_snd)))
  have hobs : (fun ω =>
      (earlierSeeds q ω, fun u : GenerationLabel q =>
        cellReducedEvent h f T (generalCells h f x ω u) (ω.1 (u, true)))) =
      F ∘ (fun ω => (earlierSeeds q ω, generationSeeds q ω)) := by
    funext ω
    congr 1
    funext u
    simp [generationEventFromSeeds, generationSeeds, revisedCellClock_eq_generalCells ω u]
  rw [hobs, ← Measure.map_map hF ((measurable_earlierSeeds q).prodMk
    (measurable_generationSeeds q)), map_earlierSeeds_generationSeeds, Measure.map_apply hF hE,
    Measure.prod_apply (hF hE)]
  apply lintegral_congr
  intro a
  have hm (u : GenerationLabel q) : Measurable (generationEventFromSeeds h f x T a u) :=
    (measurable_generationEventFromSeeds P hx T u).comp (measurable_const.prodMk measurable_id)
  let G (s : GenerationSeeds q) := fun u => generationEventFromSeeds h f x T a u (s u)
  have hG : Measurable G := measurable_pi_iff.mpr fun u => (hm u).comp (measurable_pi_apply u)
  have hmapG : (generationSeedMeasure q).map G =
      Measure.infinitePi (fun u : GenerationLabel q =>
        (Measure.infinitePi fun _ : Bool => (volume : Measure unitInterval)).map
          (generationEventFromSeeds h f x T a u)) :=
    Measure.infinitePi_map_pi _ hm
  rw [← hmapG, Measure.map_apply hG (measurable_prodMk_left hE)]
  rfl

/-! ### Continuity of the truncated event density -/

/-- Birth times and masses on a compact range below the terminal horizon. -/
abbrev TruncatedBirthData (T R : ℝ) := ↥(Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) R)

/-- The continuous part of the reduced event law, in division time and first daughter mass. -/
def reducedEventDensity (h : ℝ) (f : ℝ → ℝ → ℝ) (T : ℝ) (a p : ℝ × ℝ) : ℝ :=
  if a.1 < p.1 ∧ p.1 ≤ T ∧ 0 < p.2 ∧ p.2 < a.2 + p.1 - a.1 then
    TransferProfile.survival h f a.1 a.2 p.1 * theta h f p.1 p.2 (a.2 + p.1 - a.1)
  else 0

/-- A fixed finite reference measure containing the supports of all reduced densities on
the indicated birth-data range. -/
def reducedEventReference (T R : ℝ) : Measure (ℝ × ℝ) :=
  ((volume : Measure ℝ).prod volume).restrict (Icc 0 T ×ˢ Icc 0 (R + T))

instance (T R : ℝ) : IsFiniteMeasure (reducedEventReference T R) :=
  isFiniteMeasure_restrict.2 (by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc]))

private lemma reducedEventDensity_extension (P : TransferProfile h f) {T R : ℝ} (hT : T < h) :
    ∃ F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ, Continuous F ∧
      ∀ (a : TruncatedBirthData T R) (p : ℝ × ℝ),
        reducedEventDensity h f T a p =
          if a.1.1 < p.1 ∧ p.1 ≤ T ∧ 0 < p.2 ∧ p.2 < a.1.2 + p.1 - a.1.1 then
            F (a, p) else 0 := by
  have hclosed : IsClosed (hazardDomain T R) := by
    have he : hazardDomain T R = ((Icc 0 T ×ˢ Icc 0 R) ×ˢ Icc 0 T) ∩
        {p : (ℝ × ℝ) × ℝ | p.1.1 ≤ p.2} := by
      ext p
      simp only [hazardDomain, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_Icc]
      tauto
    rw [he]
    exact ((isClosed_Icc.prod isClosed_Icc).prod isClosed_Icc).inter
      (isClosed_le (by fun_prop) (by fun_prop))
  obtain ⟨S, hS, hSeq⟩ :=
    exists_continuous_extension hclosed (survival_continuousOn P hT (R := R))
  obtain ⟨Q, hQ, hQeq⟩ := exists_continuous_extension (isCompact_triangle T (R + T)).isClosed
    (theta_continuousOn_triangle P hT (R + T))
  refine ⟨fun w => S (w.1, w.2.1) * Q (w.2.1, w.2.2, w.1.2 + w.2.1 - w.1.1), ?_, ?_⟩
  · exact (hS.comp (by fun_prop)).mul (hQ.comp (by fun_prop))
  intro a p
  unfold reducedEventDensity
  split
  · rename_i hp
    have hb := a.2.1
    have hy := a.2.2
    have ht : 0 ≤ p.1 := hb.1.trans hp.1.le
    have hs : (a.1, p.1) ∈ hazardDomain T R :=
      ⟨hb, hy, ⟨ht, hp.2.1⟩, hp.1.le⟩
    have hq : (p.1, p.2, a.1.2 + p.1 - a.1.1) ∈ triangle T (R + T) :=
      ⟨⟨ht, hp.2.1⟩, ⟨hp.2.2.1.le, by linarith [hp.2.2.2, hy.2, hp.2.1, hb.1]⟩,
        ⟨by linarith [hp.2.2.1, hp.2.2.2], by linarith [hy.2, hp.2.1, hb.1]⟩,
        hp.2.2.2.le⟩
    have heS : S (a.1, p.1) = TransferProfile.survival h f a.1.1 a.1.2 p.1 := by
      simpa only [ite_eq_left hp.1.le] using hSeq hs
    have heQ : Q (p.1, p.2, a.1.2 + p.1 - a.1.1) =
        theta h f p.1 p.2 (a.1.2 + p.1 - a.1.1) := hQeq hq
    exact (congrArg₂ (· * ·) heS heQ).symm
  · rfl

private lemma reducedEventDensity_regular (P : TransferProfile h f) {T R : ℝ} (hT : T < h) :
    (∀ a : TruncatedBirthData T R, Measurable (reducedEventDensity h f T a)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ a : TruncatedBirthData T R,
        ∀ᵐ p ∂reducedEventReference T R, ‖reducedEventDensity h f T a p‖ ≤ C) ∧
      (∀ a : TruncatedBirthData T R, ∀ᵐ p ∂reducedEventReference T R,
        ContinuousAt (fun a' : TruncatedBirthData T R => reducedEventDensity h f T a' p) a) := by
  obtain ⟨F, hF, hEq⟩ := reducedEventDensity_extension P (R := R) hT
  constructor
  · intro a
    have heq : reducedEventDensity h f T a = fun p =>
        if a.1.1 < p.1 ∧ p.1 ≤ T ∧ 0 < p.2 ∧ p.2 < a.1.2 + p.1 - a.1.1 then
          F (a, p) else 0 := funext (hEq a)
    rw [heq]
    apply Measurable.ite
    · have hf : Measurable (Prod.fst : ℝ × ℝ → ℝ) := measurable_fst
      have hg : Measurable (Prod.snd : ℝ × ℝ → ℝ) := measurable_snd
      have hy : Measurable (fun p : ℝ × ℝ => a.1.2 + p.1 - a.1.1) :=
        (measurable_const.add hf).sub measurable_const
      exact (measurableSet_lt measurable_const hf).inter
        ((measurableSet_le hf measurable_const).inter
          ((measurableSet_lt measurable_const hg).inter (measurableSet_lt hg hy)))
    · exact (hF.comp (by fun_prop)).measurable
    · exact measurable_const
  constructor
  · let K := (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) R) ×ˢ (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) (R + T))
    have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod
      (isCompact_Icc.prod isCompact_Icc)
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun a => ?_⟩
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ).prod volume)
      (measurableSet_Icc.prod measurableSet_Icc) (s := Icc 0 T ×ˢ Icc 0 (R + T))] with p hp
    rw [hEq a p]
    split
    · exact (hC (a.1, p) ⟨a.2, hp⟩).trans (le_max_left _ _)
    · simp
  · intro a
    let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
    have htime : ∀ᵐ p ∂μ, p.1 ≠ a.1.1 := by
      apply measure_eq_zero_iff_ae_notMem.mp
      have he : {p : ℝ × ℝ | p.1 = a.1.1} = {a.1.1} ×ˢ (univ : Set ℝ) := by
        ext p
        simp
      change μ {p : ℝ × ℝ | p.1 = a.1.1} = 0
      rw [he]
      simp [μ, Measure.prod_prod]
    have hmass : ∀ᵐ p ∂μ, p.2 ≠ a.1.2 + p.1 - a.1.1 := by
      apply measure_eq_zero_iff_ae_notMem.mp
      let K : Set (ℝ × ℝ) := {p | p.2 = a.1.2 + p.1 - a.1.1}
      have hK : MeasurableSet K := measurableSet_eq_fun (by fun_prop) (by fun_prop)
      change μ K = 0
      rw [Measure.prod_apply hK]
      have hsec (r : ℝ) : Prod.mk r ⁻¹' K = {a.1.2 + r - a.1.1} := rfl
      simp_rw [hsec, measure_singleton, lintegral_zero]
    filter_upwards [ae_restrict_of_ae htime, ae_restrict_of_ae hmass] with p ht hm
    have hb : Tendsto (fun a' : TruncatedBirthData T R => a'.1.1) (𝓝 a) (𝓝 a.1.1) :=
      (show Continuous (fun a' : TruncatedBirthData T R => a'.1.1) by fun_prop).tendsto a
    have hy : Tendsto (fun a' : TruncatedBirthData T R => a'.1.2 + p.1 - a'.1.1)
        (𝓝 a) (𝓝 (a.1.2 + p.1 - a.1.1)) :=
      (show Continuous (fun a' : TruncatedBirthData T R => a'.1.2 + p.1 - a'.1.1)
        by fun_prop).tendsto a
    by_cases hp : a.1.1 < p.1 ∧ p.1 ≤ T ∧ 0 < p.2 ∧ p.2 < a.1.2 + p.1 - a.1.1
    · have he : (fun a' : TruncatedBirthData T R => reducedEventDensity h f T a' p)
          =ᶠ[𝓝 a] (fun a' => F (a', p)) := by
        filter_upwards [hb.eventually_lt_const hp.1, hy.eventually_const_lt hp.2.2.2] with a' hb' hy'
        exact (hEq a' p).trans (ite_eq_left ⟨hb', hp.2.1, hp.2.2.1, hy'⟩)
      change Tendsto _ _ (𝓝 (reducedEventDensity h f T a p))
      rw [hEq, ite_eq_left hp]
      have hcont : Continuous (fun a' : TruncatedBirthData T R => F (a', p)) :=
        hF.comp (by fun_prop)
      exact (hcont.tendsto a).congr' he.symm
    · have he : (fun a' : TruncatedBirthData T R => reducedEventDensity h f T a' p)
          =ᶠ[𝓝 a] (fun _ => 0) := by
        by_cases hbt : a.1.1 < p.1
        · by_cases hTm : p.1 ≤ T ∧ 0 < p.2
          · have hlt : a.1.2 + p.1 - a.1.1 < p.2 :=
              lt_of_le_of_ne (le_of_not_gt fun h => hp ⟨hbt, hTm.1, hTm.2, h⟩) hm.symm
            filter_upwards [hy.eventually_lt_const hlt] with a' ha'
            exact (hEq a' p).trans (ite_eq_right fun h => (not_lt_of_gt ha') h.2.2.2)
          · exact Eventually.of_forall (fun a' =>
              (hEq a' p).trans (ite_eq_right fun h => hTm ⟨h.2.1, h.2.2.1⟩))
        · have hlt : p.1 < a.1.1 := lt_of_le_of_ne (le_of_not_gt hbt) ht
          filter_upwards [hb.eventually_const_lt hlt] with a' ha'
          exact (hEq a' p).trans (ite_eq_right fun h => (not_lt_of_gt ha') h.1)
      change Tendsto _ _ (𝓝 (reducedEventDensity h f T a p))
      rw [hEq, ite_eq_right hp]
      exact tendsto_const_nhds.congr' he.symm

/-- The `L¹` difference of reduced densities tends to zero at every birth datum, including
zero mass and birth at the truncation time. -/
lemma tendsto_reducedEventDensity_l1 (P : TransferProfile h f) {T R : ℝ} (hT : T < h)
    (a : TruncatedBirthData T R) :
    Tendsto (fun a' : TruncatedBirthData T R =>
      ∫ p, |reducedEventDensity h f T a' p - reducedEventDensity h f T a p|
        ∂reducedEventReference T R) (𝓝 a) (𝓝 0) := by
  obtain ⟨hm, ⟨C, _, hC⟩, hpt⟩ := reducedEventDensity_regular P hT (R := R)
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := reducedEventReference T R) (l := 𝓝 a)
    (F := fun a' p => |reducedEventDensity h f T a' p - reducedEventDensity h f T a p|)
    (f := fun _ => (0 : ℝ)) (fun _ => C + C)
    (Eventually.of_forall fun a' => by
      have hmeas : Measurable (fun p => ‖reducedEventDensity h f T a' p -
          reducedEventDensity h f T a p‖) := ((hm a').sub (hm a)).norm
      simpa only [Real.norm_eq_abs] using hmeas.aestronglyMeasurable)
    (Eventually.of_forall fun a' => by
      filter_upwards [hC a', hC a] with p hp' hp
      simpa only [Real.norm_eq_abs, abs_abs] using
        (norm_sub_le (reducedEventDensity h f T a' p) (reducedEventDensity h f T a p)).trans
          (add_le_add hp' hp))
    (integrable_const _) (by
      filter_upwards [hpt a] with p hp
      have hzero : Tendsto (fun _ : TruncatedBirthData T R => reducedEventDensity h f T a p)
          (𝓝 a) (𝓝 (reducedEventDensity h f T a p)) := tendsto_const_nhds
      simpa only [sub_self, abs_zero] using (hp.tendsto.sub hzero).abs)
  simpa using h

/-- The cemetery atom is continuous in the birth data of a cell. -/
lemma continuous_truncatedSurvival (P : TransferProfile h f) {T R : ℝ} (hT : T < h) :
    Continuous (fun a : TruncatedBirthData T R => TransferProfile.survival h f a.1.1 a.1.2 T) := by
  have hm : MapsTo (fun a : TruncatedBirthData T R => (a.1, T)) univ (hazardDomain T R) := by
    intro a _
    exact ⟨a.2.1, a.2.2, ⟨a.2.1.1.trans a.2.1.2, le_rfl⟩, a.2.1.2⟩
  have hc : Continuous (fun a : TruncatedBirthData T R =>
      if a.1.1 ≤ T then TransferProfile.survival h f a.1.1 a.1.2 T else 1) :=
    continuousOn_univ.mp ((survival_continuousOn P hT (R := R)).comp (by fun_prop) hm)
  have he : ∀ a : TruncatedBirthData T R, a.1.1 ≤ T := fun a => a.2.1.2
  simpa only [he, ite_true] using hc

/-- The atom and density together give the total-variation modulus on reduced events. -/
lemma tendsto_reducedEvent_tv_modulus (P : TransferProfile h f) {T R : ℝ} (hT : T < h)
    (a : TruncatedBirthData T R) :
    Tendsto (fun a' : TruncatedBirthData T R =>
      |TransferProfile.survival h f a'.1.1 a'.1.2 T - TransferProfile.survival h f a.1.1 a.1.2 T| +
        ∫ p, |reducedEventDensity h f T a' p - reducedEventDensity h f T a p|
          ∂reducedEventReference T R) (𝓝 a) (𝓝 0) := by
  have hc : Tendsto (fun _ : TruncatedBirthData T R => TransferProfile.survival h f a.1.1 a.1.2 T)
      (𝓝 a) (𝓝 (TransferProfile.survival h f a.1.1 a.1.2 T)) := tendsto_const_nhds
  have ha := (((continuous_truncatedSurvival P hT).tendsto a).sub hc).abs
  simpa only [sub_self, abs_zero, zero_add] using ha.add (tendsto_reducedEventDensity_l1 P hT a)

/-- Weak continuity of the atom-plus-density formula in full event coordinates. The scalar
`g₀` is the test function's value at the cemetery point. -/
lemma continuous_fullEvent_testIntegral (P : TransferProfile h f) {T R : ℝ} (hT : T < h)
    (g₀ : ℝ) {g : ℝ × ℝ × ℝ → ℝ} (hg : Continuous g) {B : ℝ}
    (hgB : ∀ w, ‖g w‖ ≤ B) :
    Continuous (fun a : TruncatedBirthData T R =>
      TransferProfile.survival h f a.1.1 a.1.2 T * g₀ +
        ∫ p, reducedEventDensity h f T a p * g (p.1, p.2, a.1.2 + p.1 - a.1.1 - p.2)
          ∂reducedEventReference T R) := by
  apply ((continuous_truncatedSurvival P hT).mul continuous_const).add
  apply continuous_iff_continuousAt.mpr
  intro a
  obtain ⟨hm, ⟨C, hC0, hC⟩, hpt⟩ := reducedEventDensity_regular P hT (R := R)
  have hgparam (a' : TruncatedBirthData T R) : Continuous (fun p : ℝ × ℝ =>
      g (p.1, p.2, a'.1.2 + p.1 - a'.1.1 - p.2)) := hg.comp (by fun_prop)
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C * B)
  · exact Eventually.of_forall fun a' =>
      ((hm a').mul (hgparam a').measurable).aestronglyMeasurable
  · exact Eventually.of_forall fun a' => by
      filter_upwards [hC a'] with p hp
      rw [norm_mul]
      exact mul_le_mul hp (hgB _) (norm_nonneg _) hC0
  · exact integrable_const _
  · filter_upwards [hpt a] with p hp
    exact hp.tendsto.mul ((hg.comp (by fun_prop : Continuous
      (fun a' : TruncatedBirthData T R => (p.1, p.2, a'.1.2 + p.1 - a'.1.1 - p.2)))).tendsto a)

/-! ### Distribution functions of the inverse transforms -/

/-- The inverse hazard has crossed its level by `T` exactly when its seed is below the
cumulative division probability by `T`. -/
lemma divisionTimeReal_le_iff (P : TransferProfile h f) {b y T : ℝ}
    (hb : 0 ≤ b) (hy : 0 ≤ y) (hbT : b < T) (hT : T < h) (U : unitInterval) :
    (∃ t, divisionTimeReal h f b y U = some t ∧ t ≤ T) ↔
      (U : ℝ) ≤ 1 - TransferProfile.survival h f b y T := by
  classical
  constructor
  · rintro ⟨t, ht, htT⟩
    rw [divisionTimeReal_threshold P hb hy U ht]
    rcases htT.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (one_sub_survival_strict P hb hbT.le hT hy
        (divisionTimeReal_bounds U ht).1 hlt le_rfl).le
  · intro hU
    let H := divisionHits h f b y U
    have hmem : T ∈ H := ⟨hbT, hT, hU⟩
    have hH : H.Nonempty := ⟨T, hmem⟩
    have hbelow : BddBelow H := ⟨b, fun _ ht => ht.1.le⟩
    refine ⟨sInf H, ?_, csInf_le hbelow hmem⟩
    change (if H.Nonempty then some (sInf H) else none) = _
    rw [ite_eq_left hH]

/-- At an interior daughter mass, the inverse-CDF split is below the mass exactly when the
uniform seed is below the split CDF there. -/
lemma splitQuantile_le_iff (P : TransferProfile h f) {τ y z : ℝ}
    (hτ : 0 ≤ τ) (hτh : τ < h) (hz : 0 ≤ z) (hzy : z < y) (U : unitInterval) :
    splitQuantile h f τ y U ≤ z ↔ (U : ℝ) ≤ splitCDF h f τ y z := by
  have hy := hz.trans_lt hzy
  let F : ℚ → ℝ := fun q =>
    if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ y ∧ (U : ℝ) ≤ splitCDF h f τ y q then (q : ℝ) else y
  have hlo (q : ℚ) : 0 ≤ F q := by
    unfold F
    split_ifs with hp
    · exact hp.1
    · exact hy.le
  have hbdd : BddBelow (range F) := ⟨0, by rintro _ ⟨q, rfl⟩; exact hlo q⟩
  have hc := splitCDF_continuousOn P hτ le_rfl hτh hy
  have hm := (splitCDF_strictMonoOn P hτ le_rfl hτh hy).monotoneOn
  have hmem : z ∈ Icc 0 y := ⟨hz, hzy.le⟩
  rw [splitQuantile, ite_eq_left hy]
  change (⨅ q, F q) ≤ z ↔ _
  constructor
  · intro hq
    by_contra! hU
    have he := (hc z hmem).tendsto.eventually_lt_const hU
    have hsub : Ioo z y ⊆ Icc 0 y := fun _ hr => ⟨hz.trans hr.1.le, hr.2.le⟩
    have hi : ∀ᶠ r in 𝓝[Ioo z y] z, splitCDF h f τ y r < (U : ℝ) :=
      he.filter_mono (nhdsWithin_mono _ hsub)
    have : NeBot (𝓝[Ioo z y] z) := by
      apply mem_closure_iff_nhdsWithin_neBot.mp
      rw [closure_Ioo hzy.ne]
      exact ⟨le_rfl, hzy.le⟩
    obtain ⟨r, hr, hrU⟩ := (eventually_mem_nhdsWithin.and hi).exists
    have hrle : r ≤ ⨅ q, F q := by
      apply le_ciInf
      intro q
      unfold F
      split_ifs with hhit
      · by_contra! hqr
        exact (not_le_of_gt hrU) (hhit.2.2.trans
          (hm ⟨hhit.1, hhit.2.1⟩ ⟨hz.trans hr.1.le, hr.2.le⟩ hqr.le))
      · exact hr.2.le
    exact (not_le_of_gt hr.1) (hrle.trans hq)
  · intro hU
    by_contra! hq
    obtain ⟨q, hqz, hqmin⟩ := exists_rat_btwn (lt_min hzy hq)
    have hqy := hqmin.trans_le (min_le_left _ _)
    have hqF : F q = (q : ℝ) := ite_eq_left
      ⟨hz.trans hqz.le, hqy.le, hU.trans (hm hmem ⟨hz.trans hqz.le, hqy.le⟩ hqz.le)⟩
    have hle := ciInf_le hbdd q
    rw [hqF] at hle
    exact (not_le_of_gt (hqmin.trans_le (min_le_right _ _))) hle

/-- Integrating the lifetime density between birth and a finite time gives the lost survival
mass. This identity includes the degenerate interval at birth. -/
lemma integral_survival_mul_rate (P : TransferProfile h f) {b y T : ℝ}
    (hb : 0 ≤ b) (hy : 0 ≤ y) (hbT : b ≤ T) (hT : T < h) :
    (∫ t in b..T, TransferProfile.survival h f b y t * rate h f t (y + t - b)) =
      1 - TransferProfile.survival h f b y T := by
  let r (t : ℝ) := rate h f t (y + t - b)
  have hc : ContinuousOn r (Icc b T) :=
    lineRate_continuousOn P hb hbT hT hy (R := y + T - b) le_rfl
  obtain ⟨R, hR, he⟩ := exists_continuous_extension isClosed_Icc hc
  let H (t : ℝ) := ∫ s in b..t, R s
  let S (t : ℝ) := Real.exp (-H t)
  have hd (t : ℝ) : HasDerivAt H (R t) t :=
    intervalIntegral.integral_hasDerivAt_right (hR.intervalIntegrable _ _)
      hR.aestronglyMeasurable.stronglyMeasurableAtFilter hR.continuousAt
  have hS (t : ℝ) : HasDerivAt (fun t => 1 - S t) (S t * R t) t := by
    convert ((hd t).neg.exp.const_sub 1) using 1
    simp only [S, Pi.neg_apply]
    ring
  have hSeq (t : ℝ) (ht : t ∈ Icc b T) : S t = TransferProfile.survival h f b y t := by
    rw [TransferProfile.survival, ite_eq_left ht.1]
    have heq : H t = hazard h f b y t := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      exact he ⟨hs.1, hs.2.trans ht.2⟩
    simp only [S, heq]
  have hSc : Continuous S := continuous_iff_continuousAt.mpr
    (fun t => (hd t).continuousAt.neg.rexp)
  calc
    _ = ∫ t in b..T, S t * R t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hbT] at ht
      exact congrArg₂ (· * ·) (hSeq t ht).symm (he ht).symm
    _ = (1 - S T) - (1 - S b) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hbT
        (continuous_const.sub hSc).continuousOn (fun t _ => hS t)
        ((hSc.mul hR).intervalIntegrable _ _)
    _ = _ := by rw [hSeq T ⟨hbT, le_rfl⟩]; simp [S, H]

/-- The probability of division by a finite time is one minus survival. -/
lemma measure_divisionTimeReal_le (P : TransferProfile h f) {b y T : ℝ}
    (hb : 0 ≤ b) (hy : 0 ≤ y) (hbT : b ≤ T) (hT : T < h) :
    volume {U : unitInterval | ∃ t, divisionTimeReal h f b y U = some t ∧ t ≤ T} =
      ENNReal.ofReal (1 - TransferProfile.survival h f b y T) := by
  rcases hbT.eq_or_lt with heq | hbt
  · subst T
    have hset : {U : unitInterval | ∃ t, divisionTimeReal h f b y U = some t ∧ t ≤ b} =
        {U | divisionTimeReal h f b y U = some b} := by
      ext U
      constructor
      · rintro ⟨t, ht, htb⟩
        exact (le_antisymm htb (divisionTimeReal_bounds U ht).1) ▸ ht
      · intro h
        exact ⟨b, h, le_rfl⟩
    rw [hset, survival_self, sub_self, ENNReal.ofReal_zero]
    apply measure_eq_zero_iff_ae_notMem.mpr
    exact ae_divisionTimeReal_ne_of_map P hb hy volume id measurable_id Measure.map_id
  have hS : TransferProfile.survival h f b y T ≤ 1 :=
    (survival_strict P hb hbT hT hy le_rfl hbt le_rfl).le.trans_eq (survival_self b y)
  have hS0 : 0 ≤ TransferProfile.survival h f b y T := by
    rw [TransferProfile.survival, ite_eq_left hbT]
    positivity
  let a : unitInterval := ⟨1 - TransferProfile.survival h f b y T, sub_nonneg.mpr hS, by linarith⟩
  have he : {U : unitInterval | ∃ t, divisionTimeReal h f b y U = some t ∧ t ≤ T} =
      Iic a := by
    ext U
    exact divisionTimeReal_le_iff P hb hy hbt hT U
  rw [he, unitInterval.volume_Iic]

/-- The first daughter sampled by the split quantile has the normalized split density. -/
lemma map_splitQuantile_eq_density (P : TransferProfile h f) {τ y : ℝ}
    (hτ : 0 ≤ τ) (hτh : τ < h) (hy : 0 < y) :
    (volume : Measure unitInterval).map (fun U : unitInterval => splitQuantile h f τ y U) =
      ((volume : Measure ℝ).restrict (Ioc 0 y)).withDensity
        (fun z => ENNReal.ofReal (theta h f τ z y / rate h f τ y)) := by
  have hm : Measurable (fun U : unitInterval => splitQuantile h f τ y U) :=
    measurable_split P measurable_const measurable_const measurable_id (fun _ => ⟨hτ, hτh, hy.le⟩)
  apply Measure.ext_of_Iic
  intro z
  rw [Measure.map_apply hm measurableSet_Iic, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  by_cases hz : 0 ≤ z
  · let w := min z y
    have hw : w ∈ Icc 0 y := ⟨le_min hz hy.le, min_le_right _ _⟩
    have hs : Iic z ∩ Ioc 0 y = Ioc 0 w := by
      ext a
      simp only [w, mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]
      tauto
    rw [hs]
    let r := rate h f τ y
    have hr : 0 < r := rate_pos P hτ le_rfl hτh hy
    have hθ := theta_continuousOn_interval P hτ le_rfl hτh hy.le
    have hθ' := hθ.mono (Icc_subset_Icc_right hw.2)
    have hi : IntegrableOn (fun a => theta h f τ a y / r) (Ioc 0 w) volume :=
      ((hθ'.div_const r).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioc 0 w)] (fun a => theta h f τ a y / r) := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc 0 w) measurableSet_Ioc]
        with a ha
      exact div_nonneg (theta_nonneg P hτ le_rfl hτh ha.1.le (ha.2.trans hw.2)) hr.le
    rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
      ← intervalIntegral.integral_of_le hw.1, intervalIntegral.integral_div]
    change volume ((fun U : unitInterval => splitQuantile h f τ y U) ⁻¹' Iic z) =
      ENNReal.ofReal (splitCDF h f τ y z)
    by_cases hzy : z < y
    · have hcdf : splitCDF h f τ y z ∈ Icc 0 1 := by
        have hs0 := splitCDF_zero P hτ le_rfl hτh hy
        have hs1 := splitCDF_self P hτ le_rfl hτh hy
        have hmono := (splitCDF_strictMonoOn P hτ le_rfl hτh hy).monotoneOn
        exact ⟨hs0 ▸ hmono ⟨le_rfl, hy.le⟩ ⟨hz, hzy.le⟩ hz,
          hs1 ▸ hmono ⟨hz, hzy.le⟩ ⟨hy.le, le_rfl⟩ hzy.le⟩
      let v : unitInterval := ⟨_, hcdf⟩
      have hset : (fun U : unitInterval => splitQuantile h f τ y U) ⁻¹' Iic z = Iic v := by
        ext U
        exact splitQuantile_le_iff P hτ hτh hz hzy U
      rw [hset, unitInterval.volume_Iic]
    · have hzy' := le_of_not_gt hzy
      have hset : (fun U : unitInterval => splitQuantile h f τ y U) ⁻¹' Iic z = univ :=
        eq_univ_of_forall fun U => (splitQuantile_mem_Icc h τ y U f hy.le).2.trans hzy'
      rw [hset, measure_univ, show splitCDF h f τ y z = splitCDF h f τ y y by
        simp [splitCDF, min_eq_right hzy'], splitCDF_self P hτ le_rfl hτh hy, ENNReal.ofReal_one]
  · have hset : (fun U : unitInterval => splitQuantile h f τ y U) ⁻¹' Iic z = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro U hU
      exact hz ((splitQuantile_mem_Icc h τ y U f hy.le).1.trans hU)
    have hs : Iic z ∩ Ioc 0 y = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact hz (ha.2.1.le.trans ha.1)
    rw [hset, hs, measure_empty, setLIntegral_empty]

/-- The seed law of finite divisions by `T`, projected to their division times. -/
def finiteDivisionTimeLaw (h : ℝ) (f : ℝ → ℝ → ℝ) (b y T : ℝ) : Measure ℝ :=
  ((volume : Measure unitInterval).restrict
    {U | ∃ t, divisionTimeGeneral h f b y U = some t ∧ t ≤ T}).map
    (fun U => (divisionTimeGeneral h f b y U).elim 0 id)

/-- The finite part of the lifetime distribution has density survival times the rate. -/
lemma finiteDivisionTimeLaw_eq_density (P : TransferProfile h f) {b y T : ℝ}
    (hb : 0 ≤ b) (hy : 0 ≤ y) (hbT : b ≤ T) (hT : T < h) :
    finiteDivisionTimeLaw h f b y T =
      ((volume : Measure ℝ).restrict (Ioc b T)).withDensity (fun t =>
        ENNReal.ofReal (TransferProfile.survival h f b y t * rate h f t (y + t - b))) := by
  let A : Set unitInterval := {U | ∃ t, divisionTimeGeneral h f b y U = some t ∧ t ≤ T}
  let D (U : unitInterval) := (divisionTimeGeneral h f b y U).elim 0 id
  have hb' := hbT.trans_lt hT
  have hm : Measurable D := (measurable_optionElim measurable_id (0 : ℝ)).comp
    (measurable_clock P measurable_const measurable_const measurable_id (fun _ => ⟨hb, hb', hy⟩))
  change ((volume : Measure unitInterval).restrict A).map D = _
  let : IsFiniteMeasure ((volume : Measure unitInterval).restrict A) := by infer_instance
  apply Measure.ext_of_Iic
  intro z
  rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply (hm measurableSet_Iic),
    withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  by_cases hbz : b ≤ z
  · let t := min z T
    have hbt : b ≤ t := le_min hbz hbT
    have htT : t ≤ T := min_le_right _ _
    have hset : D ⁻¹' Iic z ∩ A =
        {U | ∃ s, divisionTimeReal h f b y U = some s ∧ s ≤ t} := by
      ext U
      cases hu : divisionTimeReal h f b y U with
      | none => simp [A, D, divisionTimeGeneral, hu]
      | some s => simp [A, D, divisionTimeGeneral, hu, t]
    have hsect : Iic z ∩ Ioc b T = Ioc b t := by
      ext p
      simp only [t, mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]
      tauto
    rw [hset, hsect, measure_divisionTimeReal_le P hb hy hbt (htT.trans_lt hT)]
    let F (s : ℝ) := TransferProfile.survival h f b y s * rate h f s (y + s - b)
    have hrate : ContinuousOn (fun s => rate h f s (y + s - b)) (Icc b t) :=
      lineRate_continuousOn P hb hbt (htT.trans_lt hT) hy le_rfl
    have hS : ContinuousOn (fun s => TransferProfile.survival h f b y s) (Icc b t) := by
      have hmaps : MapsTo (fun s : ℝ => ((b, y), s)) (Icc b t) (hazardDomain t y) :=
        fun s hs => ⟨⟨hb, hbt⟩, ⟨hy, le_rfl⟩, ⟨hb.trans hs.1, hs.2⟩, hs.1⟩
      apply ((survival_continuousOn P (htT.trans_lt hT)).comp (by fun_prop) hmaps).congr
      intro s hs
      exact (ite_eq_left hs.1).symm
    have hint : IntegrableOn F (Ioc b t) volume :=
      (hS.mul hrate).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioc b t)] F := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc b t) measurableSet_Ioc]
        with s hs
      apply mul_nonneg
      · rw [TransferProfile.survival, ite_eq_left hs.1.le]
        positivity
      · exact rate_nonneg P (hb.trans hs.1.le) (hs.2.trans htT) hT (by linarith [hs.1])
    rw [← ofReal_integral_eq_lintegral_ofReal hint hn,
      ← intervalIntegral.integral_of_le hbt, integral_survival_mul_rate P hb hy hbt (htT.trans_lt hT)]
  · have ha : D ⁻¹' Iic z ∩ A = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro U ⟨hD, s, hs, _⟩
      have hz : s ≤ z := by simpa [D, hs] using hD
      exact hbz ((divisionTimeReal_bounds U hs).1.trans hz)
    have hsect : Iic z ∩ Ioc b T = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hbz (hp.2.1.le.trans hp.1)
    rw [ha, hsect, measure_empty, setLIntegral_empty]

/-- Draw a cell's reduced event from independent lifetime and split uniforms. -/
def reducedEventSample (h : ℝ) (f : ℝ → ℝ → ℝ) (T : ℝ) (a : ℝ × ℝ)
    (s : unitInterval × unitInterval) : ReducedCellEvent :=
  cellReducedEvent h f T (some ⟨a.1, a.2, divisionTimeGeneral h f a.1 a.2 s.1⟩) s.2

private lemma measurable_reducedEventSample_of_birth (P : TransferProfile h f) (T : ℝ)
    {b y : ℝ} (hb : 0 ≤ b) (hbh : b < h) (hy : 0 ≤ y) :
    Measurable (reducedEventSample h f T (b, y)) := by
  have hc := measurable_clock P (Ω := unitInterval × unitInterval)
    (b := fun _ => b) (y := fun _ => y) measurable_const measurable_const measurable_fst
    (fun _ => ⟨hb, hbh, hy⟩)
  have hcell : Measurable (fun s : unitInterval × unitInterval =>
      (⟨b, y, divisionTimeGeneral h f b y s.1⟩ : Cell)) :=
    measurable_comap_iff.mpr (measurable_const.prodMk (measurable_const.prodMk hc))
  exact measurable_cellReducedEvent P T (measurable_some.comp hcell) measurable_snd (by
    intro s v hv
    cases hv
    exact ⟨hb, hbh, hy, fun t ht => divisionTimeReal_bounds s.1 ht⟩)

private lemma measurable_reducedEventSample (P : TransferProfile h f) {T R : ℝ}
    (hT : T < h) (a : TruncatedBirthData T R) :
    Measurable (reducedEventSample h f T a) :=
  measurable_reducedEventSample_of_birth P T a.2.1.1 (a.2.1.2.trans_lt hT) a.2.2.1

/-- The finite-event component of the sampled reduced law has the manuscript's joint
density in division time and first daughter mass. -/
lemma reducedEventSample_division_density (P : TransferProfile h f) {T R : ℝ}
    (hT : T < h) (a : TruncatedBirthData T R) {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    ((volume : Measure unitInterval).prod volume).map (reducedEventSample h f T a)
      (Sum.inl '' E) =
      ∫⁻ p in E, ENNReal.ofReal (reducedEventDensity h f T a p)
        ∂((volume : Measure ℝ).prod volume) := by
  let b := a.1.1
  let y := a.1.2
  have hb : 0 ≤ b := a.2.1.1
  have hbT : b ≤ T := a.2.1.2
  have hy : 0 ≤ y := a.2.2.1
  let μ : Measure unitInterval := volume
  let : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let ν : Measure ℝ := volume
  let C (U : unitInterval) := divisionTimeGeneral h f b y U
  let D (U : unitInterval) := (C U).elim 0 id
  let A : Set unitInterval := {U | ∃ t, C U = some t ∧ t ≤ T}
  have hC : Measurable C := measurable_clock P measurable_const measurable_const measurable_id
    (fun _ => ⟨hb, hbT.trans_lt hT, hy⟩)
  have hD : Measurable D := (measurable_optionElim measurable_id (0 : ℝ)).comp hC
  have hA : MeasurableSet A := by
    let F (d : Option ℝ) : Prop := d.elim False (fun t => t ≤ T)
    have hF : Measurable F := measurable_optionElim
      (measurableSet_setOfPred.mp (measurableSet_le measurable_id measurable_const)) False
    have he : A = {U | F (C U)} := by
      ext U
      cases hh : C U <;> simp [A, F, hh]
    exact he ▸ (hF.comp hC).setOf
  let c (t : ℝ) := max b (min t T)
  have hc : Measurable c := (measurable_const.max (measurable_id.min measurable_const))
  have hc1 (t : ℝ) : b ≤ c t := le_max_left _ _
  have hc2 (t : ℝ) : c t ≤ T := max_le hbT (min_le_right _ _)
  let Z (s : ℝ × unitInterval) := splitQuantile h f (c s.1) (y + c s.1 - b) s.2
  have hZ : Measurable Z := measurable_split P (hc.comp measurable_fst)
    ((measurable_const.add (hc.comp measurable_fst)).sub measurable_const) measurable_snd
    (fun s => ⟨hb.trans (hc1 _), (hc2 _).trans_lt hT, by linarith [hc1 s.1]⟩)
  let J : Set (ℝ × unitInterval) := (fun s : ℝ × unitInterval => (s.1, Z s)) ⁻¹' E
  have hJ : MeasurableSet J := (measurable_fst.prodMk hZ) hE
  let K (t : ℝ) := μ (Prod.mk t ⁻¹' J)
  have hK : Measurable K := measurable_measure_prodMk_left hJ
  have hEinl : MeasurableSet (Sum.inl '' E : Set ReducedCellEvent) :=
    hE.inl_image
  have has (U : unitInterval) :
      μ (Prod.mk U ⁻¹' reducedEventSample h f T a ⁻¹' (Sum.inl '' E)) =
        A.indicator (K ∘ D) U := by
    cases hh : C U with
    | none =>
      have hh' : divisionTimeGeneral h f a.1.1 a.1.2 U = none := hh
      have hempty : Prod.mk U ⁻¹' reducedEventSample h f T a ⁻¹' (Sum.inl '' E) = ∅ := by
        ext V
        change reducedEventSample h f T a (U, V) ∈ Sum.inl '' E ↔ V ∈ (∅ : Set unitInterval)
        simp [reducedEventSample, cellReducedEvent, hh']
      rw [hempty, measure_empty]
      simp [A, hh]
    | some t =>
      by_cases ht : t ≤ T
      · have hbt := (divisionTimeReal_bounds U hh).1
        have he : c t = t := by simp [c, min_eq_left ht, max_eq_right hbt]
        have hU : U ∈ A := ⟨t, hh, ht⟩
        rw [indicator_of_mem hU]
        congr 1
        ext V
        change (reducedEventSample h f T a (U, V) ∈ Sum.inl '' E) ↔ (D U, V) ∈ J
        have hh' : divisionTimeGeneral h f a.1.1 a.1.2 U = some t := hh
        simp [reducedEventSample, cellReducedEvent, hh', ht, J, Z, D, hh, he, b, y]
      · have hh' : divisionTimeGeneral h f a.1.1 a.1.2 U = some t := hh
        have hempty : Prod.mk U ⁻¹' reducedEventSample h f T a ⁻¹' (Sum.inl '' E) = ∅ := by
          ext V
          change reducedEventSample h f T a (U, V) ∈ Sum.inl '' E ↔ V ∈ (∅ : Set unitInterval)
          simp [reducedEventSample, cellReducedEvent, hh', ht]
        rw [hempty, measure_empty]
        simp [A, hh, ht]
  rw [Measure.map_apply (measurable_reducedEventSample P hT a) hEinl,
    Measure.prod_apply ((measurable_reducedEventSample P hT a) hEinl)]
  change (∫⁻ U, μ (Prod.mk U ⁻¹' reducedEventSample h f T a ⁻¹' (Sum.inl '' E)) ∂μ) = _
  rw [lintegral_congr has, lintegral_indicator hA]
  change (∫⁻ U, K (D U) ∂μ.restrict A) = _
  rw [← lintegral_map hK hD]
  change (∫⁻ t, K t ∂finiteDivisionTimeLaw h f b y T) = _
  rw [finiteDivisionTimeLaw_eq_density P hb hy hbT hT]
  let W (t : ℝ) := ENNReal.ofReal (TransferProfile.survival h f b y t *
    rate h f t (y + t - b))
  have hW : AEMeasurable W (ν.restrict (Ioc b T)) := by
    have hr := lineRate_continuousOn P hb hbT hT hy (R := y + T - b) le_rfl
    have hs : ContinuousOn (fun t => TransferProfile.survival h f b y t) (Icc b T) := by
      have hmaps : MapsTo (fun t : ℝ => ((b, y), t)) (Icc b T) (hazardDomain T y) :=
        fun t ht => ⟨⟨hb, hbT⟩, ⟨hy, le_rfl⟩, ⟨hb.trans ht.1, ht.2⟩, ht.1⟩
      apply ((survival_continuousOn P hT).comp (by fun_prop) hmaps).congr
      intro t ht
      exact (ite_eq_left ht.1).symm
    obtain ⟨F, hF, hFeq⟩ := exists_continuous_extension isClosed_Icc (hs.mul hr)
    apply ((hF.measurable.ennreal_ofReal).aemeasurable).congr
    filter_upwards [ae_restrict_mem (μ := ν) (s := Ioc b T) measurableSet_Ioc] with t ht
    exact congrArg ENNReal.ofReal (hFeq (Ioc_subset_Icc_self ht))
  change (∫⁻ t, K t ∂(ν.restrict (Ioc b T)).withDensity W) = _
  rw [lintegral_withDensity_eq_lintegral_mul₀ hW hK.aemeasurable]
  let G (p : ℝ × ℝ) := E.indicator (fun p => ENNReal.ofReal (reducedEventDensity h f T a p)) p
  have hG : Measurable G :=
    (((reducedEventDensity_regular P hT).1 a).ennreal_ofReal).indicator hE
  rw [← lintegral_indicator hE]
  change _ = ∫⁻ p, G p ∂ν.prod ν
  rw [lintegral_prod G hG.aemeasurable]
  have hsupport : (∫⁻ t, ∫⁻ z, G (t, z) ∂ν ∂ν) =
      ∫⁻ t in Ioc b T, ∫⁻ z, G (t, z) ∂ν ∂ν := by
    rw [← lintegral_indicator measurableSet_Ioc]
    apply lintegral_congr
    intro t
    by_cases ht : t ∈ Ioc b T
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht]
      have he : ∀ z, G (t, z) = 0 := by
        intro z
        have hn : ¬ (b < t ∧ t ≤ T ∧ 0 < z ∧ z < y + t - b) :=
          fun h => ht ⟨h.1, h.2.1⟩
        simp [G, reducedEventDensity, ← show b = a.1.1 from rfl,
          ← show y = a.1.2 from rfl, hn]
      simp_rw [he, lintegral_zero]
  rw [hsupport]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := ν) (s := Ioc b T) measurableSet_Ioc] with t ht
  let m := y + t - b
  have hm : 0 < m := by dsimp [m]; linarith [ht.1]
  have hr : 0 < rate h f t m := rate_pos P (hb.trans ht.1.le) ht.2 hT hm
  have hclamp : c t = t := by simp [c, min_eq_left ht.2, max_eq_right ht.1.le]
  let B : Set ℝ := Prod.mk t ⁻¹' E
  have hB : MeasurableSet B := measurable_prodMk_left hE
  have hprob : K t = ∫⁻ z in B ∩ Ioc 0 m,
      ENNReal.ofReal (theta h f t z m / rate h f t m) ∂ν := by
    have hq : Measurable (fun V : unitInterval => splitQuantile h f t m V) :=
      measurable_split P measurable_const measurable_const measurable_id (fun _ =>
        ⟨hb.trans ht.1.le, ht.2.trans_lt hT, hm.le⟩)
    have he : Prod.mk t ⁻¹' J = (fun V : unitInterval => splitQuantile h f t m V) ⁻¹' B := by
      ext V
      simp [J, Z, hclamp, B, m]
    rw [show K t = μ (Prod.mk t ⁻¹' J) from rfl, he, ← Measure.map_apply hq hB,
      map_splitQuantile_eq_density P (hb.trans ht.1.le) (ht.2.trans_lt hT) hm,
      withDensity_apply _ hB, Measure.restrict_restrict hB]
  have hinner : (∫⁻ z, G (t, z) ∂ν) =
      ∫⁻ z in B ∩ Ioo 0 m,
        ENNReal.ofReal (TransferProfile.survival h f b y t * theta h f t z m) ∂ν := by
    have he : (fun z => G (t, z)) = (B ∩ Ioo 0 m).indicator (fun z =>
        ENNReal.ofReal (TransferProfile.survival h f b y t * theta h f t z m)) := by
      funext z
      by_cases hz : z ∈ B
      · by_cases hzm : z ∈ Ioo 0 m
        · have he' : (t, z) ∈ E := hz
          have hcut : b < t ∧ t ≤ T ∧ 0 < z ∧ z < y + t - b := ⟨ht.1, ht.2, hzm.1, hzm.2⟩
          simp [G, reducedEventDensity, he', hz, hzm, m, b, y, hcut]
        · have he' : (t, z) ∈ E := hz
          have hn : ¬ (b < t ∧ t ≤ T ∧ 0 < z ∧ z < y + t - b) :=
            fun h => hzm ⟨h.2.2.1, h.2.2.2⟩
          simp [G, reducedEventDensity, he', hzm, m, b, y, hn]
      · have he' : (t, z) ∉ E := hz
        simp [G, he', hz]
    rw [he, lintegral_indicator (hB.inter measurableSet_Ioo)]
  change W t * K t = _
  have hre : ν.restrict (B ∩ Ioo 0 m) = ν.restrict (B ∩ Ioc 0 m) := by
    rw [← Measure.restrict_restrict hB, restrict_Ioo_eq_restrict_Ioc, Measure.restrict_restrict hB]
  rw [hinner, hprob, hre, ← lintegral_const_mul' (W t) _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := ν) (s := B ∩ Ioc 0 m)
    (hB.inter measurableSet_Ioc)] with z hz
  have hS : 0 ≤ TransferProfile.survival h f b y t := by
    rw [TransferProfile.survival, ite_eq_left ht.1.le]
    positivity
  change ENNReal.ofReal (TransferProfile.survival h f b y t * rate h f t m) *
    ENNReal.ofReal (theta h f t z m / rate h f t m) = _
  rw [← ENNReal.ofReal_mul (mul_nonneg hS hr.le)]
  congr 1
  field_simp [hr.ne']

/-- The reduced event law under independent uniform lifetime and split seeds. -/
def reducedEventLaw (h : ℝ) (f : ℝ → ℝ → ℝ) (T : ℝ) (a : ℝ × ℝ) :
    Measure ReducedCellEvent :=
  ((volume : Measure unitInterval).prod volume).map (reducedEventSample h f T a)

instance (T : ℝ) (a : ℝ × ℝ) : IsProbabilityMeasure (reducedEventLaw h f T a) := by
  unfold reducedEventLaw
  infer_instance

private lemma measurableSet_cemetery :
    MeasurableSet ({Sum.inr PUnit.unit} : Set ReducedCellEvent) := by
  have he : ({Sum.inr PUnit.unit} : Set ReducedCellEvent) =
      Sum.inr '' ({PUnit.unit} : Set PUnit) := by simp
  rw [he]
  exact (measurableSet_singleton _).inr_image

/-- The mass of the cemetery event is exactly the survival probability up to `T`. -/
lemma reducedEventLaw_cemetery (P : TransferProfile h f) {T R : ℝ} (hT : T < h)
    (a : TruncatedBirthData T R) :
    reducedEventLaw h f T a {Sum.inr PUnit.unit} =
      ENNReal.ofReal (TransferProfile.survival h f a.1.1 a.1.2 T) := by
  let b := a.1.1
  let y := a.1.2
  let C (U : unitInterval) := divisionTimeGeneral h f b y U
  let A : Set unitInterval := {U | ∃ t, C U = some t ∧ t ≤ T}
  have hb : 0 ≤ b := a.2.1.1
  have hbT : b ≤ T := a.2.1.2
  have hy : 0 ≤ y := a.2.2.1
  have hC : Measurable C := measurable_clock P measurable_const measurable_const measurable_id
    (fun _ => ⟨hb, hbT.trans_lt hT, hy⟩)
  let F (d : Option ℝ) : Prop := d.elim False (fun t => t ≤ T)
  have hF : Measurable F := measurable_optionElim
    (measurableSet_setOfPred.mp (measurableSet_le measurable_id measurable_const)) False
  have hA : MeasurableSet A := by
    have he : A = {U | F (C U)} := by
      ext U
      cases hh : C U <;> simp [A, F, hh]
    exact he ▸ (hF.comp hC).setOf
  have hpre : reducedEventSample h f T a ⁻¹' {Sum.inr PUnit.unit} =
      Aᶜ ×ˢ (univ : Set unitInterval) := by
    ext s
    cases hh : C s.1 with
    | none =>
        have hd : divisionTimeGeneral h f a.1.1 a.1.2 s.1 = none := hh
        simp [reducedEventSample, cellReducedEvent, hd, A, hh]
    | some t =>
        have hd : divisionTimeGeneral h f a.1.1 a.1.2 s.1 = some t := hh
        by_cases ht : t ≤ T <;> simp [reducedEventSample, cellReducedEvent, hd, A, hh, ht]
  have hprob : (volume : Measure unitInterval) A =
      ENNReal.ofReal (1 - TransferProfile.survival h f b y T) :=
    measure_divisionTimeReal_le P hb hy hbT hT
  have hS : TransferProfile.survival h f b y T ≤ 1 := by
    rcases hbT.eq_or_lt with he | hl
    · rw [← he, survival_self]
    · exact (survival_strict P hb hbT hT hy le_rfl hl le_rfl).le.trans_eq (survival_self _ _)
  rw [reducedEventLaw, Measure.map_apply (measurable_reducedEventSample P hT a) measurableSet_cemetery,
    hpre, Measure.prod_prod, measure_univ, mul_one,
    measure_compl hA (measure_ne_top _ _), measure_univ, hprob,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sub_nonneg.mpr hS), sub_sub_cancel]

private lemma reducedEventDensity_nonneg (P : TransferProfile h f) {T R : ℝ} (hT : T < h)
    (a : TruncatedBirthData T R) (p : ℝ × ℝ) : 0 ≤ reducedEventDensity h f T a p := by
  unfold reducedEventDensity
  split
  · rename_i hp
    apply mul_nonneg
    · rw [TransferProfile.survival, ite_eq_left hp.1.le]
      positivity
    · exact theta_nonneg P (a.2.1.1.trans hp.1.le) hp.2.1 hT hp.2.2.1.le hp.2.2.2.le
  · exact le_rfl

private lemma reducedEventDensity_integrable (P : TransferProfile h f) {T R : ℝ} (hT : T < h)
    (a : TruncatedBirthData T R) : Integrable (reducedEventDensity h f T a)
      (reducedEventReference T R) := by
  obtain ⟨hm, ⟨C, hC0, hC⟩, _⟩ := reducedEventDensity_regular P (R := R) hT
  apply (integrable_const C).mono' (hm a).aestronglyMeasurable
  filter_upwards [hC a] with p hp
  simpa [Real.norm_eq_abs, abs_of_nonneg hC0] using hp

private lemma reducedEventDensity_zero_off_reference {T R : ℝ}
    (a : TruncatedBirthData T R) {p : ℝ × ℝ} (hp : p ∉ Icc 0 T ×ˢ Icc 0 (R + T)) :
    reducedEventDensity h f T a p = 0 := by
  unfold reducedEventDensity
  apply ite_eq_right
  intro hcut
  apply hp
  exact ⟨⟨a.2.1.1.trans hcut.1.le, hcut.2.1⟩,
    ⟨hcut.2.2.1.le, by linarith [hcut.2.2.2, a.2.2.2, hcut.2.1, a.2.1.1]⟩⟩

/-- The reduced event law is the sum of its joint density and its cemetery atom. -/
lemma reducedEventLaw_eq (P : TransferProfile h f) {T R : ℝ} (hT : T < h)
    (a : TruncatedBirthData T R) :
    reducedEventLaw h f T a =
      ((reducedEventReference T R).withDensity
        (fun p => ENNReal.ofReal (reducedEventDensity h f T a p))).map Sum.inl +
      ENNReal.ofReal (TransferProfile.survival h f a.1.1 a.1.2 T) •
        Measure.dirac (Sum.inr PUnit.unit) := by
  classical
  let L := reducedEventLaw h f T a
  let z : ReducedCellEvent := Sum.inr PUnit.unit
  let D := (reducedEventReference T R).withDensity
    (fun p => ENNReal.ofReal (reducedEventDensity h f T a p))
  let S := ENNReal.ofReal (TransferProfile.survival h f a.1.1 a.1.2 T)
  have hz : MeasurableSet ({z} : Set ReducedCellEvent) := measurableSet_cemetery
  have hd (E : Set (ℝ × ℝ)) (hE : MeasurableSet E) : L (Sum.inl '' E) = D E := by
    change reducedEventLaw h f T a (Sum.inl '' E) = _
    rw [reducedEventLaw, reducedEventSample_division_density P hT a hE]
    let ν : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
    let K := Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) (R + T)
    change (∫⁻ p in E, ENNReal.ofReal (reducedEventDensity h f T a p) ∂ν) = _
    rw [show D = (ν.restrict K).withDensity _ from rfl, withDensity_apply _ hE,
      Measure.restrict_restrict hE, ← lintegral_indicator hE,
      ← lintegral_indicator (hE.inter (measurableSet_Icc.prod measurableSet_Icc))]
    apply lintegral_congr
    intro p
    change E.indicator (fun w => ENNReal.ofReal (reducedEventDensity h f T a w)) p =
      (E ∩ K).indicator (fun w => ENNReal.ofReal (reducedEventDensity h f T a w)) p
    by_cases hp : p ∈ K
    · simp only [Set.indicator, mem_inter_iff, hp, and_true]
    · have hzero : reducedEventDensity h f T a p = 0 := reducedEventDensity_zero_off_reference a hp
      simp only [Set.indicator, mem_inter_iff, hp, and_false, hzero, ENNReal.ofReal_zero, ite_self]
  change L = D.map Sum.inl + S • Measure.dirac z
  ext M hM
  let E := Sum.inl ⁻¹' M
  have hE : MeasurableSet E := measurable_inl hM
  let B := if z ∈ M then {z} else (∅ : Set ReducedCellEvent)
  have hB : MeasurableSet B := by
    by_cases hb : z ∈ M <;> simp [B, hb, hz]
  have hdisj : Disjoint (Sum.inl '' E) B := by
    by_cases hb : z ∈ M <;> simp [B, hb, z, Set.disjoint_singleton_right]
  have hMsplit : M = Sum.inl '' E ∪ B := by
    ext w
    cases w with
    | inl p => by_cases hb : z ∈ M <;> simp [E, B, hb, z]
    | inr u =>
        cases u
        by_cases hb : z ∈ M <;> simp [E, B, hb, z] at *
  have hc : L {z} = S := reducedEventLaw_cemetery P hT a
  calc
    L M = D E + L B := by rw [hMsplit, measure_union hdisj hB, hd E hE]
    _ = (D.map Sum.inl + S • Measure.dirac z : Measure ReducedCellEvent) M := by
      rw [Measure.add_apply, Measure.map_apply measurable_inl hM, Measure.smul_apply,
        Measure.dirac_apply' _ hM]
      by_cases hb : z ∈ M <;> simp [B, hb, hc, E, smul_eq_mul]

open Classical in
private lemma reducedEventLaw_real_apply (P : TransferProfile h f) {T R : ℝ} (hT : T < h)
    (a : TruncatedBirthData T R) {M : Set ReducedCellEvent} (hM : MeasurableSet M) :
    (reducedEventLaw h f T a).real M =
      (∫ p in Sum.inl ⁻¹' M, reducedEventDensity h f T a p ∂reducedEventReference T R) +
      if Sum.inr PUnit.unit ∈ M then TransferProfile.survival h f a.1.1 a.1.2 T else 0 := by
  let μ := reducedEventReference T R
  let d := reducedEventDensity h f T a
  let D := μ.withDensity fun p => ENNReal.ofReal (d p)
  let S := TransferProfile.survival h f a.1.1 a.1.2 T
  have hS : 0 ≤ S := by
    dsimp [S]
    rw [TransferProfile.survival, ite_eq_left a.2.1.2]
    positivity
  have hd := reducedEventDensity_integrable P hT a
  have hnn := ae_of_all μ (reducedEventDensity_nonneg P hT a)
  let : IsFiniteMeasure D := isFiniteMeasure_withDensity (by
    rw [← ofReal_integral_eq_lintegral_ofReal hd hnn]
    exact ENNReal.ofReal_ne_top)
  rw [reducedEventLaw_eq P hT a]
  change (D.map Sum.inl + ENNReal.ofReal S • Measure.dirac (Sum.inr PUnit.unit)).real M = _
  have ha : (ENNReal.ofReal S • Measure.dirac (Sum.inr PUnit.unit) : Measure ReducedCellEvent)
      M ≠ ∞ := by
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hM]
    by_cases hm : (Sum.inr PUnit.unit : ReducedCellEvent) ∈ M <;> simp [hm]
  rw [measureReal_add_apply (measure_ne_top _ _) ha]
  rw [show (D.map Sum.inl).real M = D.real (Sum.inl ⁻¹' M) by
    simp only [Measure.real, Measure.map_apply measurable_inl hM]]
  have hpre : MeasurableSet (Sum.inl ⁻¹' M) := measurable_inl hM
  rw [withDensity_real_apply_eq_integral
    (((reducedEventDensity_regular P hT).1 a).ennreal_ofReal.aemeasurable)
    (ae_of_all _ fun _ _ => ENNReal.ofReal_lt_top) hpre.nullMeasurableSet]
  simp only [ENNReal.toReal_ofReal (reducedEventDensity_nonneg P hT a _)]
  congr 1
  simp [Measure.real, Measure.smul_apply, Measure.dirac_apply' _ hM, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hS, S]
  split <;> simp_all

/-- The sampled reduced event laws converge in total variation, uniformly over measurable
events. This is the probability-measure convention for total variation distance. -/
lemma reducedEvent_tv_continuous (P : TransferProfile h f) {T R : ℝ} (hT : T < h)
    (a : TruncatedBirthData T R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a' : TruncatedBirthData T R in 𝓝 a, ∀ M : Set ReducedCellEvent, MeasurableSet M →
      |(reducedEventLaw h f T a').real M - (reducedEventLaw h f T a).real M| < ε := by
  classical
  filter_upwards [(tendsto_reducedEvent_tv_modulus P hT a).eventually_lt_const hε] with a' ha
  intro M hM
  rw [reducedEventLaw_real_apply P hT a' hM, reducedEventLaw_real_apply P hT a hM]
  let μ := reducedEventReference T R
  let E := Sum.inl ⁻¹' M
  let d := reducedEventDensity h f T a
  let d' := reducedEventDensity h f T a'
  let S := TransferProfile.survival h f a.1.1 a.1.2 T
  let S' := TransferProfile.survival h f a'.1.1 a'.1.2 T
  have hd : Integrable d μ := reducedEventDensity_integrable P hT a
  have hd' : Integrable d' μ := reducedEventDensity_integrable P hT a'
  have hD : |(∫ p in E, d' p ∂μ) - ∫ p in E, d p ∂μ| ≤ ∫ p, |d' p - d p| ∂μ := by
    rw [← integral_sub hd'.integrableOn hd.integrableOn]
    exact (abs_integral_le_integral_abs).trans
      (setIntegral_le_integral (hd'.sub hd).abs (ae_of_all _ fun _ => abs_nonneg _))
  let s := if Sum.inr PUnit.unit ∈ M then S else 0
  let s' := if Sum.inr PUnit.unit ∈ M then S' else 0
  have hs : |s' - s| ≤ |S' - S| := by
    by_cases h : Sum.inr PUnit.unit ∈ M <;> simp [s, s', h]
  change |((∫ p in E, d' p ∂μ) + s') - ((∫ p in E, d p ∂μ) + s)| < ε
  rw [add_sub_add_comm]
  exact (abs_add_le ..).trans_lt ((add_le_add hD hs).trans_lt (by
    simpa only [add_comm] using ha))

/-- Full event marks, with the second daughter reconstructed from the parent mass. -/
abbrev FullCellEvent := (ℝ × ℝ × ℝ) ⊕ PUnit.{1}

/-- The full three-coordinate event law induced by the reduced event law. -/
def fullEventLaw (h : ℝ) (f : ℝ → ℝ → ℝ) (T : ℝ) (a : ℝ × ℝ) :
    Measure FullCellEvent :=
  (reducedEventLaw h f T a).map
    (Sum.elim (fun p => Sum.inl (p.1, p.2, a.2 + p.1 - a.1 - p.2)) Sum.inr)

/-- The full event laws vary weakly, tested against every bounded continuous function
on the three coordinates with an arbitrary value at the isolated cemetery point. -/
lemma fullEvent_weak_continuous (P : TransferProfile h f) {T R : ℝ} (hT : T < h)
    (g₀ : ℝ) {g : ℝ × ℝ × ℝ → ℝ} (hg : Continuous g) {B : ℝ}
    (hgB : ∀ w, ‖g w‖ ≤ B) :
    Continuous (fun a : TruncatedBirthData T R =>
      ∫ w, w.elim g (fun _ => g₀) ∂fullEventLaw h f T a) := by
  have htest : Measurable (Sum.elim g (fun _ : PUnit => g₀)) :=
    hg.measurable.sumElim measurable_const
  have heq (a : TruncatedBirthData T R) :
      (∫ w, w.elim g (fun _ => g₀) ∂fullEventLaw h f T a) =
        TransferProfile.survival h f a.1.1 a.1.2 T * g₀ +
          ∫ p, reducedEventDensity h f T a p * g (p.1, p.2, a.1.2 + p.1 - a.1.1 - p.2)
            ∂reducedEventReference T R := by
    let F : ReducedCellEvent → FullCellEvent :=
      Sum.elim (fun p => .inl (p.1, p.2, a.1.2 + p.1 - a.1.1 - p.2)) Sum.inr
    have hF : Measurable F := (measurable_inl.comp (by fun_prop)).sumElim measurable_inr
    let G : ReducedCellEvent → ℝ := (Sum.elim g (fun _ : PUnit => g₀)) ∘ F
    have hG : Measurable G := htest.comp hF
    let D := (reducedEventReference T R).withDensity
      (fun p => ENNReal.ofReal (reducedEventDensity h f T a p))
    let z : ReducedCellEvent := Sum.inr PUnit.unit
    let S := TransferProfile.survival h f a.1.1 a.1.2 T
    have hS : 0 ≤ S := by
      dsimp [S]
      rw [TransferProfile.survival, ite_eq_left a.2.1.2]
      positivity
    let A := ENNReal.ofReal S • Measure.dirac z
    have hd := reducedEventDensity_integrable P hT a
    have hnn := ae_of_all (reducedEventReference T R) (reducedEventDensity_nonneg P hT a)
    let : IsFiniteMeasure D := isFiniteMeasure_withDensity (by
      rw [← ofReal_integral_eq_lintegral_ofReal hd hnn]
      exact ENNReal.ofReal_ne_top)
    let : IsFiniteMeasure A := ⟨by
      rw [show A = _ from rfl, Measure.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.univ]
      simp⟩
    have hbound : ∀ w, ‖G w‖ ≤ max B ‖g₀‖ := by
      intro w
      cases w with
      | inl p => exact (hgB _).trans (le_max_left _ _)
      | inr u => exact le_max_right _ _
    have hint {μ : Measure ReducedCellEvent} [IsFiniteMeasure μ] : Integrable G μ :=
      (integrable_const _).mono' hG.aestronglyMeasurable (ae_of_all _ hbound)
    change (∫ w, (Sum.elim g (fun _ : PUnit => g₀)) w
      ∂(reducedEventLaw h f T a).map F) = _
    rw [integral_map hF.aemeasurable htest.aestronglyMeasurable, reducedEventLaw_eq P hT a]
    change (∫ w, G w ∂(D.map Sum.inl + A)) = _
    rw [integral_add_measure hint hint, integral_map measurable_inl.aemeasurable hG.aestronglyMeasurable]
    change (∫ p, G (Sum.inl p) ∂D) + (∫ w, G w ∂A) = _
    have hm := (reducedEventDensity_regular P hT).1 a
    rw [show D = _ from rfl, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      show A = _ from rfl, integral_smul_measure, integral_dirac' G z hG.stronglyMeasurable]
    simp only [ENNReal.toReal_ofReal hS, ENNReal.toReal_ofReal (reducedEventDensity_nonneg P hT a _),
      smul_eq_mul, G, F, z, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, S, add_comm]
  exact (continuous_fullEvent_testIntegral P hT g₀ hg hgB).congr
    (fun a => (heq a).symm)

/-- Local finiteness holds simultaneously on all horizons strictly below the terminal time. -/
lemma ae_generalCells_locallyFinite (P : TransferProfile h f) {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ ω ∂generalSeedMeasure, ∀ T < h,
      {u | ∃ v, generalCells h f x ω u = some v ∧ v.birth ≤ T}.Finite := by
  have hr : ∀ q : ℚ, ∀ᵐ ω ∂generalSeedMeasure, 0 ≤ (q : ℝ) → (q : ℝ) < h →
      {u | ∃ v, generalCells h f x ω u = some v ∧ v.birth ≤ (q : ℝ)}.Finite := by
    intro q
    by_cases hq : 0 ≤ (q : ℝ) ∧ (q : ℝ) < h
    · filter_upwards [ae_generalCells_finite_births P hx hq.1 hq.2] with ω hw
      exact fun _ _ => hw
    · exact ae_of_all _ fun _ hq0 hqh => (hq ⟨hq0, hqh⟩).elim
  filter_upwards [ae_all_iff.mpr hr] with ω hω
  intro T hT
  obtain ⟨q, hql, hqh⟩ := exists_rat_btwn (max_lt hT P.h_pos)
  have hq0 : 0 ≤ (q : ℝ) := (le_max_right T 0).trans hql.le
  apply (hω q hq0 hqh).subset
  rintro u ⟨v, hv, hvT⟩
  exact ⟨v, hv, hvT.trans ((le_max_left T 0).trans hql.le)⟩

/-- The product factors in the generation rule are the reduced event laws at the realized
birth data, with a cemetery point at absent labels. -/
lemma generationEventFromSeeds_law (P : TransferProfile h f) {x : ℝ}
    (hx : 0 ≤ x) (T : ℝ) {q : ℕ} (a : EarlierSeeds q) (u : GenerationLabel q) :
    (Measure.infinitePi fun _ : Bool => (volume : Measure unitInterval)).map
        (generationEventFromSeeds h f x T a u) =
      (generalCells h f x (extendEarlierSeeds a, extendEarlierSeeds a) u).elim
        (Measure.dirac (Sum.inr PUnit.unit))
        (fun v => reducedEventLaw h f T (v.birth, v.mass)) := by
  let s := extendEarlierSeeds a
  cases hc : generalCells h f x (s, s) u with
  | none =>
    have he : generationEventFromSeeds h f x T a u = fun _ => Sum.inr PUnit.unit := by
      funext z
      simp [generationEventFromSeeds, ← show s = extendEarlierSeeds a from rfl, hc,
        revisedCellClock, cellReducedEvent]
    rw [he, Measure.map_const, measure_univ, one_smul]
    rfl
  | some v =>
    let G (z : Bool → unitInterval) := (z false, z true)
    have hmap : (Measure.infinitePi fun _ : Bool => (volume : Measure unitInterval)).map G =
        (volume : Measure unitInterval).prod volume :=
      Measure.infinitePi_map_eval_prod Bool.false_ne_true
    have hvalid := generalCells_valid P.h_pos hx f (s, s) u v hc
    have hG : Measurable G := (measurable_pi_apply false).prodMk (measurable_pi_apply true)
    have hsam : Measurable (reducedEventSample h f T (v.birth, v.mass)) :=
      measurable_reducedEventSample_of_birth P T hvalid.1 hvalid.2.1 hvalid.2.2.1
    have he : generationEventFromSeeds h f x T a u =
        reducedEventSample h f T (v.birth, v.mass) ∘ G := by
      funext z
      simp [generationEventFromSeeds, ← show s = extendEarlierSeeds a from rfl, hc,
        revisedCellClock, reducedEventSample, G]
    rw [he, ← Measure.map_map hsam hG, hmap]
    rfl

/-! ### Truncated skeleton laws -/

/-- Read the first `q` layers of a generation-indexed table. -/
def generationPrefix {X : ℕ → Type*} (q : ℕ) (a : ∀ n, X n) : ∀ i : Fin q, X i :=
  fun i => a i

private lemma measurable_generationPrefix {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (q : ℕ) : Measurable (generationPrefix (X := X) q) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply i.1

/-- A finite-prefix transition rule determines the law of the whole generation table.
In particular every measurable reconstruction of its truncated skeleton has a unique law. -/
lemma truncated_law_unique {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (μ ν : Measure (∀ n, X n)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (step : ∀ q, Measure (∀ i : Fin q, X i) → Measure (∀ i : Fin (q + 1), X i))
    (hμ : ∀ q, μ.map (generationPrefix (q + 1)) = step q (μ.map (generationPrefix q)))
    (hν : ∀ q, ν.map (generationPrefix (q + 1)) = step q (ν.map (generationPrefix q))) :
    μ = ν := by
  have heq : ∀ q, μ.map (generationPrefix q) = ν.map (generationPrefix q) := by
    intro q
    induction q with
    | zero =>
        let μ₀ := μ.map (generationPrefix 0)
        let ν₀ := ν.map (generationPrefix 0)
        have : Subsingleton (∀ i : Fin 0, X i) := ⟨fun a b => funext fun i => Fin.elim0 i⟩
        change μ₀ = ν₀
        ext s hs
        rcases s.eq_empty_or_nonempty with he | hn
        · simp [he]
        · have he := Subsingleton.eq_univ_of_nonempty hn
          rw [he, measure_univ, measure_univ]
    | succ q ih => rw [hμ q, hν q, ih]
  let P (s : Finset ℕ) := μ.map (s.restrict (π := X))
  have hprojμ : IsProjectiveLimit μ P := fun _ => rfl
  have hprojν : IsProjectiveLimit ν P := by
    intro s
    let q := s.sup id + 1
    let e (i : s) : Fin q := ⟨i.1, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.2)⟩
    let r (w : ∀ i : Fin q, X i) := fun i : s => w (e i)
    have hr : Measurable r := measurable_pi_iff.mpr fun i => measurable_pi_apply (e i)
    have hme := congrArg (Measure.map r) (heq q)
    rw [Measure.map_map hr (measurable_generationPrefix _),
      Measure.map_map hr (measurable_generationPrefix _)] at hme
    exact hme.symm
  exact hprojμ.unique hprojν

/-- Reconstruct birth times and masses from the table of reduced division events.
The cemetery mark denotes an absent cell. -/
def truncatedBirthTable (x : ℝ) (e : Word → ReducedCellEvent) : Word → ReducedCellEvent
  | [] => .inl (0, x)
  | i :: u =>
      if 2 ≤ i then .inr PUnit.unit else
        match truncatedBirthTable x e u, e u with
        | .inl (b, y), .inl (t, z) => .inl (t, if i = 0 then z else y + t - b - z)
        | _, _ => .inr PUnit.unit

/-- The reconstruction recovers exactly the cells born by `T` and their birth coordinates. -/
lemma truncatedBirthTable_eq_generalCells (P : TransferProfile h f) {x T : ℝ}
    (hx : 0 ≤ x) (hT : 0 ≤ T) (ω : GeneralSeeds) (u : Word) :
    truncatedBirthTable x (fun u =>
      cellReducedEvent h f T (generalCells h f x ω u) (ω.1 (u, true))) u =
      (generalCells h f x ω u).elim (.inr PUnit.unit) (fun v =>
        if v.birth ≤ T then .inl (v.birth, v.mass) else .inr PUnit.unit) := by
  induction u with
  | nil => simp [truncatedBirthTable, generalCells, hT]
  | cons i u ih =>
      by_cases hi : 2 ≤ i
      · simp [truncatedBirthTable, generalCells, hi]
      simp only [truncatedBirthTable, ite_eq_right hi, ih]
      cases hc : generalCells h f x ω u with
      | none => simp [hc, cellReducedEvent, generalCells, hi]
      | some v =>
          cases hd : v.division with
          | none =>
              by_cases hv : v.birth ≤ T <;>
                simp [hc, hd, hv, cellReducedEvent, generalCells, hi]
          | some t =>
              by_cases ht : t ≤ T
              · have hv := generalCells_valid P.h_pos hx f ω u v hc
                have hb := (hv.2.2.2 t hd).1.trans ht
                simp [hc, hd, hb, ht, cellReducedEvent, generalCells, hi]
              · by_cases hv : v.birth ≤ T <;>
                  simp [hc, hd, ht, hv, cellReducedEvent, generalCells, hi]

/-- The birth table is a measurable function of its reduced events. -/
lemma measurable_truncatedBirthTable (x : ℝ) : Measurable (truncatedBirthTable x) := by
  classical
  let hasMark : ReducedCellEvent → Prop := Sum.elim (fun _ => True) (fun _ => False)
  let coords : ReducedCellEvent → ℝ × ℝ := Sum.elim id (fun _ => (0, 0))
  have hh : Measurable hasMark := measurable_const.sumElim measurable_const
  have hc : Measurable coords := measurable_id.sumElim measurable_const
  apply measurable_pi_iff.mpr
  intro u
  induction u with
  | nil => exact measurable_const
  | cons i u ih =>
      by_cases hi : 2 ≤ i
      · simp [truncatedBirthTable, hi]
      let B : Set (Word → ReducedCellEvent) :=
        {e | hasMark (truncatedBirthTable x e u) ∧ hasMark (e u)}
      let p (e : Word → ReducedCellEvent) := coords (truncatedBirthTable x e u)
      let q (e : Word → ReducedCellEvent) := coords (e u)
      have hp : Measurable p := hc.comp ih
      have hq : Measurable q := hc.comp (measurable_pi_apply u)
      have heval : Measurable (fun e : Word → ReducedCellEvent => e u) :=
        measurable_pi_apply u
      have hB : MeasurableSet B := (hh.comp ih).setOf.inter (hh.comp heval).setOf
      let v (e : Word → ReducedCellEvent) := (q e).1
      let z (e : Word → ReducedCellEvent) := (q e).2
      let w (e : Word → ReducedCellEvent) := if i = 0 then z e else (p e).2 + v e - (p e).1 - z e
      have hv : Measurable v := measurable_fst.comp hq
      have hz : Measurable z := measurable_snd.comp hq
      have hw : Measurable w := by
        by_cases h0 : i = 0
        · simpa [w, h0] using hz
        · have he : w = fun e => (p e).2 + v e - (p e).1 - z e :=
            funext fun _ => ite_eq_right h0
          rw [he]
          exact (((measurable_snd.comp hp).add hv).sub (measurable_fst.comp hp)).sub hz
      have he : (fun e => truncatedBirthTable x e (i :: u)) = fun e =>
          if e ∈ B then Sum.inl (v e, w e) else Sum.inr PUnit.unit := by
        funext e
        simp only [truncatedBirthTable, ite_eq_right hi]
        have hstep (a b : ReducedCellEvent) :
            (match a, b with
              | .inl (b, y), .inl (t, z) => Sum.inl (t, if i = 0 then z else y + t - b - z)
              | _, _ => Sum.inr PUnit.unit) =
            if hasMark a ∧ hasMark b then
              Sum.inl ((coords b).1, if i = 0 then (coords b).2
                else (coords a).2 + (coords b).1 - (coords a).1 - (coords b).2)
            else Sum.inr PUnit.unit := by
          rcases a with ⟨b₀, y⟩ | a <;> rcases b with ⟨t, z₀⟩ | b <;>
            simp [hasMark, coords]
        exact hstep (truncatedBirthTable x e u) (e u)
      rw [he]
      exact Measurable.ite hB (measurable_inl.comp (hv.prodMk hw)) measurable_const

/-- Read a generation-indexed event table as a table on all words, sending nonbinary labels
to the cemetery mark. -/
def eventsByWord (e : ∀ q, GenerationLabel q → ReducedCellEvent) (u : Word) :
    ReducedCellEvent :=
  if hu : u ∈ binaryWords u.length then e u.length ⟨u, hu⟩ else Sum.inr PUnit.unit

/-- A marked truncated skeleton records both reconstructed births and reduced division events. -/
def truncatedSkeletonFromEvents (x : ℝ) (e : ∀ q, GenerationLabel q → ReducedCellEvent) :
    Word → ReducedCellEvent × ReducedCellEvent :=
  fun u => (truncatedBirthTable x (eventsByWord e) u, eventsByWord e u)

lemma measurable_truncatedSkeletonFromEvents (x : ℝ) :
    Measurable (truncatedSkeletonFromEvents x) := by
  have he : Measurable eventsByWord := by
    apply measurable_pi_iff.mpr
    intro u
    by_cases hu : u ∈ binaryWords u.length
    · have hm : Measurable (fun e : ∀ q, GenerationLabel q → ReducedCellEvent =>
          e u.length ⟨u, hu⟩) := (measurable_pi_apply _).comp (measurable_pi_apply _)
      simpa [eventsByWord, hu] using hm
    · simp [eventsByWord, hu]
  have hb := (measurable_truncatedBirthTable x).comp he
  exact measurable_pi_iff.mpr fun u =>
    ((measurable_pi_apply u).comp hb).prodMk ((measurable_pi_apply u).comp he)

/-- Two laws that obey the same successive generation rule induce the same law on the
marked truncated skeleton. -/
lemma truncatedSkeleton_law_unique (x : ℝ)
    (μ ν : Measure (∀ q, GenerationLabel q → ReducedCellEvent))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (step : ∀ q, Measure (∀ i : Fin q, GenerationLabel i → ReducedCellEvent) →
      Measure (∀ i : Fin (q + 1), GenerationLabel i → ReducedCellEvent))
    (hμ : ∀ q, μ.map (generationPrefix (q + 1)) = step q (μ.map (generationPrefix q)))
    (hν : ∀ q, ν.map (generationPrefix (q + 1)) = step q (ν.map (generationPrefix q))) :
    μ.map (truncatedSkeletonFromEvents x) = ν.map (truncatedSkeletonFromEvents x) := by
  rw [truncated_law_unique μ ν step hμ hν]

/-- Observe a whole generation in the general construction. -/
def generalGenerationEvents (h : ℝ) (f : ℝ → ℝ → ℝ) (x T : ℝ) (ω : GeneralSeeds)
    (q : ℕ) (u : GenerationLabel q) : ReducedCellEvent :=
  cellReducedEvent h f T (generalCells h f x ω u) (ω.1 (u, true))

/-- The marked event history strictly before a generation. -/
abbrev TruncatedEventPrefix (q : ℕ) := ∀ i : Fin q, GenerationLabel i → ReducedCellEvent

private def prefixEventsByWord {q : ℕ} (p : TruncatedEventPrefix q) (u : Word) : ReducedCellEvent :=
  if hu : u.length < q then
    if hb : u ∈ binaryWords u.length then p ⟨u.length, hu⟩ ⟨u, hb⟩ else .inr PUnit.unit
  else .inr PUnit.unit

private lemma measurable_prefixEventsByWord (q : ℕ) :
    Measurable (prefixEventsByWord (q := q)) := by
  apply measurable_pi_iff.mpr
  intro u
  by_cases hu : u.length < q
  · by_cases hb : u ∈ binaryWords u.length
    · let j : Fin q := ⟨u.length, hu⟩
      let v : GenerationLabel j := ⟨u, hb⟩
      have hm : Measurable (fun p : TruncatedEventPrefix q => p j v) :=
        (measurable_pi_apply v).comp (measurable_pi_apply j)
      simpa [prefixEventsByWord, hu, hb, j, v] using hm
    · simp [prefixEventsByWord, hu, hb]
  · simp [prefixEventsByWord, hu]

private lemma truncatedBirthTable_congr (x : ℝ) (e e' : Word → ReducedCellEvent) (u : Word)
    (he : ∀ w, w.length < u.length → e w = e' w) :
    truncatedBirthTable x e u = truncatedBirthTable x e' u := by
  induction u with
  | nil => rfl
  | cons i u ih =>
      have hp := ih (fun w hw => he w (hw.trans (by simp)))
      simp [truncatedBirthTable, hp, he u (by simp)]

private lemma prefix_birth_eq (P : TransferProfile h f) {x T : ℝ}
    (hx : 0 ≤ x) (hT : 0 ≤ T) (ω : GeneralSeeds) {q : ℕ} (u : GenerationLabel q) :
    truncatedBirthTable x
      (prefixEventsByWord (generationPrefix q (generalGenerationEvents h f x T ω))) u =
      (generalCells h f x ω u).elim (.inr PUnit.unit) (fun v =>
        if v.birth ≤ T then .inl (v.birth, v.mass) else .inr PUnit.unit) := by
  rw [← truncatedBirthTable_eq_generalCells P hx hT ω]
  apply truncatedBirthTable_congr
  intro w hw
  have hq : w.length < q := hw.trans_eq (mem_binaryWords u.2).1
  by_cases hb : w ∈ binaryWords w.length
  · simp [prefixEventsByWord, hq, hb, generationPrefix, generalGenerationEvents]
  · have hc : generalCells h f x ω w = none := by
      cases hc : generalCells h f x ω w with
      | none => rfl
      | some v => exact (hb (mem_binaryWords_of_length rfl
          (generalCells_some_binary ω w v hc))).elim
    simp [prefixEventsByWord, hq, hb, hc, cellReducedEvent]

private def sampleFromBirthMark (h : ℝ) (f : ℝ → ℝ → ℝ) (T : ℝ)
    (a : ReducedCellEvent) (s : unitInterval × unitInterval) : ReducedCellEvent :=
  a.elim (fun p => if 0 ≤ p.1 ∧ p.1 < h ∧ 0 ≤ p.2 then reducedEventSample h f T p s
    else Sum.inr PUnit.unit) (fun _ => Sum.inr PUnit.unit)

private lemma measurable_sampleFromBirthMark (P : TransferProfile h f) (T : ℝ) :
    Measurable (fun p : ReducedCellEvent × (unitInterval × unitInterval) =>
      sampleFromBirthMark h f T p.1 p.2) := by
  let get : ReducedCellEvent → ℝ × ℝ := Sum.elim id (fun _ => (0, 0))
  let good : ReducedCellEvent → Prop := Sum.elim
    (fun p => 0 ≤ p.1 ∧ p.1 < h ∧ 0 ≤ p.2) (fun _ => False)
  have hget : Measurable get := measurable_id.sumElim measurable_const
  have hm : Measurable good := by
    apply Measurable.sumElim _ measurable_const
    apply measurableSet_setOfPred.mp
    exact (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_const).inter
        (measurableSet_le measurable_const measurable_snd))
  let Ω := ReducedCellEvent × (unitInterval × unitInterval)
  let E : Set Ω := {p | good p.1}
  have hE : MeasurableSet E := (hm.comp measurable_fst).setOf
  let b (p : E) := (get p.1.1).1
  let y (p : E) := (get p.1.1).2
  have hv (p : E) : 0 ≤ b p ∧ b p < h ∧ 0 ≤ y p := by
    have hc := p.2
    change good p.1.1 at hc
    cases he : p.1.1 <;> simp_all [good, b, y, get]
  have hby := hget.comp (measurable_fst.comp (measurable_subtype_coe : Measurable ((↑) : E → Ω)))
  have hb : Measurable b := measurable_fst.comp hby
  have hy : Measurable y := measurable_snd.comp hby
  have hU : Measurable (fun p : E => p.1.2.1) :=
    (measurable_fst.comp measurable_snd).comp measurable_subtype_coe
  have hV : Measurable (fun p : E => p.1.2.2) :=
    (measurable_snd.comp measurable_snd).comp measurable_subtype_coe
  have hc := measurable_clock P hb hy hU hv
  let c (p : E) : Cell := ⟨b p, y p, divisionTimeGeneral h f (b p) (y p) p.1.2.1⟩
  have hmc : Measurable c := measurable_comap_iff.mpr (hb.prodMk (hy.prodMk hc))
  have hsamp : Measurable (fun p : E => cellReducedEvent h f T (some (c p)) p.1.2.2) :=
    measurable_cellReducedEvent P T (measurable_some.comp hmc) hV (by
      intro p w hw
      cases hw
      exact ⟨(hv p).1, (hv p).2.1, (hv p).2.2, fun t ht => divisionTimeReal_bounds p.1.2.1 ht⟩)
  apply measurable_of_measurable_union_cover E Eᶜ hE hE.compl (union_compl_self E).ge
  · have he : (fun p : E => sampleFromBirthMark h f T p.1.1 p.1.2) =
        fun p => cellReducedEvent h f T (some (c p)) p.1.2.2 := by
      funext p
      have hp := p.2
      change good p.1.1 at hp
      cases he : p.1.1 <;> simp_all [sampleFromBirthMark, reducedEventSample, good, get, c, b, y]
    change Measurable (fun p : E => sampleFromBirthMark h f T p.1.1 p.1.2)
    rw [he]
    exact hsamp
  · have he : (fun p : ↥(Eᶜ : Set Ω) => sampleFromBirthMark h f T p.1.1 p.1.2) =
        fun _ => Sum.inr PUnit.unit := by
      funext p
      have hp := p.2
      change ¬ good p.1.1 at hp
      cases he : p.1.1 <;> simp_all [sampleFromBirthMark, good]
    change Measurable (fun p : ↥(Eᶜ : Set Ω) => sampleFromBirthMark h f T p.1.1 p.1.2)
    rw [he]
    exact measurable_const

/-- Append a generation by sampling one independent pair of uniforms per binary label,
using only the previously observed events to recover the birth data. -/
@[no_expose] def advanceTruncatedEvents (h : ℝ) (f : ℝ → ℝ → ℝ) (x T : ℝ) (q : ℕ)
    (p : TruncatedEventPrefix q × GenerationSeeds q) : TruncatedEventPrefix (q + 1) :=
  Fin.lastCases (fun u => sampleFromBirthMark h f T
    (truncatedBirthTable x (prefixEventsByWord p.1) u) (p.2 u false, p.2 u true)) p.1

private lemma measurable_advanceTruncatedEvents (P : TransferProfile h f)
    (x T : ℝ) (q : ℕ) : Measurable (advanceTruncatedEvents h f x T q) := by
  apply measurable_pi_iff.mpr
  refine Fin.lastCases ?_ (fun i => ?_)
  · apply measurable_pi_iff.mpr
    intro u
    have hb : Measurable (fun p : TruncatedEventPrefix q × GenerationSeeds q =>
        truncatedBirthTable x (prefixEventsByWord p.1) u) :=
      (measurable_pi_apply (u : Word)).comp ((measurable_truncatedBirthTable x).comp
        ((measurable_prefixEventsByWord q).comp measurable_fst))
    have hS : Measurable (fun p : TruncatedEventPrefix q × GenerationSeeds q => p.2 u) :=
      (measurable_pi_apply u).comp measurable_snd
    simp only [advanceTruncatedEvents, Fin.lastCases_last]
    exact (measurable_sampleFromBirthMark P T).comp
      (hb.prodMk (((measurable_pi_apply false).comp hS).prodMk ((measurable_pi_apply true).comp hS)))
  · simp only [advanceTruncatedEvents, Fin.lastCases_castSucc]
    exact (measurable_pi_apply i).comp (measurable_fst (β := GenerationSeeds q))

/-- The deterministic law update from one observed generation prefix to the next. -/
def truncatedGenerationStep (h : ℝ) (f : ℝ → ℝ → ℝ) (x T : ℝ) (q : ℕ)
    (μ : Measure (TruncatedEventPrefix q)) : Measure (TruncatedEventPrefix (q + 1)) :=
  (μ.prod (generationSeedMeasure q)).map (advanceTruncatedEvents h f x T q)

private lemma measurable_generalGenerationEvents (P : TransferProfile h f) {x : ℝ}
    (hx : 0 ≤ x) (T : ℝ) : Measurable (generalGenerationEvents h f x T) := by
  apply measurable_pi_iff.mpr
  intro k
  apply measurable_pi_iff.mpr
  intro u
  have hc : Measurable (fun ω : GeneralSeeds => generalCells h f x ω u) := by
    have he : (fun ω : GeneralSeeds => generalCells h f x ω u) =
      fun ω => generalCells h f x (ω.1, ω.1) u :=
      funext fun ω => generalCells_public_only ω u
    rw [he]
    exact measurable_generalCells P hx (S := (Prod.fst : GeneralSeeds → Seeds)) measurable_fst u
  exact measurable_cellReducedEvent P T hc (by fun_prop)
    (fun ω => generalCells_valid P.h_pos hx f ω u)

private def eventHistoryOfEarlier (h : ℝ) (f : ℝ → ℝ → ℝ) (x T : ℝ) (q : ℕ)
    (a : EarlierSeeds q) : TruncatedEventPrefix q :=
  let s := extendEarlierSeeds a
  fun _ u => cellReducedEvent h f T (generalCells h f x (s, s) u) (s (u, true))

private lemma measurable_eventHistoryOfEarlier (P : TransferProfile h f) {x : ℝ}
    (hx : 0 ≤ x) (T : ℝ) (q : ℕ) : Measurable (eventHistoryOfEarlier h f x T q) := by
  apply measurable_pi_iff.mpr
  intro _i
  apply measurable_pi_iff.mpr
  intro u
  let s := extendEarlierSeeds (q := q)
  have hs : Measurable s := measurable_extendEarlierSeeds q
  have hV : Measurable (fun a : EarlierSeeds q => s a ((u : Word), true)) :=
    (measurable_pi_apply ((u : Word), true)).comp hs
  exact measurable_cellReducedEvent P T (measurable_generalCells P hx hs u) hV
    (fun a => generalCells_valid P.h_pos hx f (s a, s a) u)

private lemma eventHistoryOfEarlier_eq {x T : ℝ} (q : ℕ) (ω : GeneralSeeds) :
    eventHistoryOfEarlier h f x T q (earlierSeeds q ω) =
      generationPrefix q (generalGenerationEvents h f x T ω) := by
  funext i u
  have hu := (mem_binaryWords u.2).1.trans_lt i.2
  change cellReducedEvent h f T
      (generalCells h f x (extendEarlierSeeds (earlierSeeds q ω),
        extendEarlierSeeds (earlierSeeds q ω)) u)
      (extendEarlierSeeds (earlierSeeds q ω) (u, true)) = _
  rw [← generalCells_public_only (extendEarlierSeeds (earlierSeeds q ω), ω.2) u,
    ← generalCells_eq_of_earlierSeeds ω hu]
  simp [extendEarlierSeeds, earlierSeeds, hu, generationPrefix, generalGenerationEvents]

private lemma advanceTruncatedEvents_eq (P : TransferProfile h f) {x T : ℝ}
    (hx : 0 ≤ x) (hT : 0 ≤ T) (q : ℕ) (ω : GeneralSeeds) :
    advanceTruncatedEvents h f x T q
      (generationPrefix q (generalGenerationEvents h f x T ω), generationSeeds q ω) =
      generationPrefix (q + 1) (generalGenerationEvents h f x T ω) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [advanceTruncatedEvents, Fin.lastCases_last]
    funext u
    rw [prefix_birth_eq P hx hT ω (q := q) u]
    change sampleFromBirthMark h f T _ (ω.1 (u, false), ω.1 (u, true)) =
      cellReducedEvent h f T (generalCells h f x ω u) (ω.1 (u, true))
    cases hc : generalCells h f x ω u with
    | none => simp [sampleFromBirthMark, cellReducedEvent]
    | some v =>
      have hv := generalCells_valid P.h_pos hx f ω u v hc
      by_cases hb : v.birth ≤ T
      · have hd := generalCells_division_eq ω u v hc
        simp [sampleFromBirthMark, reducedEventSample, cellReducedEvent, hb, hv.1, hv.2.1, hv.2.2.1, hd]
      · cases hd : v.division with
        | none => simp [sampleFromBirthMark, cellReducedEvent, hb, hd]
        | some t =>
          have ht : ¬ t ≤ T := fun ht => hb ((hv.2.2.2 t hd).1.trans ht)
          simp [sampleFromBirthMark, cellReducedEvent, hb, hd, ht]
  · simp [advanceTruncatedEvents, generationPrefix]

/-- The general construction obeys the generation transition on the observed truncated history. -/
lemma map_generalGenerationEvents_succ (P : TransferProfile h f) {x T : ℝ}
    (hx : 0 ≤ x) (hT : 0 ≤ T) (q : ℕ) :
    generalSeedMeasure.map (generationPrefix (q + 1) ∘ generalGenerationEvents h f x T) =
      truncatedGenerationStep h f x T q
        (generalSeedMeasure.map (generationPrefix q ∘ generalGenerationEvents h f x T)) := by
  let H (ω : GeneralSeeds) := generationPrefix q (generalGenerationEvents h f x T ω)
  let A := eventHistoryOfEarlier h f x T q
  have hA : Measurable A := measurable_eventHistoryOfEarlier P hx T q
  have hH : H = A ∘ earlierSeeds q := funext fun ω => (eventHistoryOfEarlier_eq q ω).symm
  have hmH : Measurable H := hH.symm ▸ hA.comp (measurable_earlierSeeds q)
  have hmG := measurable_generationSeeds q
  let g (ω : GeneralSeeds) := (earlierSeeds q ω, generationSeeds q ω)
  have hg : Measurable g := (measurable_earlierSeeds q).prodMk hmG
  have hp : generalSeedMeasure.map (fun ω => (H ω, generationSeeds q ω)) =
      (generalSeedMeasure.map H).prod (generationSeedMeasure q) := by
    have he : (fun ω => (H ω, generationSeeds q ω)) = Prod.map A id ∘ g := by rw [hH]; rfl
    rw [he, ← Measure.map_map (hA.prodMap measurable_id) hg]
    change (generalSeedMeasure.map (fun ω => (earlierSeeds q ω, generationSeeds q ω))).map
      (Prod.map A id) = _
    rw [map_earlierSeeds_generationSeeds, ← Measure.map_prod_map _ _ hA measurable_id,
      Measure.map_id, Measure.map_map hA (measurable_earlierSeeds q), hH]
  have he : generationPrefix (q + 1) ∘ generalGenerationEvents h f x T =
      advanceTruncatedEvents h f x T q ∘ (fun ω => (H ω, generationSeeds q ω)) :=
    funext fun ω => (advanceTruncatedEvents_eq P hx hT q ω).symm
  rw [he, ← Measure.map_map (measurable_advanceTruncatedEvents P x T q) (hmH.prodMk hmG), hp]
  rfl

/-- The law of the marked truncated skeleton is uniquely determined by the general
cell-system transition rule on finite generation prefixes. -/
lemma generalTruncatedSkeleton_law_unique (P : TransferProfile h f) {x T : ℝ}
    (hx : 0 ≤ x) (hT : 0 ≤ T)
    (ν : Measure (∀ q, GenerationLabel q → ReducedCellEvent)) [IsProbabilityMeasure ν]
    (hν : ∀ q, ν.map (generationPrefix (q + 1)) =
      truncatedGenerationStep h f x T q (ν.map (generationPrefix q))) :
    ν.map (truncatedSkeletonFromEvents x) =
      generalSeedMeasure.map (truncatedSkeletonFromEvents x ∘ generalGenerationEvents h f x T) := by
  let μ := generalSeedMeasure.map (generalGenerationEvents h f x T)
  have hμ : ∀ q, μ.map (generationPrefix (q + 1)) =
      truncatedGenerationStep h f x T q (μ.map (generationPrefix q)) := by
    intro q
    have hm := measurable_generalGenerationEvents P hx T
    change (generalSeedMeasure.map _).map _ =
      truncatedGenerationStep h f x T q ((generalSeedMeasure.map _).map _)
    rw [Measure.map_map (measurable_generationPrefix _) hm,
      Measure.map_map (measurable_generationPrefix _) hm]
    exact map_generalGenerationEvents_succ P hx hT q
  have he := truncatedSkeleton_law_unique x ν μ (truncatedGenerationStep h f x T) hν hμ
  rw [he]
  have hm := measurable_generalGenerationEvents P hx T
  exact Measure.map_map (measurable_truncatedSkeletonFromEvents x) hm

/-- On the general construction, the skeleton encoding records the actual births and divisions
through the chosen truncation time. -/
lemma truncatedSkeletonFromEvents_eq_generalCells (P : TransferProfile h f) {x T : ℝ}
    (hx : 0 ≤ x) (hT : 0 ≤ T) (ω : GeneralSeeds) (u : Word) :
    truncatedSkeletonFromEvents x (generalGenerationEvents h f x T ω) u =
      ((generalCells h f x ω u).elim (.inr PUnit.unit) (fun v =>
        if v.birth ≤ T then .inl (v.birth, v.mass) else .inr PUnit.unit),
       cellReducedEvent h f T (generalCells h f x ω u) (ω.1 (u, true))) := by
  have he : eventsByWord (generalGenerationEvents h f x T ω) = fun w =>
      cellReducedEvent h f T (generalCells h f x ω w) (ω.1 (w, true)) := by
    funext w
    by_cases hw : w ∈ binaryWords w.length
    · simp [eventsByWord, generalGenerationEvents, hw]
    · have hc : generalCells h f x ω w = none := by
        cases hc : generalCells h f x ω w with
        | none => rfl
        | some v =>
            exact (hw (mem_binaryWords_of_length rfl (generalCells_some_binary ω w v hc))).elim
      simp [eventsByWord, hw, hc, cellReducedEvent]
  rw [truncatedSkeletonFromEvents, he, truncatedBirthTable_eq_generalCells P hx hT]

end DerridaRetaux.Genealogy
