module

public import DerridaRetaux.Window.Modulus
public import DerridaRetaux.Window.CubicTail
public import DerridaRetaux.Entrance.LimitSystem

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.Order.AtTopBotIxx

/-!
# Compactness in the signed window

The lattice functions have jumps. We interpolate on the closed mesh cells before
applying Arzelà–Ascoli.
-/

@[expose] public section

open scoped Topology
open Set Filter MeasureTheory

namespace DerridaRetaux

/-- The rescaled positive-support coefficients in the signed window. -/
noncomputable def windowStep (m : ℕ) (Y : PMF ℕ) (N lam : ℝ) (t x : ℝ) : ℝ :=
  N ^ 2 * wPos m Y (criticalParameter m Y + lam / N ^ 2) ⌊N * t⌋₊ (⌊N * x⌋₊ + 1)

private noncomputable def lerp (a b u : ℝ) : ℝ :=
  (1 - u) * a + u * b

private noncomputable def linGrid (v : ℤ → ℝ) (x : ℝ) : ℝ :=
  lerp (v ⌊x⌋) (v (⌊x⌋ + 1)) (x - ⌊x⌋)

private theorem linGrid_cell (v : ℤ → ℝ) (k : ℤ) {x : ℝ}
    (hx : x ∈ Icc (k : ℝ) ((k : ℝ) + 1)) :
    linGrid v x = lerp (v k) (v (k + 1)) (x - k) := by
  rcases eq_or_lt_of_le hx.2 with h | h
  · rw [h, ← Int.cast_one, ← Int.cast_add]
    simp [linGrid, lerp, Int.cast_add]
  · have hk : ⌊x⌋ = k := Int.floor_eq_iff.mpr ⟨hx.1, h⟩
    simp [linGrid, hk]

private theorem locallyFinite_grid :
    LocallyFinite (fun k : ℤ => Icc (k : ℝ) ((k : ℝ) + 1)) := by
  refine locallyFinite_Icc_of_tendsto tendsto_intCast_atTop_atTop ?_
  exact tendsto_atBot_add_const_right _ 1 (tendsto_intCast_atBot_iff.2 tendsto_id)

private theorem iUnion_grid :
    (⋃ k : ℤ, Icc (k : ℝ) ((k : ℝ) + 1)) = univ := by
  apply eq_univ_of_forall
  intro x
  exact mem_iUnion.mpr ⟨⌊x⌋, Int.floor_le x, (Int.lt_floor_add_one x).le⟩

private noncomputable def bilinearGrid (v : ℤ → ℤ → ℝ) (z : ℝ × ℝ) : ℝ :=
  linGrid (fun k => linGrid (v k) z.2) z.1

private theorem continuous_bilinearGrid (v : ℤ → ℤ → ℝ) :
    Continuous (bilinearGrid v) := by
  apply (locallyFinite_grid.preimage_continuous continuous_fst).continuous
  · rw [← preimage_iUnion, iUnion_grid, preimage_univ]
  · intro k
    exact isClosed_Icc.preimage continuous_fst
  · intro k
    rw [show Prod.fst ⁻¹' Icc (k : ℝ) ((k : ℝ) + 1) =
        (⋃ l : ℤ, Prod.snd ⁻¹' Icc (l : ℝ) ((l : ℝ) + 1)) ∩
        Prod.fst ⁻¹' Icc (k : ℝ) ((k : ℝ) + 1) by
          rw [← preimage_iUnion, iUnion_grid, preimage_univ, univ_inter], iUnion_inter]
    apply (locallyFinite_grid.preimage_continuous continuous_snd |>.subset
      (fun _ => inter_subset_left)).continuousOn_iUnion
    · intro l
      exact (isClosed_Icc.preimage continuous_snd).inter (isClosed_Icc.preimage continuous_fst)
    · intro l
      refine ContinuousOn.congr (?_ : ContinuousOn (fun z : ℝ × ℝ =>
        lerp (lerp (v k l) (v k (l + 1)) (z.2 - l))
          (lerp (v (k + 1) l) (v (k + 1) (l + 1)) (z.2 - l)) (z.1 - k)) _) ?_
      · unfold lerp
        fun_prop
      · intro z hz
        simp only [bilinearGrid, linGrid_cell _ k hz.2, linGrid_cell _ l hz.1]

private noncomputable def windowInterpolant (m : ℕ) (Y : PMF ℕ) (N lam : ℝ)
    (z : ℝ × ℝ) : ℝ :=
  bilinearGrid (fun n j => N ^ 2 *
    wPos m Y (criticalParameter m Y + lam / N ^ 2) n.toNat (j.toNat + 1))
    (N * z.1, N * z.2)

private theorem continuous_windowInterpolant (m : ℕ) (Y : PMF ℕ) (N lam : ℝ) :
    Continuous (windowInterpolant m Y N lam) :=
  (continuous_bilinearGrid _).comp (by fun_prop)

private theorem abs_lerp_sub_le {a b u c E : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (ha : |a - c| ≤ E) (hb : |b - c| ≤ E) :
    |lerp a b u - c| ≤ E := by
  rw [show lerp a b u - c = (1 - u) * (a - c) + u * (b - c) by unfold lerp; ring]
  calc
    _ ≤ |(1 - u) * (a - c)| + |u * (b - c)| := abs_add_le _ _
    _ = (1 - u) * |a - c| + u * |b - c| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu.2), abs_of_nonneg hu.1]
    _ ≤ (1 - u) * E + u * E :=
      add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu.2))
        (mul_le_mul_of_nonneg_left hb hu.1)
    _ = E := by ring

private theorem rescaled_window_on_tail {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {Λ η : ℝ} (hΛ : 0 ≤ Λ) (hη : 0 < η) :
    ∃ T > (0 : ℝ), ∀ᶠ N : ℝ in atTop, 0 < N ∧
      ∀ lam : ℝ, |lam| ≤ Λ →
        criticalParameter m Y + lam / N ^ 2 ∈ Icc (0 : ℝ) 1 ∧
        ∀ n : ℕ, (n : ℝ) ≤ N * T + 1 →
          |criticalParameter m Y + lam / N ^ 2 - criticalParameter m Y| *
            (n + 1 : ℝ) ^ 2 ≤ η := by
  let pc := criticalParameter m Y
  let e := min pc (1 - pc)
  let T := min 1 (η / (4 * (Λ + 1)))
  have he : 0 < e := lt_min (criticalParameter_pos hh) (sub_pos.mpr hh.criticalParameter_lt_one)
  have ht : 0 < T := lt_min zero_lt_one (div_pos hη (by positivity))
  have ht1 : T ≤ 1 := min_le_left _ _
  have het : T ≤ η / (4 * (Λ + 1)) := min_le_right _ _
  refine ⟨T, ht, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (max (2 / T) (Λ / e)))] with N hN
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hNpos : 0 < N := zero_lt_one.trans_le hN1
  have hNt : 2 ≤ N * T :=
    (div_le_iff₀ ht).mp ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have hNe : Λ ≤ N * e :=
    (div_le_iff₀ he).mp ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  refine ⟨hNpos, fun lam hlam => ⟨?_, ?_⟩⟩
  · have hN2 : N ≤ N ^ 2 := by nlinarith [mul_nonneg hNpos.le (sub_nonneg.mpr hN1)]
    have hbound : |lam / N ^ 2| ≤ e := by
      rw [abs_div, abs_of_nonneg (sq_nonneg N)]
      apply (div_le_iff₀ (sq_pos_of_pos hNpos)).mpr
      have heN := mul_le_mul_of_nonneg_right hN2 he.le
      exact hlam.trans (hNe.trans (by simpa only [mul_comm] using heN))
    change pc + lam / N ^ 2 ∈ Icc (0 : ℝ) 1
    exact ⟨by linarith [(abs_le.mp hbound).1, min_le_left pc (1 - pc)],
      by linarith [(abs_le.mp hbound).2, min_le_right pc (1 - pc)]⟩
  · intro n hn
    have hn' : ((n : ℝ) + 1) / N ≤ 2 * T := by
      apply (div_le_iff₀ hNpos).mpr
      linarith
    have hsq : (((n : ℝ) + 1) / N) ^ 2 ≤ (2 * T) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hn' _
    have hΛt : T * (4 * (Λ + 1)) ≤ η := (le_div_iff₀ (by positivity)).mp het
    calc
      _ = |lam| * (((n : ℝ) + 1) / N) ^ 2 := by
        rw [add_comm (criticalParameter m Y), add_sub_cancel_right, abs_div, abs_of_nonneg (sq_nonneg N), div_pow]
        ring
      _ ≤ Λ * (2 * T) ^ 2 := mul_le_mul hlam hsq (sq_nonneg _) hΛ
      _ = (4 * Λ * T) * T := by ring
      _ ≤ T * (4 * (Λ + 1)) := by
        have haux : 0 ≤ 4 * Λ * T := by positivity
        calc
          _ ≤ (4 * Λ * T) * 1 := mul_le_mul_of_nonneg_left ht1 haux
          _ ≤ _ := by nlinarith
      _ ≤ η := hΛt

/-- An eventual oscillation estimate on each compact in an exhaustion is enough for
Arzelà–Ascoli. For each tolerance, continuity controls the finite prefix. -/
private theorem extract_on_compact_exhaustion
    {X : Type*} [MetricSpace X] [LocallyCompactSpace X] [SigmaCompactSpace X]
    (K : CompactExhaustion X) (F : ℕ → C(X, ℝ))
    (hbound : ∀ x, ∃ B : ℝ, ∀ i, |F i x| ≤ B)
    (hosc : ∀ n, ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ i in atTop,
      ∀ x ∈ K n, ∀ y ∈ K n, dist x y < δ → dist (F i x) (F i y) < ε) :
    ∃ (σ : ℕ → ℕ) (f : C(X, ℝ)), StrictMono σ ∧
      ∀ n, TendstoUniformlyOn (fun i x => F (σ i) x) f atTop (K n) := by
  classical
  have heq : Equicontinuous (fun i x => F i x) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := K.exists_mem_nhds x
    obtain ⟨δ, hδ, htail⟩ := hosc n ε hε
    obtain ⟨I, hI⟩ := eventually_atTop.mp htail
    have hpref : ∀ᶠ y in 𝓝 x, ∀ i ∈ Iio I, dist (F i x) (F i y) < ε :=
      (finite_Iio I).eventually_all.mpr fun i _ => by
        have h := ((F i).continuous.tendsto x) (Metric.ball_mem_nhds (F i x) hε)
        change ∀ᶠ y in 𝓝 x, F i y ∈ Metric.ball (F i x) ε at h
        simpa only [Metric.mem_ball, dist_comm] using h
    have hnear : ∀ᶠ y in 𝓝 x, ∀ i, dist (F i x) (F i y) < ε := by
      filter_upwards [hpref, hn, Metric.ball_mem_nhds x hδ] with y hy hyK hyδ
      intro i
      by_cases hi : i < I
      · exact hy i hi
      · exact hI i (le_of_not_gt hi) x (mem_of_mem_nhds hn) y hyK
          (by simpa [dist_comm] using hyδ)
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hnear
    exact ⟨r, hr, fun y hy => hsub hy⟩
  have hcompact : IsCompact (closure (range F)) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (𝔖 := {S : Set X | IsCompact S}) (F := fun f : C(X, ℝ) => (f : X → ℝ))
    · exact fun _ h => h
    · let := UniformOnFun.t2Space_of_covering (β := ℝ)
        (𝔖 := {S : Set X | IsCompact S})
        (eq_univ_iff_forall.mpr fun x => mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
      exact ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    · intro S _
      have hex (f : range F) : ∃ i, F i = f.1 := f.2
      choose index hindex using hex
      simpa only [Function.comp_def, hindex] using (heq.comp index).equicontinuousOn S
    · intro S _ x _
      obtain ⟨B, hB⟩ := hbound x
      refine ⟨Icc (-B) B, isCompact_Icc, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact abs_le.mp (hB i)
  obtain ⟨f, _, σ, hσ, hlim⟩ := hcompact.tendsto_subseq
    (x := F) (fun i => subset_closure (mem_range_self i))
  exact ⟨σ, f, hσ, fun n =>
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hlim _ (K.isCompact n)⟩

private theorem mesh_index_error {x : ℝ} (hx : 0 ≤ x) {j : ℤ}
    (hj : j = ⌊x⌋ ∨ j = ⌊x⌋ + 1) : |(j.toNat : ℝ) - x| ≤ 1 := by
  have hfloor : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx
  have hnonneg : 0 ≤ j := by rcases hj with rfl | rfl <;> omega
  have hcast : (j.toNat : ℝ) = (j : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnonneg]
  rw [hcast, abs_le]
  have h₁ := Int.floor_le x
  have h₂ := Int.lt_floor_add_one x
  rcases hj with rfl | rfl <;> push_cast <;> constructor <;> linarith

private theorem abs_bilinearGrid_sub_le (v : ℤ → ℤ → ℝ) (z : ℝ × ℝ) {c E : ℝ}
    (h : ∀ i j : ℤ, (i = ⌊z.1⌋ ∨ i = ⌊z.1⌋ + 1) →
      (j = ⌊z.2⌋ ∨ j = ⌊z.2⌋ + 1) → |v i j - c| ≤ E) :
    |bilinearGrid v z - c| ≤ E := by
  have hfrac (u : ℝ) : u - ⌊u⌋ ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le u), by linarith [Int.lt_floor_add_one u]⟩
  unfold bilinearGrid linGrid
  exact abs_lerp_sub_le (hfrac z.1)
    (abs_lerp_sub_le (hfrac z.2) (h _ _ (.inl rfl) (.inl rfl))
      (h _ _ (.inl rfl) (.inr rfl)))
    (abs_lerp_sub_le (hfrac z.2) (h _ _ (.inr rfl) (.inl rfl))
      (h _ _ (.inr rfl) (.inr rfl)))


private theorem ordered_mesh_quotient {N a r : ℝ} {u v n : ℕ} (hN : 0 < N)
    (ha : 0 < a) (hr : 0 ≤ r) (hn : a * N / 2 ≤ n) (huv : u ≤ v)
    (hdist : |(v : ℝ) - u| ≤ N * r + 2) :
    ((↑(v - u) : ℝ) + 1) / n ≤ (2 / a) * (r + 3 / N) := by
  have hn0 : 0 < (n : ℝ) := (by positivity : 0 < a * N / 2).trans_le hn
  have hdiff : (↑(v - u) : ℝ) + 1 ≤ N * r + 3 := by
    rw [Nat.cast_sub huv]
    linarith [(le_abs_self ((v : ℝ) - u)).trans hdist]
  apply (div_le_iff₀ hn0).mpr
  calc
    _ ≤ N * r + 3 := hdiff
    _ = ((2 / a) * (r + 3 / N)) * (a * N / 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)

private theorem scale_mesh_inequality {N a A B : ℝ} {n : ℕ}
    (hN : 0 < N) (ha : 0 < a) (hn : a * N / 2 ≤ n) (hA : 0 ≤ A)
    (h : (n : ℝ) ^ 2 * A ≤ B) :
    N ^ 2 * A ≤ (2 / a) ^ 2 * B := by
  have hNn : N ≤ (2 / a) * n := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ ha).2
    linarith
  calc
    _ ≤ ((2 / a) * n) ^ 2 * A :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hN.le hNn _) hA
    _ = (2 / a) ^ 2 * ((n : ℝ) ^ 2 * A) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)

/-- A rescaled estimate for arbitrary vertices, obtained by changing one coordinate
at a time. The extra mesh allowance covers the displacements to cell corners. -/
private theorem rescaled_vertex_oscillation {v : ℕ → ℕ → ℝ} {N a C r : ℝ}
    (hN : 0 < N) (ha : 0 < a) (hC : 0 ≤ C) (hr : 0 ≤ r)
    {n n' k k' : ℕ} (hn : a * N / 2 ≤ n) (hn' : a * N / 2 ≤ n')
    (ht : |(n' : ℝ) - n| ≤ N * r + 2) (hx : |(k' : ℝ) - k| ≤ N * r + 2)
    (hspace : ∀ u w : ℕ, u ≤ w →
      (n : ℝ) ^ 2 * |v n w - v n u| ≤ C * (((↑(w - u) : ℝ) + 1) / n) ^ (1 / 4 : ℝ))
    (htime : ∀ i j : ℕ, i ≤ j → (i = n ∧ j = n' ∨ i = n' ∧ j = n) →
      (i : ℝ) ^ 2 * |v j k' - v i k'| ≤
        C * ((↑(j - i) : ℝ) / i + (((↑(j - i) : ℝ) + 1) / i) ^ (1 / 4 : ℝ))) :
    N ^ 2 * |v n' k' - v n k| ≤
      (2 / a) ^ 2 * C * ((2 / a) * (r + 3 / N) + 2 * ((2 / a) * (r + 3 / N)) ^ (1 / 4 : ℝ)) := by
  let b := (2 / a) * (r + 3 / N)
  have hs₁ (u w : ℕ) (huw : u ≤ w) (hd : |(w : ℝ) - u| ≤ N * r + 2) :
      N ^ 2 * |v n w - v n u| ≤ (2 / a) ^ 2 * (C * b ^ (1 / 4 : ℝ)) := by
    have hn0 : 0 < (n : ℝ) := (by positivity : 0 < a * N / 2).trans_le hn
    refine scale_mesh_inequality hN ha hn (abs_nonneg _) ((hspace u w huw).trans ?_)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (ordered_mesh_quotient hN ha hr hn huw hd)
        (by norm_num)) hC
  have hs : N ^ 2 * |v n k' - v n k| ≤ (2 / a) ^ 2 * (C * b ^ (1 / 4 : ℝ)) := by
    rcases le_total k k' with h | h
    · exact hs₁ _ _ h hx
    · rw [abs_sub_comm]
      exact hs₁ _ _ h (by simpa only [abs_sub_comm] using hx)
  have ht₁ (i j : ℕ) (hij : i ≤ j) (hi : a * N / 2 ≤ i)
      (hd : |(j : ℝ) - i| ≤ N * r + 2) (hij' : i = n ∧ j = n' ∨ i = n' ∧ j = n) :
      N ^ 2 * |v j k' - v i k'| ≤ (2 / a) ^ 2 * (C * (b + b ^ (1 / 4 : ℝ))) := by
    have hi0 : 0 < (i : ℝ) := (by positivity : 0 < a * N / 2).trans_le hi
    have hratio := ordered_mesh_quotient hN ha hr hi hij hd
    refine scale_mesh_inequality hN ha hi (abs_nonneg _) ((htime i j hij hij').trans ?_)
    apply mul_le_mul_of_nonneg_left _ hC
    exact add_le_add ((div_le_div_of_nonneg_right (by linarith) hi0.le).trans hratio)
      (Real.rpow_le_rpow (by positivity) hratio (by norm_num))
  have ht' : N ^ 2 * |v n' k' - v n k'| ≤ (2 / a) ^ 2 * (C * (b + b ^ (1 / 4 : ℝ))) := by
    rcases le_total n n' with h | h
    · exact ht₁ _ _ h hn ht (Or.inl ⟨rfl, rfl⟩)
    · rw [abs_sub_comm]
      exact ht₁ _ _ h hn' (by simpa only [abs_sub_comm] using ht) (Or.inr ⟨rfl, rfl⟩)
  calc
    _ ≤ N ^ 2 * (|v n' k' - v n k'| + |v n k' - v n k|) :=
      mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (sq_nonneg _)
    _ ≤ _ := by
      rw [mul_add]
      convert add_le_add ht' hs using 1
      dsimp [b]
      ring

private theorem abs_bilinearGrid_sub_bilinearGrid_le (v : ℤ → ℤ → ℝ) (z z' : ℝ × ℝ) {E : ℝ}
    (h : ∀ i j i' j' : ℤ, (i = ⌊z.1⌋ ∨ i = ⌊z.1⌋ + 1) →
      (j = ⌊z.2⌋ ∨ j = ⌊z.2⌋ + 1) →
      (i' = ⌊z'.1⌋ ∨ i' = ⌊z'.1⌋ + 1) →
      (j' = ⌊z'.2⌋ ∨ j' = ⌊z'.2⌋ + 1) → |v i j - v i' j'| ≤ E) :
    |bilinearGrid v z - bilinearGrid v z'| ≤ E := by
  apply abs_bilinearGrid_sub_le
  intro i j hi hj
  rw [abs_sub_comm]
  apply abs_bilinearGrid_sub_le
  intro i' j' hi' hj'
  rw [abs_sub_comm]
  exact h i j i' j' hi hj hi' hj'

private theorem mesh_index_dist {N x y : ℝ} (hN : 0 < N) (hx : 0 ≤ x) (hy : 0 ≤ y)
    {k l : ℤ} (hk : k = ⌊N * x⌋ ∨ k = ⌊N * x⌋ + 1)
    (hl : l = ⌊N * y⌋ ∨ l = ⌊N * y⌋ + 1) :
    |(l.toNat : ℝ) - (k.toNat : ℝ)| ≤ N * |y - x| + 2 := by
  have h₁ := mesh_index_error (mul_nonneg hN.le hx) hk
  have h₂ := mesh_index_error (mul_nonneg hN.le hy) hl
  have h₃ : |N * y - N * x| = N * |y - x| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hN.le]
  calc
    _ ≤ |(l.toNat : ℝ) - N * y| + |N * y - (k.toNat : ℝ)| := abs_sub_le _ _ _
    _ ≤ |(l.toNat : ℝ) - N * y| + (|N * y - N * x| + |N * x - (k.toNat : ℝ)|) :=
      add_le_add_right (abs_sub_le _ _ _) _
    _ ≤ _ := by
      rw [h₃, abs_sub_comm (N * x)]
      linarith


private noncomputable def meshOscillation (a C u : ℝ) : ℝ :=
  (2 / a) ^ 2 * C * ((2 / a) * u + 2 * ((2 / a) * u) ^ (1 / 4 : ℝ))

private theorem continuous_meshOscillation (a C : ℝ) : Continuous (meshOscillation a C) := by
  unfold meshOscillation
  have h : Continuous (fun u : ℝ => ((2 / a) * u) ^ (1 / 4 : ℝ)) :=
    (continuous_const.mul continuous_id).rpow_const (fun _ => Or.inr (by norm_num))
  exact continuous_const.mul ((continuous_const.mul continuous_id).add (continuous_const.mul h))

private theorem meshOscillation_zero (a C : ℝ) : meshOscillation a C 0 = 0 := by
  simp [meshOscillation]

private theorem mesh_generation_mem {N a T : ℝ} (hN : 0 < N) (ha : 0 < a)
    (hNa : 2 ≤ a * N) {z : ℝ} (hz : z ∈ Icc a T) {j : ℤ}
    (hj : j = ⌊N * z⌋ ∨ j = ⌊N * z⌋ + 1) :
    a * N / 2 ≤ (j.toNat : ℝ) ∧ (j.toNat : ℝ) ≤ N * T + 1 := by
  have herror := mesh_index_error (mul_nonneg hN.le (ha.le.trans hz.1)) hj
  have ht := mul_le_mul_of_nonneg_left hz.1 hN.le
  have hT := mul_le_mul_of_nonneg_left hz.2 hN.le
  constructor <;> linarith [(abs_le.mp herror).1, (abs_le.mp herror).2]

private theorem windowInterpolation_estimates {m : ℕ} {Y : PMF ℕ}
    {η₁ η₂ C₁ C₂ N lam a T : ℝ}
    (hN : 0 < N) (ha : 0 < a) (hNa : 2 ≤ a * N) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hUpper : ∀ (p : ℝ) (n : ℕ), p ∈ Icc (0 : ℝ) 1 →
      |p - criticalParameter m Y| * (n + 1 : ℝ) ^ 2 ≤ η₁ →
      (∀ k : ℕ, 1 ≤ k → 0 ≤ coeff m Y p n k ∧
        coeff m Y p n k ≤ C₁ * (n + 1 : ℝ) / ((n : ℝ) + k + 1) ^ 3) ∧
      (0 ≤ survival m Y p n ∧ survival m Y p n ≤ C₁ / (n + 1 : ℝ) ^ 2))
    (hMod : ∀ (p : ℝ) (n : ℕ), p ∈ Icc (0 : ℝ) 1 → 1 ≤ n →
      |p - criticalParameter m Y| * (n + 1 : ℝ) ^ 2 ≤ η₂ →
      ∀ k : ℕ, 1 ≤ k →
        (∀ l : ℕ, (n : ℝ) ^ 2 * |coeff m Y p n (k + l) - coeff m Y p n k| ≤
          C₂ * (((l : ℝ) + 1) / n) ^ (1 / 4 : ℝ)) ∧
        (∀ i : ℕ, |p - criticalParameter m Y| * ((n + i : ℕ) + 1 : ℝ) ^ 2 ≤ η₂ →
          (n : ℝ) ^ 2 * |coeff m Y p (n + i) k - coeff m Y p n k| ≤
            C₂ * ((i : ℝ) / n + (((i : ℝ) + 1) / n) ^ (1 / 4 : ℝ))))
    (hp : criticalParameter m Y + lam / N ^ 2 ∈ Icc (0 : ℝ) 1)
    (hw : ∀ n : ℕ, (n : ℝ) ≤ N * T + 1 →
      |criticalParameter m Y + lam / N ^ 2 - criticalParameter m Y| * (n + 1 : ℝ) ^ 2 ≤
        min η₁ η₂) :
    (∀ z ∈ Icc a T ×ˢ Ici (0 : ℝ),
      |windowInterpolant m Y N lam z| ≤ (2 / a) ^ 2 * C₁ ∧
      |windowInterpolant m Y N lam z - windowStep m Y N lam z.1 z.2| ≤
        meshOscillation a C₂ (3 / N)) ∧
    ∀ z ∈ Icc a T ×ˢ Ici (0 : ℝ), ∀ z' ∈ Icc a T ×ˢ Ici (0 : ℝ),
      |windowInterpolant m Y N lam z' - windowInterpolant m Y N lam z| ≤
        meshOscillation a C₂ (dist z z' + 3 / N) := by
  let p := criticalParameter m Y + lam / N ^ 2
  let v : ℕ → ℕ → ℝ := fun n k => wPos m Y p n (k + 1)
  let V : ℤ → ℤ → ℝ := fun i j => N ^ 2 * v i.toNat j.toNat
  have hpositive {n : ℕ} (hn : a * N / 2 ≤ (n : ℝ)) : 1 ≤ n := by
    exact_mod_cast (show (1 : ℝ) ≤ n by linarith)
  have hv (z z' : ℝ × ℝ) (hz : z ∈ Icc a T ×ˢ Ici (0 : ℝ))
      (hz' : z' ∈ Icc a T ×ˢ Ici (0 : ℝ))
      (i j i' j' : ℤ)
      (hi : i = ⌊N * z.1⌋ ∨ i = ⌊N * z.1⌋ + 1)
      (hj : j = ⌊N * z.2⌋ ∨ j = ⌊N * z.2⌋ + 1)
      (hi' : i' = ⌊N * z'.1⌋ ∨ i' = ⌊N * z'.1⌋ + 1)
      (hj' : j' = ⌊N * z'.2⌋ ∨ j' = ⌊N * z'.2⌋ + 1) :
      |V i' j' - V i j| ≤ meshOscillation a C₂ (dist z z' + 3 / N) := by
    have hn := mesh_generation_mem hN ha hNa hz.1 hi
    have hn' := mesh_generation_mem hN ha hNa hz'.1 hi'
    have ht := mesh_index_dist hN (ha.le.trans hz.1.1) (ha.le.trans hz'.1.1) hi hi'
    have hx := mesh_index_dist hN hz.2 hz'.2 hj hj'
    have ht' : |z'.1 - z.1| ≤ dist z z' := by
      rw [← Real.dist_eq, dist_comm z'.1 z.1, Prod.dist_eq]
      exact le_max_left _ _
    have hx' : |z'.2 - z.2| ≤ dist z z' := by
      rw [← Real.dist_eq, dist_comm z'.2 z.2, Prod.dist_eq]
      exact le_max_right _ _
    change |N ^ 2 * v i'.toNat j'.toNat - N ^ 2 * v i.toNat j.toNat| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg N)]
    apply rescaled_vertex_oscillation hN ha hC₂ dist_nonneg hn.1 hn'.1
    · exact ht.trans (by gcongr)
    · exact hx.trans (by gcongr)
    · intro u w huw
      have hh := (hMod p i.toNat hp (hpositive hn.1)
        ((hw _ hn.2).trans (min_le_right _ _)) (u + 1) (by omega)).1 (w - u)
      rw [show u + 1 + (w - u) = w + 1 by omega] at hh
      simpa only [v, wPos_of_ne_zero _ _ _ _ (Nat.succ_ne_zero _)] using hh
    · intro u w huw hpair
      have hu : a * N / 2 ≤ (u : ℝ) := by
        rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hn.1
        · exact hn'.1
      have huT : (u : ℝ) ≤ N * T + 1 := by
        rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hn.2
        · exact hn'.2
      have hwT : (w : ℝ) ≤ N * T + 1 := by
        rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact hn'.2
        · exact hn.2
      have hfin : u + (w - u) = w := Nat.add_sub_of_le huw
      have hh := (hMod p u hp (hpositive hu) ((hw _ huT).trans (min_le_right _ _))
        (j'.toNat + 1) (by omega)).2 (w - u)
          (by simpa only [hfin] using (hw _ hwT).trans (min_le_right η₁ η₂))
      simpa only [v, wPos_of_ne_zero _ _ _ _ (Nat.succ_ne_zero _), hfin] using hh
  constructor
  · intro z hz
    constructor
    · have h := abs_bilinearGrid_sub_le V (N * z.1, N * z.2)
        (c := 0) (E := (2 / a) ^ 2 * C₁)
      simpa only [sub_zero, windowInterpolant] using h (by
        intro i j hi _
        have hn := mesh_generation_mem hN ha hNa hz.1 hi
        have hb := (hUpper p i.toNat hp
          ((hw _ hn.2).trans (min_le_left _ _))).1 (j.toNat + 1) (by omega)
        change |N ^ 2 * wPos m Y p i.toNat (j.toNat + 1) - 0| ≤ _
        rw [sub_zero, wPos_of_ne_zero _ _ _ _ (Nat.succ_ne_zero _),
          abs_of_nonneg (mul_nonneg (sq_nonneg N) hb.1)]
        apply scale_mesh_inequality hN ha hn.1 hb.1
        have hbden : 0 < ((i.toNat : ℝ) + (j.toNat + 1 : ℕ) + 1) ^ 3 := by positivity
        calc
          _ ≤ (i.toNat : ℝ) ^ 2 * (C₁ * (i.toNat + 1 : ℝ) /
              ((i.toNat : ℝ) + (j.toNat + 1 : ℕ) + 1) ^ 3) :=
            mul_le_mul_of_nonneg_left hb.2 (sq_nonneg _)
          _ ≤ C₁ := by
            rw [← mul_div_assoc]
            apply (div_le_iff₀ hbden).mpr
            have h₀ : (i.toNat : ℝ) ≤ (i.toNat + 1 : ℝ) := by linarith
            have h₁ : (i.toNat + 1 : ℝ) ≤ (i.toNat : ℝ) + (j.toNat + 1 : ℕ) + 1 := by
              linarith [Nat.cast_nonneg (α := ℝ) (j.toNat + 1)]
            calc
              _ ≤ C₁ * (i.toNat + 1 : ℝ) ^ 3 := by
                calc
                  _ ≤ (i.toNat + 1 : ℝ) ^ 2 * (C₁ * (i.toNat + 1 : ℝ)) := by gcongr
                  _ = _ := by ring
              _ ≤ _ := by gcongr)
    · change |bilinearGrid V (N * z.1, N * z.2) -
        V ⌊N * z.1⌋ ⌊N * z.2⌋| ≤ _
      apply abs_bilinearGrid_sub_le
      intro i j hi hj
      simpa only [dist_self, zero_add] using
        hv z z hz hz _ _ _ _ (.inl rfl) (.inl rfl) hi hj
  · intro z hz z' hz'
    change |bilinearGrid V (N * z'.1, N * z'.2) - bilinearGrid V (N * z.1, N * z.2)| ≤ _
    apply abs_bilinearGrid_sub_bilinearGrid_le
    intro i j i' j' hi hj hi' hj'
    exact hv z z' hz hz' i' j' i j hi' hj' hi hj


/-- The compactness part of `lem:compact`. The common time horizon is chosen before
the input sequence. The extracted step functions converge uniformly on every compact
subset of the time-space domain, including its spatial boundary. -/
theorem window_subseq_compact {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    ∃ T > (0 : ℝ), ∀ (N lam : ℕ → ℝ), Tendsto N atTop atTop →
      (∀ᶠ i in atTop, |lam i| ≤ Λ) →
      ∃ (σ : ℕ → ℕ) (f : ℝ → ℝ → ℝ), StrictMono σ ∧
        ContinuousOn (Function.uncurry f) (Ioo 0 T ×ˢ Ici 0) ∧
        (∀ t ∈ Ioo 0 T, ∀ x ≥ 0, 0 ≤ f t x) ∧
        ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ioo 0 T ×ˢ Ici 0 →
          TendstoUniformlyOn (fun i z => windowStep m Y (N (σ i)) (lam (σ i)) z.1 z.2)
            (Function.uncurry f) atTop K := by
  classical
  obtain ⟨η₁, C₁, hη₁, hC₁, hUpper⟩ := upper hh
  obtain ⟨η₂, C₂, hη₂, hC₂, hMod⟩ := modulus hh
  obtain ⟨T, hT, hSafe⟩ := rescaled_window_on_tail hh hΛ (lt_min hη₁ hη₂)
  refine ⟨T, hT, ?_⟩
  intro N lam hN hLam
  let D : Set (ℝ × ℝ) := Ioo 0 T ×ˢ Ici 0
  have hD : IsLocallyClosed D :=
    ⟨Prod.fst ⁻¹' Ioo 0 T, Prod.snd ⁻¹' Ici 0,
      isOpen_Ioo.preimage continuous_fst, isClosed_Ici.preimage continuous_snd, rfl⟩
  let := hD.locallyCompactSpace
  let K := CompactExhaustion.choice D
  let F : ℕ → C(D, ℝ) := fun i =>
    ⟨fun z => windowInterpolant m Y (N i) (lam i) z,
      (continuous_windowInterpolant m Y (N i) (lam i)).comp continuous_subtype_val⟩
  have hEst (a : ℝ) (ha : 0 < a) : ∀ᶠ i : ℕ in atTop,
      (∀ z ∈ Icc a T ×ˢ Ici (0 : ℝ),
        |windowInterpolant m Y (N i) (lam i) z| ≤ (2 / a) ^ 2 * C₁ ∧
        |windowInterpolant m Y (N i) (lam i) z - windowStep m Y (N i) (lam i) z.1 z.2| ≤
          meshOscillation a C₂ (3 / N i)) ∧
      ∀ z ∈ Icc a T ×ˢ Ici (0 : ℝ), ∀ z' ∈ Icc a T ×ˢ Ici (0 : ℝ),
        |windowInterpolant m Y (N i) (lam i) z' - windowInterpolant m Y (N i) (lam i) z| ≤
          meshOscillation a C₂ (dist z z' + 3 / N i) := by
    filter_upwards [hN.eventually hSafe, hN.eventually (eventually_ge_atTop (2 / a)), hLam]
      with i hi hia hiLam
    exact windowInterpolation_estimates hi.1 ha
      (by linarith [(div_le_iff₀ ha).mp hia]) (zero_le_one.trans hC₁) (zero_le_one.trans hC₂)
      hUpper hMod (hi.2 _ hiLam).1 (hi.2 _ hiLam).2
  have hSmall : Tendsto (fun i => 3 / N i) atTop (𝓝 (0 : ℝ)) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := (3 : ℝ))).mul (tendsto_inv_atTop_zero.comp hN)
  have hStrip {L : Set D} (hL : IsCompact L) :
      ∃ a > (0 : ℝ), ∀ z ∈ L, (z : ℝ × ℝ) ∈ Icc a T ×ˢ Ici 0 := by
    rcases L.eq_empty_or_nonempty with rfl | hne
    · exact ⟨T, hT, fun _ hz => hz.elim⟩
    · obtain ⟨z, _, hz⟩ := hL.exists_isMinOn hne (continuous_fst.comp continuous_subtype_val).continuousOn
      exact ⟨z.1.1, z.2.1.1, fun w hw => ⟨⟨hz hw, w.2.1.2.le⟩, w.2.2⟩⟩
  have hBound (z : D) : ∃ B : ℝ, ∀ i, |F i z| ≤ B := by
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (hEst z.1.1 z.2.1.1)
    obtain ⟨B, hB⟩ := ((finite_Iio J).image (fun i => |F i z|)).bddAbove
    refine ⟨max B ((2 / z.1.1) ^ 2 * C₁), fun i => ?_⟩
    by_cases hi : i < J
    · exact (hB (mem_image_of_mem _ hi)).trans (le_max_left _ _)
    · exact ((hJ i (le_of_not_gt hi)).1 z ⟨⟨le_rfl, z.2.1.2.le⟩, z.2.2⟩).1.trans
        (le_max_right _ _)
  obtain ⟨σ, L, hσ, hConv⟩ := extract_on_compact_exhaustion K F hBound (by
    intro n ε hε
    obtain ⟨a, ha, hKA⟩ := hStrip (K.isCompact n)
    have hnear : {u : ℝ | meshOscillation a C₂ u < ε} ∈ 𝓝 0 := by
      exact (continuous_meshOscillation a C₂).continuousAt.tendsto
        (Iio_mem_nhds (by simpa [meshOscillation_zero] using hε))
    obtain ⟨r, hr, hrε⟩ := Metric.mem_nhds_iff.mp hnear
    refine ⟨r / 2, by positivity, ?_⟩
    filter_upwards [hEst a ha, hSmall.eventually_lt_const (half_pos hr),
      hN.eventually (eventually_gt_atTop (0 : ℝ))] with i hi hsmall hNi
    intro x hx y hy hxy
    have hmore : dist x y + 3 / N i ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      linarith
    have hle := hi.2 x (hKA x hx) y (hKA y hy)
    change dist (windowInterpolant m Y (N i) (lam i) x)
      (windowInterpolant m Y (N i) (lam i) y) < ε
    rw [dist_comm, Real.dist_eq]
    exact hle.trans_lt (hrε hmore))
  let f : ℝ → ℝ → ℝ := fun t x =>
    if h : (t, x) ∈ D then L ⟨(t, x), h⟩ else 0
  have hf : ∀ z : D, f z.1.1 z.1.2 = L z := fun z => dite_eq_left z.2
  have hCont : ContinuousOn (Function.uncurry f) D := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact L.continuous.congr (fun z => (hf z).symm)
  have hUniform (A : Set (ℝ × ℝ)) (hA : IsCompact A) (hAD : A ⊆ D) :
      TendstoUniformlyOn (fun i z => windowStep m Y (N (σ i)) (lam (σ i)) z.1 z.2)
        (Function.uncurry f) atTop A := by
    have hpre : IsCompact (Subtype.val ⁻¹' A : Set D) :=
      Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hA (by
        simpa only [Subtype.range_coe] using hAD)
    obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hpre
    obtain ⟨a, ha, hKA⟩ := hStrip (K.isCompact n)
    have hclose := (continuous_meshOscillation a C₂).continuousAt.tendsto.comp
      (hSmall.comp hσ.tendsto_atTop)
    rw [meshOscillation_zero] at hclose
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hσ.tendsto_atTop.eventually (hEst a ha),
      hclose.eventually_lt_const (half_pos hε),
      Metric.tendstoUniformlyOn_iff.mp (hConv n) (ε / 2) (half_pos hε)] with i hi herr hconv
    intro z hz
    let zD : D := ⟨z, hAD hz⟩
    have hzK : zD ∈ K n := hn hz
    have hstep := ((hi.1 z (hKA zD hzK)).2).trans_lt herr
    have hlim := hconv zD hzK
    rw [dist_comm]
    change dist (windowStep m Y (N (σ i)) (lam (σ i)) z.1 z.2) (f z.1 z.2) < ε
    rw [show f z.1 z.2 = L zD from hf zD]
    apply (dist_triangle _ (windowInterpolant m Y (N (σ i)) (lam (σ i)) z) _).trans_lt
    have hstep' : dist (windowStep m Y (N (σ i)) (lam (σ i)) z.1 z.2)
        (windowInterpolant m Y (N (σ i)) (lam (σ i)) z) < ε / 2 := by
      simpa only [Real.dist_eq, abs_sub_comm] using hstep
    have hlim' : dist (windowInterpolant m Y (N (σ i)) (lam (σ i)) z) (L zD) < ε / 2 := by
      rw [dist_comm]
      exact hlim
    exact (add_lt_add hstep' hlim').trans_le (by linarith)
  refine ⟨σ, f, hσ, hCont, ?_, hUniform⟩
  intro t ht x hx
  have htx : (t, x) ∈ D := ⟨ht, hx⟩
  have hconv := (hUniform {(t, x)} isCompact_singleton (singleton_subset_iff.mpr htx)).tendsto_at
    (mem_singleton (t, x))
  apply ge_of_tendsto' hconv
  intro i
  unfold windowStep
  apply mul_nonneg (sq_nonneg _)
  rw [wPos_of_ne_zero _ _ _ _ (Nat.succ_ne_zero _)]
  exact coeff_nonneg (by have := hh.two_le; omega) _ _ _ _

private theorem wPos_nonneg_of_hyp {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    (p : ℝ) (n k : ℕ) : 0 ≤ wPos m Y p n k := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [wPos_of_ne_zero _ _ _ _ hk]
    exact coeff_nonneg (by have := hh.two_le; omega) _ _ _ _

private theorem measurable_windowStep (m : ℕ) (Y : PMF ℕ) (N lam t : ℝ) :
    Measurable (windowStep m Y N lam t) := by
  unfold windowStep
  exact measurable_const.mul
    ((measurable_of_countable (f := fun k : ℕ =>
      wPos m Y (criticalParameter m Y + lam / N ^ 2) ⌊N * t⌋₊ (k + 1))).comp
        (Nat.measurable_floor.comp (measurable_const.mul measurable_id)))

set_option maxHeartbeats 800000 in
/-- Bound a weighted integral by the corresponding lattice sum. At the right
endpoint of the cell the coordinate is at most `(k + 1) / N`. -/
private theorem windowStep_lintegral_le {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {N lam t R b : ℝ} (hN : 0 < N) (hR : 0 ≤ R) (hb : b ≤ N * R)
    {j : ℕ} (hj : j ≤ 3)
    (hp : criticalParameter m Y + lam / N ^ 2 ∈ Icc (0 : ℝ) 1) :
    (∫⁻ x in Ioi R, ENNReal.ofReal (x ^ j * windowStep m Y N lam t x)) ≤
      ENNReal.ofReal ((N / N ^ j) * ∑' k : ℕ,
        if b < (k : ℝ) then
          (k : ℝ) ^ j * wPos m Y (criticalParameter m Y + lam / N ^ 2) ⌊N * t⌋₊ k else 0) := by
  classical
  let p := criticalParameter m Y + lam / N ^ 2
  let n := ⌊N * t⌋₊
  let w := wPos m Y p n
  let cell : ℕ → Set ℝ := fun k => Ico ((k : ℝ) / N) (((k : ℝ) + 1) / N)
  let s : ℕ → Set ℝ := fun k => cell k ∩ Ioi R
  let a : ℕ → ℝ := fun k => if b < (k : ℝ) then (k : ℝ) ^ j * w k else 0
  have ha (k : ℕ) : 0 ≤ a k := by
    unfold a
    split
    · exact mul_nonneg (by positivity) (wPos_nonneg_of_hyp hh _ _ _)
    · rfl
  have haSum : Summable a := by
    apply (summable_nat_add_iff 1).mp
    have hsum := summable_tiltedMoment hh hp.1 hp.2 hj n
    apply Summable.of_nonneg_of_le (fun k => ha (k + 1)) _ hsum
    intro k
    unfold a w
    rw [wPos_of_ne_zero _ _ _ _ (Nat.succ_ne_zero _)]
    split
    · rfl
    · exact mul_nonneg (by positivity) (coeff_nonneg (by have := hh.two_le; omega) _ _ _ _)
  have hsUnion : (⋃ k, s k) = Ioi R := by
    ext x
    constructor
    · exact fun hx => (mem_iUnion.mp hx).choose_spec.2
    · intro hx
      have hx0 : 0 ≤ x := hR.trans hx.le
      refine mem_iUnion.mpr ⟨⌊N * x⌋₊, ⟨?_, ?_⟩, hx⟩
      · have h := Nat.floor_le (mul_nonneg hN.le hx0)
        exact (div_le_iff₀ hN).mpr (by simpa only [mul_comm N] using h)
      · exact (lt_div_iff₀ hN).mpr (by simpa only [mul_comm N] using Nat.lt_floor_add_one (N * x))
  have hs k : (∫⁻ x in s k, ENNReal.ofReal (x ^ j * windowStep m Y N lam t x)) ≤
      ENNReal.ofReal ((N / N ^ j) * a (k + 1)) := by
    by_cases hk : b < ((k + 1 : ℕ) : ℝ)
    · have hk0 : 0 ≤ w (k + 1) := wPos_nonneg_of_hyp hh _ _ _
      have hdom (x : ℝ) (hx : x ∈ s k) :
          ENNReal.ofReal (x ^ j * windowStep m Y N lam t x) ≤
            ENNReal.ofReal ((((k : ℝ) + 1) / N) ^ j * (N ^ 2 * w (k + 1))) := by
        have hx0 : 0 ≤ x := hR.trans hx.2.le
        have hfloor : ⌊N * x⌋₊ = k := (Nat.floor_eq_iff (mul_nonneg hN.le hx0)).mpr
          ⟨by simpa only [mul_comm N] using (div_le_iff₀ hN).mp hx.1.1,
           by simpa only [mul_comm N] using (lt_div_iff₀ hN).mp hx.1.2⟩
        unfold windowStep
        rw [hfloor]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hx.1.2.le _) (mul_nonneg (sq_nonneg _) hk0))
      calc
        _ ≤ ∫⁻ _ in s k, ENNReal.ofReal ((((k : ℝ) + 1) / N) ^ j * (N ^ 2 * w (k + 1))) :=
          setLIntegral_mono' (measurableSet_Ico.inter measurableSet_Ioi) hdom
        _ ≤ ∫⁻ _ in cell k, ENNReal.ofReal ((((k : ℝ) + 1) / N) ^ j * (N ^ 2 * w (k + 1))) :=
          lintegral_mono_set inter_subset_left
        _ = _ := by
          rw [setLIntegral_const, show volume (cell k) = ENNReal.ofReal (1 / N) by
            dsimp [cell]
            rw [Real.volume_Ico, ← sub_div, add_sub_cancel_left]]
          rw [← ENNReal.ofReal_mul (show 0 ≤ (((k : ℝ) + 1) / N) ^ j * (N ^ 2 * w (k + 1)) from
            mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) hk0))]
          simp only [a, ite_eq_left hk, Nat.cast_add, Nat.cast_one, div_pow]
          congr 1
          field_simp
    · have hsempty : s k = ∅ := eq_empty_of_forall_notMem fun x hx => hk (by
        push_cast
        have hlt := (lt_div_iff₀ hN).mp hx.1.2
        exact hb.trans_lt ((mul_lt_mul_of_pos_left hx.2 hN).trans (by simpa only [mul_comm N] using hlt)))
      simp [hsempty]
  have hscale : ∀ k, 0 ≤ (N / N ^ j) * a (k + 1) := fun k =>
    mul_nonneg (by positivity) (ha _)
  have hshift : (∑' k : ℕ, a (k + 1)) = ∑' k : ℕ, a k := by
    have ha0 : a 0 = 0 := by simp [a, w]
    have H : (∑' k : ℕ, a k) = a 0 + ∑' k : ℕ, a (k + 1) :=
      tsum_eq_zero_add' ((summable_nat_add_iff 1).mpr haSum)
    rw [ha0, zero_add] at H
    exact H.symm
  calc
    _ = ∫⁻ x in ⋃ k, s k, ENNReal.ofReal (x ^ j * windowStep m Y N lam t x) := by rw [hsUnion]
    _ ≤ ∑' k, ∫⁻ x in s k, ENNReal.ofReal (x ^ j * windowStep m Y N lam t x) :=
      lintegral_iUnion_le s _
    _ ≤ ∑' k, ENNReal.ofReal ((N / N ^ j) * a (k + 1)) := ENNReal.tsum_le_tsum hs
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hscale
        (((summable_nat_add_iff 1).mpr haSum).mul_left _), tsum_mul_left, hshift]


private theorem windowStep_integrableOn {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {N lam : ℝ} (hN : 0 < N)
    (hp : criticalParameter m Y + lam / N ^ 2 ∈ Icc (0 : ℝ) 1)
    (t : ℝ) {j : ℕ} (hj : j ≤ 3) :
    IntegrableOn (fun x => x ^ j * windowStep m Y N lam t x) (Ioi 0) := by
  have hlo : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun x =>
      x ^ j * windowStep m Y N lam t x := by
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx =>
      mul_nonneg (pow_nonneg hx.le _) (mul_nonneg (sq_nonneg _) (wPos_nonneg_of_hyp hh _ _ _)))
  have hmeas : Measurable (fun x => x ^ j * windowStep m Y N lam t x) :=
    (continuous_id.pow j).measurable.mul (measurable_windowStep m Y N lam t)
  exact (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable hlo).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (windowStep_lintegral_le hh hN (R := 0) le_rfl (b := 0) (by simp) hj hp))

private theorem cell_tail_at_moving_cutoff {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {N lam t q B : ℝ} (hN : 0 < N) (ht : 0 < t) (hq : 1 ≤ q) (hB : 0 ≤ B)
    (hp : criticalParameter m Y + lam / N ^ 2 ∈ Icc (0 : ℝ) 1)
    (hn : 1 ≤ ⌊N * t⌋₊)
    (hTail : cubicTail m Y (criticalParameter m Y + lam / N ^ 2) ⌊N * t⌋₊
      (q * ⌊N * t⌋₊) / (⌊N * t⌋₊ : ℝ) ^ 2 ≤ B) :
    (∫⁻ x in Ioi (q * t), ENNReal.ofReal (x ^ 3 * windowStep m Y N lam t x)) ≤
      ENNReal.ofReal (t ^ 2 * B) := by
  let n := ⌊N * t⌋₊
  let p := criticalParameter m Y + lam / N ^ 2
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hnt : (n : ℝ) ≤ N * t := Nat.floor_le (by positivity)
  have hnr : (n : ℝ) / N ≤ t := (div_le_iff₀ hN).mpr (by simpa [mul_comm] using hnt)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn |> Nat.pos_of_ne_zero)
  have hcut : q * (n : ℝ) ≤ N * (q * t) := by
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left hnt hq0
  refine (windowStep_lintegral_le hh hN (mul_nonneg hq0 ht.le) hcut (j := 3) le_rfl hp).trans ?_
  apply ENNReal.ofReal_le_ofReal
  change N / N ^ 3 * cubicTail m Y p n (q * n) ≤ _
  have hnTail := (div_le_iff₀ (sq_pos_of_pos hn0)).mp hTail
  calc
    _ ≤ N / N ^ 3 * (B * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hnTail (by positivity)
    _ = ((n : ℝ) / N) ^ 2 * B := by field_simp
    _ ≤ t ^ 2 * B :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hnr _) hB

private theorem tail_le_of_pointwise_limit {g : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {R B : ℝ}
    (hMeas : ∀ i, Measurable (g i))
    (hConv : ∀ x > R, Tendsto (fun i => g i x) atTop (𝓝 (f x)))
    (hBound : ∀ᶠ i in atTop, (∫⁻ x in Ioi R, ENNReal.ofReal (g i x)) ≤ ENNReal.ofReal B) :
    (∫⁻ x in Ioi R, ENNReal.ofReal (f x)) ≤ ENNReal.ofReal B := by
  have heq : (∫⁻ x in Ioi R, ENNReal.ofReal (f x)) =
      ∫⁻ x in Ioi R, liminf (fun i => ENNReal.ofReal (g i x)) atTop := by
    apply lintegral_congr_ae
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact Eventually.of_forall fun x hx =>
      ((ENNReal.continuous_ofReal.tendsto (f x)).comp (hConv x hx)).liminf_eq.symm
  rw [heq]
  exact (lintegral_liminf_le' fun i => (hMeas i).ennreal_ofReal.aemeasurable).trans
    (liminf_le_of_frequently_le' hBound.frequently)

private theorem window_slice_continuous {T : ℝ} {f : ℝ → ℝ → ℝ}
    (hc : ContinuousOn (Function.uncurry f) (Ioo 0 T ×ˢ Ici 0)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ContinuousOn (f t) (Ici 0) := by
  exact hc.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hx => ⟨ht, hx⟩)

private theorem weighted_tail_integrable {g : ℝ → ℝ} {R B : ℝ} (hR : 1 ≤ R)
    (hMeas : AEMeasurable g (volume.restrict (Ioi R))) (hNonneg : ∀ x > R, 0 ≤ g x)
    (hBound : (∫⁻ x in Ioi R, ENNReal.ofReal (x ^ 3 * g x)) ≤ ENNReal.ofReal B)
    {j : ℕ} (hj : j ≤ 3) :
    IntegrableOn (fun x => x ^ j * g x) (Ioi R) ∧ (∫ x in Ioi R, x ^ j * g x) ≤ max B 0 := by
  have hMeas' : AEMeasurable (fun x => x ^ j * g x) (volume.restrict (Ioi R)) :=
    ((continuous_id.pow j).measurable.aemeasurable.mul hMeas)
  have hn : 0 ≤ᵐ[volume.restrict (Ioi R)] (fun x => x ^ j * g x) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx =>
      mul_nonneg (pow_nonneg (zero_le_one.trans (hR.trans hx.le)) _) (hNonneg x hx))
  have hle : (∫⁻ x in Ioi R, ENNReal.ofReal (x ^ j * g x)) ≤ ENNReal.ofReal B :=
    (setLIntegral_mono' measurableSet_Ioi (fun x hx => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (hR.trans hx.le) hj) (hNonneg x hx)))).trans hBound
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hMeas'.aestronglyMeasurable hn).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hMeas'.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofReal'] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle


private theorem weighted_integral_split {g : ℝ → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hg : IntegrableOn g (Ioi 0)) :
    (∫ x in Ioi 0, g x) = (∫ x in Ioc 0 R, g x) + ∫ x in Ioi R, g x := by
  rw [← Ioc_union_Ioi_eq_Ioi hR, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hg.mono_set Ioc_subset_Ioi_self) (hg.mono_set (Ioi_subset_Ioi hR))]

private theorem weighted_integral_truncations_converge
    {A : Set ℝ} {G : ℕ → ℝ → ℝ → ℝ} {f : ℝ → ℝ → ℝ} {j : ℕ}
    (hConv : ∀ R ≥ 1, TendstoUniformlyOn
      (fun i => Function.uncurry (G i)) (Function.uncurry f) atTop (A ×ˢ Icc 0 R))
    (hIntegrable : ∀ᶠ i in atTop, ∀ t ∈ A, IntegrableOn (fun x => x ^ j * G i t x) (Ioi 0))
    (hfIntegrable : ∀ t ∈ A, IntegrableOn (fun x => x ^ j * f t x) (Ioi 0))
    (hTail : ∀ ε > (0 : ℝ), ∃ R ≥ 1,
      (∀ t ∈ A, |∫ x in Ioi R, x ^ j * f t x| ≤ ε) ∧
      ∀ᶠ i in atTop, ∀ t ∈ A, |∫ x in Ioi R, x ^ j * G i t x| ≤ ε) :
    TendstoUniformlyOn (fun i => Entrance.moment (G i) j) (Entrance.moment f j) atTop A := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨R, hR, hfTail, hGTail⟩ := hTail (ε / 4) (by positivity)
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  let δ := (ε / 4) / (R ^ j * R + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [hIntegrable, hGTail, Metric.tendstoUniformlyOn_iff.mp (hConv R hR) δ hδ]
    with i hi htail hclose
  intro t ht
  have htrunc :
      |(∫ x in Ioc 0 R, x ^ j * f t x) - ∫ x in Ioc 0 R, x ^ j * G i t x| ≤ ε / 4 := by
    rw [← integral_sub ((hfIntegrable t ht).mono_set Ioc_subset_Ioi_self)
      ((hi t ht).mono_set Ioc_subset_Ioi_self), ← Real.norm_eq_abs]
    have hdom (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) R) :
        ‖x ^ j * f t x - x ^ j * G i t x‖ ≤ R ^ j * δ := by
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx.1.le _)]
      have hclose' := hclose (t, x) ⟨ht, hx.1.le, hx.2⟩
      exact mul_le_mul (pow_le_pow_left₀ hx.1.le hx.2 _) (by simpa only [Real.dist_eq, Function.uncurry_apply_pair] using hclose'.le)
        (abs_nonneg _) (pow_nonneg hR0 _)
    calc
      _ ≤ R ^ j * δ * volume.real (Ioc (0 : ℝ) R) :=
        norm_setIntegral_le_of_norm_le_const (s := Ioc 0 R)
          (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) hdom
      _ ≤ _ := by
        rw [Real.volume_real_Ioc_of_le hR0, sub_zero]
        calc
          _ = δ * (R ^ j * R) := by ring
          _ ≤ δ * (R ^ j * R + 1) := by gcongr; linarith
          _ = ε / 4 := by dsimp [δ]; field_simp
  rw [Real.dist_eq, Entrance.moment, Entrance.moment, weighted_integral_split hR0 (hfIntegrable t ht),
    weighted_integral_split hR0 (hi t ht)]
  have htail' := hfTail t ht
  have htail'' := htail t ht
  rw [add_sub_add_comm]
  have hdiff : |(∫ x in Ioi R, x ^ j * f t x) - ∫ x in Ioi R, x ^ j * G i t x| ≤
      |∫ x in Ioi R, x ^ j * f t x| + |∫ x in Ioi R, x ^ j * G i t x| := abs_sub _ _
  exact (abs_add_le _ _).trans_lt (by linarith)

private theorem continuousOn_truncated_moment {T R : ℝ} {f : ℝ → ℝ → ℝ}
    (hCont : ContinuousOn (Function.uncurry f) (Ioo 0 T ×ˢ Ici 0)) (j : ℕ) :
    ContinuousOn (fun t => ∫ x in Ioc 0 R, x ^ j * f t x) (Ioo 0 T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let X := Ioo (0 : ℝ) T
  let Y := Icc (0 : ℝ) R
  let := (isOpen_Ioo : IsOpen X).locallyCompactSpace
  let g : X → Y → ℝ := fun t x => (x : ℝ) ^ j * f t x
  have hg : Continuous (Function.uncurry g) := by
    apply Continuous.mul (by
      change Continuous (fun z : X × Y => ((z.2 : Y) : ℝ) ^ j)
      fun_prop)
    exact hCont.comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val)
      (fun z => ⟨z.1.2, z.2.2.1⟩)
  let μ : Measure Y := (volume : Measure ℝ).comap Subtype.val
  let : IsFiniteMeasureOnCompacts μ := IsFiniteMeasureOnCompacts.comap' _
    continuous_subtype_val (MeasurableEmbedding.subtype_coe measurableSet_Icc)
  have h := continuous_parametric_integral_of_continuous (μ := μ)
    hg (s := univ) (isCompact_univ : IsCompact (univ : Set Y))
  refine h.congr fun t => ?_
  change (∫ x in univ, g t x ∂μ) = ∫ x in Ioc 0 R, x ^ j * f (t : ℝ) x
  rw [setIntegral_univ, ← integral_Icc_eq_integral_Ioc]
  exact integral_subtype_comap measurableSet_Icc (fun x => x ^ j * f (t : ℝ) x)


/-- Subsequence compactness with convergence of the first four moments and
cubic tail control at cutoffs proportional to time. -/
theorem window_subseq_moments {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    ∃ T > (0 : ℝ), ∃ ω : ℝ → ℝ, Tendsto ω atTop (𝓝 0) ∧ (∀ q ≥ 1, 0 ≤ ω q) ∧
      ∀ (N lam : ℕ → ℝ), Tendsto N atTop atTop → (∀ᶠ i in atTop, |lam i| ≤ Λ) →
      ∃ (σ : ℕ → ℕ) (f : ℝ → ℝ → ℝ), StrictMono σ ∧
        ContinuousOn (Function.uncurry f) (Ioo 0 T ×ˢ Ici 0) ∧
        (∀ t ∈ Ioo 0 T, ∀ x ≥ 0, 0 ≤ f t x) ∧
        (∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ioo 0 T ×ˢ Ici 0 →
          TendstoUniformlyOn (fun i z => windowStep m Y (N (σ i)) (lam (σ i)) z.1 z.2)
            (Function.uncurry f) atTop K) ∧
        (∀ t ∈ Ioo 0 T, ∀ j ≤ 3, IntegrableOn (fun x => x ^ j * f t x) (Ioi 0)) ∧
        (∀ j ≤ 3, ContinuousOn (Entrance.moment f j) (Ioo 0 T)) ∧
        (∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∀ j ≤ 3,
          TendstoUniformlyOn
            (fun i => Entrance.moment (windowStep m Y (N (σ i)) (lam (σ i))) j)
            (Entrance.moment f j) atTop (Icc a b)) ∧
        (∀ t ∈ Ioo 0 T, ∀ q ≥ 1, (∫ x in Ioi (q * t), x ^ 3 * f t x) ≤ t ^ 2 * ω q) ∧
        (∀ a b : ℝ, 0 < a → a ≤ b → b < T →
          TendstoUniformlyOn
            (fun i t => ∫ x in Ioi 0, |windowStep m Y (N (σ i)) (lam (σ i)) t x - f t x|)
            (fun _ => 0) atTop (Icc a b)) := by
  obtain ⟨T₁, hT₁, hCompact⟩ := window_subseq_compact hh Λ hΛ
  obtain ⟨η, hη, ω, _, hω, hω0, hTail⟩ := uniform_cubic_tail_modulus hh
  obtain ⟨T₂, hT₂, hSafe⟩ := rescaled_window_on_tail hh hΛ hη
  let T := min T₁ T₂
  have hTo₁ : Ioo (0 : ℝ) T ⊆ Ioo 0 T₁ := Ioo_subset_Ioo_right (min_le_left _ _)
  have hTle : T ≤ T₂ := min_le_right _ _
  refine ⟨T, lt_min hT₁ hT₂, ω, hω, hω0, ?_⟩
  intro N lam hN hLam
  obtain ⟨σ, f, hσ, hCont, hNonneg, hConv⟩ := hCompact N lam hN hLam
  let G : ℕ → ℝ → ℝ → ℝ := fun i => windowStep m Y (N (σ i)) (lam (σ i))
  have hNσ : Tendsto (N ∘ σ) atTop atTop := hN.comp hσ.tendsto_atTop
  have hLamσ := hσ.tendsto_atTop.eventually hLam
  have hSafeσ := hNσ.eventually hSafe
  have hDom : Ioo (0 : ℝ) T ×ˢ Ici (0 : ℝ) ⊆ Ioo 0 T₁ ×ˢ Ici 0 :=
    prod_mono hTo₁ subset_rfl
  have hCont' := hCont.mono hDom
  have hConv' (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hKD : K ⊆ Ioo 0 T ×ˢ Ici 0) :
      TendstoUniformlyOn (fun i => Function.uncurry (G i)) (Function.uncurry f) atTop K :=
    hConv K hK (hKD.trans hDom)
  have hG0 (i : ℕ) (t x : ℝ) : 0 ≤ G i t x :=
    mul_nonneg (sq_nonneg _) (wPos_nonneg_of_hyp hh _ _ _)
  have hGmeas (i : ℕ) (t : ℝ) : Measurable (G i t) := measurable_windowStep _ _ _ _ _
  have hGintegrable : ∀ᶠ i in atTop, ∀ t : ℝ, ∀ j ≤ 3,
      IntegrableOn (fun x => x ^ j * G i t x) (Ioi 0) := by
    filter_upwards [hSafeσ, hLamσ] with i hi hli
    exact fun t j hj => windowStep_integrableOn hh hi.1 (hi.2 _ hli).1 t hj
  have hLat (a : ℝ) (ha : 0 < a) : ∀ᶠ i in atTop, ∀ t ∈ Icc a T, ∀ q ≥ 1,
      (∫⁻ x in Ioi (q * t), ENNReal.ofReal (x ^ 3 * G i t x)) ≤ ENNReal.ofReal (t ^ 2 * ω q) := by
    filter_upwards [hSafeσ, hLamσ, hNσ.eventually (eventually_ge_atTop (1 / a))]
      with i hi hli hscale
    intro t ht q hq
    have ht0 := ha.trans_le ht.1
    have hNp : 0 < N (σ i) := hi.1
    have hflow : 1 ≤ ⌊N (σ i) * t⌋₊ := Nat.le_floor (by
      have haN : 1 ≤ N (σ i) * a := (div_le_iff₀ ha).mp hscale
      simpa only [Nat.cast_one] using haN.trans (mul_le_mul_of_nonneg_left ht.1 hNp.le))
    have hp := hi.2 _ hli
    have hn := Nat.floor_le (mul_nonneg hNp.le ht0.le)
    have hUpperGen : (⌊N (σ i) * t⌋₊ : ℝ) ≤ N (σ i) * T₂ + 1 :=
      hn.trans ((mul_le_mul_of_nonneg_left (ht.2.trans hTle) hNp.le).trans (by linarith))
    exact cell_tail_at_moving_cutoff hh hNp ht0 hq (hω0 q hq) hp.1 hflow
      (hTail q _ _ hq hp.1 hflow (hp.2 _ hUpperGen))
  have hfTail (t : ℝ) (ht : t ∈ Ioo 0 T) (q : ℝ) (hq : 1 ≤ q) :
      (∫⁻ x in Ioi (q * t), ENNReal.ofReal (x ^ 3 * f t x)) ≤ ENNReal.ofReal (t ^ 2 * ω q) := by
    apply tail_le_of_pointwise_limit (g := fun i x => x ^ 3 * G i t x)
    · intro i
      exact (continuous_id.pow 3).measurable.mul (hGmeas i t)
    · intro x hx
      have hx0 : 0 ≤ x := (mul_nonneg (zero_le_one.trans hq) ht.1.le).trans hx.le
      have hpt : (t, x) ∈ Ioo (0 : ℝ) T ×ˢ Ici 0 := ⟨ht, hx0⟩
      have h := (hConv' {(t, x)} isCompact_singleton (singleton_subset_iff.mpr hpt)).tendsto_at
        (mem_singleton (t, x))
      exact tendsto_const_nhds.mul h
    · exact (hLat t ht.1).mono (fun i hi => hi t ⟨le_rfl, ht.2.le⟩ q hq)
  have hfInt (t : ℝ) (ht : t ∈ Ioo 0 T) (j : ℕ) (hj : j ≤ 3) :
      IntegrableOn (fun x => x ^ j * f t x) (Ioi 0) := by
    let R := max 1 t
    have hR : 1 ≤ R := le_max_left _ _
    have hs := window_slice_continuous hCont' ht
    have hcut : R / t * t = R := div_mul_cancel₀ _ ht.1.ne'
    have hfR := hfTail t ht (R / t) ((le_div_iff₀ ht.1).mpr (by rw [one_mul]; exact le_max_right 1 t))
    rw [hcut] at hfR
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one.trans hR)]
    apply IntegrableOn.union
    · exact ((continuous_id.pow j).continuousOn.mul
        (hs.mono (fun (x : ℝ) (hx : x ∈ Icc (0 : ℝ) R) => hx.1))).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · exact (weighted_tail_integrable hR
        ((hs.mono (fun (x : ℝ) (hx : x ∈ Ioi R) => (zero_le_one.trans hR).trans hx.le)).aemeasurable
          measurableSet_Ioi)
        (fun x hx => hNonneg t (hTo₁ ht) x ((zero_le_one.trans hR).trans hx.le)) hfR hj).1
  have hTailAbs {R B : ℝ} (hR : 1 ≤ R) (hB : 0 ≤ B)
      {g : ℝ → ℝ} (hMeas : AEMeasurable g (volume.restrict (Ioi R))) (hpos : ∀ x > R, 0 ≤ g x)
      (hbound : (∫⁻ x in Ioi R, ENNReal.ofReal (x ^ 3 * g x)) ≤ ENNReal.ofReal B)
      (j : ℕ) (hj : j ≤ 3) :
      |∫ x in Ioi R, x ^ j * g x| ≤ B := by
    rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi (fun x hx =>
      mul_nonneg (pow_nonneg (zero_le_one.trans (hR.trans hx.le)) _) (hpos x hx)))]
    simpa only [max_eq_left hB] using (weighted_tail_integrable hR hMeas hpos hbound hj).2
  have hOnI {a b : ℝ} (ha : 0 < a) (hb : b < T) :
      Icc a b ⊆ Ioo 0 T := fun _ hx => ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
  have hBoth {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < T) {R : ℝ}
      (hR : 1 ≤ R) (hbR : b ≤ R) (j : ℕ) (hj : j ≤ 3) :
      (∀ t ∈ Icc a b, |∫ x in Ioi R, x ^ j * f t x| ≤ b ^ 2 * ω (R / b)) ∧
      ∀ᶠ i in atTop, ∀ t ∈ Icc a b, |∫ x in Ioi R, x ^ j * G i t x| ≤ b ^ 2 * ω (R / b) := by
    let q := R / b
    have hb0 := ha.trans_le hab
    have hq : 1 ≤ q := (le_div_iff₀ hb0).mpr (by simpa using hbR)
    have hq0 := zero_le_one.trans hq
    have hB : 0 ≤ b ^ 2 * ω q := mul_nonneg (sq_nonneg _) (hω0 q hq)
    have hmono (t : ℝ) (ht : t ∈ Icc a b) (g : ℝ → ℝ) :
        (∫⁻ x in Ioi R, ENNReal.ofReal (x ^ 3 * g x)) ≤
          ∫⁻ x in Ioi (q * t), ENNReal.ofReal (x ^ 3 * g x) :=
      lintegral_mono_set (Ioi_subset_Ioi ((mul_le_mul_of_nonneg_left ht.2 hq0).trans_eq
        (div_mul_cancel₀ R hb0.ne')))
    have hpow (t : ℝ) (ht : t ∈ Icc a b) :
        ENNReal.ofReal (t ^ 2 * ω q) ≤ ENNReal.ofReal (b ^ 2 * ω q) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (ha.le.trans ht.1) ht.2 _) (hω0 q hq))
    have hR0 {x : ℝ} (hx : x > R) : 0 ≤ x := zero_le_one.trans (hR.trans hx.le)
    constructor
    · intro t ht
      have htc := hOnI ha hb ht
      exact hTailAbs hR hB
        (((window_slice_continuous hCont' htc).mono (fun x hx => hR0 hx)).aemeasurable
          measurableSet_Ioi) (fun x hx => hNonneg t (hTo₁ htc) x (hR0 hx))
        ((hmono t ht (f t)).trans ((hfTail t htc q hq).trans (hpow t ht))) j hj
    · filter_upwards [hLat a ha] with i hi
      intro t ht
      exact hTailAbs hR hB (hGmeas i t).aemeasurable (fun x _ => hG0 i t x)
        ((hmono t ht (G i t)).trans ((hi t ⟨ht.1, ht.2.trans hb.le⟩ q hq).trans (hpow t ht))) j hj
  have hDecay {b : ℝ} (hb : 0 < b) :
      Tendsto (fun R : ℝ => b ^ 2 * ω (R / b)) atTop (𝓝 0) := by
    have hscale : Tendsto (fun R : ℝ => R / b) atTop atTop :=
      (tendsto_div_const_atTop_of_pos hb).mpr tendsto_id
    simpa only [mul_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := b ^ 2)).mul (hω.comp hscale)
  refine ⟨σ, f, hσ, hCont', fun t ht => hNonneg t (hTo₁ ht), hConv', hfInt, ?_, ?_, ?_, ?_⟩
  · intro j hj t ht
    let a := t / 2
    let b := (t + T) / 2
    have ha : 0 < a := by dsimp [a]; linarith [ht.1]
    have hat : a < t := by dsimp [a]; linarith [ht.1]
    have htb : t < b := by dsimp [b]; linarith [ht.2]
    have hb : b < T := by dsimp [b]; linarith [ht.2]
    have hab := hat.le.trans htb.le
    have hlim : TendstoUniformlyOn (fun R : ℝ => fun u => ∫ x in Ioc 0 R, x ^ j * f u x)
        (Entrance.moment f j) atTop (Icc a b) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [eventually_ge_atTop (max 1 b),
        (hDecay (ha.trans_le hab)).eventually_lt_const hε] with R hR hsmall
      intro u hu
      have hR1 := (le_max_left 1 b).trans hR
      rw [Real.dist_eq, Entrance.moment,
        weighted_integral_split (zero_le_one.trans hR1) (hfInt u (hOnI ha hb hu) j hj),
        add_sub_cancel_left]
      exact ((hBoth ha hab hb hR1 ((le_max_right 1 b).trans hR) j hj).1 u hu).trans_lt hsmall
    have hc := hlim.continuousOn (Frequently.of_forall fun R =>
      (continuousOn_truncated_moment (R := R) hCont' j).mono (hOnI ha hb))
    exact (hc t ⟨hat.le, htb.le⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hat htb))
  · intro a b ha hab hb j hj
    apply weighted_integral_truncations_converge
    · intro R _
      exact hConv' _ (isCompact_Icc.prod isCompact_Icc) (prod_mono (hOnI ha hb) Icc_subset_Ici_self)
    · exact hGintegrable.mono (fun _ hi t _ => hi t j hj)
    · exact fun t ht => hfInt t (hOnI ha hb ht) j hj
    · intro ε hε
      obtain ⟨R, ⟨hR, he⟩⟩ := ((eventually_ge_atTop (max 1 b)).and
        ((hDecay (ha.trans_le hab)).eventually_lt_const hε)).exists
      have hR1 := (le_max_left 1 b).trans hR
      obtain ⟨hfB, hGB⟩ := hBoth ha hab hb hR1 ((le_max_right 1 b).trans hR) j hj
      exact ⟨R, hR1, fun _ ht => (hfB _ ht).trans he.le,
        hGB.mono (fun _ hi _ ht => (hi _ ht).trans he.le)⟩
  · intro t ht q hq
    have hz : 0 ≤ q * t := mul_nonneg (zero_le_one.trans hq) ht.1.le
    have hF := (hfInt t ht 3 le_rfl).mono_set (Ioi_subset_Ioi hz)
    have hfn : 0 ≤ᵐ[volume.restrict (Ioi (q * t))] (fun x => x ^ 3 * f t x) :=
      (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx =>
        mul_nonneg (pow_nonneg (hz.trans hx.le) _) (hNonneg t (hTo₁ ht) x (hz.trans hx.le)))
    rw [integral_eq_lintegral_of_nonneg_ae hfn hF.aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg t) (hω0 q hq))] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hfTail t ht q hq)

  · intro a b ha hab hb
    have H : TendstoUniformlyOn
        (fun i => Entrance.moment (fun t x => |G i t x - f t x|) 0)
        (Entrance.moment (fun _ _ => 0) 0) atTop (Icc a b) := by
      apply weighted_integral_truncations_converge
      · intro R _
        have hC := hConv' (Icc a b ×ˢ Icc 0 R) (isCompact_Icc.prod isCompact_Icc)
          (prod_mono (hOnI ha hb) Icc_subset_Ici_self)
        rw [Metric.tendstoUniformlyOn_iff] at hC ⊢
        intro ε hε
        filter_upwards [hC ε hε] with i hi z hz
        change dist 0 |G i z.1 z.2 - f z.1 z.2| < ε
        rw [dist_comm, Real.dist_eq, sub_zero, abs_abs, abs_sub_comm]
        exact hi z hz
      · filter_upwards [hGintegrable] with i hi t ht
        simpa only [IntegrableOn, pow_zero, one_mul, Real.norm_eq_abs, Pi.sub_apply] using
          ((hi t 0 (by decide)).sub (hfInt t (hOnI ha hb ht) 0 (by decide))).norm
      · simp
      · intro ε hε
        obtain ⟨R, ⟨hR, he⟩⟩ := ((eventually_ge_atTop (max 1 b)).and
          ((hDecay (ha.trans_le hab)).eventually_lt_const (half_pos hε))).exists
        have hR1 := (le_max_left 1 b).trans hR
        have hR0 := zero_le_one.trans hR1
        obtain ⟨hfB, hGB⟩ := hBoth ha hab hb hR1 ((le_max_right 1 b).trans hR) 0 (by decide)
        refine ⟨R, hR1, by simp [hε.le], ?_⟩
        filter_upwards [hGB, hGintegrable] with i hBi hInt
        intro t ht
        have hF := (hfInt t (hOnI ha hb ht) 0 (by decide)).mono_set (Ioi_subset_Ioi hR0)
        have hG := (hInt t 0 (by decide)).mono_set (Ioi_subset_Ioi hR0)
        simp only [pow_zero, one_mul] at hF hG hfB hBi ⊢
        have hdiff : IntegrableOn (fun x => |G i t x - f t x|) (Ioi R) := by
          simpa only [IntegrableOn, Real.norm_eq_abs, Pi.sub_apply] using (hG.sub hF).norm
        rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi (fun _ _ => abs_nonneg _))]
        calc
          _ ≤ ∫ x in Ioi R, (G i t x + f t x) := by
            apply setIntegral_mono_on hdiff (hG.add hF) measurableSet_Ioi
            intro x hx
            have hx0 := hR0.trans hx.le
            exact (abs_sub _ _).trans_eq (by
              rw [Pi.add_apply, abs_of_nonneg (hG0 i t x), abs_of_nonneg (hNonneg t (hTo₁ (hOnI ha hb ht)) x hx0)])
          _ ≤ ε := by
            rw [integral_add hG hF]
            have h₁ := (le_abs_self _).trans (hBi t ht)
            have h₂ := (le_abs_self _).trans (hfB t ht)
            linarith
    change TendstoUniformlyOn
      (fun i t => ∫ x in Ioi 0, x ^ (0 : ℕ) * |G i t x - f t x|)
      (fun _ => ∫ x in Ioi 0, x ^ (0 : ℕ) * (0 : ℝ)) atTop (Icc a b) at H
    simpa only [pow_zero, one_mul, integral_zero] using H

private noncomputable def spatialCell (N : ℝ) (k : ℕ) : Set ℝ :=
  Ico ((k : ℝ) / N) (((k : ℝ) + 1) / N)

private theorem floor_eq_of_mem_spatialCell {N : ℝ} (hN : 0 < N) {k : ℕ} {x : ℝ}
    (hx : x ∈ spatialCell N k) : ⌊N * x⌋₊ = k := by
  have hx0 : 0 ≤ x := (div_nonneg (Nat.cast_nonneg _) hN.le).trans hx.1
  apply (Nat.floor_eq_iff (mul_nonneg hN.le hx0)).mpr
  have hleft := (div_le_iff₀ hN).mp hx.1
  have hright := (lt_div_iff₀ hN).mp hx.2
  exact ⟨by rwa [mul_comm], by rwa [mul_comm]⟩

private theorem iUnion_spatialCell {N : ℝ} (hN : 0 < N) : (⋃ k, spatialCell N k) = Ici 0 := by
  ext x
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    exact (div_nonneg (Nat.cast_nonneg k) hN.le).trans hk.1
  · intro hx
    have hleft := Nat.floor_le (mul_nonneg hN.le hx)
    have hright := Nat.lt_floor_add_one (N * x)
    refine mem_iUnion.mpr ⟨⌊N * x⌋₊, ?_, ?_⟩
    · exact (div_le_iff₀ hN).mpr (by simpa only [mul_comm N] using hleft)
    · exact (lt_div_iff₀ hN).mpr (by simpa only [mul_comm N] using hright)

private theorem pairwise_disjoint_spatialCell {N : ℝ} (hN : 0 < N) :
    Pairwise (fun i j => Disjoint (spatialCell N i) (spatialCell N j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro x hi hj
  exact hij ((floor_eq_of_mem_spatialCell hN hi).symm.trans (floor_eq_of_mem_spatialCell hN hj))

private theorem windowStep_weighted_integral {m : ℕ} {Y : PMF ℕ} {a : ℝ → ℝ}
    {N lam t : ℝ} (hN : 0 < N)
    (hI : IntegrableOn (fun x => a x * windowStep m Y N lam t x) (Ioi 0)) :
    (∫ x in Ioi 0, a x * windowStep m Y N lam t x) =
      ∑' k : ℕ, (N ^ 2 * wPos m Y (criticalParameter m Y + lam / N ^ 2) ⌊N * t⌋₊ (k + 1)) *
        ∫ x in spatialCell N k, a x := by
  rw [← integral_Ici_eq_integral_Ioi, ← iUnion_spatialCell hN,
    integral_iUnion (s := spatialCell N) (fun _ => measurableSet_Ico) (pairwise_disjoint_spatialCell hN)]
  · apply tsum_congr
    intro k
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ico
    intro x hx
    simp only [windowStep, floor_eq_of_mem_spatialCell hN hx, mul_comm]
  · exact (iUnion_spatialCell hN).symm ▸ (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hI

/-- Exact lattice-to-cell conversion of the moments. -/
private theorem windowStep_moment_tsum {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {N lam : ℝ} (hN : 0 < N)
    (hp : criticalParameter m Y + lam / N ^ 2 ∈ Icc (0 : ℝ) 1)
    (t : ℝ) {j : ℕ} (hj : j ≤ 3) :
    Entrance.moment (windowStep m Y N lam) j t =
      (N / N ^ j) * ∑' k : ℕ, wPos m Y (criticalParameter m Y + lam / N ^ 2) ⌊N * t⌋₊ (k + 1) *
        (((k : ℝ) + 1) ^ (j + 1) - (k : ℝ) ^ (j + 1)) / (j + 1 : ℝ) := by
  rw [Entrance.moment, windowStep_weighted_integral hN (windowStep_integrableOn hh hN hp t hj),
    ← tsum_mul_left]
  apply tsum_congr
  intro k
  have hcell : (k : ℝ) / N ≤ ((k : ℝ) + 1) / N :=
    div_le_div_of_nonneg_right (by linarith) hN.le
  rw [spatialCell, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcell, integral_pow,
    div_pow, div_pow, ← sub_div]
  simp only [pow_succ N j]
  field_simp



private theorem intervalIntegral_limit_of_uniform {a b : ℝ}
    {u : ℕ → ℝ → ℝ} {v : ℝ → ℝ}
    (h : TendstoUniformlyOn u v atTop (Icc a b)) (hab : a ≤ b)
    (hu : ∀ᶠ i in atTop, IntervalIntegrable (u i) volume a b)
    (hv : IntervalIntegrable v volume a b) :
    Tendsto (fun i => ∫ x in a..b, u i x) atTop (𝓝 (∫ x in a..b, v x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (b - a + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  filter_upwards [hu, Metric.tendstoUniformlyOn_iff.mp h δ hδ] with i hi his
  rw [Real.dist_eq, ← Real.norm_eq_abs, ← intervalIntegral.integral_sub hi hv]
  have hnorm : ∀ x ∈ Set.uIoc a b, ‖u i x - v x‖ ≤ δ := by
    rw [uIoc_of_le hab]
    intro x hx
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (his x ⟨hx.1.le, hx.2⟩).le
  apply (intervalIntegral.norm_integral_le_of_norm_le_const hnorm).trans_lt
  rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  have heq : δ * (b - a + 1) = ε := div_mul_cancel₀ _ (by linarith)
  nlinarith

private theorem short_interval_average {N : ℕ → ℝ}
    {u : ℕ → ℝ → ℝ} {v : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hN : Tendsto N atTop atTop)
    (h : TendstoUniformlyOn u v atTop (Icc a b))
    (hv : ContinuousWithinAt v (Icc a b) a)
    (hu : ∀ᶠ i in atTop, IntervalIntegrable (u i) volume a b) :
    Tendsto (fun i => N i * (∫ x in a..a + 1 / N i, u i x)) atTop (𝓝 (v a)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < ε / 4 := by positivity
  rw [Metric.continuousWithinAt_iff] at hv
  obtain ⟨r, hr, hvr⟩ := hv (ε / 4) hε'
  have hSmall : Tendsto (fun i => 1 / N i) atTop (𝓝 (0 : ℝ)) := by
    rw [show (fun i => 1 / N i) = (fun r : ℝ => r⁻¹) ∘ N by funext i; exact one_div _]
    exact tendsto_inv_atTop_zero.comp hN
  filter_upwards [hu, hN.eventually (eventually_gt_atTop (0 : ℝ)),
    hSmall.eventually_lt_const (lt_min hr (sub_pos.mpr hab)),
    Metric.tendstoUniformlyOn_iff.mp h (ε / 4) hε'] with i hi hNi hr' hU
  have hfwd : 0 < 1 / N i := by positivity
  have hend : a + 1 / N i ≤ b := by linarith [hr'.trans_le (min_le_right r (b - a))]
  have habi : a ≤ a + 1 / N i := by linarith
  have hiInt : IntervalIntegrable (u i) volume a (a + 1 / N i) := hi.mono_set (by
    rw [uIcc_of_le habi, uIcc_of_le hab.le]
    exact Icc_subset_Icc_right hend)
  have hnorm : ∀ x ∈ uIoc a (a + 1 / N i), ‖u i x - v a‖ ≤ ε / 2 := by
    rw [uIoc_of_le habi]
    intro x hx
    have hxI : x ∈ Icc a b := ⟨hx.1.le, hx.2.trans hend⟩
    have hxa : dist x a < r := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
      linarith [hx.2, hr'.trans_le (min_le_left r (b - a))]
    have hclose₁ := hU x hxI
    have hclose₂ := hvr hxI hxa
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    exact (dist_triangle (u i x) (v x) (v a)).trans (by
      have hclose₁' : dist (u i x) (v x) < ε / 4 := by simpa only [dist_comm] using hclose₁
      linarith)
  have heq : v a = N i * (∫ _ : ℝ in a..a + 1 / N i, v a) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
    field_simp
  have hintegral : |∫ x in a..a + 1 / N i, u i x - v a| ≤ (ε / 2) * (1 / N i) := by
    rw [← Real.norm_eq_abs]
    simpa only [add_sub_cancel_left, abs_of_nonneg hfwd.le] using
      intervalIntegral.norm_integral_le_of_norm_le_const hnorm
  rw [Real.dist_eq, heq, ← mul_sub, abs_mul, abs_of_nonneg hNi.le,
    ← intervalIntegral.integral_sub hiInt intervalIntegrable_const]
  apply (mul_le_mul_of_nonneg_left hintegral hNi.le).trans_lt
  calc
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

/-- Integrate a forward mesh difference by translating the interval. Only the
two end cells survive. Their averages converge to the endpoint values. -/
private theorem integrate_mesh_difference {N : ℕ → ℝ} {u r : ℕ → ℝ → ℝ}
    {v q : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b < c)
    (hN : Tendsto N atTop atTop)
    (hu : TendstoUniformlyOn u v atTop (Icc a c))
    (hr : TendstoUniformlyOn r q atTop (Icc a b))
    (hv : ContinuousOn v (Icc a c)) (hq : ContinuousOn q (Icc a b))
    (hUi : ∀ᶠ i in atTop, IntervalIntegrable (u i) volume a c)
    (hRi : ∀ᶠ i in atTop, IntervalIntegrable (r i) volume a b)
    (hrec : ∀ᶠ i in atTop, ∀ t ∈ Icc a b, r i t =
      N i * (u i (t + 1 / N i) - u i t)) :
    v b - v a = ∫ x in a..b, q x := by
  have hac : a < c := hab.trans_lt hbc
  have hBi : ∀ᶠ i in atTop, IntervalIntegrable (u i) volume b c := by
    filter_upwards [hUi] with i hi
    exact hi.mono_set (by rw [uIcc_of_le hbc.le, uIcc_of_le hac.le]; exact Icc_subset_Icc_left hab)
  have hbavg := short_interval_average hbc hN (hu.mono (Icc_subset_Icc_left hab))
    ((hv.mono (Icc_subset_Icc_left hab)) b ⟨le_rfl, hbc.le⟩) hBi
  have haavg := short_interval_average hac hN hu (hv a ⟨le_rfl, hac.le⟩) hUi
  have hR := intervalIntegral_limit_of_uniform hr hab hRi (hq.intervalIntegrable_of_Icc hab)
  apply tendsto_nhds_unique (hbavg.sub haavg)
  refine hR.congr' ?_
  have hSmall : Tendsto (fun i => 1 / N i) atTop (𝓝 (0 : ℝ)) := by
    rw [show (fun i => 1 / N i) = (fun r : ℝ => r⁻¹) ∘ N by funext i; exact one_div _]
    exact tendsto_inv_atTop_zero.comp hN
  filter_upwards [hrec, hUi, hN.eventually (eventually_gt_atTop (0 : ℝ)),
    hSmall.eventually_lt_const (sub_pos.mpr hbc)] with i hri hi hNi hstep
  let s := 1 / N i
  have hs : 0 ≤ s := by unfold s; positivity
  have hbs : b + s ≤ c := by dsimp [s]; linarith
  have hI (p r : ℝ) (hap : a ≤ p) (hpr : p ≤ r) (hrc : r ≤ c) :
      IntervalIntegrable (u i) volume p r := by
    apply hi.mono_set
    rw [uIcc_of_le hpr, uIcc_of_le hac.le]
    exact Icc_subset_Icc hap hrc
  have h₁ := hI a b le_rfl hab hbc.le
  have h₂ := hI (a + s) (b + s) (by linarith) (by linarith) hbs
  have h₃ := hI a (a + s) le_rfl (by linarith) (by linarith)
  have h₄ := hI b (b + s) hab (by linarith) hbs
  have h₂' : IntervalIntegrable (fun x => u i (x + s)) volume a b := by
    simpa only [add_sub_cancel_right] using h₂.comp_add_right s
  calc
    _ = ∫ x in a..b, N i * (u i (x + s) - u i x) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hab]
      exact hri
    _ = N i * ((∫ x in a + s..b + s, u i x) - ∫ x in a..b, u i x) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub h₂' h₁,
        intervalIntegral.integral_comp_add_right]
    _ = _ := by
      have htel₁ := intervalIntegral.integral_add_adjacent_intervals h₃ h₂
      have htel₂ := intervalIntegral.integral_add_adjacent_intervals h₁ h₄
      have hdiff :
          (∫ x in a + s..b + s, u i x) - (∫ x in a..b, u i x) =
            (∫ x in b..b + s, u i x) - ∫ x in a..a + s, u i x := by
        linarith
      rw [hdiff, mul_sub]


private theorem windowStep_moments_of_tiltedMoment {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {N lam : ℝ} (hN : 0 < N)
    (hp : criticalParameter m Y + lam / N ^ 2 ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    let W := tiltedMoment m Y (criticalParameter m Y + lam / N ^ 2) ⌊N * t⌋₊
    let M := fun j => Entrance.moment (windowStep m Y N lam) j t
    M 0 = N * W 0 ∧
    M 1 = W 1 - W 0 / 2 ∧
    M 2 = (W 2 - W 1 + W 0 / 3) / N ∧
    M 3 = (W 3 - (3 / 2) * W 2 + W 1 - W 0 / 4) / N ^ 2 := by
  let p := criticalParameter m Y + lam / N ^ 2
  let n := ⌊N * t⌋₊
  let w := fun k => coeff m Y p n (k + 1)
  let b := fun (j k : ℕ) => ((k : ℝ) + 1) ^ j * w k
  let W := tiltedMoment m Y p n
  let M := fun j => Entrance.moment (windowStep m Y N lam) j t
  have hb (j : ℕ) (hj : j ≤ 3) : Summable (b j) := by
    simpa only [b, w, Nat.cast_add, Nat.cast_one] using summable_tiltedMoment hh hp.1 hp.2 hj n
  have hW j : (∑' k, b j k) = W j := by simp only [tiltedMoment, W, b, w, Nat.cast_add, Nat.cast_one]
  have hM (j : ℕ) (hj : j ≤ 3) : M j = (N / N ^ j) *
      ∑' k : ℕ, w k * (((k : ℝ) + 1) ^ (j + 1) - (k : ℝ) ^ (j + 1)) / (j + 1 : ℝ) := by
    simpa only [M, w, n, p, wPos_of_ne_zero _ _ _ _ (Nat.succ_ne_zero _)] using
      windowStep_moment_tsum hh hN hp t hj
  change M 0 = N * W 0 ∧ M 1 = W 1 - W 0 / 2 ∧
    M 2 = (W 2 - W 1 + W 0 / 3) / N ∧
    M 3 = (W 3 - (3 / 2) * W 2 + W 1 - W 0 / 4) / N ^ 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hM 0 (by decide), ← hW 0]
    norm_num [hN.ne']
    apply tsum_congr
    intro k
    unfold b
    ring
  · rw [hM 1 (by decide)]
    have hsum : (∑' k, w k * (((k : ℝ) + 1) ^ (1 + 1 : ℕ) - (k : ℝ) ^ (1 + 1 : ℕ)) /
        (((1 : ℕ) : ℝ) + 1)) = W 1 - W 0 / 2 := by
      calc
        _ = (∑' k, (b 1 k - b 0 k / 2)) := by
          apply tsum_congr
          intro k
          unfold b
          ring
        _ = _ := by rw [(hb 1 (by decide)).tsum_sub ((hb 0 (by decide)).div_const 2),
          tsum_div_const, hW, hW]
    rw [hsum, pow_one, div_self hN.ne', one_mul]
  · rw [hM 2 (by decide)]
    have hsum : (∑' k, w k * (((k : ℝ) + 1) ^ (2 + 1 : ℕ) - (k : ℝ) ^ (2 + 1 : ℕ)) /
        (((2 : ℕ) : ℝ) + 1)) = W 2 - W 1 + W 0 / 3 := by
      calc
        _ = (∑' k, (b 2 k - b 1 k + b 0 k / 3)) := by
          apply tsum_congr
          intro k
          unfold b
          ring
        _ = _ := by
          have h₂ := hb 2 (by decide)
          have h₁ := hb 1 (by decide)
          have h₀ := (hb 0 (by decide)).div_const 3
          rw [(h₂.sub h₁).tsum_add h₀, h₂.tsum_sub h₁, tsum_div_const, hW, hW, hW]
    rw [hsum]
    field_simp
  · rw [hM 3 (by decide)]
    have hsum : (∑' k, w k * (((k : ℝ) + 1) ^ (3 + 1 : ℕ) - (k : ℝ) ^ (3 + 1 : ℕ)) /
        (((3 : ℕ) : ℝ) + 1)) = W 3 - (3 / 2) * W 2 + W 1 - W 0 / 4 := by
      calc
        _ = (∑' k, (b 3 k - (3 / 2) * b 2 k + b 1 k - b 0 k / 4)) := by
          apply tsum_congr
          intro k
          unfold b
          ring
        _ = _ := by
          have h₃ := hb 3 (by decide)
          have h₂ := (hb 2 (by decide)).mul_left (3 / 2)
          have h₁ := hb 1 (by decide)
          have h₀ := (hb 0 (by decide)).div_const 4
          rw [((h₃.sub h₂).add h₁).tsum_sub h₀, (h₃.sub h₂).tsum_add h₁, h₃.tsum_sub h₂,
            tsum_div_const, tsum_mul_left, hW, hW, hW, hW]
    rw [hsum]
    field_simp


private theorem floor_forward_mesh {N t : ℝ} (hN : 0 < N) (ht : 0 ≤ t) :
    ⌊N * (t + 1 / N)⌋₊ = ⌊N * t⌋₊ + 1 := by
  have heq : N * (t + 1 / N) = N * t + 1 := by field_simp
  rw [heq, Nat.floor_add_one (mul_nonneg hN.le ht)]

/-- The exact rescaled increments used in the first three Euler equations. -/
private theorem rescaled_moment_increments {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p N : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hN : 0 < N) (n : ℕ) :
    let G := g m Y p n
    let Z := prob m Y p n 0
    let D := d m Y p n
    let A := N * (G ^ (m - 1) - 1)
    let K₀ := K m Y p n / N
    let P₀ := P m Y p n / N ^ 2
    N * (d m Y p (n + 1) - D) = A * D ∧
    N * (K m Y p (n + 1) / N - K₀) = A * K₀ + G ^ (m - 2) * D ^ 2 - Z ^ m ∧
    N * (P m Y p (n + 1) / N ^ 2 - P₀) = A * P₀ + 3 * G ^ (m - 2) * D * K₀ +
      (((m : ℝ) - 2) / ((m : ℝ) - 1)) * G ^ (m - 3) * D ^ 2 * (G + D) / N := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [d_succ hh hp.1 hp.2]
    ring
  · rw [K_succ hh hp.1 hp.2]
    field_simp
    ring
  · by_cases hm : m = 2
    · subst m
      rw [P_succ_two hh hp.1 hp.2]
      norm_num
      field_simp
      ring
    · rw [P_succ_of_three_le hh (by have := hh.two_le; omega) hp.1 hp.2]
      have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hh.two_le
      field_simp
      ring


private theorem tiltedMoments_eq_discrete_moments {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    let β : ℝ := (m : ℝ) - 1
    let W := tiltedMoment m Y p n
    W 0 = β * (g m Y p n - prob m Y p n 0) ∧
    W 1 = g m Y p n + d m Y p n ∧
    K m Y p n = W 2 - W 1 / β ∧
    P m Y p n = W 3 + (1 - 1 / β) * W 2 - W 1 / β := by
  let β : ℝ := (m : ℝ) - 1
  let a := fun (j k : ℕ) => (k : ℝ) ^ j * (m : ℝ) ^ k * prob m Y p n k
  let A := fun j => ∑' k : ℕ, a j k
  let W := tiltedMoment m Y p n
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast hh.two_le
  have hβ : 0 < β := by dsimp [β]; linarith
  have ha (j : ℕ) (hj : j ≤ 3) : Summable (a j) :=
    summable_tilted_law_of_le_three hh hp.1 hp.2 hj n
  have hW (j : ℕ) : W j = β * ∑' k : ℕ, a j (k + 1) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    simp only [a, coeff, β]
    ring
  have hA0 : A 0 = g m Y p n := by simp [A, a, g, realPGF, prob]
  have ha0 : a 0 0 = prob m Y p n 0 := by simp [a]
  have hW0 : W 0 = β * (g m Y p n - prob m Y p n 0) := by
    rw [hW, ← hA0]
    have hsum := (ha 0 (by decide)).tsum_eq_zero_add
    change A 0 = a 0 0 + ∑' k, a 0 (k + 1) at hsum
    rw [hsum, ha0, add_sub_cancel_left]
  have hWpos (j : ℕ) (hj : j ≤ 3) (hj0 : j ≠ 0) : W j = β * A j := by
    rw [hW]
    have hsum := (ha j hj).tsum_eq_zero_add
    change A j = a j 0 + ∑' k, a j (k + 1) at hsum
    rw [show a j 0 = 0 by simp [a, zero_pow hj0], zero_add] at hsum
    rw [hsum]
  have hd : d m Y p n = β * A 1 - g m Y p n := by simp [d, A, a, β]
  have hK : K m Y p n = β * A 2 - A 1 := by
    unfold K
    calc
      _ = ∑' k, (β * a 2 k - a 1 k) := by
        apply tsum_congr
        intro k
        dsimp [a, β]
        ring
      _ = _ := by
        rw [((ha 2 (by decide)).mul_left β).tsum_sub (ha 1 (by decide)), tsum_mul_left]
  have hP : P m Y p n = β * A 3 + (β - 1) * A 2 - A 1 := by
    unfold P
    calc
      _ = ∑' k, (β * a 3 k + (β - 1) * a 2 k - a 1 k) := by
        apply tsum_congr
        intro k
        dsimp [a, β]
        ring
      _ = _ := by
        have h₃ := (ha 3 (by decide)).mul_left β
        have h₂ := (ha 2 (by decide)).mul_left (β - 1)
        rw [(h₃.add h₂).tsum_sub (ha 1 (by decide)), h₃.tsum_add h₂, tsum_mul_left, tsum_mul_left]
  change W 0 = _ ∧ W 1 = _ ∧ K m Y p n = W 2 - W 1 / β ∧
    P m Y p n = W 3 + (1 - 1 / β) * W 2 - W 1 / β
  refine ⟨hW0, ?_, ?_, ?_⟩
  · rw [hd, hWpos 1 (by decide) (by decide)]
    ring
  · rw [hK, hWpos 1 (by decide) (by decide), hWpos 2 (by decide) (by decide)]
    field_simp
  · rw [hP, hWpos 1 (by decide) (by decide), hWpos 2 (by decide) (by decide),
      hWpos 3 (by decide) (by decide)]
    field_simp


private theorem uniform_mul_on_compact {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsCompact A) {u v : ℕ → X → ℝ} {x y : X → ℝ}
    (hu : TendstoUniformlyOn u x atTop A) (hv : TendstoUniformlyOn v y atTop A)
    (hx : ContinuousOn x A) (hy : ContinuousOn y A) :
    TendstoUniformlyOn (fun i t => u i t * v i t) (fun t => x t * y t) atTop A := by
  exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hA).mp
    (hu.tendstoLocallyUniformlyOn.mul₀ hv.tendstoLocallyUniformlyOn hx hy)

private theorem uniform_pow_on_compact {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsCompact A) {u : ℕ → X → ℝ} {x : X → ℝ}
    (hu : TendstoUniformlyOn u x atTop A) (hx : ContinuousOn x A) (j : ℕ) :
    TendstoUniformlyOn (fun i t => u i t ^ j) (fun t => x t ^ j) atTop A := by
  induction j with
  | zero => simpa only [pow_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).tendstoUniformlyOn_const A
  | succ j ih =>
    simp only [pow_succ]
    exact uniform_mul_on_compact hA ih hu (hx.pow j) hx

private theorem uniform_const_mul {X : Type*} {A : Set X}
    (c : ℝ) {u : ℕ → X → ℝ} {x : X → ℝ} (hu : TendstoUniformlyOn u x atTop A) :
    TendstoUniformlyOn (fun i t => c * u i t) (fun t => c * x t) atTop A := by
  exact (Real.uniformContinuous_const_mul (x := c)).comp_tendstoUniformlyOn hu

private theorem uniform_sum {X ι : Type*} {A : Set X}
    {u : ι → ℕ → X → ℝ} {x : ι → X → ℝ} (s : Finset ι)
    (hu : ∀ j ∈ s, TendstoUniformlyOn (u j) (x j) atTop A) :
    TendstoUniformlyOn (fun i t => ∑ j ∈ s, u j i t) (fun t => ∑ j ∈ s, x j t) atTop A := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (tendsto_const_nhds (x := (0 : ℝ))).tendstoUniformlyOn_const A
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hu j (Finset.mem_insert_self _ _)).add (ih (fun k hk => hu k (Finset.mem_insert_of_mem hk)))

private theorem uniform_add {X : Type*} {I : Set X} {u v : ℕ → X → ℝ} {x y : X → ℝ}
    (hu : TendstoUniformlyOn u x atTop I) (hv : TendstoUniformlyOn v y atTop I) :
    TendstoUniformlyOn (fun i t => u i t + v i t) (fun t => x t + y t) atTop I :=
  hu.add hv

private theorem uniform_sub {X : Type*} {I : Set X} {u v : ℕ → X → ℝ} {x y : X → ℝ}
    (hu : TendstoUniformlyOn u x atTop I) (hv : TendstoUniformlyOn v y atTop I) :
    TendstoUniformlyOn (fun i t => u i t - v i t) (fun t => x t - y t) atTop I :=
  hu.sub hv

/-- Convert the converging cell moments into the normalized discrete moments.
The input for the atom at zero is the scaled survival bound from `upper`. -/
private theorem rescaled_moments_converge {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {N lam : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    (hp : ∀ᶠ i in atTop, criticalParameter m Y + lam i / N i ^ 2 ∈ Icc (0 : ℝ) 1)
    {f : ℝ → ℝ → ℝ} {I : Set ℝ} (hI : IsCompact I)
    (hcont : ∀ j ≤ 3, ContinuousOn (Entrance.moment f j) I)
    (hconv : ∀ j ≤ 3, TendstoUniformlyOn
      (fun i => Entrance.moment (windowStep m Y (N i) (lam i)) j) (Entrance.moment f j) atTop I)
    (hzero : TendstoUniformlyOn (fun i t => N i *
      (prob m Y (criticalParameter m Y + lam i / N i ^ 2) ⌊N i * t⌋₊ 0 - 1)) (fun _ => 0) atTop I) :
    let p := fun i => criticalParameter m Y + lam i / N i ^ 2
    let n := fun i t => ⌊N i * t⌋₊
    let G := fun i t => g m Y (p i) (n i t)
    let Z := fun i t => prob m Y (p i) (n i t) 0
    TendstoUniformlyOn G (fun _ => 1) atTop I ∧
    TendstoUniformlyOn Z (fun _ => 1) atTop I ∧
    TendstoUniformlyOn (fun i t => N i * (G i t ^ (m - 1) - 1)) (Entrance.mass f) atTop I ∧
    TendstoUniformlyOn (fun i t => d m Y (p i) (n i t)) (Entrance.defect f) atTop I ∧
    TendstoUniformlyOn (fun i t => K m Y (p i) (n i t) / N i) (Entrance.secondMoment f) atTop I ∧
    TendstoUniformlyOn (fun i t => P m Y (p i) (n i t) / N i ^ 2) (Entrance.thirdMoment f) atTop I := by
  let p := fun i => criticalParameter m Y + lam i / N i ^ 2
  let n := fun i t => ⌊N i * t⌋₊
  let G := fun i t => g m Y (p i) (n i t)
  let Z := fun i t => prob m Y (p i) (n i t) 0
  let W := fun j i t => tiltedMoment m Y (p i) (n i t) j
  let M := fun j i t => Entrance.moment (windowStep m Y (N i) (lam i)) j t
  let F := Entrance.moment f
  let J : ℕ → ℝ → ℝ := fun i _ => (N i)⁻¹
  let β : ℝ := (m : ℝ) - 1
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast hh.two_le
  have hβ : 0 < β := by dsimp [β]; linarith
  have hc : ∀ j ≤ 3, ContinuousOn (F j) I := hcont
  have hM : ∀ j ≤ 3, TendstoUniformlyOn (M j) (F j) atTop I := hconv
  have hNpos := hN.eventually (eventually_gt_atTop (0 : ℝ))
  have hJ : TendstoUniformlyOn J (fun _ => 0) atTop I :=
    (tendsto_inv_atTop_zero.comp hN).tendstoUniformlyOn_const I
  have hOne : TendstoUniformlyOn (fun (_ : ℕ) _ => (1 : ℝ)) (fun _ => 1) atTop I :=
    tendsto_const_nhds.tendstoUniformlyOn_const I
  let hCell (i : ℕ) (hNi : 0 < N i) (hpi : p i ∈ Icc 0 1) (t : ℝ) :=
    windowStep_moments_of_tiltedMoment hh hNi hpi t
  let hDsc (i : ℕ) (hpi : p i ∈ Icc 0 1) (t : ℝ) :=
    tiltedMoments_eq_discrete_moments hh hpi (n i t)
  have hW₀ : TendstoUniformlyOn (W 0) (fun _ => 0) atTop I := by
    have H := uniform_mul_on_compact hI hJ (hM 0 (by decide)) continuousOn_const (hc 0 (by decide))
    simp only [zero_mul] at H
    apply H.congr
    filter_upwards [hNpos, hp] with i hNi hpi
    intro t _
    change J i t * M 0 i t = W 0 i t
    rw [show M 0 i t = N i * W 0 i t from (hCell i hNi hpi t).1]
    dsimp [J]
    rw [← mul_assoc, inv_mul_cancel₀ hNi.ne', one_mul]
  have hW₁ : TendstoUniformlyOn (W 1) (F 1) atTop I := by
    have H := uniform_add (hM 1 (by decide)) (uniform_const_mul (1 / 2) hW₀)
    simp only [mul_zero, add_zero] at H
    apply H.congr
    filter_upwards [hNpos, hp] with i hNi hpi
    intro t _
    change M 1 i t + (1 / 2) * W 0 i t = W 1 i t
    rw [show M 1 i t = W 1 i t - W 0 i t / 2 from (hCell i hNi hpi t).2.1]
    ring
  have hJ₀ := uniform_mul_on_compact hI hJ hW₀ continuousOn_const continuousOn_const
  have hJ₁ := uniform_mul_on_compact hI hJ hW₁ continuousOn_const (hc 1 (by decide))
  simp only [zero_mul] at hJ₀ hJ₁
  have hW₂ : TendstoUniformlyOn (fun i t => J i t * W 2 i t) (F 2) atTop I := by
    have H := uniform_sub (uniform_add (hM 2 (by decide)) hJ₁) (uniform_const_mul (1 / 3) hJ₀)
    simp only [mul_zero, add_zero, sub_zero] at H
    apply H.congr
    filter_upwards [hNpos, hp] with i hNi hpi
    intro t _
    change M 2 i t + J i t * W 1 i t - (1 / 3) * (J i t * W 0 i t) = J i t * W 2 i t
    rw [show M 2 i t = (W 2 i t - W 1 i t + W 0 i t / 3) / N i from (hCell i hNi hpi t).2.2.1]
    simp only [J, div_eq_mul_inv]
    ring
  have hJJ₀ := uniform_mul_on_compact hI hJ hJ₀ continuousOn_const continuousOn_const
  have hJJ₁ := uniform_mul_on_compact hI hJ hJ₁ continuousOn_const continuousOn_const
  have hJW₂ := uniform_mul_on_compact hI hJ hW₂ continuousOn_const (hc 2 (by decide))
  simp only [zero_mul] at hJJ₀ hJJ₁ hJW₂
  have hW₃ : TendstoUniformlyOn (fun i t => J i t ^ 2 * W 3 i t) (F 3) atTop I := by
    have H := uniform_add (uniform_sub (uniform_add (hM 3 (by decide))
      (uniform_const_mul (3 / 2) hJW₂)) hJJ₁) (uniform_const_mul (1 / 4) hJJ₀)
    simp only [mul_zero, add_zero, sub_zero] at H
    apply H.congr
    filter_upwards [hNpos, hp] with i hNi hpi
    intro t _
    change M 3 i t + (3 / 2) * (J i t * (J i t * W 2 i t)) -
      J i t * (J i t * W 1 i t) + (1 / 4) * (J i t * (J i t * W 0 i t)) =
      J i t ^ 2 * W 3 i t
    rw [show M 3 i t = (W 3 i t - (3 / 2) * W 2 i t + W 1 i t - W 0 i t / 4) / N i ^ 2 from
      (hCell i hNi hpi t).2.2.2]
    simp only [J, div_eq_mul_inv, inv_pow]
    ring
  have hZ : TendstoUniformlyOn Z (fun _ => 1) atTop I := by
    have H := uniform_add (uniform_mul_on_compact hI hJ hzero continuousOn_const continuousOn_const) hOne
    simp only [zero_mul, zero_add] at H
    apply H.congr
    filter_upwards [hNpos] with i hNi
    intro t _
    change J i t * (N i * (Z i t - 1)) + 1 = Z i t
    simp only [J, ← mul_assoc, inv_mul_cancel₀ hNi.ne', one_mul, sub_add_cancel]
  have hG : TendstoUniformlyOn G (fun _ => 1) atTop I := by
    have H := uniform_add hZ (uniform_const_mul β⁻¹ hW₀)
    simp only [mul_zero, add_zero] at H
    apply H.congr
    filter_upwards [hp] with i hpi
    intro t _
    change Z i t + β⁻¹ * W 0 i t = G i t
    rw [show W 0 i t = β * (G i t - Z i t) from (hDsc i hpi t).1]
    rw [← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul]
    ring
  have hSlope : TendstoUniformlyOn (fun i t => N i * (G i t - 1))
      (fun t => β⁻¹ * F 0 t) atTop I := by
    have H := uniform_add hzero (uniform_const_mul β⁻¹ (hM 0 (by decide)))
    simp only [zero_add] at H
    apply H.congr
    filter_upwards [hNpos, hp] with i hNi hpi
    intro t _
    change N i * (Z i t - 1) + β⁻¹ * M 0 i t = N i * (G i t - 1)
    rw [show M 0 i t = N i * W 0 i t from (hCell i hNi hpi t).1,
      show W 0 i t = β * (G i t - Z i t) from (hDsc i hpi t).1]
    calc
      _ = N i * (Z i t - 1) + N i * ((β⁻¹ * β) * (G i t - Z i t)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hβ.ne', one_mul]; ring
  have hGeo : TendstoUniformlyOn (fun i t => ∑ j ∈ Finset.range (m - 1), G i t ^ j)
      (fun _ => β) atTop I := by
    have H := uniform_sum (Finset.range (m - 1)) (fun j _ =>
      uniform_pow_on_compact hI hG continuousOn_const j)
    have hcast : ((m - 1 : ℕ) : ℝ) = β := by
      dsimp [β]
      rw [Nat.cast_sub (by have := hh.two_le; omega), Nat.cast_one]
    simpa only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hcast] using H
  refine ⟨hG, hZ, ?_, ?_, ?_, ?_⟩
  · have H := uniform_mul_on_compact hI hSlope hGeo (continuousOn_const.mul (hc 0 (by decide)))
      continuousOn_const
    refine (H.congr (.of_forall fun i t _ => ?_)).congr_right ?_
    · change N i * (G i t - 1) * (∑ j ∈ Finset.range (m - 1), G i t ^ j) =
        N i * (G i t ^ (m - 1) - 1)
      rw [mul_assoc, mul_comm (G i t - 1), geom_sum_mul]
    · intro t _
      change β⁻¹ * F 0 t * β = F 0 t
      rw [mul_right_comm, inv_mul_cancel₀ hβ.ne', one_mul]
  · exact ((hW₁.sub hG).congr (hp.mono fun i hpi t _ => by
      change W 1 i t - G i t = _
      rw [show W 1 i t = G i t + d m Y (p i) (n i t) from (hDsc i hpi t).2.1]
      ring))
  · have H := uniform_sub hW₂ (uniform_const_mul β⁻¹ hJ₁)
    simp only [mul_zero, sub_zero] at H
    apply H.congr
    filter_upwards [hp] with i hpi
    intro t _
    change J i t * W 2 i t - β⁻¹ * (J i t * W 1 i t) = K m Y (p i) (n i t) / N i
    rw [(hDsc i hpi t).2.2.1]
    simp only [J, div_eq_mul_inv]
    ring
  · have H := uniform_sub (uniform_add hW₃ (uniform_const_mul (1 - β⁻¹) hJW₂)) (uniform_const_mul β⁻¹ hJJ₁)
    simp only [mul_zero, add_zero, sub_zero] at H
    apply H.congr
    filter_upwards [hp] with i hpi
    intro t _
    change J i t ^ 2 * W 3 i t + (1 - β⁻¹) * (J i t * (J i t * W 2 i t)) -
      β⁻¹ * (J i t * (J i t * W 1 i t)) = P m Y (p i) (n i t) / N i ^ 2
    rw [(hDsc i hpi t).2.2.2]
    simp only [J, div_eq_mul_inv, inv_pow, one_mul]
    ring


private theorem eventually_intervalIntegrable_of_uniform {a b : ℝ} (hab : a ≤ b)
    {u : ℕ → ℝ → ℝ} {v : ℝ → ℝ}
    (hu : TendstoUniformlyOn u v atTop (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hm : ∀ i, Measurable (u i)) :
    ∀ᶠ i in atTop, IntervalIntegrable (u i) volume a b := by
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hv.norm
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu 1 zero_lt_one] with i hi
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
  apply IntegrableOn.of_bound measure_Icc_lt_top (hm i).aestronglyMeasurable (B + 1)
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  exact Eventually.of_forall fun t ht => by
    have hvi := hB (mem_image_of_mem _ ht)
    have hui := hi t ht
    rw [← dist_zero_right]
    have hui' : dist (u i t) (v t) < 1 := by simpa only [dist_comm] using hui
    exact (dist_triangle (u i t) (v t) 0).trans (by
      rw [dist_zero_right]
      linarith)

private theorem integrate_local_mesh_difference {N : ℕ → ℝ} {u r : ℕ → ℝ → ℝ}
    {v q : ℝ → ℝ} {T : ℝ} (hN : Tendsto N atTop atTop)
    (hu : ∀ a b : ℝ, 0 < a → a ≤ b → b < T → TendstoUniformlyOn u v atTop (Icc a b))
    (hr : ∀ a b : ℝ, 0 < a → a ≤ b → b < T → TendstoUniformlyOn r q atTop (Icc a b))
    (hv : ContinuousOn v (Ioo 0 T)) (hq : ContinuousOn q (Ioo 0 T))
    (hUM : ∀ i, Measurable (u i)) (hRM : ∀ i, Measurable (r i))
    (hrec : ∀ᶠ i in atTop, ∀ t ∈ Ioo 0 T, r i t =
      N i * (u i (t + 1 / N i) - u i t)) :
    ∀ a ∈ Ioo 0 T, ∀ b ∈ Ioo 0 T, v b - v a = ∫ x in a..b, q x := by
  have hordered (a b : ℝ) (ha : a ∈ Ioo 0 T) (hb : b ∈ Ioo 0 T) (hab : a ≤ b) :
      v b - v a = ∫ x in a..b, q x := by
    let c := (b + T) / 2
    have hbc : b < c := by dsimp [c]; linarith [hb.2]
    have hc : c < T := by dsimp [c]; linarith [hb.2]
    have hAc : Icc a c ⊆ Ioo 0 T := fun _ hx => ⟨ha.1.trans_le hx.1, hx.2.trans_lt hc⟩
    have hAb : Icc a b ⊆ Ioo 0 T := fun _ hx => ⟨ha.1.trans_le hx.1, hx.2.trans_lt hb.2⟩
    have hU := hu a c ha.1 (hab.trans hbc.le) hc
    have hR := hr a b ha.1 hab hb.2
    exact integrate_mesh_difference hab hbc hN hU hR (hv.mono hAc) (hq.mono hAb)
      (eventually_intervalIntegrable_of_uniform (hab.trans hbc.le) hU (hv.mono hAc) hUM)
      (eventually_intervalIntegrable_of_uniform hab hR (hq.mono hAb) hRM)
      (hrec.mono fun i hi t ht => hi t (hAb ht))
  intro a ha b hb
  obtain hab | hab := le_total a b
  · exact hordered a b ha hb hab
  · rw [intervalIntegral.integral_symm, ← hordered b a hb ha hab, neg_sub]

private theorem measurable_stepOnMesh (N : ℝ) (f : ℕ → ℝ) :
    Measurable (fun t => f ⌊N * t⌋₊) :=
  (measurable_of_countable (f := f)).comp
    (Nat.measurable_floor.comp (measurable_const.mul measurable_id))

private theorem scaled_survival_tendsto {m : ℕ} {Y : PMF ℕ} {C a b : ℝ}
    {N lam : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (ha : 0 < a) (hC : 0 ≤ C)
    (hBound : ∀ᶠ i in atTop, ∀ t ∈ Icc a b,
      0 ≤ survival m Y (criticalParameter m Y + lam i / N i ^ 2) ⌊N i * t⌋₊ ∧
      survival m Y (criticalParameter m Y + lam i / N i ^ 2) ⌊N i * t⌋₊ ≤
        C / (⌊N i * t⌋₊ + 1 : ℝ) ^ 2) :
    TendstoUniformlyOn (fun i t => N i *
      (prob m Y (criticalParameter m Y + lam i / N i ^ 2) ⌊N i * t⌋₊ 0 - 1))
      (fun _ => 0) atTop (Icc a b) := by
  have hzero : Tendsto (fun i => (C / a ^ 2) / N i) atTop (𝓝 0) := by
    simp_rw [div_eq_mul_inv (C / a ^ 2)]
    simpa only [Function.comp_apply, mul_zero] using
      (tendsto_const_nhds (x := (C / a ^ 2))).mul (tendsto_inv_atTop_zero.comp hN)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hN.eventually (eventually_gt_atTop (0 : ℝ)), hBound, hzero.eventually_lt_const hε]
    with i hi hB hsmall
  intro t ht
  let n := ⌊N i * t⌋₊
  let p := criticalParameter m Y + lam i / N i ^ 2
  have hs := hB t ht
  have hnt := Nat.lt_floor_add_one (N i * t)
  have hna : N i * a ≤ (n : ℝ) + 1 :=
    (mul_le_mul_of_nonneg_left ht.1 hi.le).trans hnt.le
  have hpos : 0 < (N i * a) ^ 2 := by positivity
  have hden : (N i * a) ^ 2 ≤ (n + 1 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hna _
  have hnorm : dist 0 (N i * (prob m Y p n 0 - 1)) = N i * survival m Y p n := by
    rw [Real.dist_eq, zero_sub, abs_neg, abs_mul, abs_of_nonneg hi.le]
    congr 1
    change |prob m Y p n 0 - 1| = 1 - prob m Y p n 0
    rw [abs_sub_comm]
    exact abs_of_nonneg hs.1
  rw [hnorm]
  refine lt_of_le_of_lt ?_ hsmall
  calc
    _ ≤ N i * (C / (n + 1 : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hs.2 hi.le
    _ ≤ N i * (C / (N i * a) ^ 2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hC hpos hden) hi.le
    _ = _ := by field_simp


private theorem integrated_moment_system {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {T : ℝ} {N lam : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    (hp : ∀ᶠ i in atTop, criticalParameter m Y + lam i / N i ^ 2 ∈ Icc (0 : ℝ) 1)
    {f : ℝ → ℝ → ℝ}
    (hcont : ∀ j ≤ 3, ContinuousOn (Entrance.moment f j) (Ioo 0 T))
    (hconv : ∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∀ j ≤ 3, TendstoUniformlyOn
      (fun i => Entrance.moment (windowStep m Y (N i) (lam i)) j) (Entrance.moment f j) atTop (Icc a b))
    (hzero : ∀ a b : ℝ, 0 < a → a ≤ b → b < T →
      TendstoUniformlyOn (fun i t => N i *
        (prob m Y (criticalParameter m Y + lam i / N i ^ 2) ⌊N i * t⌋₊ 0 - 1))
        (fun _ => 0) atTop (Icc a b)) :
    (∀ a ∈ Ioo 0 T, ∀ b ∈ Ioo 0 T, Entrance.defect f b - Entrance.defect f a =
      ∫ t in a..b, Entrance.mass f t * Entrance.defect f t) ∧
    (∀ a ∈ Ioo 0 T, ∀ b ∈ Ioo 0 T, Entrance.secondMoment f b - Entrance.secondMoment f a =
      ∫ t in a..b, Entrance.mass f t * Entrance.secondMoment f t + Entrance.defect f t ^ 2 - 1) ∧
    (∀ a ∈ Ioo 0 T, ∀ b ∈ Ioo 0 T, Entrance.thirdMoment f b - Entrance.thirdMoment f a =
      ∫ t in a..b, Entrance.mass f t * Entrance.thirdMoment f t + 3 * Entrance.defect f t * Entrance.secondMoment f t) := by
  let p := fun i => criticalParameter m Y + lam i / N i ^ 2
  let n := fun i t => ⌊N i * t⌋₊
  let G := fun i t => g m Y (p i) (n i t)
  let Z := fun i t => prob m Y (p i) (n i t) 0
  let A := fun i t => N i * (G i t ^ (m - 1) - 1)
  let D := fun i t => d m Y (p i) (n i t)
  let Q := fun i t => K m Y (p i) (n i t) / N i
  let C := fun i t => P m Y (p i) (n i t) / N i ^ 2
  let βc := ((m : ℝ) - 2) / ((m : ℝ) - 1)
  let rD := fun i t => A i t * D i t
  let rQ := fun i t => A i t * Q i t + G i t ^ (m - 2) * D i t ^ 2 - Z i t ^ m
  let rC := fun i t => A i t * C i t + 3 * G i t ^ (m - 2) * D i t * Q i t +
    βc * G i t ^ (m - 3) * D i t ^ 2 * (G i t + D i t) / N i
  let S := Entrance.mass f
  let d₀ := Entrance.defect f
  let K₀ := Entrance.secondMoment f
  let P₀ := Entrance.thirdMoment f
  have hS : ContinuousOn S (Ioo 0 T) := hcont 0 (by decide)
  have hd₀ : ContinuousOn d₀ (Ioo 0 T) := (hcont 1 (by decide)).sub continuousOn_const
  have hK₀ : ContinuousOn K₀ (Ioo 0 T) := hcont 2 (by decide)
  have hP₀ : ContinuousOn P₀ (Ioo 0 T) := hcont 3 (by decide)
  have hSub (a b : ℝ) (ha : 0 < a) (hb : b < T) :
      Icc a b ⊆ Ioo 0 T := fun _ ht => ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  let hLim a b ha hab hb := rescaled_moments_converge hh hN hp isCompact_Icc
    (fun j hj => (hcont j hj).mono (hSub a b ha hb)) (hconv a b ha hab hb) (hzero a b ha hab hb)
  have hrec : ∀ᶠ i in atTop, ∀ t ∈ Ioo 0 T,
      rD i t = N i * (D i (t + 1 / N i) - D i t) ∧
      rQ i t = N i * (Q i (t + 1 / N i) - Q i t) ∧
      rC i t = N i * (C i (t + 1 / N i) - C i t) := by
    filter_upwards [hN.eventually (eventually_gt_atTop (0 : ℝ)), hp] with i hi hpi
    intro t ht
    have hstep : n i (t + 1 / N i) = n i t + 1 := floor_forward_mesh hi ht.1.le
    obtain ⟨h₁, h₂, h₃⟩ := rescaled_moment_increments hh hpi hi (n i t)
    exact ⟨by simpa only [D, p, hstep] using h₁.symm,
      by simpa only [Q, p, hstep] using h₂.symm, by simpa only [C, p, hstep] using h₃.symm⟩
  refine ⟨?_, ?_, ?_⟩
  · refine integrate_local_mesh_difference hN (u := D) (r := rD)
      (fun a b ha hab hb => (hLim a b ha hab hb).2.2.2.1) ?_ hd₀ (hS.mul hd₀) ?_ ?_ ?_
    · intro a b ha hab hb
      have H := hLim a b ha hab hb
      exact uniform_mul_on_compact isCompact_Icc H.2.2.1 H.2.2.2.1
        (hS.mono (hSub a b ha hb)) (hd₀.mono (hSub a b ha hb))
    · intro i
      exact measurable_stepOnMesh (N i) (fun j => d m Y (p i) j)
    · intro i
      exact measurable_stepOnMesh (N i) (fun j => N i * (g m Y (p i) j ^ (m - 1) - 1) * d m Y (p i) j)
    · exact hrec.mono (fun _ hi t ht => (hi t ht).1)
  · refine integrate_local_mesh_difference hN (u := Q) (r := rQ)
      (fun a b ha hab hb => (hLim a b ha hab hb).2.2.2.2.1) ?_ hK₀
      (((hS.mul hK₀).add (hd₀.pow 2)).sub continuousOn_const) ?_ ?_ ?_
    · intro a b ha hab hb
      have hs := hSub a b ha hb
      obtain ⟨hG, hZ, hA, hd, hK, _⟩ := hLim a b ha hab hb
      have hAK := uniform_mul_on_compact isCompact_Icc hA hK (hS.mono hs) (hK₀.mono hs)
      have hGpow := uniform_pow_on_compact isCompact_Icc hG continuousOn_const (m - 2)
      have hDpow := uniform_pow_on_compact isCompact_Icc hd (hd₀.mono hs) 2
      have hGD := uniform_mul_on_compact isCompact_Icc hGpow hDpow
        (continuousOn_const.pow _) ((hd₀.mono hs).pow _)
      have hZm := uniform_pow_on_compact isCompact_Icc hZ continuousOn_const m
      simpa only [rQ, Pi.add_apply, Pi.sub_apply, one_pow, one_mul] using uniform_sub (uniform_add hAK hGD) hZm
    · intro i
      exact measurable_stepOnMesh (N i) (fun j => K m Y (p i) j / N i)
    · intro i
      exact measurable_stepOnMesh (N i) (fun j => N i * (g m Y (p i) j ^ (m - 1) - 1) * (K m Y (p i) j / N i) +
        g m Y (p i) j ^ (m - 2) * d m Y (p i) j ^ 2 - prob m Y (p i) j 0 ^ m)
    · exact hrec.mono (fun _ hi t ht => (hi t ht).2.1)
  · refine integrate_local_mesh_difference hN (u := C) (r := rC)
      (fun a b ha hab hb => (hLim a b ha hab hb).2.2.2.2.2) ?_ hP₀
      ((hS.mul hP₀).add ((continuousOn_const.mul hd₀).mul hK₀)) ?_ ?_ ?_
    · intro a b ha hab hb
      have hs := hSub a b ha hb
      obtain ⟨hG, _, hA, hd, hK, hP⟩ := hLim a b ha hab hb
      have hAP := uniform_mul_on_compact isCompact_Icc hA hP (hS.mono hs) (hP₀.mono hs)
      have hGpow := uniform_pow_on_compact isCompact_Icc hG continuousOn_const (m - 2)
      have hGD := uniform_mul_on_compact isCompact_Icc (uniform_const_mul 3 hGpow) hd
        (continuousOn_const.mul (continuousOn_const.pow _)) (hd₀.mono hs)
      have hGDK := uniform_mul_on_compact isCompact_Icc hGD hK
        ((continuousOn_const.mul (continuousOn_const.pow _)).mul (hd₀.mono hs)) (hK₀.mono hs)
      have hG3 := uniform_pow_on_compact isCompact_Icc hG continuousOn_const (m - 3)
      have hD2 := uniform_pow_on_compact isCompact_Icc hd (hd₀.mono hs) 2
      have hC1 := uniform_mul_on_compact isCompact_Icc (uniform_const_mul βc hG3) hD2
        (continuousOn_const.mul (continuousOn_const.pow _)) ((hd₀.mono hs).pow _)
      have hC2 := uniform_mul_on_compact isCompact_Icc hC1 (uniform_add hG hd)
        ((continuousOn_const.mul (continuousOn_const.pow _)).mul ((hd₀.mono hs).pow _))
        (continuousOn_const.add (hd₀.mono hs))
      have hInv : TendstoUniformlyOn (fun i (_ : ℝ) => (N i)⁻¹) (fun _ => 0) atTop (Icc a b) :=
        (tendsto_inv_atTop_zero.comp hN).tendstoUniformlyOn_const (Icc a b)
      have hCorrection := uniform_mul_on_compact isCompact_Icc hC2 hInv
        (((continuousOn_const.mul (continuousOn_const.pow _)).mul ((hd₀.mono hs).pow _)).mul
          (continuousOn_const.add (hd₀.mono hs))) continuousOn_const
      simpa only [rC, A, C, G, D, Q, p, n, one_pow, mul_one, mul_zero, add_zero, div_eq_mul_inv] using
        uniform_add (uniform_add hAP hGDK) hCorrection
    · intro i
      exact measurable_stepOnMesh (N i) (fun j => P m Y (p i) j / N i ^ 2)
    · intro i
      exact measurable_stepOnMesh (N i) (fun j => N i * (g m Y (p i) j ^ (m - 1) - 1) * (P m Y (p i) j / N i ^ 2) +
        3 * g m Y (p i) j ^ (m - 2) * d m Y (p i) j * (K m Y (p i) j / N i) +
        βc * g m Y (p i) j ^ (m - 3) * d m Y (p i) j ^ 2 * (g m Y (p i) j + d m Y (p i) j) / N i)
    · exact hrec.mono (fun _ hi t ht => (hi t ht).2.2)


private theorem tilted_h_difference {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p v : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hv : 0 ≤ v) (n : ℕ) :
    let β : ℝ := (m : ℝ) - 1
    β * (h m Y p n v - g m Y p n) =
      β * prob m Y p n 0 * v + ∑' k : ℕ, wPos m Y p n (k + 1) *
        ((1 + v) ^ (1 - β * ((k : ℝ) + 1)) - 1) := by
  let β : ℝ := (m : ℝ) - 1
  let q := (m : ℝ) * (1 + v) ^ (-β)
  let a := fun k : ℕ => (m : ℝ) ^ k * prob m Y p n k
  let b := fun k : ℕ => (1 + v) * (q ^ k * prob m Y p n k)
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast hh.two_le
  have hβ : 0 ≤ β := by dsimp [β]; linarith
  have h₁v : 0 < 1 + v := by linarith
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hqm : q ≤ (m : ℝ) := by
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith) (neg_nonpos.mpr hβ))
  have ha : Summable a := summable_pgf hh hp.1 hp.2 (Nat.cast_nonneg m) le_rfl n
  have hb : Summable b := (summable_pgf hh hp.1 hp.2 hq hqm n).mul_left _
  have ha₀ : a 0 = prob m Y p n 0 := by simp [a]
  have hb₀ : b 0 = (1 + v) * prob m Y p n 0 := by simp [b]
  have hH : h m Y p n v = ∑' k, b k := by
    rw [tsum_mul_left]
    rfl
  have hG : g m Y p n = ∑' k, a k := rfl
  change β * (h m Y p n v - g m Y p n) = _
  rw [hH, hG, ha.tsum_eq_zero_add, hb.tsum_eq_zero_add, ha₀, hb₀]
  have hsa := (summable_nat_add_iff 1).mpr ha
  have hsb := (summable_nat_add_iff 1).mpr hb
  calc
    _ = β * prob m Y p n 0 * v + β * ((∑' k, b (k + 1)) - ∑' k, a (k + 1)) := by ring
    _ = _ := by
      rw [← hsb.tsum_sub hsa, ← tsum_mul_left]
      congr 1
      apply tsum_congr
      intro k
      have hkpow : (1 + v) * ((1 + v) ^ (-β)) ^ (k + 1 : ℕ) =
          (1 + v) ^ (1 - β * ((k : ℝ) + 1)) := by
        rw [← Real.rpow_mul_natCast h₁v.le]
        conv_lhs => arg 1; rw [← Real.rpow_one (1 + v)]
        rw [← Real.rpow_add h₁v]
        push_cast
        congr 1
        ring
      rw [wPos_of_ne_zero _ _ _ _ (Nat.succ_ne_zero k)]
      dsimp [a, b, q, coeff]
      rw [mul_pow, ← hkpow]
      simp only [pow_succ]
      ring


private noncomputable def powerRemainder : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | n + 1, x, y => (x + y) * powerRemainder n x y + (n : ℝ) * x ^ (n - 1)

private theorem add_pow_quadratic (n : ℕ) (x y : ℝ) :
    (x + y) ^ n = x ^ n + (n : ℝ) * x ^ (n - 1) * y + y ^ 2 * powerRemainder n x y := by
  induction n with
  | zero => simp [powerRemainder]
  | succ n ih =>
    cases n with
    | zero => simp [powerRemainder]
    | succ n =>
      have hR : powerRemainder (n + 1 + 1) x y =
          (x + y) * powerRemainder (n + 1) x y + ((n + 1 : ℕ) : ℝ) * x ^ (n + 1 - 1) := rfl
      rw [hR, pow_succ (x + y) (n + 1), ih]
      simp only [Nat.add_sub_cancel, pow_succ x (n + 1), Nat.cast_add, Nat.cast_one]
      ring

private theorem powerRemainder_one_zero (n : ℕ) :
    powerRemainder n 1 0 = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp [powerRemainder]
  | succ n ih =>
    rw [powerRemainder, ih]
    simp only [add_zero, one_mul, one_pow, mul_one, Nat.cast_succ]
    ring

private theorem varphi_sub_varphi_zero (m : ℕ) (v : ℝ) :
    varphi m v - varphi m 0 = -(v ^ 2 * powerRemainder m 1 v) := by
  unfold varphi
  rw [add_pow_quadratic]
  simp only [one_pow, mul_one, add_zero]
  ring


private theorem integrableOn_bounded_weight {f w : ℝ → ℝ} {C : ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hw : Measurable w) (hC : ∀ x > 0, |w x| ≤ C) :
    IntegrableOn (fun x => w x * f x) (Ioi 0) := by
  apply (hf.norm.const_mul C).mono' (hw.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  exact Eventually.of_forall fun x hx => by
    change ‖w x * f x‖ ≤ C * ‖f x‖
    rw [norm_mul, Real.norm_eq_abs (w x)]
    exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)

private theorem windowStep_stepWeight_integral {m : ℕ} {Y : PMF ℕ}
    {N lam t : ℝ} {a : ℕ → ℝ} (hN : 0 < N) (C : ℝ) (ha : ∀ k, |a k| ≤ C)
    (hF : IntegrableOn (windowStep m Y N lam t) (Ioi 0)) :
    (∫ x in Ioi 0, a ⌊N * x⌋₊ * windowStep m Y N lam t x) =
      N * ∑' k : ℕ, wPos m Y (criticalParameter m Y + lam / N ^ 2) ⌊N * t⌋₊ (k + 1) * a k := by
  have hI := integrableOn_bounded_weight hF (measurable_stepOnMesh N a) (fun x _ => ha ⌊N * x⌋₊)
  rw [windowStep_weighted_integral hN hI, ← tsum_mul_left]
  apply tsum_congr
  intro k
  have heq : (∫ x in spatialCell N k, a ⌊N * x⌋₊) = (1 / N) * a k := by
    calc
      _ = ∫ _ in spatialCell N k, a k :=
        setIntegral_congr_fun measurableSet_Ico (fun x hx => congrArg a (floor_eq_of_mem_spatialCell hN hx))
      _ = _ := by
        rw [setIntegral_const, smul_eq_mul, spatialCell, Real.volume_real_Ico_of_le
          (div_le_div_of_nonneg_right (by linarith) hN.le), ← sub_div, add_sub_cancel_left]
  rw [heq]
  field_simp

private noncomputable def laplaceMeshKernel (β v : ℝ) (k : ℕ) : ℝ :=
  (1 + v) ^ (1 - β * ((k : ℝ) + 1))

private theorem laplaceMeshKernel_mem {β v : ℝ} (hβ : 1 ≤ β) (hv : 0 ≤ v) (k : ℕ) :
    laplaceMeshKernel β v k ∈ Icc (0 : ℝ) 1 := by
  have hkv : 1 ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have he : 1 - β * ((k : ℝ) + 1) ≤ 0 := by
    have := mul_le_mul hβ hkv zero_le_one (zero_le_one.trans hβ)
    linarith
  exact ⟨Real.rpow_nonneg (by positivity) _,
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) he⟩

private theorem abs_exp_sub_exp_le {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
    |Real.exp a - Real.exp b| ≤ |a - b| := by
  have H := (convex_Iic (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x (_ : x ∈ Iic (0 : ℝ)) => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    (C := 1) (fun x (hx : x ∈ Iic (0 : ℝ)) => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr hx) hb ha
  simpa only [Real.norm_eq_abs, one_mul] using H

private theorem log_one_add_error {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ Real.log (1 + v) ∧ Real.log (1 + v) ≤ v ∧ v - Real.log (1 + v) ≤ v ^ 2 := by
  have h₁v : 0 < 1 + v := by linarith
  refine ⟨Real.log_nonneg (by linarith), ?_, ?_⟩
  · linarith [Real.log_le_sub_one_of_pos h₁v]
  calc
    _ ≤ v - (1 - (1 + v)⁻¹) := sub_le_sub_left (Real.one_sub_inv_le_log_of_pos h₁v) _
    _ = v ^ 2 / (1 + v) := by field_simp; ring
    _ ≤ _ := div_le_self (sq_nonneg _) (by linarith)

private theorem laplaceMeshKernel_error {β N s x : ℝ}
    (hβ : 1 ≤ β) (hN : 0 < N) (hs : 0 ≤ s) (hx : 0 ≤ x) :
    |laplaceMeshKernel β (s / (β * N)) ⌊N * x⌋₊ - Real.exp (-s * x)| ≤
      2 * s / N + s ^ 2 / (β * N) * x := by
  let v := s / (β * N)
  let L := Real.log (1 + v)
  let r := β * N * L
  let k := (⌊N * x⌋₊ : ℝ) + 1
  have hβ0 : 0 < β := zero_lt_one.trans_le hβ
  have hBN : 0 < β * N := mul_pos hβ0 hN
  have hv : 0 ≤ v := div_nonneg hs hBN.le
  obtain ⟨hL0, hLv, hLv2⟩ := log_one_add_error hv
  have hLv' : L ≤ s / N := hLv.trans (div_le_div_of_nonneg_left hs hN
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hβ hN.le))
  have hr0 : 0 ≤ r := mul_nonneg hBN.le hL0
  have hrv : β * N * v = s := by dsimp [v]; field_simp
  have hrs : r ≤ s := (mul_le_mul_of_nonneg_left hLv hBN.le).trans_eq hrv
  have hsr : s - r ≤ s ^ 2 / (β * N) := by
    calc
      _ = β * N * (v - L) := by rw [mul_sub, hrv]
      _ ≤ β * N * v ^ 2 := mul_le_mul_of_nonneg_left hLv2 hBN.le
      _ = _ := by dsimp [v]; field_simp
  have hkn : 0 ≤ k / N - x ∧ k / N - x ≤ 1 / N := by
    constructor
    · exact sub_nonneg.mpr ((le_div_iff₀ hN).mpr (by
        rw [mul_comm x N]
        exact (Nat.lt_floor_add_one (N * x)).le))
    · apply (le_div_iff₀ hN).mpr
      rw [sub_mul, div_mul_cancel₀ _ hN.ne', mul_comm x N]
      have hsmall := Nat.floor_le (mul_nonneg hN.le hx)
      dsimp [k]
      linarith
  have hk1 : 1 ≤ k := by dsimp [k]; linarith [Nat.cast_nonneg (α := ℝ) ⌊N * x⌋₊]
  have he : 1 - β * k ≤ 0 := by
    have := mul_le_mul hβ hk1 zero_le_one hβ0.le
    linarith
  unfold laplaceMeshKernel
  rw [Real.rpow_def_of_pos (by linarith : 0 < 1 + v)]
  apply (abs_exp_sub_exp_le (mul_nonpos_of_nonneg_of_nonpos hL0 he)
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hx)).trans
  have hform : L * (1 - β * k) - (-s * x) = L - r * (k / N - x) + (s - r) * x := by
    dsimp [r]
    field_simp
    ring
  change |L * (1 - β * k) - (-s * x)| ≤ _
  rw [hform]
  calc
    _ ≤ |L - r * (k / N - x)| + |(s - r) * x| := abs_add_le _ _
    _ ≤ |L| + |r * (k / N - x)| + |(s - r) * x| := by
      gcongr
      exact abs_sub _ _
    _ = L + r * (k / N - x) + (s - r) * x := by
      rw [abs_of_nonneg hL0, abs_of_nonneg (mul_nonneg hr0 hkn.1),
        abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hrs) hx)]
    _ ≤ s / N + s * (1 / N) + s ^ 2 / (β * N) * x :=
      add_le_add (add_le_add hLv' (mul_le_mul hrs hkn.2 hkn.1 hs))
        (mul_le_mul_of_nonneg_right hsr hx)
    _ = _ := by ring


private noncomputable def rescaledH (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ)
    (N s : ℝ) : ℝ :=
  ((m : ℝ) - 1) * N * (h m Y p n (s / (((m : ℝ) - 1) * N)) - g m Y p n)

private theorem rescaledH_integral_eq {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {N lam s : ℝ} (hN : 0 < N) (hs : 0 ≤ s)
    (hp : criticalParameter m Y + lam / N ^ 2 ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    let p := criticalParameter m Y + lam / N ^ 2
    let n := ⌊N * t⌋₊
    let β := (m : ℝ) - 1
    rescaledH m Y p n N s = prob m Y p n 0 * s +
      ∫ x in Ioi 0, (laplaceMeshKernel β (s / (β * N)) ⌊N * x⌋₊ - 1) *
        windowStep m Y N lam t x := by
  let p := criticalParameter m Y + lam / N ^ 2
  let n := ⌊N * t⌋₊
  let β : ℝ := (m : ℝ) - 1
  let v := s / (β * N)
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast hh.two_le
  have hβ : 1 ≤ β := by dsimp [β]; linarith
  have hBN : 0 < β * N := mul_pos (zero_lt_one.trans_le hβ) hN
  have hv : 0 ≤ v := div_nonneg hs hBN.le
  have hFg : IntegrableOn (windowStep m Y N lam t) (Ioi 0) := by
    simpa only [pow_zero, one_mul] using windowStep_integrableOn hh hN hp t (j := 0) (by decide)
  change β * N * (h m Y p n v - g m Y p n) = prob m Y p n 0 * s +
    ∫ x in Ioi 0, (laplaceMeshKernel β v ⌊N * x⌋₊ - 1) * windowStep m Y N lam t x
  rw [windowStep_stepWeight_integral hN 1
    (a := fun k => laplaceMeshKernel β v k - 1)
    (fun k => by
      obtain ⟨ha, hb⟩ := laplaceMeshKernel_mem hβ hv k
      exact abs_le.mpr ⟨by linarith, by linarith⟩) hFg]
  have hex := tilted_h_difference hh hp hv n
  change β * (h m Y p n v - g m Y p n) = _ at hex
  rw [mul_comm β N, mul_assoc, hex, mul_add]
  have hvN : N * (β * prob m Y p n 0 * v) = prob m Y p n 0 * s := by
    dsimp [v]
    field_simp
  rw [hvN]
  rfl

private theorem rescaledH_increment {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p N s : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hN : 0 < N) (hs : 0 ≤ s) (n : ℕ) :
    let β : ℝ := (m : ℝ) - 1
    let G := g m Y p n
    let H := rescaledH m Y p n N s
    N * (rescaledH m Y p (n + 1) N s - H) =
      N * (G ^ (m - 1) - 1) * H +
      H ^ 2 * powerRemainder m G (H / (β * N)) / (β * (m : ℝ)) -
      prob m Y p n 0 ^ m * s ^ 2 * powerRemainder m 1 (s / (β * N)) / (β * (m : ℝ)) := by
  let β : ℝ := (m : ℝ) - 1
  let G := g m Y p n
  let Z := prob m Y p n 0
  let H := rescaledH m Y p n N s
  let v := s / (β * N)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hh.two_le
  have hm : 0 < (m : ℝ) := by linarith
  have hβ : 0 < β := by dsimp [β]; linarith
  have hv : 0 ≤ v := div_nonneg hs (mul_nonneg hβ.le hN.le)
  have hz (j : ℕ) : h m Y p j 0 = g m Y p j := by simp [h, g]
  have hgv : h m Y p n v = G + H / (β * N) := by
    change h m Y p n v = G + (β * N * (h m Y p n v - G)) / (β * N)
    rw [mul_div_cancel_left₀ _ (mul_pos hβ hN).ne']
    ring
  have h0 := h_identity hh hp.1 hp.2 n (v := 0) le_rfl
  rw [hz, hz] at h0
  have hn := h_identity hh hp.1 hp.2 n hv
  have hnext : rescaledH m Y p (n + 1) N s =
      β * N * ((m : ℝ)⁻¹ * ((G + H / (β * N)) ^ m - G ^ m -
        Z ^ m * (v ^ 2 * powerRemainder m 1 v))) := by
    change β * N * (h m Y p (n + 1) v - g m Y p (n + 1)) = _
    rw [hn, h0, hgv]
    change β * N * ((m : ℝ)⁻¹ * ((G + H / (β * N)) ^ m + Z ^ m * varphi m v) -
      (m : ℝ)⁻¹ * (G ^ m + Z ^ m * varphi m 0)) = _
    rw [← mul_sub, add_sub_add_comm, ← mul_sub, varphi_sub_varphi_zero]
    ring
  change N * (rescaledH m Y p (n + 1) N s - H) =
    N * (G ^ (m - 1) - 1) * H + H ^ 2 * powerRemainder m G (H / (β * N)) / (β * (m : ℝ)) -
      Z ^ m * s ^ 2 * powerRemainder m 1 v / (β * (m : ℝ))
  rw [hnext, add_pow_quadratic m G (H / (β * N))]
  set R := powerRemainder m G (H / (β * N))
  set R' := powerRemainder m 1 v
  have hvEq : v ^ 2 = s ^ 2 / (β * N) ^ 2 := div_pow ..
  rw [hvEq]
  field_simp [hm.ne', hβ.ne', hN.ne']
  ring


private noncomputable def laplaceDifference (s x : ℝ) : ℝ :=
  Real.exp (-s * x) - 1

private theorem abs_laplaceDifference_le {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) :
    |laplaceDifference s x| ≤ 1 := by
  have h₁ := Real.exp_pos (-s * x)
  have h₂ : Real.exp (-s * x) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (by assumption))
  exact abs_le.mpr ⟨by unfold laplaceDifference; linarith, by unfold laplaceDifference; linarith⟩

private theorem transform_eq_integral {f : ℝ → ℝ → ℝ} {s t : ℝ} (hs : 0 ≤ s)
    (hF : IntegrableOn (f t) (Ioi 0)) :
    Entrance.transform f t s = s + ∫ x in Ioi 0, laplaceDifference s x * f t x := by
  have hE : IntegrableOn (fun x => Real.exp (-s * x) * f t x) (Ioi 0) :=
    integrableOn_bounded_weight hF (by fun_prop) (fun x hx => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hx.le))
  unfold Entrance.transform Entrance.laplace Entrance.mass Entrance.moment
  simp only [pow_zero, one_mul, laplaceDifference, sub_mul]
  rw [integral_sub hE hF]
  ring

private theorem rescaledH_converges {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {N lam : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    (hp : ∀ᶠ i in atTop, criticalParameter m Y + lam i / N i ^ 2 ∈ Icc (0 : ℝ) 1)
    {f : ℝ → ℝ → ℝ} {I : Set ℝ} (hI : IsCompact I) {s : ℝ} (hs : 0 ≤ s)
    (hfInt : ∀ t ∈ I, IntegrableOn (f t) (Ioi 0))
    (hcont : ∀ j ≤ 1, ContinuousOn (Entrance.moment f j) I)
    (hconv : ∀ j ≤ 1, TendstoUniformlyOn
      (fun i => Entrance.moment (windowStep m Y (N i) (lam i)) j)
      (Entrance.moment f j) atTop I)
    (hL1 : TendstoUniformlyOn
      (fun i t => ∫ x in Ioi 0, |windowStep m Y (N i) (lam i) t x - f t x|)
      (fun _ => 0) atTop I)
    (hZ : TendstoUniformlyOn
      (fun i t => prob m Y (criticalParameter m Y + lam i / N i ^ 2) ⌊N i * t⌋₊ 0)
      (fun _ => 1) atTop I) :
    TendstoUniformlyOn
      (fun i t => rescaledH m Y (criticalParameter m Y + lam i / N i ^ 2) ⌊N i * t⌋₊ (N i) s)
      (fun t => Entrance.transform f t s) atTop I := by
  let β : ℝ := (m : ℝ) - 1
  let F := fun i => windowStep m Y (N i) (lam i)
  let Z := fun i t => prob m Y (criticalParameter m Y + lam i / N i ^ 2) ⌊N i * t⌋₊ 0
  let A := fun i (t : ℝ) => 2 * s / N i
  let B := fun i (t : ℝ) => s ^ 2 / (β * N i)
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast hh.two_le
  have hβ : 1 ≤ β := by dsimp [β]; linarith
  have hA : TendstoUniformlyOn A (fun _ => 0) atTop I := by
    have H := uniform_const_mul (2 * s) ((tendsto_inv_atTop_zero.comp hN).tendstoUniformlyOn_const I)
    simpa only [A, div_eq_mul_inv, mul_zero, Function.comp_apply] using H
  have hB : TendstoUniformlyOn B (fun _ => 0) atTop I := by
    have H := uniform_const_mul (s ^ 2 / β) ((tendsto_inv_atTop_zero.comp hN).tendstoUniformlyOn_const I)
    simpa only [B, div_eq_mul_inv, mul_inv, mul_assoc, mul_zero, Function.comp_apply] using H
  have hE := uniform_add
    (uniform_mul_on_compact hI hA (hconv 0 (by decide)) continuousOn_const (hcont 0 (by decide)))
    (uniform_mul_on_compact hI hB (hconv 1 (by decide)) continuousOn_const (hcont 1 (by decide)))
  simp only [zero_mul, add_zero] at hE
  have hz := uniform_const_mul s hZ
  simp only [mul_one] at hz
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hε' : 0 < ε / 4 := by positivity
  filter_upwards [hp, hN.eventually (eventually_gt_atTop (0 : ℝ)),
    Metric.tendstoUniformlyOn_iff.mp hE (ε / 4) hε',
    Metric.tendstoUniformlyOn_iff.mp hL1 (ε / 4) hε',
    Metric.tendstoUniformlyOn_iff.mp hz (ε / 4) hε'] with i hpi hNi hei hLi hZi
  intro t ht
  let k := fun x : ℝ => laplaceMeshKernel β (s / (β * N i)) ⌊N i * x⌋₊ - 1
  let k₀ := laplaceDifference s
  have hk : Measurable k := measurable_stepOnMesh (N i)
    (fun j => laplaceMeshKernel β (s / (β * N i)) j - 1)
  have hk₀ : Measurable k₀ := by unfold k₀ laplaceDifference; fun_prop
  have hF₀ : IntegrableOn (F i t) (Ioi 0) := by
    simpa only [F, pow_zero, one_mul] using windowStep_integrableOn hh hNi hpi t (j := 0) (by decide)
  have hF₁ : IntegrableOn (fun x => x * F i t x) (Ioi 0) := by
    simpa only [F, pow_one] using windowStep_integrableOn hh hNi hpi t (j := 1) (by decide)
  have hMk : IntegrableOn (fun x => k x * F i t x) (Ioi 0) :=
    integrableOn_bounded_weight (C := 1) hF₀ hk (fun x _ => by
      have hv : 0 ≤ s / (β * N i) := div_nonneg hs
        (mul_nonneg (zero_le_one.trans hβ) hNi.le)
      obtain ⟨h₁, h₂⟩ := laplaceMeshKernel_mem hβ hv ⌊N i * x⌋₊
      exact abs_le.mpr ⟨by dsimp [k]; linarith, by dsimp [k]; linarith⟩)
  have hMk₀ := integrableOn_bounded_weight hF₀ hk₀ (fun x hx => abs_laplaceDifference_le hs hx.le)
  have hfK₀ := integrableOn_bounded_weight (hfInt t ht) hk₀ (fun x hx => abs_laplaceDifference_le hs hx.le)
  have hkernel :
      |(∫ x in Ioi 0, k x * F i t x) - ∫ x in Ioi 0, k₀ x * F i t x| ≤
        A i t * Entrance.moment (F i) 0 t + B i t * Entrance.moment (F i) 1 t := by
    rw [← integral_sub hMk hMk₀, ← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    rw [Entrance.moment, Entrance.moment]
    simp only [pow_zero, one_mul, pow_one]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hF₀.const_mul _) (hF₁.const_mul _)]
    apply setIntegral_mono_on (hMk.sub hMk₀).norm ((hF₀.const_mul _).add (hF₁.const_mul _))
      measurableSet_Ioi
    intro x hx
    have hFpos : 0 ≤ F i t x := mul_nonneg (sq_nonneg _) (wPos_nonneg_of_hyp hh _ _ _)
    rw [Pi.sub_apply, Pi.add_apply, ← sub_mul, norm_mul]
    simp only [Real.norm_eq_abs, abs_of_nonneg hFpos]
    have hval : |k x - k₀ x| ≤ A i t + B i t * x := by
      dsimp [k, k₀, laplaceDifference, A, B]
      rw [sub_sub_sub_cancel_right]
      exact laplaceMeshKernel_error hβ hNi hs hx.le
    calc
      _ ≤ (A i t + B i t * x) * F i t x := mul_le_mul_of_nonneg_right hval hFpos
      _ = _ := by ring
  have hL :
      |(∫ x in Ioi 0, k₀ x * F i t x) - ∫ x in Ioi 0, k₀ x * f t x| ≤
        ∫ x in Ioi 0, |F i t x - f t x| := by
    rw [← integral_sub hMk₀ hfK₀, ← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    apply setIntegral_mono_on (hMk₀.sub hfK₀).norm (by
      simpa only [IntegrableOn, Real.norm_eq_abs, Pi.sub_apply] using (hF₀.sub (hfInt t ht)).norm) measurableSet_Ioi
    intro x hx
    rw [Pi.sub_apply, ← mul_sub, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_laplaceDifference_le hs hx.le)
  rw [dist_comm, Real.dist_eq, transform_eq_integral hs (hfInt t ht), rescaledH_integral_eq hh hNi hs hpi]
  change |Z i t * s + (∫ x in Ioi 0, k x * F i t x) -
    (s + ∫ x in Ioi 0, k₀ x * f t x)| < ε
  rw [add_sub_add_comm]
  refine (abs_add_le _ _).trans_lt ?_
  have hError := abs_sub_le (∫ x in Ioi 0, k x * F i t x)
    (∫ x in Ioi 0, k₀ x * F i t x) (∫ x in Ioi 0, k₀ x * f t x)
  have hei' := hei t ht
  have hLi' := hLi t ht
  have hZi' := hZi t ht
  rw [dist_comm, Real.dist_eq, sub_zero] at hei' hLi'
  rw [dist_comm, Real.dist_eq, mul_comm s] at hZi'
  have he₁ := (le_abs_self (A i t * Entrance.moment (F i) 0 t +
    B i t * Entrance.moment (F i) 1 t)).trans_lt hei'
  have he₂ := (le_abs_self (∫ x in Ioi 0, |F i t x - f t x|)).trans_lt hLi'
  have hsum : ε / 4 + (ε / 4 + ε / 4) ≤ ε := by linarith only [hε]
  exact (add_le_add_right (hError.trans (add_le_add hkernel hL)) _).trans_lt
    ((add_lt_add hZi' (add_lt_add he₁ he₂)).trans_le hsum)


private theorem transform_continuous_of_cubic_tail {T : ℝ} {f : ℝ → ℝ → ℝ}
    (hCont : ContinuousOn (Function.uncurry f) (Ioo 0 T ×ˢ Ici 0))
    (hNonneg : ∀ t ∈ Ioo 0 T, ∀ x ≥ 0, 0 ≤ f t x)
    (hInt : ∀ t ∈ Ioo 0 T, ∀ j ≤ 3, IntegrableOn (fun x => x ^ j * f t x) (Ioi 0))
    {ω : ℝ → ℝ} (hω : Tendsto ω atTop (𝓝 0)) (hω0 : ∀ q ≥ 1, 0 ≤ ω q)
    (hTail : ∀ t ∈ Ioo 0 T, ∀ q ≥ 1, (∫ x in Ioi (q * t), x ^ 3 * f t x) ≤ t ^ 2 * ω q)
    {s : ℝ} (hs : 0 ≤ s) :
    ContinuousOn (fun t => Entrance.transform f t s) (Ioo 0 T) := by
  let w := laplaceDifference s
  let G : ℝ → ℝ → ℝ := fun t x => w x * f t x
  have hw : Continuous w := by unfold w laplaceDifference; fun_prop
  have hG : ContinuousOn (Function.uncurry G) (Ioo 0 T ×ˢ Ici 0) :=
    (hw.comp continuous_snd).continuousOn.mul hCont
  have hGI (t : ℝ) (ht : t ∈ Ioo 0 T) : IntegrableOn (G t) (Ioi 0) :=
    integrableOn_bounded_weight (by
      simpa only [pow_zero, one_mul] using hInt t ht 0 (by decide)) hw.measurable
      (fun x hx => abs_laplaceDifference_le hs hx.le)
  suffices H : ContinuousOn (fun t => s + ∫ x in Ioi 0, G t x) (Ioo 0 T) by
    refine H.congr fun t ht => ?_
    exact transform_eq_integral hs (by simpa only [pow_zero, one_mul] using hInt t ht 0 (by decide))
  apply continuousOn_const.add
  intro t ht
  let a := t / 2
  let b := (t + T) / 2
  have ha : 0 < a := by dsimp [a]; linarith [ht.1]
  have hat : a < t := by dsimp [a]; linarith [ht.1]
  have htb : t < b := by dsimp [b]; linarith [ht.2]
  have hb : b < T := by dsimp [b]; linarith [ht.2]
  have hb0 : 0 < b := ht.1.trans htb
  have hsub : Icc a b ⊆ Ioo 0 T := fun _ hu => ⟨ha.trans_le hu.1, hu.2.trans_lt hb⟩
  have hdecay : Tendsto (fun R : ℝ => b ^ 2 * ω (R / b)) atTop (𝓝 0) := by
    have htω := hω.comp ((tendsto_div_const_atTop_of_pos hb0).mpr tendsto_id)
    simpa only [mul_zero, Function.comp_apply, id_eq] using (tendsto_const_nhds (x := b ^ 2)).mul htω
  have hlim : TendstoUniformlyOn (fun R : ℝ => fun u => ∫ x in Ioc 0 R, G u x)
      (fun u => ∫ x in Ioi 0, G u x) atTop (Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [eventually_ge_atTop (max 1 b), hdecay.eventually_lt_const hε]
      with R hR hsmall
    intro u hu
    have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
    have hR0 := zero_le_one.trans hR1
    rw [Real.dist_eq, weighted_integral_split hR0 (hGI u (hsub hu)), add_sub_cancel_left]
    apply lt_of_le_of_lt _ hsmall
    let q := R / b
    have hq : 1 ≤ q := (le_div_iff₀ hb0).mpr (by simpa using (le_max_right 1 b).trans hR)
    have hqR : q * u ≤ R := (mul_le_mul_of_nonneg_left hu.2 (zero_le_one.trans hq)).trans_eq
      (div_mul_cancel₀ _ hb0.ne')
    have hqu0 : 0 ≤ q * u := mul_nonneg (zero_le_one.trans hq) (ha.le.trans hu.1)
    have hCub := hInt u (hsub hu) 3 le_rfl
    calc
      _ ≤ ∫ x in Ioi R, ‖G u x‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioi R, x ^ 3 * f u x := by
        apply setIntegral_mono_on ((hGI u (hsub hu)).mono_set (Ioi_subset_Ioi hR0)).norm
          (hCub.mono_set (Ioi_subset_Ioi hR0)) measurableSet_Ioi
        intro x hx
        have hx0 := hR0.trans hx.le
        have hf0 := hNonneg u (hsub hu) x hx0
        dsimp [G]
        rw [abs_mul, abs_of_nonneg hf0]
        apply mul_le_mul_of_nonneg_right _ hf0
        exact (abs_laplaceDifference_le hs hx0).trans (one_le_pow₀ (hR1.trans hx.le))
      _ ≤ ∫ x in Ioi (q * u), x ^ 3 * f u x := by
        apply setIntegral_mono_set (hCub.mono_set (Ioi_subset_Ioi hqu0))
        · apply (ae_restrict_iff' measurableSet_Ioi).mpr
          exact Eventually.of_forall (fun x hx => by
            have hx0 := hqu0.trans hx.le
            exact mul_nonneg (pow_nonneg hx0 _) (hNonneg u (hsub hu) x hx0))
        · exact Filter.Eventually.of_forall (Ioi_subset_Ioi hqR)
      _ ≤ u ^ 2 * ω q := hTail u (hsub hu) q hq
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (ha.le.trans hu.1) hu.2 _) (hω0 q hq)
  have hlimc := hlim.continuousOn (Frequently.of_forall fun R =>
    (show ContinuousOn (fun u => ∫ x in Ioc 0 R, G u x) (Ioo 0 T) from by
      simpa only [pow_zero, one_mul] using continuousOn_truncated_moment (R := R) hG 0).mono hsub)
  exact (hlimc t ⟨hat.le, htb.le⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hat htb))


private theorem powerRemainder_converges {I : Set ℝ} (hI : IsCompact I)
    {G V : ℕ → ℝ → ℝ}
    (hG : TendstoUniformlyOn G (fun _ => 1) atTop I)
    (hV : TendstoUniformlyOn V (fun _ => 0) atTop I) (m : ℕ) :
    TendstoUniformlyOn (fun i t => powerRemainder m (G i t) (V i t))
      (fun _ => powerRemainder m 1 0) atTop I := by
  induction m with
  | zero =>
    simpa only [powerRemainder] using (tendsto_const_nhds (x := (0 : ℝ))).tendstoUniformlyOn_const I
  | succ j ih =>
    have H := uniform_mul_on_compact hI (uniform_add hG hV) ih continuousOn_const continuousOn_const
    have Hp := uniform_const_mul (j : ℝ) (uniform_pow_on_compact hI hG continuousOn_const (j - 1))
    simpa only [powerRemainder] using uniform_add H Hp

private theorem integrated_transform_system {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {T : ℝ} {N lam : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    (hp : ∀ᶠ i in atTop, criticalParameter m Y + lam i / N i ^ 2 ∈ Icc (0 : ℝ) 1)
    {f : ℝ → ℝ → ℝ} (hInt : ∀ t ∈ Ioo 0 T, IntegrableOn (f t) (Ioi 0))
    (hcont : ∀ j ≤ 3, ContinuousOn (Entrance.moment f j) (Ioo 0 T))
    (hconv : ∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∀ j ≤ 3, TendstoUniformlyOn
      (fun i => Entrance.moment (windowStep m Y (N i) (lam i)) j) (Entrance.moment f j) atTop (Icc a b))
    (hL1 : ∀ a b : ℝ, 0 < a → a ≤ b → b < T → TendstoUniformlyOn
      (fun i t => ∫ x in Ioi 0, |windowStep m Y (N i) (lam i) t x - f t x|)
      (fun _ => 0) atTop (Icc a b))
    (hzero : ∀ a b : ℝ, 0 < a → a ≤ b → b < T →
      TendstoUniformlyOn (fun i t => N i *
        (prob m Y (criticalParameter m Y + lam i / N i ^ 2) ⌊N i * t⌋₊ 0 - 1))
        (fun _ => 0) atTop (Icc a b))
    {s : ℝ} (hs : 0 ≤ s) (hHcont : ContinuousOn (fun t => Entrance.transform f t s) (Ioo 0 T)) :
    ∀ a ∈ Ioo 0 T, ∀ b ∈ Ioo 0 T, Entrance.transform f b s - Entrance.transform f a s =
      ∫ t in a..b, Entrance.mass f t * Entrance.transform f t s +
        Entrance.transform f t s ^ 2 / 2 - s ^ 2 / 2 := by
  let p := fun i => criticalParameter m Y + lam i / N i ^ 2
  let n := fun i t => ⌊N i * t⌋₊
  let G := fun i t => g m Y (p i) (n i t)
  let Z := fun i t => prob m Y (p i) (n i t) 0
  let A := fun i t => N i * (G i t ^ (m - 1) - 1)
  let H := fun i t => rescaledH m Y (p i) (n i t) (N i) s
  let H₀ := fun t => Entrance.transform f t s
  let S := Entrance.mass f
  let β : ℝ := (m : ℝ) - 1
  let b₀ := (β * (m : ℝ))⁻¹
  let r := fun i t => A i t * H i t +
    H i t ^ 2 * powerRemainder m (G i t) (H i t / (β * N i)) / (β * (m : ℝ)) -
    Z i t ^ m * s ^ 2 * powerRemainder m 1 (s / (β * N i)) / (β * (m : ℝ))
  have hS : ContinuousOn S (Ioo 0 T) := hcont 0 (by decide)
  have hSub (a b : ℝ) (ha : 0 < a) (hb : b < T) :
      Icc a b ⊆ Ioo 0 T := fun _ ht => ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  let hLim a b ha hab hb := rescaled_moments_converge hh hN hp isCompact_Icc
    (fun j hj => (hcont j hj).mono (hSub a b ha hb)) (hconv a b ha hab hb) (hzero a b ha hab hb)
  have hH (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < T) :
      TendstoUniformlyOn H H₀ atTop (Icc a b) :=
    rescaledH_converges hh hN hp isCompact_Icc hs (fun t ht => hInt t (hSub a b ha hb ht))
      (fun j hj => (hcont j (hj.trans (by decide))).mono (hSub a b ha hb))
      (fun j hj => hconv a b ha hab hb j (hj.trans (by decide))) (hL1 a b ha hab hb)
      (hLim a b ha hab hb).2.1
  have hb0 : b₀ * powerRemainder m 1 0 = 1 / 2 := by
    rw [powerRemainder_one_zero]
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hh.two_le
    dsimp [b₀, β]
    have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hm1]
  refine integrate_local_mesh_difference hN (u := H) (r := r) hH ?_ hHcont ?_ ?_ ?_ ?_
  · intro a b ha hab hb
    obtain ⟨hG, hZ, hA, _, _, _⟩ := hLim a b ha hab hb
    have hHc := hHcont.mono (hSub a b ha hb)
    have hHu := hH a b ha hab hb
    have hAH := uniform_mul_on_compact isCompact_Icc hA hHu (hS.mono (hSub a b ha hb)) hHc
    have hInv := (tendsto_inv_atTop_zero.comp hN).tendstoUniformlyOn_const (Icc a b)
    have hInvβ := uniform_const_mul β⁻¹ hInv
    simp only [mul_zero] at hInvβ
    have hSmall := uniform_mul_on_compact isCompact_Icc hHu hInvβ hHc continuousOn_const
    simp only [mul_zero] at hSmall
    have hV : TendstoUniformlyOn (fun i t => H i t / (β * N i)) (fun _ => 0) atTop (Icc a b) := by
      simpa only [div_eq_mul_inv, mul_inv, mul_assoc, Function.comp_apply] using hSmall
    have hP := powerRemainder_converges isCompact_Icc hG hV m
    have hSq := uniform_pow_on_compact isCompact_Icc hHu hHc 2
    have hQuad := uniform_mul_on_compact isCompact_Icc (uniform_const_mul b₀ hP) hSq
      continuousOn_const (hHc.pow 2)
    rw [hb0] at hQuad
    have hV₀ : TendstoUniformlyOn (fun i (_ : ℝ) => s / (β * N i)) (fun _ => 0) atTop (Icc a b) := by
      simpa only [div_eq_mul_inv, mul_inv, mul_zero, Function.comp_apply] using uniform_const_mul s hInvβ
    have hOne : TendstoUniformlyOn (fun (_ : ℕ) (_ : ℝ) => (1 : ℝ)) (fun _ => 1) atTop (Icc a b) :=
      tendsto_const_nhds.tendstoUniformlyOn_const _
    have hP₀ := powerRemainder_converges isCompact_Icc hOne hV₀ m
    have hP₀' := uniform_const_mul b₀ hP₀
    rw [hb0] at hP₀'
    have hZpow := uniform_pow_on_compact isCompact_Icc hZ continuousOn_const m
    have hForcing := uniform_mul_on_compact isCompact_Icc (uniform_const_mul (s ^ 2) hZpow)
      hP₀' (continuousOn_const.mul (continuousOn_const.pow _)) continuousOn_const
    refine ((uniform_sub (uniform_add hAH hQuad) hForcing).congr
      (.of_forall fun i t _ => ?_)).congr_right ?_
    · dsimp only [r, b₀]
      ring
    · intro t _
      simp only [one_pow, mul_one, div_eq_mul_inv]
      ring
  · exact ((hS.mul hHcont).add ((hHcont.pow 2).div_const 2)).sub continuousOn_const
  · intro i
    exact measurable_stepOnMesh (N i) (fun j => rescaledH m Y (p i) j (N i) s)
  · intro i
    exact measurable_stepOnMesh (N i) (fun j =>
      N i * (g m Y (p i) j ^ (m - 1) - 1) * rescaledH m Y (p i) j (N i) s +
      rescaledH m Y (p i) j (N i) s ^ 2 *
        powerRemainder m (g m Y (p i) j) (rescaledH m Y (p i) j (N i) s / (β * N i)) /
          (β * (m : ℝ)) -
      prob m Y (p i) j 0 ^ m * s ^ 2 * powerRemainder m 1 (s / (β * N i)) / (β * (m : ℝ)))
  · filter_upwards [hp, hN.eventually (eventually_gt_atTop (0 : ℝ))] with i hpi hNi
    intro t ht
    have hn : n i (t + 1 / N i) = n i t + 1 := floor_forward_mesh hNi ht.1.le
    simpa only [H, hn] using (rescaledH_increment hh hpi hNi hs (n i t)).symm


/-- Compactness, moment convergence, and the integrated continuum system. -/
theorem window_subseq_continuum {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    ∃ T > (0 : ℝ), ∃ ω : ℝ → ℝ, Tendsto ω atTop (𝓝 0) ∧ (∀ q ≥ 1, 0 ≤ ω q) ∧
      ∀ (N lam : ℕ → ℝ), Tendsto N atTop atTop → (∀ᶠ i in atTop, |lam i| ≤ Λ) →
      ∃ (σ : ℕ → ℕ) (f : ℝ → ℝ → ℝ), StrictMono σ ∧ EntranceContinuum T f ∧
        (∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ioo 0 T ×ˢ Ici 0 →
          TendstoUniformlyOn (fun i z => windowStep m Y (N (σ i)) (lam (σ i)) z.1 z.2)
            (Function.uncurry f) atTop K) ∧
        (∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∀ j ≤ 3,
          TendstoUniformlyOn
            (fun i => Entrance.moment (windowStep m Y (N (σ i)) (lam (σ i))) j)
            (Entrance.moment f j) atTop (Icc a b)) ∧
        (∀ t ∈ Ioo 0 T, ∀ q ≥ 1, (∫ x in Ioi (q * t), x ^ 3 * f t x) ≤ t ^ 2 * ω q) := by
  obtain ⟨T₁, hT₁, ω, hω, hω0, hSubseq⟩ := window_subseq_moments hh Λ hΛ
  obtain ⟨η, C, hη, hC, hUpper⟩ := upper hh
  obtain ⟨T₂, hT₂, hSafe⟩ := rescaled_window_on_tail hh hΛ hη
  let T := min T₁ T₂
  have hTo₁ : Ioo (0 : ℝ) T ⊆ Ioo 0 T₁ := Ioo_subset_Ioo_right (min_le_left _ _)
  have hTle : T ≤ T₂ := min_le_right _ _
  refine ⟨T, lt_min hT₁ hT₂, ω, hω, hω0, ?_⟩
  intro N lam hN hLam
  obtain ⟨σ, f, hσ, hCont, hNonneg, hConv, hIntegrable, hMomentCont, hMomentConv, hTail, hL1⟩ :=
    hSubseq N lam hN hLam
  have hNσ : Tendsto (N ∘ σ) atTop atTop := hN.comp hσ.tendsto_atTop
  have hLamσ := hσ.tendsto_atTop.eventually hLam
  have hSafeσ := hNσ.eventually hSafe
  have hParam : ∀ᶠ i in atTop,
      criticalParameter m Y + lam (σ i) / N (σ i) ^ 2 ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hSafeσ, hLamσ] with i hi hli
    exact (hi.2 _ hli).1
  have hLim (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < T) (j : ℕ) (hj : j ≤ 3) :=
    hMomentConv a b ha hab (hb.trans_le (min_le_left T₁ T₂)) j hj
  have hCmom j hj := (hMomentCont j hj).mono hTo₁
  have hZero (a b : ℝ) (ha : 0 < a) (_ : a ≤ b) (hb : b < T) :
      TendstoUniformlyOn (fun i t => N (σ i) *
        (prob m Y (criticalParameter m Y + lam (σ i) / N (σ i) ^ 2) ⌊N (σ i) * t⌋₊ 0 - 1))
        (fun _ => 0) atTop (Icc a b) := by
    apply scaled_survival_tendsto hNσ ha (zero_le_one.trans hC)
    filter_upwards [hSafeσ, hLamσ] with i hi hli
    intro t ht
    have hNi : 0 < N (σ i) := hi.1
    have hNt : 0 ≤ N (σ i) * t := mul_nonneg hNi.le (ha.le.trans ht.1)
    have ht₂ : t ≤ T₂ := ht.2.trans (hb.le.trans hTle)
    have hgen : (⌊N (σ i) * t⌋₊ : ℝ) ≤ N (σ i) * T₂ + 1 :=
      (Nat.floor_le hNt).trans ((mul_le_mul_of_nonneg_left ht₂ hNi.le).trans
        (le_add_of_nonneg_right zero_le_one))
    have hp := hi.2 _ hli
    exact (hUpper _ _ hp.1 (hp.2 _ hgen)).2
  have hSys := integrated_moment_system (T := T) hh hNσ hParam hCmom hLim hZero
  have hJoint : ContinuousOn (Function.uncurry f) (Ioo 0 T ×ˢ Ici 0) :=
    hCont.mono (prod_mono hTo₁ subset_rfl)
  have hNon (t : ℝ) (ht : t ∈ Ioo 0 T) := hNonneg t (hTo₁ ht)
  have hFint (t : ℝ) (ht : t ∈ Ioo 0 T) := hIntegrable t (hTo₁ ht)
  have hTail' (t : ℝ) (ht : t ∈ Ioo 0 T) := hTail t (hTo₁ ht)
  have hHc (s : ℝ) (hs : 0 ≤ s) :=
    transform_continuous_of_cubic_tail hJoint hNon hFint hω hω0 hTail' hs
  refine ⟨σ, f, hσ, ?_, fun K hK hKD =>
    hConv K hK (hKD.trans (prod_mono hTo₁ subset_rfl)), hLim, hTail'⟩
  refine ⟨lt_min hT₁ hT₂, hNon, hJoint, hFint, hCmom, hHc, hSys.1, hSys.2.1, hSys.2.2, ?_⟩
  intro s hs
  apply integrated_transform_system (T := T) hh hNσ hParam
    (fun t ht => by simpa only [pow_zero, one_mul] using hFint t ht 0 (by decide))
    hCmom hLim (fun a b ha hab hb => hL1 a b ha hab (hb.trans_le (min_le_left _ _))) hZero hs (hHc s hs)


private theorem normalized_cubic_tail_tendsto {T c : ℝ} {f : ℝ → ℝ → ℝ} {ω : ℝ → ℝ}
    (hT : 0 < T) (hc : 0 < c) (hω : Tendsto ω atTop (𝓝 0))
    (hω0 : ∀ q ≥ 1, 0 ≤ ω q)
    (hNonneg : ∀ t ∈ Ioo 0 T, ∀ x ≥ 0, 0 ≤ f t x)
    (hP : ∀ t ∈ Ioo 0 T, c * t ^ 2 ≤ Entrance.thirdMoment f t)
    (hTail : ∀ t ∈ Ioo 0 T, ∀ q ≥ 1, (∫ x in Ioi (q * t), x ^ 3 * f t x) ≤ t ^ 2 * ω q)
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun t => (∫ x in Ioi δ, x ^ 3 * f t x) / Entrance.thirdMoment f t)
      (𝓝[>] 0) (𝓝 0) := by
  have hArg : Tendsto (fun t => δ / t) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hδ
  have hlim : Tendsto (fun t => ω (δ / t) / c) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_div, Function.comp_apply] using (hω.comp hArg).div_const c
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min hT hδ)), hlim.eventually_lt_const hε]
    with t ht0 hsmall hε'
  have ht : t ∈ Ioo (0 : ℝ) T := ⟨ht0, hsmall.trans_le (min_le_left _ _)⟩
  have hq : 1 ≤ δ / t := (le_div_iff₀ ht.1).mpr (by simpa using hsmall.le.trans (min_le_right _ _))
  have hB := hTail t ht (δ / t) hq
  rw [div_mul_cancel₀ _ ht.1.ne'] at hB
  have hInt0 : 0 ≤ ∫ x in Ioi δ, x ^ 3 * f t x :=
    setIntegral_nonneg measurableSet_Ioi (fun x hx =>
      mul_nonneg (pow_nonneg (hδ.le.trans hx.le) _) (hNonneg t ht x (hδ.le.trans hx.le)))
  have hP0 := (mul_pos hc (sq_pos_of_pos ht.1)).trans_le (hP t ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hInt0 hP0.le)]
  refine (div_le_div_of_nonneg_right hB hP0.le).trans_lt ?_
  refine (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (hω0 _ hq))
    (mul_pos hc (sq_pos_of_pos ht.1)) (hP t ht)).trans_lt ?_
  have hcancel : t ^ 2 * ω (δ / t) / (c * t ^ 2) = ω (δ / t) / c := by
    field_simp [ht.1.ne']
  rwa [hcancel]


private theorem tiltedMoment_zero_eq_wPos {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    tiltedMoment m Y p n 0 = ∑' k, wPos m Y p n k := by
  have hs : Summable fun k : ℕ => wPos m Y p n (k + 1) := by
    simpa only [pow_zero, one_mul, wPos_of_ne_zero _ _ _ _ (Nat.succ_ne_zero _)] using
      summable_tiltedMoment hh hp.1 hp.2 (j := 0) (by decide) n
  rw [tsum_eq_zero_add' hs, wPos_zero, zero_add, tiltedMoment]
  apply tsum_congr
  intro k
  rw [pow_zero, one_mul, wPos_of_ne_zero _ _ _ _ (Nat.succ_ne_zero k)]

private theorem secondMoment_lower_of_mass_defect {f : ℝ → ℝ → ℝ} {t C : ℝ}
    (ht : 0 < t) (hC : 0 < C)
    (hI : ∀ j ≤ 3, IntegrableOn (fun x => x ^ j * f t x) (Ioi 0))
    (hNonneg : ∀ x ≥ 0, 0 ≤ f t x)
    (hMass : Entrance.mass f t ≤ C / t)
    (hDefect : |Entrance.defect f t| ≤ 1 / 2) :
    (4 * C)⁻¹ * t ≤ Entrance.secondMoment f t := by
  let z := t / (2 * C)
  have hz : 0 < z := div_pos ht (by positivity)
  have h₀ : IntegrableOn (f t) (Ioi 0) := by
    simpa only [pow_zero, one_mul] using hI 0 (by decide)
  have h₁ : IntegrableOn (fun x => x * f t x) (Ioi 0) := by
    simpa only [pow_one] using hI 1 (by decide)
  have h₂ := hI 2 (by decide)
  have hvar : 0 ≤ ∫ x in Ioi 0, x ^ 2 * f t x - (2 * z) * (x * f t x) + z ^ 2 * f t x := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro x hx
    have hsq : (x - z) ^ 2 * f t x =
        x ^ 2 * f t x - (2 * z) * (x * f t x) + z ^ 2 * f t x := by ring
    rw [← hsq]
    exact mul_nonneg (sq_nonneg _) (hNonneg x hx.le)
  have hsum := integral_add (h₂.sub (h₁.const_mul (2 * z))) (h₀.const_mul (z ^ 2))
  have hdiff := integral_sub h₂ (h₁.const_mul (2 * z))
  simp only [Pi.sub_apply] at hsum hdiff
  rw [hsum, hdiff, integral_const_mul, integral_const_mul] at hvar
  have hM1 : (1 / 2 : ℝ) ≤ ∫ x in Ioi 0, x * f t x := by
    have H := (abs_le.mp hDefect).1
    unfold Entrance.defect Entrance.moment at H
    simp only [pow_one] at H
    linarith
  have hB₀ : z ^ 2 * (∫ x in Ioi 0, f t x) ≤ z / 2 := by
    have hMass' : (∫ x in Ioi 0, f t x) ≤ C / t := by
      simpa only [Entrance.mass, Entrance.moment, pow_zero, one_mul] using hMass
    refine (mul_le_mul_of_nonneg_left hMass' (sq_nonneg _)).trans_eq ?_
    dsimp [z]
    field_simp [ht.ne', hC.ne']
  have hB₁ := mul_le_mul_of_nonneg_left hM1 (by positivity : 0 ≤ 2 * z)
  have hzEq : (4 * C)⁻¹ * t = z / 2 := by
    dsimp [z]
    field_simp [hC.ne']
    norm_num
  rw [hzEq]
  unfold Entrance.secondMoment Entrance.moment
  linarith

private theorem rescaled_window_error {N lam Λ t : ℝ}
    (hN : 0 < N) (hLam : |lam| ≤ Λ) (ht : 0 < t) :
    let x := (⌊N * t⌋₊ + 1 : ℝ) / N
    t ≤ x ∧ x ≤ t + 1 / N ∧ |lam / N ^ 2| * (⌊N * t⌋₊ + 1 : ℝ) ^ 2 ≤ Λ * (t + 1 / N) ^ 2 := by
  let x := (⌊N * t⌋₊ + 1 : ℝ) / N
  have hx0 : t ≤ x := by
    exact (le_div_iff₀ hN).mpr (by simpa only [mul_comm N] using (Nat.lt_floor_add_one (N * t)).le)
  have hx1 : x ≤ t + 1 / N := by
    rw [show x = (⌊N * t⌋₊ : ℝ) / N + 1 / N by unfold x; rw [add_div]]
    apply add_le_add_left
    exact (div_le_iff₀ hN).mpr (by simpa only [mul_comm N] using Nat.floor_le (mul_nonneg hN.le ht.le))
  refine ⟨hx0, hx1, ?_⟩
  rw [abs_div, abs_of_nonneg (sq_nonneg N)]
  calc
    _ = |lam| * x ^ 2 := by dsimp [x]; rw [div_pow]; ring
    _ ≤ Λ * (t + 1 / N) ^ 2 :=
      mul_le_mul hLam (pow_le_pow_left₀ (ht.le.trans hx0) hx1 _) (sq_nonneg _) ((abs_nonneg _).trans hLam)


private noncomputable def expCubicRemainder (s x : ℝ) : ℝ :=
  laplaceDifference s x + s * x - (s ^ 2 / 2) * x ^ 2 + (s ^ 3 / 6) * x ^ 3

private theorem expCubicRemainder_local {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ x ∈ Icc 0 δ, |expCubicRemainder s x| ≤ ε * x ^ 3 := by
  have hTaylor := Asymptotics.isLittleO_iff.mp (Real.exp_sub_sum_range_succ_isLittleO_pow 3)
    (c := ε / s ^ 3) (by positivity)
  have hLinear : Tendsto (fun x : ℝ => -s * x) (𝓝 0) (𝓝 0) := by
    have H : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) := tendsto_id
    simpa only [mul_zero] using (tendsto_const_nhds (x := -s)).mul H
  obtain ⟨r, hr, hnear⟩ := Metric.mem_nhds_iff.mp (hLinear.eventually hTaylor)
  refine ⟨r / 2, by positivity, ?_⟩
  intro x hx
  have hball : x ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    linarith [hx.2]
  have H := hnear hball
  have hpoly : Real.exp (-s * x) - (∑ i ∈ Finset.range (3 + 1), (-s * x) ^ i / (i.factorial : ℝ)) =
      expCubicRemainder s x := by
    norm_num [Finset.sum_range_succ, Nat.factorial, expCubicRemainder, laplaceDifference]
    ring
  change ‖Real.exp (-s * x) - (∑ i ∈ Finset.range (3 + 1),
    (-s * x) ^ i / (i.factorial : ℝ))‖ ≤ (ε / s ^ 3) * ‖(-s * x) ^ (3 : ℕ)‖ at H
  rw [hpoly, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_mul, abs_neg, abs_of_nonneg hs.le,
    abs_of_nonneg hx.1, mul_pow] at H
  calc
    _ ≤ ε / s ^ 3 * (s ^ 3 * x ^ 3) := H
    _ = _ := by field_simp [hs.ne']

private theorem expCubicRemainder_global {s : ℝ} (hs : 0 < s) :
    ∃ B > (0 : ℝ), ∀ x ≥ 0, |expCubicRemainder s x| ≤ B * x ^ 3 := by
  obtain ⟨δ, hδ, hlocal⟩ := expCubicRemainder_local hs zero_lt_one
  let M := δ⁻¹
  let B := 1 + M ^ 3 + s * M ^ 2 + s ^ 2 / 2 * M + s ^ 3 / 6
  have hM : 0 ≤ M := inv_nonneg.mpr hδ.le
  have hB : 1 ≤ B := by
    have hpos : 0 ≤ M ^ 3 + s * M ^ 2 + s ^ 2 / 2 * M + s ^ 3 / 6 := by positivity
    dsimp [B]
    linarith
  refine ⟨B, zero_lt_one.trans_le hB, ?_⟩
  intro x hx
  by_cases hxδ : x ≤ δ
  · exact (hlocal x ⟨hx, hxδ⟩).trans (mul_le_mul_of_nonneg_right hB (pow_nonneg hx _))
  have hxM : 1 ≤ M * x := by
    dsimp [M]
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hδ).mpr (by simpa only [one_mul] using le_of_lt (lt_of_not_ge hxδ))
  have h0 : 1 ≤ M ^ 3 * x ^ 3 := by
    rw [← mul_pow]
    exact one_le_pow₀ hxM
  have h1 : x ≤ M ^ 2 * x ^ 3 := by
    have H := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) hxM) hx
    convert H using 1 <;> ring
  have h2 : x ^ 2 ≤ M * x ^ 3 := by
    have H := mul_le_mul_of_nonneg_right hxM (sq_nonneg x)
    convert H using 1 <;> ring
  have hpos : 0 ≤ s * x := mul_nonneg hs.le hx
  have hpos₂ : 0 ≤ s ^ 2 / 2 * x ^ 2 := by positivity
  have hpos₃ : 0 ≤ s ^ 3 / 6 * x ^ 3 := by positivity
  calc
    _ ≤ ((|laplaceDifference s x| + |s * x|) + |s ^ 2 / 2 * x ^ 2|) + |s ^ 3 / 6 * x ^ 3| := by
      unfold expCubicRemainder
      exact (abs_add_le _ _).trans (add_le_add
        ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ 1 + s * x + s ^ 2 / 2 * x ^ 2 + s ^ 3 / 6 * x ^ 3 := by
      rw [abs_of_nonneg hpos, abs_of_nonneg hpos₂, abs_of_nonneg hpos₃]
      linarith [abs_laplaceDifference_le hs.le hx]
    _ ≤ M ^ 3 * x ^ 3 + s * (M ^ 2 * x ^ 3) +
        s ^ 2 / 2 * (M * x ^ 3) + s ^ 3 / 6 * x ^ 3 :=
      add_le_add (add_le_add (add_le_add h0 (mul_le_mul_of_nonneg_left h1 hs.le))
        (mul_le_mul_of_nonneg_left h2 (show 0 ≤ s ^ 2 / 2 by positivity))) le_rfl
    _ ≤ B * x ^ 3 := by
      dsimp [B]
      nlinarith only [pow_nonneg hx 3]

private theorem transform_expansion_of_cubic_concentration {T : ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hC : EntranceContinuum T f)
    (hP : ∀ t ∈ Ioo 0 T, 0 < Entrance.thirdMoment f t)
    (hTail : ∀ δ > 0,
      Tendsto (fun t => (∫ x in Ioi δ, x ^ 3 * f t x) / Entrance.thirdMoment f t) (𝓝[>] 0) (𝓝 0))
    {s : ℝ} (hs : 0 < s) :
    (fun t => Entrance.transform f t s -
      (-s * Entrance.defect f t + s ^ 2 / 2 * Entrance.secondMoment f t -
        s ^ 3 / 6 * Entrance.thirdMoment f t)) =o[𝓝[>] 0] Entrance.thirdMoment f := by
  obtain ⟨B, hB, hcoeff⟩ := expCubicRemainder_global hs
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hlocal⟩ := expCubicRemainder_local hs (half_pos hε)
  have hεB : 0 < ε / (2 * B) := by positivity
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT),
    (hTail δ hδ).eventually_lt_const hεB] with t ht0 htT hratio
  have ht : t ∈ Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hPos := hP t ht
  have h₀ : IntegrableOn (f t) (Ioi 0) := by
    simpa only [pow_zero, one_mul] using hC.integrableOn_moment t ht 0 (by decide)
  have h₁ : IntegrableOn (fun x => x * f t x) (Ioi 0) := by
    simpa only [pow_one] using hC.integrableOn_moment t ht 1 (by decide)
  have h₂ := hC.integrableOn_moment t ht 2 (by decide)
  have h₃ := hC.integrableOn_moment t ht 3 le_rfl
  let R := fun x => expCubicRemainder s x * f t x
  have hLap := integrableOn_bounded_weight h₀ (w := laplaceDifference s)
    (by unfold laplaceDifference; fun_prop) (fun x hx => abs_laplaceDifference_le hs.le hx.le)
  have hMono : IntegrableOn R (Ioi 0) := by
    have H := ((hLap.add (h₁.const_mul s)).sub (h₂.const_mul (s ^ 2 / 2))).add
      (h₃.const_mul (s ^ 3 / 6))
    apply H.congr_fun ?_ measurableSet_Ioi
    intro x _
    dsimp [R, expCubicRemainder]
    ring
  have hIntEq : (∫ x in Ioi 0, R x) = Entrance.transform f t s -
      (-s * Entrance.defect f t + s ^ 2 / 2 * Entrance.secondMoment f t -
        s ^ 3 / 6 * Entrance.thirdMoment f t) := by
    rw [transform_eq_integral hs.le h₀]
    unfold Entrance.defect Entrance.secondMoment Entrance.thirdMoment Entrance.moment
    simp only [pow_one]
    have hpoint : R = fun x =>
        laplaceDifference s x * f t x + s * (x * f t x) -
          (s ^ 2 / 2) * (x ^ 2 * f t x) + (s ^ 3 / 6) * (x ^ 3 * f t x) := by
      funext x
      dsimp [R, expCubicRemainder]
      ring
    have hsum := integral_add ((hLap.add (h₁.const_mul s)).sub (h₂.const_mul (s ^ 2 / 2)))
      (h₃.const_mul (s ^ 3 / 6))
    have hdiff := integral_sub (hLap.add (h₁.const_mul s)) (h₂.const_mul (s ^ 2 / 2))
    simp only [Pi.add_apply, Pi.sub_apply] at hsum hdiff
    rw [hpoint, hsum, hdiff, integral_add hLap (h₁.const_mul s),
      integral_const_mul, integral_const_mul, integral_const_mul]
    ring
  have hpart {A : Set ℝ} (hA : MeasurableSet A) (hApos : A ⊆ Ioi (0 : ℝ)) (E : ℝ)
      (hE : ∀ x ∈ A, |expCubicRemainder s x| ≤ E * x ^ 3) :
      |∫ x in A, R x| ≤ E * (∫ x in A, x ^ 3 * f t x) := by
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    apply (norm_integral_le_integral_norm _).trans
    apply setIntegral_mono_on (hMono.mono_set hApos).norm ((h₃.mono_set hApos).const_mul E) hA
    intro x hx
    have hx0 : 0 ≤ x := (hApos hx).le
    have hf0 := hC.nonneg t ht x hx0
    change |expCubicRemainder s x * f t x| ≤ E * (x ^ 3 * f t x)
    rw [abs_mul, abs_of_nonneg hf0]
    exact (mul_le_mul_of_nonneg_right (hE x hx) hf0).trans_eq (by ring)
  rw [← hIntEq, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hPos,
    weighted_integral_split hδ.le hMono]
  have h0 := hpart measurableSet_Ioc Ioc_subset_Ioi_self (ε / 2)
    (fun x hx => hlocal x ⟨hx.1.le, hx.2⟩)
  have h1 := hpart measurableSet_Ioi (Ioi_subset_Ioi hδ.le) B (fun x hx => hcoeff x (hδ.le.trans hx.le))
  have hcub0 : 0 ≤ ∫ x in Ioi δ, x ^ 3 * f t x :=
    setIntegral_nonneg measurableSet_Ioi (fun x hx =>
      mul_nonneg (pow_nonneg (hδ.le.trans hx.le) _) (hC.nonneg t ht x (hδ.le.trans hx.le)))
  have hcubS : (∫ x in Ioc 0 δ, x ^ 3 * f t x) ≤ Entrance.thirdMoment f t := by
    rw [Entrance.thirdMoment, Entrance.moment, weighted_integral_split hδ.le h₃]
    exact le_add_of_nonneg_right hcub0
  have htail : B * (∫ x in Ioi δ, x ^ 3 * f t x) ≤ (ε / 2) * Entrance.thirdMoment f t := by
    have h := (div_lt_iff₀ hPos).mp hratio
    refine le_of_lt ((mul_lt_mul_of_pos_left h hB).trans_eq ?_)
    field_simp [hB.ne']
  calc
    _ ≤ |∫ x in Ioc 0 δ, R x| + |∫ x in Ioi δ, R x| := abs_add_le _ _
    _ ≤ (ε / 2) * Entrance.thirdMoment f t + (ε / 2) * Entrance.thirdMoment f t :=
      add_le_add (h0.trans (mul_le_mul_of_nonneg_left hcubS (half_pos hε).le)) (h1.trans htail)
    _ = _ := by ring

set_option maxHeartbeats 1200000 in

/-- The manuscript's compactness lemma, with the constants fixed before the sequence
and with the entrance data in the normalization used by entrance_profile_eq. -/
theorem compact {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    ∃ T₀ cₑ Cₑ : ℝ, 0 < T₀ ∧ 0 < cₑ ∧ cₑ ≤ 1 ∧ 1 ≤ Cₑ ∧
      ∀ (N lamSeq : ℕ → ℝ) (lam : ℝ), Tendsto N atTop atTop →
        Tendsto lamSeq atTop (𝓝 lam) → (∀ᶠ i in atTop, |lamSeq i| ≤ Λ) →
        ∃ (σ : ℕ → ℕ) (f : ℝ → ℝ → ℝ), StrictMono σ ∧
          EntranceLimitData T₀ cₑ Cₑ (2 * (kappa m Y ^ 2 * lam) / 3) f ∧
          (∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ Ioo 0 T₀ ×ˢ Ici 0 →
            TendstoUniformlyOn
              (fun i z => windowStep m Y (N (σ i)) (lamSeq (σ i)) z.1 z.2)
              (Function.uncurry f) atTop K) ∧
          (∀ a b : ℝ, 0 < a → a ≤ b → b < T₀ → ∀ j ≤ 3,
            TendstoUniformlyOn
              (fun i => Entrance.moment (windowStep m Y (N (σ i)) (lamSeq (σ i))) j)
              (Entrance.moment f j) atTop (Icc a b)) := by
  obtain ⟨T₁, hT₁, ω, hω, hω0, hSubseq⟩ := window_subseq_continuum hh Λ hΛ
  obtain ⟨η₁, C, hη₁, hC, hMatch⟩ := matching hh
  obtain ⟨η₂, U, hη₂, hU, hUpper⟩ := upper hh
  let pc := criticalParameter m Y
  let Pc := cubicConstant m Y
  have hpc : 0 < pc := criticalParameter_pos hh
  have hPc : 0 < Pc := cubicConstant_pos hh
  have hC0 := zero_lt_one.trans_le hC
  let η := min η₁ (min η₂ (min (1 / (2 * C)) (Pc / (2 * C))))
  have hη : 0 < η := lt_min hη₁ (lt_min hη₂ (lt_min (by positivity) (by positivity)))
  have hηm : η ≤ η₁ := min_le_left _ _
  have hηu : η ≤ η₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hηd : η ≤ 1 / (2 * C) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨T₂, hT₂, hSafe⟩ := rescaled_window_on_tail hh hΛ hη
  let T := min T₁ T₂
  let cₑ := (4 * C)⁻¹
  let Cₑ := max C (C * Λ)
  have hT : 0 < T := lt_min hT₁ hT₂
  have hcₑ : 0 < cₑ := by unfold cₑ; positivity
  have hcC : cₑ ≤ C⁻¹ := inv_anti₀ hC0 (by linarith)
  have hCinv : C⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC
  have hCe : 1 ≤ Cₑ := hC.trans (le_max_left _ _)
  have hTo₁ : Ioo (0 : ℝ) T ⊆ Ioo 0 T₁ := Ioo_subset_Ioo_right (min_le_left _ _)
  have hTle : T ≤ T₂ := min_le_right _ _
  refine ⟨T, cₑ, Cₑ, hT, hcₑ, hcC.trans hCinv, hCe, ?_⟩
  intro N lamSeq lam hN hLam hLamBound
  obtain ⟨σ, f, hσ, hF, hConv, hMomentConv, hTail⟩ := hSubseq N lamSeq hN hLamBound
  let L := N ∘ σ
  let ℓ := lamSeq ∘ σ
  let p := fun i => pc + ℓ i / L i ^ 2
  let n := fun i t => ⌊L i * t⌋₊
  have hL : Tendsto L atTop atTop := hN.comp hσ.tendsto_atTop
  have hℓ : Tendsto ℓ atTop (𝓝 lam) := hLam.comp hσ.tendsto_atTop
  have hSafeL := hL.eventually hSafe
  have hℓB := hσ.tendsto_atTop.eventually hLamBound
  have hPvalid : ∀ᶠ i in atTop, p i ∈ Icc 0 1 := by
    filter_upwards [hSafeL, hℓB] with i hi hli
    exact (hi.2 _ hli).1
  have hWindow : ∀ᶠ i in atTop, ∀ t ∈ Ioo 0 T,
      |p i - pc| * (n i t + 1 : ℝ) ^ 2 ≤ η := by
    filter_upwards [hSafeL, hℓB] with i hi hli
    intro t ht
    have hg : (n i t : ℝ) ≤ L i * T₂ + 1 := (Nat.floor_le (mul_nonneg hi.1.le ht.1.le)).trans
      ((mul_le_mul_of_nonneg_left (ht.2.le.trans hTle) hi.1.le).trans (le_add_of_nonneg_right zero_le_one))
    exact (hi.2 _ hli).2 _ hg
  let hMom (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < T) (j : ℕ) (hj : j ≤ 3) :=
    hMomentConv a b ha hab (hb.trans_le (min_le_left T₁ T₂)) j hj
  have hZero (a b : ℝ) (ha : 0 < a) (_ : a ≤ b) (hb : b < T) :
      TendstoUniformlyOn (fun i t => L i * (prob m Y (p i) (n i t) 0 - 1))
        (fun _ => 0) atTop (Icc a b) := by
    apply scaled_survival_tendsto hL ha (zero_le_one.trans hU)
    filter_upwards [hWindow, hPvalid] with i hi hp
    intro t ht
    exact (hUpper (p i) (n i t) hp
      ((hi t ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩).trans hηu)).2
  let S := Entrance.mass f
  let D := Entrance.defect f
  let Q := Entrance.secondMoment f
  let R := Entrance.thirdMoment f
  have hBounds (t : ℝ) (ht : t ∈ Ioo 0 T) :
      S t ≤ C / t ∧ |D t| ≤ C * Λ * t ^ 2 ∧ |D t| ≤ 1 / 2 ∧ Q t ≤ C * t ∧
      C⁻¹ * t ^ 2 ≤ R t ∧ R t ≤ C * t ^ 2 ∧
      |Pc * D t - (lam / pc) * R t| ≤ (C * Λ * t ^ 2) ^ 2 := by
    let A := fun i => d m Y (p i) (n i t)
    let B := fun i => K m Y (p i) (n i t) / L i
    let E := fun i => P m Y (p i) (n i t) / L i ^ 2
    let M := fun i => Entrance.moment (windowStep m Y (L i) (ℓ i)) 0 t
    let τ := fun i => t + 1 / L i
    have htc : t ∈ Icc t t := ⟨le_rfl, le_rfl⟩
    have hDt := rescaled_moments_converge hh hL hPvalid (isCompact_Icc (a := t) (b := t))
      (fun j hj => (hF.continuousOn_moment j hj).mono (fun _ hu =>
        hTo₁ ⟨ht.1.trans_le hu.1, hu.2.trans_lt ht.2⟩))
      (hMom t t ht.1 le_rfl ht.2) (hZero t t ht.1 le_rfl ht.2)
    have hA : Tendsto A atTop (𝓝 (D t)) := hDt.2.2.2.1.tendsto_at htc
    have hB : Tendsto B atTop (𝓝 (Q t)) := hDt.2.2.2.2.1.tendsto_at htc
    have hE : Tendsto E atTop (𝓝 (R t)) := hDt.2.2.2.2.2.tendsto_at htc
    have hM : Tendsto M atTop (𝓝 (S t)) := (hMom t t ht.1 le_rfl ht.2 0 (by decide)).tendsto_at htc
    have hτ : Tendsto τ atTop (𝓝 t) := by
      simpa only [τ, one_div, Function.comp_apply, add_zero] using
        (tendsto_const_nhds (x := t)).add (tendsto_inv_atTop_zero.comp hL)
    have hEst : ∀ᶠ i in atTop,
        M i ≤ C / t ∧ |A i| ≤ C * Λ * (τ i) ^ 2 ∧ |A i| ≤ 1 / 2 ∧
        B i ≤ C * τ i ∧ C⁻¹ * t ^ 2 ≤ E i ∧ E i ≤ C * (τ i) ^ 2 ∧
        |Pc * A i - (ℓ i / pc) * E i| ≤ (C * Λ * (τ i) ^ 2) ^ 2 := by
      filter_upwards [hSafeL, hℓB, hPvalid, hWindow] with i hi hli hpi hwi
      have hLi := hi.1
      have hwin := hwi t ht
      let k := n i t
      let x := (k + 1 : ℝ) / L i
      have hdx : p i - pc = ℓ i / L i ^ 2 := by unfold p; ring
      obtain ⟨h₁, h₂, h₃⟩ := rescaled_window_error hLi hli ht.1
      have hx : 0 < x := ht.1.trans_le h₁
      obtain ⟨_, _, hρ, _, hK, hPlo, hPhi, hd, hW, _⟩ :=
        hMatch (p i) k hpi (hwin.trans hηm)
      have hscale : C * |p i - pc| * (k + 1 : ℝ) ^ 2 ≤ C * Λ * (τ i) ^ 2 := by
        rw [hdx, mul_assoc]
        exact (mul_le_mul_of_nonneg_left h₃ hC0.le).trans_eq (by ring)
      have hd' := hd.trans hscale
      have hxℝ : 0 < (k + 1 : ℝ) := by positivity
      refine ⟨?_, hd', ?_, ?_, ?_, ?_, ?_⟩
      · rw [show M i = L i * tiltedMoment m Y (p i) k 0 from
          (windowStep_moments_of_tiltedMoment hh hLi hpi t).1,
          tiltedMoment_zero_eq_wPos hh hpi]
        calc
          _ ≤ L i * (C / (k + 1 : ℝ)) := mul_le_mul_of_nonneg_left hW hLi.le
          _ = C / x := by dsimp [x]; field_simp
          _ ≤ _ := div_le_div_of_nonneg_left hC0.le ht.1 h₁
      · calc
          _ ≤ C * η := by
            rw [mul_assoc] at hd
            exact hd.trans (mul_le_mul_of_nonneg_left hwin hC0.le)
          _ ≤ C * (1 / (2 * C)) := mul_le_mul_of_nonneg_left hηd hC0.le
          _ = _ := by field_simp
      · calc
          _ ≤ C * (k + 1 : ℝ) / L i := div_le_div_of_nonneg_right hK hLi.le
          _ = C * x := by unfold x; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h₂ hC0.le
      · calc
          _ ≤ C⁻¹ * x ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le h₁ _) (inv_nonneg.mpr hC0.le)
          _ = (C⁻¹ * (k + 1 : ℝ) ^ 2) / L i ^ 2 := by unfold x; rw [div_pow]; ring
          _ ≤ _ := div_le_div_of_nonneg_right hPlo (sq_nonneg _)
      · calc
          _ ≤ (C * (k + 1 : ℝ) ^ 2) / L i ^ 2 := div_le_div_of_nonneg_right hPhi (sq_nonneg _)
          _ = C * x ^ 2 := by unfold x; rw [div_pow]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le h₂ _) hC0.le
      · let ρ := P m Y (p i) k / tiltedPi m Y (p i) k
        have hPi := tiltedPi_pos_of_standing hh hpi.1 hpi.2 k
        have hid : ρ * A i = (ℓ i / pc) * E i := by
          change P m Y (p i) k / tiltedPi m Y (p i) k * d m Y (p i) k =
            (ℓ i / pc) * (P m Y (p i) k / L i ^ 2)
          rw [d_eq_criticalParameter_mul_tiltedPi hh hpi.1 hpi.2, hdx]
          change P m Y (p i) k / tiltedPi m Y (p i) k *
            ((ℓ i / L i ^ 2 * tiltedPi m Y (p i) k) / pc) =
            (ℓ i / pc) * (P m Y (p i) k / L i ^ 2)
          field_simp [hPi.ne', hpc.ne', hLi.ne']
        rw [← hid, ← sub_mul, abs_mul, abs_sub_comm Pc]
        exact (mul_le_mul (hρ.trans hscale) hd' (abs_nonneg _) (by positivity)).trans_eq (by ring)
    refine ⟨le_of_tendsto hM (hEst.mono fun _ hi => hi.1), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact le_of_tendsto_of_tendsto hA.abs (tendsto_const_nhds.mul (hτ.pow 2))
        (hEst.mono fun _ hi => hi.2.1)
    · exact le_of_tendsto hA.abs (hEst.mono fun _ hi => hi.2.2.1)
    · exact le_of_tendsto_of_tendsto hB (tendsto_const_nhds.mul hτ) (hEst.mono fun _ hi => hi.2.2.2.1)
    · exact ge_of_tendsto hE (hEst.mono fun _ hi => hi.2.2.2.2.1)
    · exact le_of_tendsto_of_tendsto hE (tendsto_const_nhds.mul (hτ.pow 2)) (hEst.mono fun _ hi => hi.2.2.2.2.2.1)
    · exact le_of_tendsto_of_tendsto
        ((tendsto_const_nhds.mul hA).sub ((hℓ.div_const pc).mul hE)).abs
        ((tendsto_const_nhds.mul (hτ.pow 2)).pow 2) (hEst.mono fun _ hi => hi.2.2.2.2.2.2)
  have hRlo (t : ℝ) (ht : t ∈ Ioo 0 T) : cₑ * t ^ 2 ≤ R t :=
    (mul_le_mul_of_nonneg_right hcC (sq_nonneg _)).trans (hBounds t ht).2.2.2.2.1
  have hRpos (t : ℝ) (ht : t ∈ Ioo 0 T) : 0 < R t :=
    (mul_pos hcₑ (sq_pos_of_pos ht.1)).trans_le (hRlo t ht)
  have hTail' (t : ℝ) (ht : t ∈ Ioo 0 T) := hTail t (hTo₁ ht)
  have hConc := normalized_cubic_tail_tendsto hT hcₑ hω hω0
    (fun t ht => hF.nonneg t (hTo₁ ht)) hRlo hTail'
  have hRatio : Tendsto (fun t => D t / R t) (𝓝[>] 0) (𝓝 (entranceRatio m Y lam)) := by
    let J := (C * Λ) ^ 2 / (Pc * cₑ)
    have hSmall : Tendsto (fun t : ℝ => J * t ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => J * t ^ 2) := by fun_prop
      have hlim : Tendsto (fun t : ℝ => J * t ^ 2) (𝓝[>] 0) (𝓝 (J * (0 : ℝ) ^ 2)) :=
        (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using hlim
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT), hSmall.eventually_lt_const hε]
      with t ht0 htT hsmall
    have ht : t ∈ Ioo (0 : ℝ) T := ⟨ht0, htT⟩
    have hp0 := hRpos t ht
    have hEq : D t / R t - entranceRatio m Y lam =
        (Pc * D t - (lam / pc) * R t) / (Pc * R t) := by
      unfold entranceRatio
      change D t / R t - lam / (pc * Pc) = _
      field_simp [hp0.ne', hpc.ne', hPc.ne']
    rw [Real.dist_eq, hEq, abs_div, abs_of_pos (mul_pos hPc hp0)]
    refine ((div_le_div_of_nonneg_right (hBounds t ht).2.2.2.2.2.2 (mul_nonneg hPc.le hp0.le)).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hPc (mul_pos hcₑ (sq_pos_of_pos ht0)))
        (mul_le_mul_of_nonneg_left (hRlo t ht) hPc.le))).trans_lt ?_
    have hcalc : (C * Λ * t ^ 2) ^ 2 / (Pc * (cₑ * t ^ 2)) = J * t ^ 2 := by
      dsimp [J]
      field_simp [hPc.ne', hcₑ.ne', ht0.ne']
    rwa [hcalc]
  refine ⟨σ, f, hσ, ?_, fun K hK hKD =>
    hConv K hK (hKD.trans (prod_mono hTo₁ subset_rfl)), hMom⟩
  rw [← entranceRatio_eq m Y lam (mul_nonneg hpc.le hPc.le)]
  let hF' : EntranceContinuum T f :=
    ⟨hT, fun t ht => hF.nonneg t (hTo₁ ht), hF.continuousOn.mono (prod_mono hTo₁ subset_rfl),
      fun t ht => hF.integrableOn_moment t (hTo₁ ht),
      fun j hj => (hF.continuousOn_moment j hj).mono hTo₁,
      fun s hs => (hF.continuousOn_transform s hs).mono hTo₁,
      fun a ha b hb => hF.defect_eq a (hTo₁ ha) b (hTo₁ hb),
      fun a ha b hb => hF.secondMoment_eq a (hTo₁ ha) b (hTo₁ hb),
      fun a ha b hb => hF.thirdMoment_eq a (hTo₁ ha) b (hTo₁ hb),
      fun s hs a ha b hb => hF.transform_eq s hs a (hTo₁ ha) b (hTo₁ hb)⟩
  exact
    { toEntranceContinuum := hF'
      cₑ_pos := hcₑ
      cₑ_le_one := hcC.trans hCinv
      one_le_Cₑ := hCe
      mass_le := fun t ht => (hBounds t ht).1.trans (div_le_div_of_nonneg_right (le_max_left _ _) ht.1.le)
      abs_defect_le := fun t ht => (hBounds t ht).2.1.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
      secondMoment_mem := fun t ht => ⟨
        secondMoment_lower_of_mass_defect ht.1 hC0
          (hF'.integrableOn_moment t ht) (hF'.nonneg t ht) (hBounds t ht).1 (hBounds t ht).2.2.1,
        (hBounds t ht).2.2.2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.1.le)⟩
      thirdMoment_mem := fun t ht => ⟨hRlo t ht,
        (hBounds t ht).2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩
      tendsto_defect_div_thirdMoment := hRatio
      tendsto_tail := hConc
      transform_expansion := fun _ hs =>
        transform_expansion_of_cubic_concentration hT hF' hRpos hConc hs }


end DerridaRetaux
