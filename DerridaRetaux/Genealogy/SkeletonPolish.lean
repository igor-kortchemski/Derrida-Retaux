module

public import DerridaRetaux.Genealogy.SkeletonTopology
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Algebra.Order.Floor

/-! # Finite-event comparison and topology of finite skeletons -/

@[expose] public section
noncomputable section

open Filter Set Topology MeasureTheory TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction

namespace DerridaRetaux.Genealogy

/-! ## Time alignment and population comparison -/

private theorem affine_interval {a b c d δ : ℝ} (hab : a < b) (hcd : c < d)
    (ha : |c - a| ≤ δ) (hb : |d - b| ≤ δ) :
    ∃ f : ℝ → ℝ, StrictMonoOn f (Icc a b) ∧ MapsTo f (Icc a b) (Icc c d) ∧
      SurjOn f (Icc a b) (Icc c d) ∧ f a = c ∧ f b = d ∧
      ∀ x ∈ Icc a b, |f x - x| ≤ δ := by
  let f := fun x : ℝ => c + (x - a) / (b - a) * (d - c)
  have hp : 0 < b - a := sub_pos.mpr hab
  have hq : 0 < d - c := sub_pos.mpr hcd
  have hfa : f a = c := by simp [f]
  have hfb : f b = d := by simp [f, hp.ne']
  have hm : StrictMono f := by
    intro x y hxy
    exact add_lt_add_right
      (mul_lt_mul_of_pos_right ((div_lt_div_iff_of_pos_right hp).2 (sub_lt_sub_right hxy a)) hq) c
  refine ⟨f, hm.strictMonoOn _, ?_, ?_, hfa, hfb, ?_⟩
  · intro x hx
    exact ⟨hfa ▸ hm.monotone hx.1, hfb ▸ hm.monotone hx.2⟩
  · intro y hy
    let x := a + (y - c) / (d - c) * (b - a)
    have hx : f x = y := by dsimp [f, x]; field_simp [hp.ne', hq.ne']; ring
    exact ⟨x, ⟨hm.le_iff_le.mp (hfa.symm ▸ hx.symm ▸ hy.1),
      hm.le_iff_le.mp (hfb.symm ▸ hx.symm ▸ hy.2)⟩, hx⟩
  · intro x hx
    let q := (x - a) / (b - a)
    have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.mpr hx.1) hp.le
    have hq1 : q ≤ 1 := (div_le_iff₀ hp).2 (by linarith [hx.2])
    have hxq : q * (b - a) = x - a := div_mul_cancel₀ _ hp.ne'
    have he : f x - x = (1 - q) * (c - a) + q * (d - b) := by
      change c + q * (d - c) - x = _
      linear_combination hxq
    rw [he]
    calc
      _ ≤ |(1 - q) * (c - a)| + |q * (d - b)| := abs_add_le _ _
      _ ≤ (1 - q) * δ + q * δ := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hq1), abs_of_nonneg hq0]
        exact add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hq1))
          (mul_le_mul_of_nonneg_left hb hq0)
      _ = δ := by ring

/-- Interpolate affine segments between successive matched knots. Induction splits at the
last interior knot, so the right-hand interval is a single affine segment. -/
private theorem interpolate_knots (s : Finset ℝ) (g : ℝ → ℝ) {a b c d δ : ℝ}
    (hab : a < b) (hcd : c < d) (ha : |c - a| ≤ δ) (hb : |d - b| ≤ δ)
    (hs : ∀ x ∈ s, x ∈ Ioo a b ∧ g x ∈ Ioo c d ∧ |g x - x| ≤ δ)
    (hg : StrictMonoOn g (s : Set ℝ)) :
    ∃ f : ℝ → ℝ, StrictMonoOn f (Icc a b) ∧ MapsTo f (Icc a b) (Icc c d) ∧
      SurjOn f (Icc a b) (Icc c d) ∧ f a = c ∧ f b = d ∧
      (∀ x ∈ s, f x = g x) ∧ ∀ x ∈ Icc a b, |f x - x| ≤ δ := by
  classical
  revert a b c d hg
  intro a b c d
  refine (Finset.strongInductionOn (p := fun s =>
    ∀ (a b c d : ℝ), a < b → c < d → |c - a| ≤ δ → |d - b| ≤ δ →
      (∀ x ∈ s, x ∈ Ioo a b ∧ g x ∈ Ioo c d ∧ |g x - x| ≤ δ) →
      StrictMonoOn g (s : Set ℝ) →
      ∃ f : ℝ → ℝ, StrictMonoOn f (Icc a b) ∧ MapsTo f (Icc a b) (Icc c d) ∧
        SurjOn f (Icc a b) (Icc c d) ∧ f a = c ∧ f b = d ∧
        (∀ x ∈ s, f x = g x) ∧ ∀ x ∈ Icc a b, |f x - x| ≤ δ) s ?_) a b c d
  intro s ih a b c d hab hcd ha hb hs hg
  by_cases hn : s.Nonempty
  · let k := s.max' hn
    have hk : k ∈ s := s.max'_mem hn
    obtain ⟨⟨hak, hkb⟩, ⟨hck, hkd⟩, hδk⟩ := hs k hk
    obtain ⟨f₁, hm₁, hmap₁, hsurj₁, hleft₁, hright₁, hmatch₁, hdisp₁⟩ :=
      ih (s.erase k) (Finset.erase_ssubset hk) a k c (g k) hak hck ha hδk
        (fun x hx => by
          have hxs := Finset.mem_of_mem_erase hx
          have hxk : x < k := s.lt_max'_of_mem_erase_max' hn hx
          exact ⟨⟨(hs x hxs).1.1, hxk⟩,
            ⟨(hs x hxs).2.1.1, hg hxs hk hxk⟩, (hs x hxs).2.2⟩)
        (hg.mono (by intro x hx; exact Finset.mem_of_mem_erase hx))
    obtain ⟨f₂, hm₂, hmap₂, hsurj₂, hleft₂, hright₂, hdisp₂⟩ :=
      affine_interval hkb hkd hδk hb
    let f := fun x => if x ≤ k then f₁ x else f₂ x
    refine ⟨f, ?_, ?_, ?_, by simp [f, hak.le, hleft₁],
      by simp [f, hkb.not_ge, hright₂], ?_, ?_⟩
    · intro x hx y hy hxy
      by_cases hyk : y ≤ k
      · have hxk := hxy.le.trans hyk
        simpa [f, hxk, hyk] using hm₁ ⟨hx.1, hxk⟩ ⟨hy.1, hyk⟩ hxy
      · by_cases hxk : x ≤ k
        · have h₁ : f₁ x ≤ g k := (hmap₁ ⟨hx.1, hxk⟩).2
          have h₂ : g k < f₂ y := hleft₂ ▸
            hm₂ ⟨le_rfl, hkb.le⟩ ⟨le_of_not_ge hyk, hy.2⟩ (lt_of_not_ge hyk)
          simpa [f, hxk, hyk] using h₁.trans_lt h₂
        · simpa [f, hxk, hyk] using
            hm₂ ⟨le_of_not_ge hxk, hx.2⟩ ⟨le_of_not_ge hyk, hy.2⟩ hxy
    · intro x hx
      by_cases hxk : x ≤ k
      · have h := hmap₁ ⟨hx.1, hxk⟩
        simpa [f, hxk] using (show f₁ x ∈ Icc c d from ⟨h.1, h.2.trans hkd.le⟩)
      · have h := hmap₂ ⟨le_of_not_ge hxk, hx.2⟩
        simpa [f, hxk] using (show f₂ x ∈ Icc c d from ⟨hck.le.trans h.1, h.2⟩)
    · intro y hy
      by_cases hyk : y ≤ g k
      · obtain ⟨x, hx, rfl⟩ := hsurj₁ ⟨hy.1, hyk⟩
        exact ⟨x, ⟨hx.1, hx.2.trans hkb.le⟩, ite_eq_left hx.2⟩
      · obtain ⟨x, hx, hxy⟩ := hsurj₂ ⟨le_of_not_ge hyk, hy.2⟩
        have hxk : ¬x ≤ k := fun h => hyk (by
          have he := le_antisymm h hx.1
          subst x
          simp_all)
        exact ⟨x, ⟨hak.le.trans hx.1, hx.2⟩, (ite_eq_right hxk).trans hxy⟩
    · intro x hx
      by_cases he : x = k
      · subst x; simp [f, hright₁]
      · have hxe := Finset.mem_erase.mpr ⟨he, hx⟩
        have hxk : x ≤ k := s.le_max' x hx
        simpa [f, hxk] using hmatch₁ x hxe
    · intro x hx
      by_cases hxk : x ≤ k
      · simpa [f, hxk] using hdisp₁ x ⟨hx.1, hxk⟩
      · simpa [f, hxk] using hdisp₂ x ⟨le_of_not_ge hxk, hx.2⟩
  · obtain ⟨f, hm, hmap, hsurj, hleft, hright, hdisp⟩ := affine_interval hab hcd ha hb
    exact ⟨f, hm, hmap, hsurj, hleft, hright, fun x hx => (hn ⟨x, hx⟩).elim, hdisp⟩

/-- Matching the ordered interior event times by affine interpolation gives an increasing
time change whose displacement is bounded by the largest knot displacement. -/
theorem finiteEvent_timeChange {T δ : ℝ} (hT : 0 < T) (hδ : 0 ≤ δ)
    {ι : Type*} [Finite ι] (x y : ι → ℝ)
    (hx : ∀ i, x i ∈ Ioo 0 T) (hy : ∀ i, y i ∈ Ioo 0 T)
    (horder : ∀ i j, x i < x j ↔ y i < y j)
    (hgap : ∀ i, |y i - x i| ≤ δ) :
    ∃ σ : Time T ≃o Time T,
      (∀ i, (σ ⟨x i, ⟨(hx i).1.le, (hx i).2.le⟩⟩ : ℝ) = y i) ∧
        ∀ t, |(σ t : ℝ) - t| ≤ δ := by
  classical
  let := Fintype.ofFinite ι
  let s := Finset.univ.image x
  have hs : ∀ z ∈ s, ∃ i, x i = z := by simp [s, Finset.mem_image]
  let g := fun z => if hz : z ∈ s then y ((hs z hz).choose) else z
  have hge (i : ι) : g (x i) = y i := by
    have hi : x i ∈ s := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    rw [show g (x i) = y ((hs _ hi).choose) from dite_eq_left hi]
    have he := (hs _ hi).choose_spec
    apply le_antisymm <;> apply le_of_not_gt
    · intro hn
      have hlt := (horder i ((hs _ hi).choose)).mpr hn
      rw [he] at hlt
      exact (lt_irrefl _) hlt
    · intro hn
      have hlt := (horder ((hs _ hi).choose) i).mpr hn
      rw [he] at hlt
      exact (lt_irrefl _) hlt
  obtain ⟨f, hm, hmap, hsurj, _, _, hmatch, hdisp⟩ :=
    interpolate_knots s g hT hT (by simpa using hδ) (by simpa using hδ)
      (fun z hz => by obtain ⟨i, rfl⟩ := hs z hz; exact ⟨hx i, hge i ▸ hy i, hge i ▸ hgap i⟩)
      (fun z hz w hw hzw => by
        obtain ⟨i, rfl⟩ := hs z hz
        obtain ⟨j, rfl⟩ := hs w hw
        simpa only [hge] using (horder i j).mp hzw)
  let F : Time T → Time T := fun t => ⟨f t, hmap t.2⟩
  have hF : StrictMono F := fun t u htu => hm t.2 u.2 htu
  have hFs : Function.Surjective F := by
    intro t
    obtain ⟨z, hz, he⟩ := hsurj t.2
    exact ⟨⟨z, hz⟩, Subtype.ext he⟩
  exact ⟨OrderIso.ofSurjective (OrderEmbedding.ofStrictMono F hF) hFs,
    fun i => (hmatch _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)).trans (hge i),
    fun t => hdisp t t.2⟩

private theorem sort_ofFn {n : ℕ} (x : Fin n → ℝ≥0) :
    (↑(List.ofFn x) : Multiset ℝ≥0).sort = List.ofFn (x ∘ Tuple.sort x) := by
  have hp : ((↑(List.ofFn x) : Multiset ℝ≥0).sort).Perm (List.ofFn (x ∘ Tuple.sort x)) :=
    Multiset.coe_eq_coe.mp
      ((Multiset.sort_eq _ (· ≤ ·)).trans
        (Multiset.coe_eq_coe.mpr ((Tuple.sort x).ofFn_comp_perm x)).symm)
  exact hp.eq_of_pairwise' (Multiset.pairwise_sort _ (· ≤ ·))
    (Tuple.monotone_sort x).sortedLE_ofFn.pairwise

private theorem sorted_le_of_matched {n : ℕ} (x y : Fin n → ℝ≥0) {δ : ℝ}
    (h : ∀ i, (x i : ℝ) ≤ (y i : ℝ) + δ) (i : Fin n) :
    (x (Tuple.sort x i) : ℝ) ≤ (y (Tuple.sort y i) : ℝ) + δ := by
  classical
  let z : ℝ := y (Tuple.sort y i)
  let s := Finset.univ.filter (fun j : Fin n => (y (Tuple.sort y j) : ℝ) ≤ z)
  let t := Finset.univ.filter (fun j : Fin n => (x (Tuple.sort x j) : ℝ) ≤ z + δ)
  have hy : Monotone (fun j => (y (Tuple.sort y j) : ℝ)) :=
    fun j k hjk => NNReal.coe_le_coe.mpr (Tuple.monotone_sort y hjk)
  have hx : Monotone (fun j => (x (Tuple.sort x j) : ℝ)) :=
    fun j k hjk => NNReal.coe_le_coe.mpr (Tuple.monotone_sort x hjk)
  have hi : (i : ℕ) < s.card := (Tuple.lt_card_le_iff_apply_le_of_monotone hy).2 le_rfl
  have hst : s.card ≤ t.card := by
    refine Finset.card_le_card_of_injOn
      ((Tuple.sort y).trans (Tuple.sort x).symm) ?_ (Equiv.injective _).injOn
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa using (h (Tuple.sort y j)).trans (add_le_add_left hj' δ)
  exact (Tuple.lt_card_le_iff_apply_le_of_monotone hx).1 (hi.trans_le hst)

private theorem foldl_max_le {l : List ℝ} {z δ : ℝ} (hz : z ≤ δ)
    (h : ∀ v ∈ l, v ≤ δ) : l.foldl max z ≤ δ := by
  induction l generalizing z with
  | nil => exact hz
  | cons v l ih =>
      exact ih (max_le hz (h v (by simp))) (fun w hw => h w (by simp [hw]))

/-- A matching of all atoms with displacement at most δ bounds the sorted atom distance. -/
theorem atomDist_map_le {α : Type*} (s : Multiset α) (x y : α → ℝ≥0) {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∀ u ∈ s, dist (x u) (y u) ≤ δ) :
    atomDist ⟨s.map x⟩ ⟨s.map y⟩ ≤ δ := by
  let l := s.toList
  let X : Fin l.length → ℝ≥0 := x ∘ l.get
  let Y : Fin l.length → ℝ≥0 := y ∘ l.get
  have hX : (↑(List.ofFn X) : Multiset ℝ≥0) = s.map x := by
    rw [show X = x ∘ l.get from rfl, ← List.map_ofFn, List.ofFn_get]
    change Multiset.map _ (l : Multiset α) = _
    rw [Multiset.coe_toList]
  have hY : (↑(List.ofFn Y) : Multiset ℝ≥0) = s.map y := by
    rw [show Y = y ∘ l.get from rfl, ← List.map_ofFn, List.ofFn_get]
    change Multiset.map _ (l : Multiset α) = _
    rw [Multiset.coe_toList]
  have hxy (i : Fin l.length) : |(X i : ℝ) - Y i| ≤ δ :=
    h _ (Multiset.mem_toList.mp (List.get_mem l i))
  have hf (i : Fin l.length) : dist (X (Tuple.sort X i)) (Y (Tuple.sort Y i)) ≤ δ := by
    change |(X (Tuple.sort X i) : ℝ) - Y (Tuple.sort Y i)| ≤ δ
    have h₁ := sorted_le_of_matched X Y (δ := δ) (fun j => by linarith [(abs_le.mp (hxy j)).2]) i
    have h₂ := sorted_le_of_matched Y X (δ := δ) (fun j => by linarith [(abs_le.mp (hxy j)).1]) i
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  unfold atomDist
  simp only [Multiset.card_map, ite_true]
  rw [← hX, ← hY, sort_ofFn, sort_ofFn]
  refine (min_le_right _ _).trans (foldl_max_le hδ ?_)
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  simp only [List.length_zipWith, List.length_ofFn, min_self] at hi
  simpa using hf ⟨i, hi⟩

/-- The start and end coordinates of the cell, with an undivided end read at the horizon. -/
def skeletonEventTime {T : ℝ} (S : Skeleton T) : Word ⊕ Word → ℝ
  | .inl u => (cell S.data u).birth
  | .inr u => (cell S.data u).division.getD T

private theorem division_some_iff {T : ℝ} {S : Skeleton T} {u : Word} (hu : u ∈ S.nodes) :
    (∃ r, (cell S.data u).division = some r) ↔ 0 :: u ∈ S.nodes := by
  rw [← S.internal u hu]
  cases (cell S.data u).division <;> simp

private theorem eventTime_mem {T : ℝ} (S : Skeleton T) :
    ∀ j : S.nodes ⊕ S.nodes, skeletonEventTime S (j.map Subtype.val Subtype.val) ∈ Icc 0 T
  | .inl u => (S.bounds u u.2).1
  | .inr u => by
      have hb := (S.bounds u u.2).1
      have hd := S.time_bounds u
      change (cell S.data (u : Word)).division.getD T ∈ Icc 0 T
      cases he : (cell S.data (u : Word)).division with
      | none => exact ⟨hb.1.trans hb.2, le_rfl⟩
      | some r => exact ⟨hb.1.trans (hd r he).1, (hd r he).2⟩

private theorem timeChange_endpoints {T : ℝ} (hT : 0 ≤ T) (σ : Time T ≃o Time T) :
    (σ ⟨0, ⟨le_rfl, hT⟩⟩ : ℝ) = 0 ∧ (σ ⟨T, ⟨hT, le_rfl⟩⟩ : ℝ) = T := by
  let lo : Time T := ⟨0, ⟨le_rfl, hT⟩⟩
  let hi : Time T := ⟨T, ⟨hT, le_rfl⟩⟩
  have hl : lo ≤ σ.symm lo := (σ.symm lo).2.1
  have hh : σ.symm hi ≤ hi := (σ.symm hi).2.2
  have hl' : σ lo ≤ lo := by simpa only [OrderIso.apply_symm_apply] using σ.monotone hl
  have hh' : hi ≤ σ hi := by simpa only [OrderIso.apply_symm_apply] using σ.monotone hh
  exact ⟨le_antisymm hl' (σ lo).2.1, le_antisymm (σ hi).2.2 hh'⟩

private theorem align_closed_events {T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 ≤ δ)
    {ι : Type*} [Finite ι] (x y : ι → ℝ)
    (hx : ∀ i, x i ∈ Icc 0 T) (hy : ∀ i, y i ∈ Icc 0 T)
    (h0 : ∀ i, x i = 0 ↔ y i = 0) (hT' : ∀ i, x i = T ↔ y i = T)
    (horder : ∀ i j, x i < x j ↔ y i < y j) (hgap : ∀ i, |y i - x i| ≤ δ) :
    ∃ σ : Time T ≃o Time T, (∀ i, (σ ⟨x i, hx i⟩ : ℝ) = y i) ∧
      ∀ t, |(σ t : ℝ) - t| ≤ δ := by
  rcases hT.lt_or_eq with hT | hzero
  swap
  · subst T
    refine ⟨OrderIso.refl _, fun i => ?_, by simp [hδ]⟩
    exact (le_antisymm (hx i).2 (hx i).1).trans (le_antisymm (hy i).2 (hy i).1).symm
  let J := {i : ι // x i ∈ Ioo 0 T}
  have hy' (i : J) : y i ∈ Ioo 0 T :=
    ⟨lt_of_le_of_ne (hy i).1 (Ne.symm fun h => (i.2.1.ne ((h0 i).mpr h).symm)),
      lt_of_le_of_ne (hy i).2 (fun h => i.2.2.ne ((hT' i).mpr h))⟩
  obtain ⟨σ, hm, hd⟩ := finiteEvent_timeChange hT hδ (ι := J)
    (fun i => x i) (fun i => y i) Subtype.property hy'
    (fun i j => horder i j) (fun i => hgap i)
  have hend := timeChange_endpoints hT.le σ
  refine ⟨σ, fun i => ?_, hd⟩
  by_cases hleft : x i = 0
  · rw [(h0 i).mp hleft]
    rw [show (⟨x i, hx i⟩ : Time T) = ⟨0, ⟨le_rfl, hT.le⟩⟩ from Subtype.ext hleft]
    exact hend.1
  · by_cases hright : x i = T
    · rw [(hT' i).mp hright]
      rw [show (⟨x i, hx i⟩ : Time T) = ⟨T, ⟨hT.le, le_rfl⟩⟩ from Subtype.ext hright]
      exact hend.2
    · exact hm ⟨i, lt_of_le_of_ne (hx i).1 (Ne.symm hleft), lt_of_le_of_ne (hx i).2 hright⟩

private theorem alive_align {T : ℝ} {A B : Skeleton T} (hn : A.nodes = B.nodes)
    (σ : Time T ≃o Time T) {u : Word} (hu : u ∈ A.nodes)
    (hbirth : (σ ⟨(cell A.data u).birth, (A.bounds u hu).1⟩ : ℝ) = (cell B.data u).birth)
    (hend : (σ ⟨skeletonEventTime A (.inr u), eventTime_mem A (.inr ⟨u, hu⟩)⟩ : ℝ) =
      skeletonEventTime B (.inr u)) (t : Time T) :
    alive (cell A.data u) t ↔ alive (cell B.data u) (σ t) := by
  have hb : (cell A.data u).birth ≤ (t : ℝ) ↔ (cell B.data u).birth ≤ (σ t : ℝ) := by
    rw [← hbirth]
    exact (@OrderIso.le_iff_le _ _ _ _ σ ⟨_, (A.bounds u hu).1⟩ t).symm
  have huv : u ∈ B.nodes := hn ▸ hu
  have hs := (division_some_iff hu).trans (hn ▸ (division_some_iff huv).symm)
  unfold alive
  apply and_congr hb
  cases ha : (cell A.data u).division with
  | none =>
    have hB : (cell B.data u).division = none := by
      cases h : (cell B.data u).division <;> simp_all
    simp [hB]
  | some r =>
    obtain ⟨s, hB⟩ := hs.mp ⟨r, ha⟩
    have hr : r ∈ Icc 0 T :=
      ⟨(A.bounds u hu).1.1.trans (A.time_bounds u r ha).1, (A.time_bounds u r ha).2⟩
    have he : (σ ⟨r, hr⟩ : ℝ) = s := by
      simpa only [skeletonEventTime, ha, hB, Option.getD_some] using hend
    simp only [hB, Option.some.injEq, forall_eq']
    rw [← he]
    exact (@OrderIso.lt_iff_lt _ _ _ _ σ t ⟨r, hr⟩).symm

private theorem toNNReal_gap (x y : ℝ) :
    dist x.toNNReal y.toNNReal ≤ |x - y| := by
  change |max x 0 - max y 0| ≤ |x - y|
  exact abs_max_sub_max_le_abs _ _ _

private theorem population_gap_of_alignment {T δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (A B : Skeleton T) (a b : SampleTree) (hn : A.nodes = B.nodes)
    (σ : Time T ≃o Time T)
    (hm : ∀ i : A.nodes ⊕ A.nodes,
      (σ ⟨skeletonEventTime A (i.map Subtype.val Subtype.val), eventTime_mem A i⟩ : ℝ) =
        skeletonEventTime B (i.map Subtype.val Subtype.val))
    (hgap : ∀ u ∈ A.nodes, |(cell B.data u).birth - (cell A.data u).birth| ≤ δ)
    (hmass : ∀ u ∈ A.nodes, |(cell A.data u).mass - (cell B.data u).mass| ≤ δ)
    (t : Time T) (hclock : |grid a t - grid b (σ t)| ≤ η) :
    atomDist (population a A t) (population b B (σ t)) ≤ 2 * δ + η := by
  classical
  let L := A.nodes.filter fun u => alive (cell A.data u) t
  have hL : B.nodes.filter (fun u => alive (cell B.data u) (σ t)) = L := by
    ext u
    simp only [L, Finset.mem_filter, ← hn]
    exact and_congr_right (fun hu => (alive_align hn σ hu (hm (.inl ⟨u, hu⟩))
      (hm (.inr ⟨u, hu⟩)) t).symm)
  unfold population
  rw [hL]
  refine atomDist_map_le L.val _ _ (by positivity) ?_
  intro u hu
  have huA : u ∈ A.nodes := (Finset.mem_filter.mp (Finset.mem_def.mpr hu)).1
  refine (toNNReal_gap _ _).trans (abs_le.mpr ⟨?_, ?_⟩)
  all_goals
    linarith [(abs_le.mp (hmass u huA)).1, (abs_le.mp (hmass u huA)).2,
      (abs_le.mp (hgap u huA)).1, (abs_le.mp (hgap u huA)).2,
      (abs_le.mp hclock).1, (abs_le.mp hclock).2]

/-- On a common shape with the same order of event times, including all ties, the J₁
error is at most three times the coordinate error plus the errors of the two clocks. -/
theorem finiteEvent_j1_bound {T δ εA εB : ℝ} (hT : 0 ≤ T)
    (hδ : 0 ≤ δ) (hεA : 0 ≤ εA) (hεB : 0 ≤ εB)
    (A B : Skeleton T) (a b : SampleTree) (p q : MassPath T)
    (hp : ∀ t : Time T, p.value t = population a A t)
    (hq : ∀ t : Time T, q.value t = population b B t)
    (hn : A.nodes = B.nodes)
    (hclockA : ∀ t : Time T, |grid a t - (t : ℝ)| ≤ εA)
    (hclockB : ∀ t : Time T, |grid b t - (t : ℝ)| ≤ εB)
    (h0 : ∀ i : A.nodes ⊕ A.nodes,
      skeletonEventTime A (i.map Subtype.val Subtype.val) = 0 ↔
      skeletonEventTime B (i.map Subtype.val Subtype.val) = 0)
    (hT' : ∀ i : A.nodes ⊕ A.nodes,
      skeletonEventTime A (i.map Subtype.val Subtype.val) = T ↔
      skeletonEventTime B (i.map Subtype.val Subtype.val) = T)
    (horder : ∀ i j : A.nodes ⊕ A.nodes,
      skeletonEventTime A (i.map Subtype.val Subtype.val) <
        skeletonEventTime A (j.map Subtype.val Subtype.val) ↔
      skeletonEventTime B (i.map Subtype.val Subtype.val) <
        skeletonEventTime B (j.map Subtype.val Subtype.val))
    (hgap : ∀ i : A.nodes ⊕ A.nodes,
      |skeletonEventTime B (i.map Subtype.val Subtype.val) -
        skeletonEventTime A (i.map Subtype.val Subtype.val)| ≤ δ)
    (hmass : ∀ u ∈ A.nodes, |(cell A.data u).mass - (cell B.data u).mass| ≤ δ) :
    j1 p q ≤ 3 * δ + εA + εB := by
  let x := fun i : A.nodes ⊕ A.nodes => skeletonEventTime A (i.map Subtype.val Subtype.val)
  let y := fun i : A.nodes ⊕ A.nodes => skeletonEventTime B (i.map Subtype.val Subtype.val)
  have hy (i : A.nodes ⊕ A.nodes) : y i ∈ Icc 0 T := by
    cases i with
    | inl u => exact eventTime_mem B (.inl ⟨u, hn ▸ u.2⟩)
    | inr u => exact eventTime_mem B (.inr ⟨u, hn ▸ u.2⟩)
  obtain ⟨σ, hm, hd⟩ := align_closed_events hT hδ x y (eventTime_mem A) hy
    h0 hT' horder hgap
  apply (j1_le_timeChange_bounds hT p q σ hd ?_).trans
  · exact max_le (by linarith) le_rfl
  · intro t
    rw [hp t, hq (σ t)]
    have hclock : |grid a t - grid b (σ t)| ≤ δ + εA + εB := by
      refine abs_le.mpr ⟨?_, ?_⟩
      all_goals
        linarith [(abs_le.mp (hd t)).1, (abs_le.mp (hd t)).2,
          (abs_le.mp (hclockA t)).1, (abs_le.mp (hclockA t)).2,
          (abs_le.mp (hclockB (σ t))).1, (abs_le.mp (hclockB (σ t))).2]
    have hg := population_gap_of_alignment hδ (by positivity) A B a b hn σ hm
      (fun u hu => hgap (.inl ⟨u, hu⟩)) hmass t hclock
    linarith

/-- Coordinate convergence along a common event-order piece implies J₁ convergence to the
continuum-clock path when the approximating clock error tends to zero. The piece may include
simultaneous events and endpoint ties. -/
theorem finiteEvent_j1_tendsto_of_order {T : ℝ} (hT : 0 ≤ T)
    {α : Type*} {l : Filter α} (A : α → Skeleton T) (B : Skeleton T)
    (a : α → SampleTree) (b : SampleTree) (p : α → MassPath T) (q : MassPath T)
    (hp : ∀ k (t : Time T), (p k).value t = population (a k) (A k) t)
    (hq : ∀ t : Time T, q.value t = population b B t)
    (ε : α → ℝ) (hε : Tendsto ε l (𝓝 0))
    (hclock : ∀ k (t : Time T), |grid (a k) t - (t : ℝ)| ≤ ε k)
    (hb : b.scale = none)
    (hn : ∀ᶠ k in l, (A k).nodes = B.nodes)
    (h0 : ∀ᶠ k in l, ∀ i : B.nodes ⊕ B.nodes,
      skeletonEventTime (A k) (i.map Subtype.val Subtype.val) = 0 ↔
      skeletonEventTime B (i.map Subtype.val Subtype.val) = 0)
    (hT' : ∀ᶠ k in l, ∀ i : B.nodes ⊕ B.nodes,
      skeletonEventTime (A k) (i.map Subtype.val Subtype.val) = T ↔
      skeletonEventTime B (i.map Subtype.val Subtype.val) = T)
    (horder : ∀ᶠ k in l, ∀ i j : B.nodes ⊕ B.nodes,
      skeletonEventTime (A k) (i.map Subtype.val Subtype.val) <
        skeletonEventTime (A k) (j.map Subtype.val Subtype.val) ↔
      skeletonEventTime B (i.map Subtype.val Subtype.val) <
        skeletonEventTime B (j.map Subtype.val Subtype.val))
    (htime : ∀ i : B.nodes ⊕ B.nodes,
      Tendsto (fun k => skeletonEventTime (A k) (i.map Subtype.val Subtype.val)) l
        (𝓝 (skeletonEventTime B (i.map Subtype.val Subtype.val))))
    (hmass : ∀ u : B.nodes, Tendsto (fun k => (cell (A k).data u).mass) l
      (𝓝 ((cell B.data u).mass))) :
    Tendsto (fun k => j1 (p k) q) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun r hr => ?_
  let δ := r / 5
  have hδ : 0 < δ := div_pos hr (by norm_num)
  have htδ : ∀ᶠ k in l, ∀ i : B.nodes ⊕ B.nodes,
      |skeletonEventTime B (i.map Subtype.val Subtype.val) -
        skeletonEventTime (A k) (i.map Subtype.val Subtype.val)| ≤ δ :=
    eventually_all.2 fun i =>
      ((Metric.tendsto_nhds.1 (htime i)) δ hδ).mono fun k hk => by
        rw [Real.dist_eq, abs_sub_comm] at hk
        exact hk.le
  have hmδ : ∀ᶠ k in l, ∀ u : B.nodes,
      |(cell (A k).data u).mass - (cell B.data u).mass| ≤ δ :=
    eventually_all.2 fun u => ((Metric.tendsto_nhds.1 (hmass u)) δ hδ).mono
      fun k hk => le_of_lt hk
  have hεδ := hε.eventually_lt_const hδ
  filter_upwards [hn, h0, hT', horder, htδ, hmδ, hεδ] with k hnk h0k hTk hok htk hmk hek
  have he0 : 0 ≤ ε k := (abs_nonneg _).trans (hclock k ⟨0, ⟨le_rfl, hT⟩⟩)
  have htransfer (i : (A k).nodes ⊕ (A k).nodes) :
      ∃ j : B.nodes ⊕ B.nodes, j.map Subtype.val Subtype.val = i.map Subtype.val Subtype.val := by
    cases i with
    | inl u => exact ⟨.inl ⟨u, hnk ▸ u.2⟩, rfl⟩
    | inr u => exact ⟨.inr ⟨u, hnk ▸ u.2⟩, rfl⟩
  have hbound := finiteEvent_j1_bound hT hδ.le he0 (le_refl 0) (A k) B (a k) b
    (p k) q (hp k) hq hnk (hclock k) (by simp [grid, hb])
    (fun i => by obtain ⟨j, hj⟩ := htransfer i; simpa only [hj] using h0k j)
    (fun i => by obtain ⟨j, hj⟩ := htransfer i; simpa only [hj] using hTk j)
    (fun i i' => by
      obtain ⟨j, hj⟩ := htransfer i
      obtain ⟨j', hj'⟩ := htransfer i'
      simpa only [hj, hj'] using hok j j')
    (fun i => by obtain ⟨j, hj⟩ := htransfer i; simpa only [hj] using htk j)
    (fun u hu => hmk ⟨u, hnk ▸ hu⟩)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (j1_nonneg _ _)]
  dsimp [δ] at hek hbound
  linarith

/-- The floor clock is within one mesh width of the continuum clock. -/
theorem grid_error_le {a : SampleTree} {N t : ℝ} (ha : a.scale = some N)
    (hN : 0 < N) (ht : 0 ≤ t) : |grid a t - t| ≤ 1 / N := by
  have hfloor := Nat.floor_le (mul_nonneg hN.le ht)
  have hceil := Nat.lt_floor_add_one (N * t)
  simp only [grid, ha, Option.elim_some]
  have h₁ : (⌊N * t⌋₊ : ℝ) / N ≤ t := (div_le_iff₀ hN).2 (by simpa [mul_comm] using hfloor)
  have h₂ : t ≤ ((⌊N * t⌋₊ : ℝ) + 1) / N :=
    (le_div_iff₀ hN).2 (by simpa [mul_comm] using hceil.le)
  rw [add_div] at h₂
  rw [abs_of_nonpos (sub_nonpos.mpr h₁)]
  linarith

/-! ## Completeness and separability of finite skeletons -/

private theorem complete_of_separated_fibers {X I : Type*} [MetricSpace X]
    (shape : X → I) (hsep : ∀ x y, dist x y < 1 → shape x = shape y)
    (hcomplete : ∀ i, CompleteSpace {x // shape x = i}) : CompleteSpace X := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro f hf
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hf 1 zero_lt_one
  let g : ℕ → {x // shape x = shape (f N)} := fun k =>
    ⟨f (k + N), hsep _ _ (hN _ (by omega) _ le_rfl)⟩
  have hg : CauchySeq g := by
    apply Metric.cauchySeq_iff.2
    intro ε hε
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 hf ε hε
    exact ⟨M, fun k hk j hj => hM _ (by omega) _ (by omega)⟩
  let := hcomplete (shape (f N))
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hg
  exact ⟨x, (tendsto_add_atTop_iff_nat N).mp ((continuous_subtype_val.tendsto x).comp hx)⟩

private theorem separable_of_separable_fibers {X I : Type*} [TopologicalSpace X]
    [Countable I] (shape : X → I) (hsep : ∀ i, SeparableSpace {x // shape x = i}) :
    SeparableSpace X := by
  have h : (⋃ i, {x | shape x = i}) = univ := by ext x; simp
  have hs : IsSeparable (⋃ i, {x | shape x = i}) :=
    IsSeparable.iUnion fun i => by
      let : SeparableSpace ({x | shape x = i} : Set X) := hsep i
      exact IsSeparable.of_subtype _
  rwa [h, isSeparable_univ_iff] at hs

/-- The fixed-shape embedding sends each vertex to its birth, mass, and end coordinates. -/
def skeletonCoords {T : ℝ} (n : Finset Word) (S : Skeleton T) : n → ℝ × ℝ × ℝ := fun u =>
  ((cell S.data u).birth, (cell S.data u).mass, (cell S.data u).division.getD T)

theorem skeletonDist_eq_dist {T : ℝ} (A B : Skeleton T) : dist A B = skeletonDist A B := rfl

private theorem skeletonCoords_control {T : ℝ} (n : Finset Word) {A B : Skeleton T}
    (hA : A.nodes = n) (hB : B.nodes = n) :
    min 1 (dist (skeletonCoords n A) (skeletonCoords n B)) ≤ dist A B ∧
      dist A B ≤ 3 * dist (skeletonCoords n A) (skeletonCoords n B) := by
  subst n
  let x : A.nodes → ℝ := fun u => |(cell A.data u).birth - (cell B.data u).birth|
  let y : A.nodes → ℝ := fun u => |(cell A.data u).mass - (cell B.data u).mass|
  let z : A.nodes → ℝ := fun u => |(cell A.data u).division.getD T - (cell B.data u).division.getD T|
  let d := dist (skeletonCoords A.nodes A) (skeletonCoords A.nodes B)
  have hd : 0 ≤ d := dist_nonneg
  have hcoord (u : A.nodes) (r : ℝ) :
      dist (skeletonCoords A.nodes A u) (skeletonCoords A.nodes B u) ≤ r ↔
        x u ≤ r ∧ y u ≤ r ∧ z u ≤ r := by
    simp [Prod.dist_eq, Real.dist_eq, skeletonCoords, x, y, z]
  have he (u : A.nodes) := (hcoord u d).mp ((dist_pi_le_iff hd).mp le_rfl u)
  rw [skeletonDist_eq_dist, skeletonDist, ite_eq_left hB.symm]
  change min 1 d ≤ min 1 ((⨆ u, x u + y u) + ⨆ u, z u) ∧
    min 1 ((⨆ u, x u + y u) + ⨆ u, z u) ≤ 3 * d
  have hx : 0 ≤ ⨆ u, x u + y u := Real.iSup_nonneg fun _ => by positivity
  have hz : 0 ≤ ⨆ u, z u := Real.iSup_nonneg fun _ => by positivity
  constructor
  · apply min_le_min_left
    refine (dist_pi_le_iff (add_nonneg hx hz)).2 fun u => (hcoord u _).2 ?_
    have hxy := le_ciSup (Finite.bddAbove_range (fun v => x v + y v)) u
    have hzu := le_ciSup (Finite.bddAbove_range z) u
    exact ⟨by linarith [abs_nonneg ((cell A.data (u : Word)).mass - (cell B.data (u : Word)).mass)],
      by linarith [abs_nonneg ((cell A.data (u : Word)).birth - (cell B.data (u : Word)).birth)],
      by linarith⟩
  · apply (min_le_right _ _).trans
    have hxy : (⨆ u, x u + y u) ≤ 2 * d :=
      Real.iSup_le (fun u => by linarith [(he u).1, (he u).2.1]) (by positivity)
    have hzu : (⨆ u, z u) ≤ d := Real.iSup_le (fun u => (he u).2.2) hd
    linarith

/-- On one fixed shape, the skeleton metric and the finite coordinate sup metric induce the
same uniformity. -/
theorem skeletonCoords_isUniformInducing {T : ℝ} (n : Finset Word) :
    IsUniformInducing (fun S : {S : Skeleton T // S.nodes = n} => skeletonCoords n S.1) := by
  refine Metric.isUniformInducing_iff.2 ⟨Metric.uniformContinuous_iff.2 ?_, ?_⟩
  · intro ε hε
    refine ⟨min 1 ε, lt_min zero_lt_one hε, ?_⟩
    intro A B h
    change dist A.1 B.1 < _ at h
    have h' := (skeletonCoords_control n A.2 B.2).1.trans_lt h
    exact (min_lt_iff.mp h').resolve_left (not_lt_of_ge (min_le_left _ _)) |>.trans_le
      (min_le_right _ _)
  · intro ε hε
    refine ⟨ε / 3, by positivity, fun {A B} h => ?_⟩
    change dist A.1 B.1 < _
    exact (skeletonCoords_control n A.2 B.2).2.trans_lt (by linarith)

private def shapeConstraints (T : ℝ) (n : Finset Word) (h : Plane n) :
    Set (n → ℝ × ℝ × ℝ) :=
  {v | (v ⟨[], h.1⟩).1 = 0 ∧
    (∀ u : n, (v u).1 ∈ Icc 0 T ∧ 0 ≤ (v u).2.1 ∧ (v u).2.2 ∈ Icc (v u).1 T ∧
      (0 :: (u : Word) ∉ n → (v u).2.2 = T)) ∧
    ∀ (u w : n) (i : ℕ), (w : Word) = i :: (u : Word) → (v u).2.2 = (v w).1}

private theorem shapeConstraints_closed (T : ℝ) (n : Finset Word) (h : Plane n) :
    IsClosed (shapeConstraints T n h) := by
  have hb (u : n) : Continuous (fun v : n → ℝ × ℝ × ℝ => (v u).1) :=
    (continuous_apply u).fst
  have hm (u : n) : Continuous (fun v : n → ℝ × ℝ × ℝ => (v u).2.1) :=
    (continuous_apply u).snd.fst
  have hd (u : n) : Continuous (fun v : n → ℝ × ℝ × ℝ => (v u).2.2) :=
    (continuous_apply u).snd.snd
  unfold shapeConstraints
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_eq (hb _) continuous_const).inter (IsClosed.inter ?_ ?_)
  · refine isClosed_iInter fun u => ?_
    refine (isClosed_Icc.preimage (hb u)).inter
      ((isClosed_le continuous_const (hm u)).inter
        (((isClosed_le (hb u) (hd u)).inter (isClosed_le (hd u) continuous_const)).inter ?_))
    refine isClosed_iInter fun _ => isClosed_eq (hd u) continuous_const
  · exact isClosed_iInter fun u => isClosed_iInter fun w => isClosed_iInter fun i =>
      isClosed_iInter fun _ => isClosed_eq (hd u) (hb w)

/-- The fixed-shape coordinate image is closed, including the zero-duration cells and
events at either endpoint. -/
theorem skeletonCoords_isClosed_range {T : ℝ} (n : Finset Word) :
    IsClosed (range fun S : {S : Skeleton T // S.nodes = n} => skeletonCoords n S.1) := by
  classical
  by_cases h : Plane n
  · convert shapeConstraints_closed T n h using 1
    ext v
    constructor
    · rintro ⟨⟨S, hS⟩, rfl⟩
      subst n
      refine ⟨S.root_zero, ?_, ?_⟩
      · intro u
        simp only [skeletonCoords]
        obtain ⟨hb, hm⟩ := S.bounds u u.2
        refine ⟨hb, hm, ?_, ?_⟩
        · cases he : (cell S.data u).division with
          | none => simpa only [he, Option.getD_none] using (show T ∈ Icc (cell S.data u).birth T from ⟨hb.2, le_rfl⟩)
          | some t => exact S.time_bounds u t he
        · intro hu
          have he : (cell S.data u).division = none := by
            cases he : (cell S.data u).division with
            | none => rfl
            | some t => exact (hu ((division_some_iff u.2).mp ⟨t, he⟩)).elim
          simp [he]
      · intro u w i hw
        change (cell S.data u).division.getD T = (cell S.data w).birth
        rw [show (cell S.data u).division = some (cell S.data w).birth by
          simpa only [hw] using S.glued i u (hw ▸ w.2)]
        rfl
    · intro hv
      obtain ⟨hroot, hcoord, hglue⟩ := hv
      let D (u : Word) : Option Cell := if hu : u ∈ n then
        some ⟨(v ⟨u, hu⟩).1, (v ⟨u, hu⟩).2.1,
          if 0 :: u ∈ n then some (v ⟨u, hu⟩).2.2 else none⟩ else none
      have hD (u : n) : cell D u = ⟨(v u).1, (v u).2.1,
          if 0 :: (u : Word) ∈ n then some (v u).2.2 else none⟩ := by
        simp [D, cell, u.2]
      let S : Skeleton T := {
        nodes := n
        plane := h
        data := D
        support_eq := fun u => by by_cases hu : u ∈ n <;> simp [D, hu]
        root_zero := by simpa only [hD ⟨[], h.1⟩] using hroot
        bounds := fun u hu => by
          rw [hD ⟨u, hu⟩]
          exact ⟨(hcoord ⟨u, hu⟩).1, (hcoord ⟨u, hu⟩).2.1⟩
        internal := fun u hu => by
          rw [hD ⟨u, hu⟩]
          by_cases hi : 0 :: u ∈ n <;> simp [hi]
        time_bounds := fun u t he => by
          by_cases hu : u ∈ n
          · rw [hD ⟨u, hu⟩] at he ⊢
            by_cases hi : 0 :: u ∈ n
            · simp only [hi, ite_true, Option.some.injEq] at he
              rw [← he]
              exact (hcoord ⟨u, hu⟩).2.2.1
            · simp [hi] at he
          · change ((D u).getD default).division = some t at he
            simp [D, hu] at he
            exact nomatch he
        glued := fun i u hu => by
          have ht := h.2 i u hu
          have hi : 0 :: u ∈ n := by
            cases i with
            | zero => exact hu
            | succ i => exact ht.2 0 (Nat.zero_lt_succ i)
          rw [hD ⟨u, ht.1⟩, hD ⟨i :: u, hu⟩]
          simp only [hi, ite_true, Option.some.injEq]
          exact hglue ⟨u, ht.1⟩ ⟨i :: u, hu⟩ i rfl }
      refine ⟨⟨S, rfl⟩, funext fun u => ?_⟩
      change ((cell D u).birth, (cell D u).mass, (cell D u).division.getD T) = v u
      rw [hD u]
      by_cases hi : 0 :: (u : Word) ∈ n
      · simp [hi]
      · simp only [hi, ite_false, Option.getD_none]
        exact Prod.ext rfl (Prod.ext rfl ((hcoord u).2.2.2 hi).symm)
  · rw [show (range fun S : {S : Skeleton T // S.nodes = n} => skeletonCoords n S.1) = ∅ by
      ext v
      exact ⟨fun ⟨S, _⟩ => (h (S.2 ▸ S.1.plane)).elim, False.elim⟩]
    exact isClosed_empty

instance {T : ℝ} : CompleteSpace (Skeleton T) :=
  complete_of_separated_fibers Skeleton.nodes
    (fun _ _ hd => by
      by_contra hn
      exact (lt_irrefl (1 : ℝ)) (skeletonDist_eq_one_of_nodes_ne hn ▸ hd))
    (fun n => (skeletonCoords_isUniformInducing n).completeSpace
      (skeletonCoords_isClosed_range n).isComplete)

instance {T : ℝ} : SeparableSpace (Skeleton T) :=
  separable_of_separable_fibers Skeleton.nodes fun n =>
    (skeletonCoords_isUniformInducing n).isUniformEmbedding.isEmbedding.separableSpace

/-- The manuscript's skeleton metric is complete and separable. -/
theorem skeleton_polish (T : ℝ) : PolishSpace (Skeleton T) := inferInstance

/-! ## Event convergence on a fixed tree shape -/

private def internalKnot {T : ℝ} (n : Finset Word) (S : Skeleton T) :
    Option (Option {u : Word // 0 :: u ∈ n}) → ℝ
  | none => 0
  | some none => T
  | some (some u) => (cell S.data u).division.getD T

private def eventIndex (n : Finset Word) (hn : Plane n) :
    n ⊕ n → Option (Option {u : Word // 0 :: u ∈ n})
  | .inl ⟨[], _⟩ => none
  | .inl ⟨i :: u, hu⟩ =>
    some (some ⟨u, match i with
      | 0 => hu
      | j + 1 => (hn.2 (j + 1) u hu).2 0 (Nat.zero_lt_succ j)⟩)
  | .inr u => if hu : 0 :: (u : Word) ∈ n then some (some ⟨u, hu⟩) else some none

private theorem eventTime_internalKnot {T : ℝ} {n : Finset Word} (hp : Plane n)
    (S : Skeleton T) (hn : S.nodes = n) (j : n ⊕ n) :
    skeletonEventTime S (j.map Subtype.val Subtype.val) = internalKnot n S (eventIndex n hp j) := by
  classical
  subst n
  rcases j with ⟨(_ | ⟨i, u⟩), hu⟩ | ⟨u, hu⟩
  · exact S.root_zero
  · change (cell S.data (i :: u)).birth = (cell S.data u).division.getD T
    rw [S.glued i u hu]
    rfl
  · change (cell S.data u).division.getD T =
      internalKnot _ _ (if hv : 0 :: u ∈ S.nodes then some (some ⟨u, hv⟩) else some none)
    split
    · rfl
    · rename_i h
      cases he : (cell S.data u).division with
      | none => rfl
      | some r => exact (h ((division_some_iff hu).mp ⟨r, he⟩)).elim

/-- With eventually constant shape, convergence of the internal division times and birth
masses gives J₁ convergence to a continuum-clock path when the limiting division times
are distinct and strictly inside the observation interval. -/
theorem finiteEvent_j1_tendsto {T : ℝ} (hT : 0 < T)
    {α : Type*} {l : Filter α} (A : α → Skeleton T) (B : Skeleton T)
    (a : α → SampleTree) (b : SampleTree) (p : α → MassPath T) (q : MassPath T)
    (hp : ∀ k (t : Time T), (p k).value t = population (a k) (A k) t)
    (hq : ∀ t : Time T, q.value t = population b B t)
    (ε : α → ℝ) (hε : Tendsto ε l (𝓝 0))
    (hclock : ∀ k (t : Time T), |grid (a k) t - (t : ℝ)| ≤ ε k)
    (hb : b.scale = none)
    (hn : ∀ᶠ k in l, (A k).nodes = B.nodes)
    (hinterior : ∀ u : {u : Word // 0 :: u ∈ B.nodes},
      (cell B.data u).division.getD T ∈ Ioo 0 T)
    (hdistinct : Function.Injective (fun u : {u : Word // 0 :: u ∈ B.nodes} =>
      (cell B.data u).division.getD T))
    (hdivide : ∀ u : {u : Word // 0 :: u ∈ B.nodes},
      Tendsto (fun k => (cell (A k).data u).division.getD T) l
        (𝓝 ((cell B.data u).division.getD T)))
    (hmass : ∀ u : B.nodes, Tendsto (fun k => (cell (A k).data u).mass) l
      (𝓝 ((cell B.data u).mass))) :
    Tendsto (fun k => j1 (p k) q) l (𝓝 0) := by
  let n := B.nodes
  let I := Option (Option {u : Word // 0 :: u ∈ n})
  let : Finite {u : Word // 0 :: u ∈ n} :=
    Finite.of_injective (fun u : {u : Word // 0 :: u ∈ n} =>
      (⟨u, (B.plane.2 0 u u.2).1⟩ : n)) (fun _ _ h => Subtype.ext (congrArg (fun v : n => (v : Word)) h))
  let X : α → I → ℝ := fun k => internalKnot n (A k)
  let Y : I → ℝ := internalKnot n B
  have hinj : Function.Injective Y := by
    rintro (_ | (_ | u)) (_ | (_ | v)) he
    all_goals first | rfl | exact False.elim (hT.ne' he) |
      exact False.elim (hT.ne' he.symm) |
      exact False.elim ((hinterior u).1.ne' he) |
      exact False.elim ((hinterior v).1.ne' he.symm) |
      exact False.elim ((hinterior u).2.ne he) |
      exact False.elim ((hinterior v).2.ne he.symm) |
      exact congrArg (fun w => (some (some w) : I)) (hdistinct he)
  have hX (i : I) : Tendsto (fun k => X k i) l (𝓝 (Y i)) := by
    rcases i with (_ | (_ | u))
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact hdivide u
  have hord : ∀ᶠ k in l, ∀ i j : I, X k i < X k j ↔ Y i < Y j :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      rcases lt_trichotomy (Y i) (Y j) with hij | hij | hij
      · exact ((hX i).eventually_lt (hX j) hij).mono fun _ h => iff_of_true h hij
      · have he := hinj hij
        subst j
        exact Eventually.of_forall fun _ => iff_of_false (lt_irrefl _) (lt_irrefl _)
      · exact ((hX j).eventually_lt (hX i) hij).mono fun _ h => iff_of_false h.not_gt hij.not_gt
  have hXY :
      ∀ᶠ k in l, ∀ i : n ⊕ n,
      skeletonEventTime (A k) (i.map Subtype.val Subtype.val) = X k (eventIndex n B.plane i) :=
    hn.mono fun _ hk i => eventTime_internalKnot B.plane _ hk i
  have hY (i : n ⊕ n) :
      skeletonEventTime B (i.map Subtype.val Subtype.val) = Y (eventIndex n B.plane i) :=
    eventTime_internalKnot B.plane B rfl i
  apply finiteEvent_j1_tendsto_of_order hT.le A B a b p q hp hq ε hε hclock hb hn
    _ _ _ _ hmass
  · filter_upwards [hXY, hord] with k hk ho i
    rw [hk i, hY i]
    have h₁ := ho (eventIndex n B.plane i) none
    have h₂ := ho none (eventIndex n B.plane i)
    change X k (eventIndex n B.plane i) < 0 ↔ Y (eventIndex n B.plane i) < 0 at h₁
    change 0 < X k (eventIndex n B.plane i) ↔ 0 < Y (eventIndex n B.plane i) at h₂
    simp only [eq_iff_le_not_lt, ← not_lt]
    exact and_congr (not_congr h₂) (not_congr h₁)
  · filter_upwards [hXY, hord] with k hk ho i
    rw [hk i, hY i]
    have h₁ := ho (eventIndex n B.plane i) (some none)
    have h₂ := ho (some none) (eventIndex n B.plane i)
    change X k (eventIndex n B.plane i) < T ↔ Y (eventIndex n B.plane i) < T at h₁
    change T < X k (eventIndex n B.plane i) ↔ T < Y (eventIndex n B.plane i) at h₂
    simp only [eq_iff_le_not_lt, ← not_lt]
    exact and_congr (not_congr h₂) (not_congr h₁)
  · filter_upwards [hXY, hord] with k hk ho i j
    rw [hk i, hk j, hY i, hY j]
    exact ho _ _
  · intro i
    rw [hY i]
    exact (hX _).congr' (hXY.mono fun _ hk => (hk i).symm)

/-! ## Weak topology of finite counting measures -/

private def tupleAtoms {n : ℕ} (x : Fin n → ℝ≥0) : Atoms := ⟨List.ofFn x⟩

@[simp] private theorem tupleAtoms_card {n : ℕ} (x : Fin n → ℝ≥0) :
    (tupleAtoms x).points.card = n := by simp [tupleAtoms]

private def atomTuple (n : ℕ) (A : {A : Atoms // A.points.card = n}) : Fin n → ℝ≥0 :=
  fun i => A.1.points.sort.get (i.cast ((Multiset.length_sort (s := A.1.points) (· ≤ ·)).trans A.2).symm)

private theorem ofFn_atomTuple {n : ℕ} (A : {A : Atoms // A.points.card = n}) :
    List.ofFn (atomTuple n A) = A.1.points.sort := by
  apply List.ext_getElem
  · simpa using A.2.symm
  · intro i hi hj
    simp [atomTuple]

private theorem tupleAtoms_atomTuple {n : ℕ} (A : {A : Atoms // A.points.card = n}) :
    tupleAtoms (atomTuple n A) = A.1 := by
  cases A with
  | mk A h =>
    cases A
    simp [tupleAtoms, ofFn_atomTuple]

private theorem atomTuple_mono {n : ℕ} (A : {A : Atoms // A.points.card = n}) :
    Monotone (atomTuple n A) := by
  apply List.sortedLE_ofFn_iff.mp
  rw [ofFn_atomTuple]
  exact (Multiset.pairwise_sort _ (· ≤ ·)).sortedLE

private theorem sorted_tupleAtoms {n : ℕ} {x : Fin n → ℝ≥0} (hx : Monotone x) :
    (tupleAtoms x).points.sort = List.ofFn x := by
  change (↑(List.ofFn x) : Multiset ℝ≥0).sort = _
  rw [sort_ofFn, Tuple.sort_eq_refl_iff_monotone.mpr hx]
  rfl

private theorem foldl_max_mem_le {l : List ℝ} {z v : ℝ} (hv : v ∈ l) :
    v ≤ l.foldl max z := by
  have hbase (xs : List ℝ) (w : ℝ) : w ≤ xs.foldl max w := by
    induction xs generalizing w with
    | nil => exact le_rfl
    | cons x xs ih => exact (le_max_left w x).trans (ih _)
  induction l generalizing z with
  | nil => simp at hv
  | cons x xs ih =>
    rcases List.mem_cons.mp hv with rfl | hm
    · exact (le_max_right z v).trans (hbase _ _)
    · exact ih hm

private theorem atomTuple_dist {n : ℕ} (A B : {A : Atoms // A.points.card = n}) :
    atomDist A.1 B.1 = min 1 (dist (atomTuple n A) (atomTuple n B)) := by
  unfold atomDist
  rw [ite_eq_left (A.2.trans B.2.symm), ← ofFn_atomTuple A, ← ofFn_atomTuple B]
  let X := atomTuple n A
  let Y := atomTuple n B
  let l := (List.ofFn X).zipWith dist (List.ofFn Y)
  have hlen : l.length = n := by simp [l]
  have hpos : 0 ≤ l.foldl max 0 := by
    induction l generalizing n with
    | nil => simp
    | cons v l _ =>
      -- The starting value remains below each successive maximum.
      have hbase (xs : List ℝ) (w : ℝ) : w ≤ xs.foldl max w := by
        induction xs generalizing w with
        | nil => exact le_rfl
        | cons x xs ih => exact (le_max_left w x).trans (ih _)
      exact (le_max_left 0 v).trans (hbase _ _)
  change min 1 (l.foldl max 0) = _
  congr 1
  apply le_antisymm
  · refine foldl_max_le dist_nonneg ?_
    intro v hv
    obtain ⟨i, hi, hvi⟩ := List.mem_iff_getElem.mp hv
    have hin : i < n := hlen ▸ hi
    rw [← hvi]
    simpa [l] using dist_le_pi_dist X Y ⟨i, hin⟩
  · refine (dist_pi_le_iff hpos).2 fun i => ?_
    apply foldl_max_mem_le
    have hi : (i : ℕ) < l.length := hlen.symm ▸ i.2
    exact List.mem_iff_getElem.mpr ⟨i, hi, by simp [l, X, Y]⟩

private def pointMeasure (x : ℝ≥0) : FiniteMeasure ℝ≥0 := ⟨Measure.dirac x, inferInstance⟩

private theorem countingMeasure_tuple {n : ℕ} (x : Fin n → ℝ≥0) :
    countingMeasure (tupleAtoms x) = ∑ i, pointMeasure (x i) := by
  change (List.map pointMeasure (List.ofFn x)).sum = _
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

private theorem continuous_countingMeasure_tuple (n : ℕ) :
    Continuous (fun x : Fin n → ℝ≥0 => countingMeasure (tupleAtoms x)) := by
  simp only [countingMeasure_tuple]
  refine continuous_finsetSum _ fun i _ => ?_
  have h : Continuous pointMeasure := by
    refine continuous_iff_continuousAt.2 fun x =>
      FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.2 fun f => ?_
    change Tendsto (fun i => ∫⁻ z, (f z : ℝ≥0∞) ∂Measure.dirac i) _
      (𝓝 (∫⁻ z, (f z : ℝ≥0∞) ∂Measure.dirac x))
    simp only [lintegral_dirac]
    exact (ENNReal.continuous_coe.comp f.continuous).continuousAt
  exact h.comp (continuous_apply i)

/-- Evaluation at a singleton counts every occurrence of that atom. -/
theorem countingMeasure_singleton (A : Atoms) (x : ℝ≥0) :
    (countingMeasure A : Measure ℝ≥0) {x} = A.points.count x := by
  cases A with
  | mk s =>
    unfold countingMeasure
    change ((s.map pointMeasure).sum : Measure ℝ≥0) {x} = s.count x
    induction s using Multiset.induction_on with
    | empty => simp
    | cons y s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, FiniteMeasure.toMeasure_add,
        Measure.add_apply, ih]
      by_cases h : y = x
      · subst y
        simp [pointMeasure, add_comm]
      · simp [pointMeasure, h, Ne.symm h]

theorem countingMeasure_injective : Function.Injective countingMeasure := by
  intro A B h
  cases A with
  | mk s =>
    cases B with
    | mk t =>
      congr 1
      apply Multiset.ext'
      intro x
      have he := congrArg (fun μ : FiniteMeasure ℝ≥0 => (μ : Measure ℝ≥0) {x}) h
      rw [countingMeasure_singleton, countingMeasure_singleton] at he
      exact_mod_cast he

private theorem countingMeasure_test_tuple {n : ℕ} (x : Fin n → ℝ≥0) (f : ℝ≥0 →ᵇ ℝ≥0) :
    (countingMeasure (tupleAtoms x)).testAgainstNN f = ∑ i, f (x i) := by
  rw [countingMeasure_tuple, FiniteMeasure.testAgainstNN, FiniteMeasure.toMeasure_sum,
    lintegral_finsetSum_measure]
  have h (i : Fin n) : (∫⁻ z, (f z : ℝ≥0∞) ∂(pointMeasure (x i) : Measure ℝ≥0)) =
      (f (x i) : ℝ≥0∞) := lintegral_dirac _ _
  simp only [h, ← ENNReal.ofNNReal_finsetSum, ENNReal.toNNReal_coe]

private def AtomBall := Atoms

private instance : MetricSpace AtomBall :=
  let : TopologicalSpace AtomBall := ballTopology (fun (a b : AtomBall) => atomDist a b)
  MetricSpace.ofDistTopology (fun a b : AtomBall => atomDist a b)
    atomDist_self atomDist_comm atomDist_triangle
    (ballTopology_open_iff _ atomDist_self atomDist_triangle)
    (fun a b h => (atomDist_eq_zero_iff a b).mp h)

private def toAtomBall (a : Atoms) : AtomBall := a

private theorem continuous_tupleAtoms_ball (n : ℕ) :
    Continuous (fun x : Fin n → ℝ≥0 => toAtomBall (tupleAtoms x)) := by
  apply UniformContinuous.continuous
  apply Metric.uniformContinuous_iff.2
  intro ε hε
  refine ⟨ε, hε, fun x y h => ?_⟩
  change atomDist (tupleAtoms x) (tupleAtoms y) < ε
  let s : Multiset (Fin n) := List.finRange n
  have he (z : Fin n → ℝ≥0) : (tupleAtoms z).points = s.map z := by
    change ((List.ofFn z : List ℝ≥0) : Multiset ℝ≥0) = _
    rw [List.ofFn_eq_map]
    rfl
  have hxy : atomDist (tupleAtoms x) (tupleAtoms y) ≤ dist x y := by
    rw [show tupleAtoms x = ⟨s.map x⟩ from congrArg Atoms.mk (he x),
      show tupleAtoms y = ⟨s.map y⟩ from congrArg Atoms.mk (he y)]
    exact atomDist_map_le s x y dist_nonneg (fun i _ => dist_le_pi_dist _ _ _)
  exact hxy.trans_lt h

private theorem continuous_ball_countingMeasure :
    Continuous (fun a : AtomBall => countingMeasure a) := by
  classical
  refine continuous_iff_continuousAt.2 fun a => ?_
  let A : Atoms := a
  let n := A.points.card
  let x := atomTuple n ⟨A, rfl⟩
  let Z : AtomBall → Fin n → ℝ≥0 := fun b =>
    if hb : (show Atoms from b).points.card = n then atomTuple n ⟨b, hb⟩ else x
  have hc : ∀ᶠ b : AtomBall in 𝓝 a, (show Atoms from b).points.card = n := by
    filter_upwards [Metric.ball_mem_nhds a zero_lt_one] with b hb
    exact of_not_not (fun he => (lt_irrefl (1 : ℝ)) (atomDist_eq_one_of_card_ne he ▸ hb))
  have hZ : Tendsto Z (𝓝 a) (𝓝 x) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hc, Metric.ball_mem_nhds a (lt_min zero_lt_one hε)] with b hb hball
    rw [show Z b = atomTuple n ⟨b, hb⟩ from dite_eq_left hb]
    change atomDist b A < min 1 ε at hball
    rw [atomTuple_dist ⟨b, hb⟩ ⟨A, rfl⟩] at hball
    exact ((min_lt_iff.mp hball).resolve_left (not_lt_of_ge (min_le_left _ _))).trans_le
      (min_le_right _ _)
  have h := ((continuous_countingMeasure_tuple n).tendsto x).comp hZ
  rw [tupleAtoms_atomTuple] at h
  refine h.congr' (hc.mono fun b hb => ?_)
  change countingMeasure (tupleAtoms (Z b)) = _
  rw [show Z b = atomTuple n ⟨b, hb⟩ from dite_eq_left hb, tupleAtoms_atomTuple]

private theorem continuous_countingMeasure_weak : Continuous countingMeasure :=
  continuous_induced_dom

private theorem eventually_same_card (A : Atoms) :
    ∀ᶠ B in 𝓝 A, B.points.card = A.points.card := by
  have h := ((FiniteMeasure.continuous_mass.comp continuous_countingMeasure_weak).tendsto A)
  have h' := Metric.tendsto_nhds.1 h 1 zero_lt_one
  filter_upwards [h'] with B hB
  change dist (countingMeasure B).mass (countingMeasure A).mass < 1 at hB
  rw [countingMeasure_mass, countingMeasure_mass, NNReal.dist_eq, NNReal.coe_natCast,
    NNReal.coe_natCast] at hB
  have hh := abs_lt.mp hB
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hcast : (B.points.card : ℝ) + 1 ≤ A.points.card := by exact_mod_cast hlt
    linarith [hh.1]
  · have hcast : (A.points.card : ℝ) + 1 ≤ B.points.card := by exact_mod_cast hlt
    linarith [hh.2]

private def cutoff (R : ℝ≥0) : ℝ≥0 →ᵇ ℝ≥0 :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z => ⟨min 1 (max ((z : ℝ) - R) 0), le_min zero_le_one (le_max_right _ _)⟩,
      (continuous_const.min ((NNReal.continuous_coe.sub continuous_const).max
        continuous_const)).subtype_mk _⟩
    1 (fun x y => by
      change |min 1 (max ((x : ℝ) - R) 0) - min 1 (max ((y : ℝ) - R) 0)| ≤ 1
      have h (z : ℝ≥0) : min 1 (max ((z : ℝ) - R) 0) ∈ Icc (0 : ℝ) 1 :=
        ⟨le_min zero_le_one (le_max_right _ _), min_le_left _ _⟩
      exact abs_le.mpr ⟨by linarith [(h x).1, (h y).2], by linarith [(h x).2, (h y).1]⟩)

private theorem eventually_bounded_atoms (A : Atoms) :
    ∃ R : ℝ≥0, ∀ᶠ B in 𝓝 A, ∀ z ∈ B.points, z ≤ R := by
  obtain ⟨R, hR⟩ := A.points.toFinset.finite_toSet.bddAbove
  have hzero : (countingMeasure A).testAgainstNN (cutoff R) = 0 := by
    have he : tupleAtoms (atomTuple A.points.card ⟨A, rfl⟩) = A :=
      tupleAtoms_atomTuple ⟨A, rfl⟩
    rw [← he, countingMeasure_test_tuple]
    apply Finset.sum_eq_zero
    intro i _
    have hi : atomTuple A.points.card ⟨A, rfl⟩ i ∈ A.points := by
      apply (Multiset.mem_sort (· ≤ ·)).mp
      rw [← ofFn_atomTuple ⟨A, rfl⟩]
      exact List.mem_ofFn.mpr ⟨i, rfl⟩
    apply Subtype.ext
    change min 1 (max (_ - (R : ℝ)) 0) = 0
    have h := hR (show atomTuple A.points.card ⟨A, rfl⟩ i ∈
      (A.points.toFinset : Set ℝ≥0) from Multiset.mem_toFinset.mpr hi)
    rw [max_eq_right (sub_nonpos.mpr (NNReal.coe_le_coe.mpr h)), min_eq_right zero_le_one]
  have h := ((FiniteMeasure.continuous_testAgainstNN_eval (cutoff R)).comp
    continuous_countingMeasure_weak).tendsto A
  change Tendsto (fun B => (countingMeasure B).testAgainstNN (cutoff R)) (𝓝 A)
    (𝓝 ((countingMeasure A).testAgainstNN (cutoff R))) at h
  rw [hzero] at h
  refine ⟨R + 1, (h.eventually_lt_const zero_lt_one).mono fun B hB z hz => ?_⟩
  by_contra! hz'
  let x := atomTuple B.points.card ⟨B, rfl⟩
  have hm : z ∈ List.ofFn x := by
    rw [ofFn_atomTuple]
    exact (Multiset.mem_sort (· ≤ ·)).mpr hz
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
  have hi : cutoff R (x i) = 1 := by
    apply Subtype.ext
    change min 1 (max ((x i : ℝ) - R) 0) = 1
    have hlt : (R : ℝ) + 1 < (x i : ℝ) := by exact_mod_cast hz'
    exact min_eq_left ((by linarith : 1 ≤ (x i : ℝ) - R).trans (le_max_left _ _))
  have he : tupleAtoms x = B := tupleAtoms_atomTuple ⟨B, rfl⟩
  rw [← he, countingMeasure_test_tuple] at hB
  have hle : cutoff R (x i) ≤ ∑ j, cutoff R (x j) :=
    Finset.single_le_sum (f := fun j => cutoff R (x j)) (fun _ _ => zero_le) (Finset.mem_univ i)
  exact (not_le_of_gt hB) (hi ▸ hle)

private theorem continuous_weak_ball : Continuous toAtomBall := by
  refine continuous_iff_continuousAt.2 fun A => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨R, hR⟩ := eventually_bounded_atoms A
  let n := A.points.card
  let K : Set (Fin n → ℝ≥0) := Set.pi univ (fun _ => Icc 0 R)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  let bad : Set (Fin n → ℝ≥0) :=
    {x | ε ≤ dist (toAtomBall (tupleAtoms x)) (toAtomBall A)}
  have hbad : IsClosed bad :=
    isClosed_le continuous_const ((continuous_tupleAtoms_ball n).dist continuous_const)
  let imageBad := (fun x => countingMeasure (tupleAtoms x)) '' (K ∩ bad)
  have hclosed : IsClosed imageBad :=
    ((hK.inter_right hbad).image (continuous_countingMeasure_tuple n)).isClosed
  have hnmem : countingMeasure A ∉ imageBad := by
    rintro ⟨x, ⟨_, hx⟩, he⟩
    have he' := countingMeasure_injective he
    change ε ≤ atomDist (tupleAtoms x) A at hx
    rw [he', atomDist_self] at hx
    exact (not_le_of_gt hε) hx
  have hevent : ∀ᶠ B in 𝓝 A, countingMeasure B ∉ imageBad :=
    (continuous_countingMeasure_weak.tendsto A)
      (hclosed.isOpen_compl.mem_nhds hnmem)
  filter_upwards [eventually_same_card A, hR, hevent] with B hcard hbound hnot
  by_contra! hge
  let x := atomTuple n ⟨B, hcard⟩
  have hx : tupleAtoms x = B := tupleAtoms_atomTuple ⟨B, hcard⟩
  apply hnot
  refine ⟨x, ⟨?_, ?_⟩, congrArg countingMeasure hx⟩
  · intro i _
    refine ⟨zero_le, hbound _ ?_⟩
    rw [← hx]
    exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
  · change ε ≤ atomDist (tupleAtoms x) A
    rw [hx]
    exact hge

/-- The capped sorted-coordinate metric generates the frozen weak topology on finite
counting measures, with multiplicities and the atom at zero retained. -/
theorem atomDist_metrizes_weak :
    ballTopology atomDist = TopologicalSpace.induced countingMeasure inferInstance := by
  apply le_antisymm
  · exact continuous_iff_le_induced.mp continuous_ball_countingMeasure
  · exact continuous_id_iff_le.mp continuous_weak_ball

@[instance_reducible] noncomputable instance : MetricSpace Atoms :=
  MetricSpace.ofDistTopology atomDist atomDist_self atomDist_comm atomDist_triangle
    (fun s => by
      change @IsOpen Atoms (TopologicalSpace.induced countingMeasure inferInstance) s ↔ _
      rw [← atomDist_metrizes_weak]
      exact ballTopology_open_iff atomDist atomDist_self atomDist_triangle s)
    (fun a b h => (atomDist_eq_zero_iff a b).mp h)

theorem atomDist_eq_dist (a b : Atoms) : dist a b = atomDist a b := rfl

private theorem atomTuple_uniform (n : ℕ) : IsUniformInducing (atomTuple n) := by
  refine Metric.isUniformInducing_iff.2 ⟨Metric.uniformContinuous_iff.2 ?_, ?_⟩
  · intro ε hε
    refine ⟨min 1 ε, lt_min zero_lt_one hε, fun A B h => ?_⟩
    change atomDist A.1 B.1 < _ at h
    rw [atomTuple_dist A B] at h
    exact ((min_lt_iff.mp h).resolve_left (not_lt_of_ge (min_le_left _ _))).trans_le
      (min_le_right _ _)
  · intro ε hε
    refine ⟨ε, hε, fun {A B} h => ?_⟩
    change atomDist A.1 B.1 < _
    rw [atomTuple_dist A B]
    exact (min_le_right _ _).trans_lt h

private theorem atomTuple_closed (n : ℕ) : IsClosed (range (atomTuple n)) := by
  have he : range (atomTuple n) = {x | Monotone x} := by
    ext x
    constructor
    · rintro ⟨A, rfl⟩
      exact atomTuple_mono A
    · intro hx
      refine ⟨⟨tupleAtoms x, tupleAtoms_card x⟩, List.ofFn_injective ?_⟩
      rw [ofFn_atomTuple, sorted_tupleAtoms hx]
  rw [he]
  change IsClosed {x : Fin n → ℝ≥0 | ∀ i j : Fin n, i ≤ j → x i ≤ x j}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le (continuous_apply i) (continuous_apply j)

instance : CompleteSpace Atoms :=
  complete_of_separated_fibers (fun a : Atoms => a.points.card)
    (fun _ _ hd => by
      by_contra hn
      exact (lt_irrefl (1 : ℝ)) (atomDist_eq_one_of_card_ne hn ▸ hd))
    (fun n => (atomTuple_uniform n).completeSpace (atomTuple_closed n).isComplete)

instance : SeparableSpace Atoms :=
  separable_of_separable_fibers (fun a : Atoms => a.points.card) fun n =>
    (atomTuple_uniform n).isUniformEmbedding.isEmbedding.separableSpace

/-- The weak topology on finite atom configurations is Polish for the manuscript metric. -/
theorem atoms_polish : PolishSpace Atoms := inferInstance

/-! ## Uniform edge marks -/

/-- Bounded edge marks equipped with the uniform metric, allowing discontinuous marks. -/
abbrev UniformEdge := WithDiscreteTopology unitInterval →ᵇ ℝ

/-- Read an edge mark as an element of the uniform metric space. -/
def uniformEdge {T : ℝ} (S : EdgeSkeleton T) (u : Word) : UniformEdge := by
  have h : BddAbove (range fun q => |readEdge S u q|) := by
    by_cases hu : u ∈ S.nodes
    · simpa [readEdge, hu] using S.bounded ⟨u, hu⟩
    · simp [readEdge, hu]
  let M := h.choose
  have hM := h.choose_spec
  exact BoundedContinuousFunction.mkOfDiscrete
    (fun q => readEdge S u (WithTopology.ofTopology q)) (M + M) fun x y =>
      (dist_triangle (readEdge S u (WithTopology.ofTopology x)) 0
        (readEdge S u (WithTopology.ofTopology y))).trans (by
          rw [Real.dist_eq, Real.dist_eq, sub_zero, zero_sub, abs_neg]
          exact add_le_add (hM (mem_range_self _)) (hM (mem_range_self _)))

@[simp] theorem uniformEdge_apply {T : ℝ} (S : EdgeSkeleton T) (u : Word)
    (q : WithDiscreteTopology unitInterval) :
    uniformEdge S u q = readEdge S u (WithTopology.ofTopology q) := by
  unfold uniformEdge
  rfl

/-- The tuple of normalized edge marks on a prescribed shape. -/
def edgeMarks {T : ℝ} (n : Finset Word) (S : EdgeSkeleton T) : n → UniformEdge :=
  fun u => uniformEdge S u

private theorem edgeGap_eq {T : ℝ} (n : Finset Word) (A B : EdgeSkeleton T) :
    (⨆ u : n, ⨆ q, |readEdge A u q - readEdge B u q|) =
      dist (edgeMarks n A) (edgeMarks n B) := by
  have he (u : n) :
      (⨆ q, |readEdge A u q - readEdge B u q|) = dist (uniformEdge A u) (uniformEdge B u) := by
    rw [BoundedContinuousFunction.dist_eq_iSup]
    simp only [uniformEdge_apply, Real.dist_eq]
    change sSup (range fun q : unitInterval => |readEdge A u q - readEdge B u q|) =
      sSup (range ((fun q : unitInterval => |readEdge A u q - readEdge B u q|) ∘
        (WithTopology.equiv unitInterval ⊥)))
    rw [Function.Surjective.range_comp (WithTopology.equiv unitInterval ⊥).surjective]
  simp_rw [he]
  apply le_antisymm
  · exact Real.iSup_le (fun u => dist_le_pi_dist (edgeMarks n A) (edgeMarks n B) u) dist_nonneg
  · apply (dist_pi_le_iff (Real.iSup_nonneg fun _ => dist_nonneg)).2
    intro u
    exact le_ciSup (Finite.bddAbove_range (fun v : n => dist (uniformEdge A v) (uniformEdge B v))) u

private theorem edgeDist_eq {T : ℝ} {A B : EdgeSkeleton T} {n : Finset Word}
    (hA : A.nodes = n) (hB : B.nodes = n) :
    edgeDist A B = min 1 (dist A.toSkeleton B.toSkeleton + dist (edgeMarks n A) (edgeMarks n B)) := by
  subst n
  rw [edgeDist, ite_eq_left hB.symm, edgeGap_eq]
  rfl

private theorem edgeDist_le_one {T : ℝ} (A B : EdgeSkeleton T) : edgeDist A B ≤ 1 := by
  unfold edgeDist
  split
  · exact min_le_left _ _
  · exact le_rfl

private theorem edgeDist_nonneg {T : ℝ} (A B : EdgeSkeleton T) : 0 ≤ edgeDist A B := by
  by_cases h : A.nodes = B.nodes
  · rw [edgeDist_eq rfl h.symm]
    positivity
  · simp [edgeDist, h]

theorem edgeDist_self {T : ℝ} (A : EdgeSkeleton T) : edgeDist A A = 0 := by
  rw [edgeDist_eq rfl rfl]
  simp

theorem edgeDist_comm {T : ℝ} (A B : EdgeSkeleton T) : edgeDist A B = edgeDist B A := by
  by_cases h : A.nodes = B.nodes
  · rw [edgeDist_eq rfl h.symm, edgeDist_eq h.symm rfl, dist_comm B.toSkeleton,
      dist_comm (edgeMarks A.nodes B)]
  · simp [edgeDist, h, Ne.symm h]

private theorem cap_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min 1 (x + y) ≤ min 1 x + min 1 y := by
  rcases le_or_gt 1 x with h | h
  · rw [min_eq_left h]
    linarith [min_le_left (1 : ℝ) (x + y), le_min zero_le_one hy]
  · rcases le_or_gt 1 y with h' | h'
    · rw [min_eq_left h']
      linarith [min_le_left (1 : ℝ) (x + y), le_min zero_le_one hx]
    · rw [min_eq_right h.le, min_eq_right h'.le]
      exact min_le_right _ _

theorem edgeDist_triangle {T : ℝ} (A B C : EdgeSkeleton T) :
    edgeDist A C ≤ edgeDist A B + edgeDist B C := by
  by_cases hab : A.nodes = B.nodes
  · by_cases hbc : B.nodes = C.nodes
    · have hc := hbc.symm.trans hab.symm
      rw [edgeDist_eq rfl hc, edgeDist_eq rfl hab.symm, edgeDist_eq hab.symm hc]
      refine (min_le_min_left 1 ?_).trans (cap_add_le (by positivity) (by positivity))
      linarith [dist_triangle A.toSkeleton B.toSkeleton C.toSkeleton,
        dist_triangle (edgeMarks A.nodes A) (edgeMarks A.nodes B) (edgeMarks A.nodes C)]
    · have he : edgeDist B C = 1 := by simp [edgeDist, hbc]
      rw [he]
      linarith [edgeDist_le_one A C, edgeDist_nonneg A B]
  · have he : edgeDist A B = 1 := by simp [edgeDist, hab]
    rw [he]
    linarith [edgeDist_le_one A C, edgeDist_nonneg B C]

theorem edgeDist_separates {T : ℝ} (A B : EdgeSkeleton T) (h : edgeDist A B = 0) :
    A = B := by
  have hn : A.nodes = B.nodes := by
    by_contra hn
    simp [edgeDist, hn] at h
  rw [edgeDist_eq rfl hn.symm, min_def] at h
  split at h
  · norm_num at h
  · have hs : A.toSkeleton = B.toSkeleton := dist_eq_zero.mp (by
      linarith [dist_nonneg (x := edgeMarks A.nodes A) (y := edgeMarks A.nodes B),
        dist_nonneg (x := A.toSkeleton) (y := B.toSkeleton)])
    have hm : edgeMarks A.nodes A = edgeMarks A.nodes B := dist_eq_zero.mp (by
      linarith [dist_nonneg (x := edgeMarks A.nodes A) (y := edgeMarks A.nodes B),
        dist_nonneg (x := A.toSkeleton) (y := B.toSkeleton)])
    cases A with
    | mk A pathA boundedA =>
      cases B with
      | mk B pathB boundedB =>
        change A = B at hs
        subst B
        congr 1
        funext u q
        have he := congrArg (fun f : UniformEdge => f (WithTopology.toTopology ⊥ q))
          (congrFun hm u)
        simpa [edgeMarks, readEdge, u.2] using he

/-- The edge metric has the ball topology already assigned to the frozen carrier. -/
@[instance_reducible] noncomputable instance {T : ℝ} : MetricSpace (EdgeSkeleton T) :=
  MetricSpace.ofDistTopology edgeDist edgeDist_self edgeDist_comm edgeDist_triangle
    (ballTopology_open_iff edgeDist edgeDist_self edgeDist_triangle) edgeDist_separates

theorem edgeDist_eq_dist {T : ℝ} (A B : EdgeSkeleton T) : dist A B = edgeDist A B := rfl

/-- Restrict each shape to a closed separable family of tuples of edge marks. -/
abbrev RestrictedEdges (T : ℝ) (C : (n : Finset Word) → Set (n → UniformEdge)) :=
  {S : EdgeSkeleton T // edgeMarks S.nodes S ∈ C S.nodes}

private def restrictedEdgeCoords {T : ℝ} {C : (n : Finset Word) → Set (n → UniformEdge)}
    (n : Finset Word) (S : {S : RestrictedEdges T C // S.1.nodes = n}) :
    {A : Skeleton T // A.nodes = n} × C n :=
  ⟨⟨S.1.1.toSkeleton, S.2⟩, ⟨edgeMarks n S.1.1, by
    have h := S.1.2
    cases S with
    | mk S hn =>
      change S.1.nodes = n at hn
      subst n
      exact h⟩⟩

private theorem restrictedEdgeCoords_uniform {T : ℝ}
    {C : (n : Finset Word) → Set (n → UniformEdge)} (n : Finset Word) :
    IsUniformInducing (restrictedEdgeCoords (T := T) (C := C) n) := by
  have he (A B : {S : RestrictedEdges T C // S.1.nodes = n}) :
      dist A B = min 1 (dist A.1.1.toSkeleton B.1.1.toSkeleton +
        dist (edgeMarks n A.1.1) (edgeMarks n B.1.1)) :=
    edgeDist_eq A.2 B.2
  refine Metric.isUniformInducing_iff.2 ⟨Metric.uniformContinuous_iff.2 ?_, ?_⟩
  · intro ε hε
    refine ⟨min 1 ε, lt_min zero_lt_one hε, fun A B h => ?_⟩
    rw [he] at h
    have h' := ((min_lt_iff.mp h).resolve_left (not_lt_of_ge (min_le_left _ _))).trans_le
      (min_le_right _ _)
    change max (dist A.1.1.toSkeleton B.1.1.toSkeleton)
      (dist (edgeMarks n A.1.1) (edgeMarks n B.1.1)) < ε
    exact (max_le (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)).trans_lt h'
  · intro ε hε
    refine ⟨ε / 2, by positivity, fun {A B} h => ?_⟩
    change max (dist A.1.1.toSkeleton B.1.1.toSkeleton)
      (dist (edgeMarks n A.1.1) (edgeMarks n B.1.1)) < ε / 2 at h
    rw [he]
    exact (min_le_right _ _).trans_lt (by
      linarith [lt_of_le_of_lt (le_max_left _ _) h, lt_of_le_of_lt (le_max_right _ _) h])

private theorem restrictedEdgeCoords_surj {T : ℝ}
    {C : (n : Finset Word) → Set (n → UniformEdge)} (n : Finset Word) :
    Function.Surjective (restrictedEdgeCoords (T := T) (C := C) n) := by
  rintro ⟨⟨S, hS⟩, ⟨p, hp⟩⟩
  subst n
  let Q := (WithTopology.equiv unitInterval ⊥).symm
  let E : EdgeSkeleton T := {
    toSkeleton := S
    path := fun u q => p u (Q q)
    bounded := fun u => by
      obtain ⟨M, hM⟩ := (p u).map_bounded'
      refine ⟨M + |p u (Q 0)|, ?_⟩
      rintro _ ⟨q, rfl⟩
      calc
        |p u (Q q)| = dist (p u (Q q)) 0 := by simp
        _ ≤ dist (p u (Q q)) (p u (Q 0)) + dist (p u (Q 0)) 0 := dist_triangle _ _ _
        _ ≤ M + |p u (Q 0)| := add_le_add (hM _ _) (by simp) }
  have he : edgeMarks S.nodes E = p := by
    funext u
    apply BoundedContinuousFunction.ext
    intro q
    simp [edgeMarks, E, readEdge, u.2, Q, WithTopology.equiv]
  have hE : E ∈ {S : EdgeSkeleton T | edgeMarks S.nodes S ∈ C S.nodes} := by
    change edgeMarks S.nodes E ∈ C S.nodes
    rwa [he]
  refine ⟨⟨⟨E, hE⟩, rfl⟩, Prod.ext rfl (Subtype.ext he)⟩

/-- Each closed separable restriction of the mark tuples, indexed by the countable set
of shapes, gives a Polish restricted edge skeleton space. -/
theorem restrictedEdges_polish {T : ℝ}
    (C : (n : Finset Word) → Set (n → UniformEdge))
    (hc : ∀ n, IsClosed (C n)) (hs : ∀ n, SeparableSpace (C n)) :
    PolishSpace (RestrictedEdges T C) := by
  let shape : RestrictedEdges T C → Finset Word := fun S => S.1.nodes
  have : CompleteSpace (RestrictedEdges T C) :=
    complete_of_separated_fibers shape
      (fun A B hab => by
        by_contra h
        change edgeDist A.1 B.1 < 1 at hab
        change A.1.nodes ≠ B.1.nodes at h
        simp [edgeDist, h] at hab)
      (fun n => by
        let : CompleteSpace {S : Skeleton T // S.nodes = n} :=
          (skeletonCoords_isUniformInducing n).completeSpace (skeletonCoords_isClosed_range n).isComplete
        let : CompleteSpace (C n) := (hc n).isComplete.completeSpace_coe
        exact ((restrictedEdgeCoords_uniform (T := T) (C := C) n).completeSpace_congr
          (restrictedEdgeCoords_surj n)).mpr inferInstance)
  have : SeparableSpace (RestrictedEdges T C) :=
    separable_of_separable_fibers shape fun n => by
      let : SeparableSpace {S : Skeleton T // S.nodes = n} :=
        (skeletonCoords_isUniformInducing n).isUniformEmbedding.isEmbedding.separableSpace
      let : SeparableSpace (C n) := hs n
      exact (restrictedEdgeCoords_uniform (T := T) (C := C) n).isUniformEmbedding.isEmbedding.separableSpace
  infer_instance

/-! ## Càdlàg reconstruction and its Borel measurability -/

private theorem atomMap_continuous {α β : Type*} [TopologicalSpace β] (s : Multiset α)
    (f : α → β → ℝ≥0) (hf : ∀ u ∈ s, Continuous (f u)) :
    Continuous (fun t => (⟨s.map (fun u => f u t)⟩ : Atoms)) := by
  refine continuous_iff_continuousAt.2 fun t => Metric.tendsto_nhds.2 fun ε hε => ?_
  have hall : ∀ᶠ r in 𝓝 t, ∀ u ∈ s, dist (f u r) (f u t) < ε / 2 := by
    classical
    simpa only [Multiset.mem_toFinset] using
      (s.toFinset.eventually_all).2 (fun u hu =>
        Metric.tendsto_nhds.1 ((hf u (Multiset.mem_toFinset.mp hu)).tendsto t) _ (half_pos hε))
  exact hall.mono fun r hr =>
    (atomDist_map_le s (fun u => f u r) (fun u => f u t) (half_pos hε).le
      (fun u hu => (hr u hu).le)).trans_lt (half_lt_self hε)

private theorem right_threshold {T : ℝ} (t : Time T) (z : ℝ) :
    ∀ᶠ s : Time T in 𝓝[>] t, (z ≤ (s : ℝ) ↔ z ≤ (t : ℝ)) := by
  by_cases hz : z ≤ (t : ℝ)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact iff_of_true (hz.trans (le_of_lt hs)) hz
  · have h := (continuous_subtype_val.continuousWithinAt (s := Ioi t)).eventually_lt_const
      (lt_of_not_ge hz)
    exact h.mono fun _ hs => iff_of_false (not_le_of_gt hs) hz

private theorem left_threshold {T : ℝ} (t : Time T) (z : ℝ) :
    ∀ᶠ s : Time T in 𝓝[<] t, (z ≤ (s : ℝ) ↔ z < (t : ℝ)) := by
  by_cases hz : z < (t : ℝ)
  · have h := (continuous_subtype_val.continuousWithinAt (s := Iio t)).eventually_const_lt hz
    exact h.mono fun _ hs => iff_of_true hs.le hz
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact iff_of_false (not_le_of_gt ((show (s : ℝ) < t from hs).trans_le (le_of_not_gt hz))) hz

private def aliveLeft (c : Cell) (t : ℝ) : Prop :=
  c.birth < t ∧ ∀ z, c.division = some z → t ≤ z

private theorem alive_right {T : ℝ} (t : Time T) (c : Cell) :
    ∀ᶠ s : Time T in 𝓝[>] t, alive c s ↔ alive c t := by
  have hb := right_threshold t c.birth
  cases h : c.division with
  | none => simpa [alive, h] using hb
  | some z =>
    filter_upwards [hb, right_threshold t z] with s hs hz
    simp only [alive, h, Option.some.injEq, forall_eq', ← not_le]
    exact and_congr hs (not_congr hz)

private theorem alive_left {T : ℝ} (t : Time T) (c : Cell) :
    ∀ᶠ s : Time T in 𝓝[<] t, alive c s ↔ aliveLeft c t := by
  have hb := left_threshold t c.birth
  cases h : c.division with
  | none => simpa [alive, aliveLeft, h] using hb
  | some z =>
    filter_upwards [hb, left_threshold t z] with s hs hz
    simp only [alive, aliveLeft, h, Option.some.injEq, forall_eq']
    exact and_congr hs (not_le.symm.trans ((not_congr hz).trans not_lt))

private def massesOn {T : ℝ} (S : Skeleton T) (L : Finset Word) (t : ℝ) : Atoms :=
  ⟨L.val.map fun u => ((cell S.data u).mass + t - (cell S.data u).birth).toNNReal⟩

private theorem massesOn_continuous {T : ℝ} (S : Skeleton T) (L : Finset Word) :
    Continuous (massesOn S L) := by
  apply atomMap_continuous
  intro u _
  refine Metric.continuous_iff.2 fun t ε hε => ⟨ε, hε, fun s hs => ?_⟩
  refine (toNNReal_gap _ _).trans_lt ?_
  rw [Real.dist_eq] at hs
  convert hs using 2; ring

private def continuumTree {T : ℝ} (S : Skeleton T) : SampleTree := ⟨S.data, none⟩

private theorem population_isCadlag_of_clock {T : ℝ} (S : Skeleton T) (a : SampleTree)
    (hclock : IsCadlag (fun t : Time T => grid a t)) :
    IsCadlag (fun t : Time T => population a S t) := by
  classical
  have hagree {t : Time T} {l : Filter (Time T)} (P : Word → Prop)
      (h : ∀ᶠ s : Time T in l, ∀ u ∈ S.nodes, alive (cell S.data u) s ↔ P u) :
      (fun s : Time T => population a S s) =ᶠ[l]
        fun s => massesOn S (S.nodes.filter P) (grid a s) := by
    filter_upwards [h] with s hs
    have he : S.nodes.filter (fun u => alive (cell S.data u) s) = S.nodes.filter P := by
      ext u
      simp only [Finset.mem_filter]
      exact and_congr_right (hs u)
    unfold population massesOn
    exact congrArg (fun L : Finset Word =>
      (⟨L.val.map fun u => ((cell S.data u).mass + grid a s - (cell S.data u).birth).toNNReal⟩ :
        Atoms)) he
  constructor
  · intro t
    let P := fun u => alive (cell S.data u) t
    have h := hagree (t := t) P (S.nodes.eventually_all.2 fun u _ => alive_right t _)
    have hcont := ((massesOn_continuous S (S.nodes.filter P)).tendsto (grid a t)).comp
      (hclock.isRightContinuous t)
    exact hcont.congr' h.symm
  · intro t
    let P := fun u => aliveLeft (cell S.data u) t
    have h := hagree (t := t) P (S.nodes.eventually_all.2 fun u _ => alive_left t _)
    obtain ⟨z, hz⟩ := hclock.tendsto_nhdsLT t
    exact ⟨_, (((massesOn_continuous S (S.nodes.filter P)).tendsto z).comp hz).congr' h.symm⟩

/-- Finite skeletons reconstruct càdlàg continuum-growth populations, with the
post-event value at birth and division times. -/
theorem population_continuum_isCadlag {T : ℝ} (S : Skeleton T) :
    IsCadlag (fun t : Time T => population ⟨S.data, none⟩ S t) :=
  population_isCadlag_of_clock S (continuumTree S) continuous_subtype_val.isCadlag

/-- The continuum-growth population path reconstructed from a skeleton. -/
def reconstructPopulation {T : ℝ} (S : Skeleton T) : MassPath T :=
  ⟨fun t => population ⟨S.data, none⟩ S t, population_continuum_isCadlag S⟩

private def gridTree {T : ℝ} (N : ℝ) (S : Skeleton T) : SampleTree := ⟨S.data, some N⟩

private theorem grid_clock_isCadlag {T N : ℝ} (hN : 0 < N) (S : Skeleton T) :
    IsCadlag (fun t : Time T => grid (gridTree N S) t) := by
  let f : Time T → ℝ := fun t => N * (t : ℝ)
  have hf : Continuous f := continuous_const.mul continuous_subtype_val
  have hmono : StrictMono f := fun _ _ h => mul_lt_mul_of_pos_left h hN
  let g : ℤ → ℝ := fun z => (z.toNat : ℝ) / N
  have hgrid (t : Time T) : grid (gridTree N S) t = g ⌊f t⌋ := by
    simp [grid, gridTree, f, g, Int.floor_toNat]
  simp_rw [hgrid]
  constructor
  · intro t
    have ht : Tendsto f (𝓝[>] t) (𝓝[≥] f t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hf.tendsto t).mono_left nhdsWithin_le_nhds)
        ((show ∀ᶠ s in 𝓝[>] t, s ∈ Ioi t from self_mem_nhdsWithin).mono
          fun _ hs => (hmono hs).le)
    exact ((tendsto_pure_pure _ _).comp ((tendsto_floor_right_pure_floor _).comp ht)).mono_right
      (pure_le_nhds _)
  · intro t
    have ht : Tendsto f (𝓝[<] t) (𝓝[<] f t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((hf.tendsto t).mono_left nhdsWithin_le_nhds)
        ((show ∀ᶠ s in 𝓝[<] t, s ∈ Iio t from self_mem_nhdsWithin).mono
          fun _ hs => hmono hs)
    exact ⟨g (⌈f t⌉ - 1),
      ((tendsto_pure_pure _ _).comp ((tendsto_floor_left_pure_ceil_sub_one _).comp ht)).mono_right
        (pure_le_nhds _)⟩

/-- The grid-clock population reconstructed from a finite skeleton is càdlàg. -/
theorem population_grid_isCadlag {T N : ℝ} (hN : 0 < N) (S : Skeleton T) :
    IsCadlag (fun t : Time T => population ⟨S.data, some N⟩ S t) :=
  population_isCadlag_of_clock S (gridTree N S) (grid_clock_isCadlag hN S)

/-- The grid-clock population path reconstructed from a skeleton at positive scale. -/
def reconstructGridPopulation {T N : ℝ} (hN : 0 < N) (S : Skeleton T) : MassPath T :=
  ⟨fun t => population ⟨S.data, some N⟩ S t, population_grid_isCadlag hN S⟩

private def gridKnot {T N : ℝ} (hT : 0 ≤ T) (hN : 0 < N)
    (i : Fin (⌊N * T⌋₊ + 1)) : Time T :=
  ⟨(i.val : ℝ) / N, ⟨by positivity,
    (div_le_iff₀ hN).2 (by
      calc
        (i.val : ℝ) ≤ ⌊N * T⌋₊ := Nat.cast_le.mpr (Nat.le_of_lt_succ i.2)
        _ ≤ N * T := Nat.floor_le (mul_nonneg hN.le hT)
        _ = T * N := mul_comm _ _)⟩⟩

private theorem grid_eq_of_fixed_knots {T N : ℝ} (hT : 0 ≤ T) (hN : 0 < N)
    (σ : Time T ≃o Time T) (hσ : ∀ i, σ (gridKnot hT hN i) = gridKnot hT hN i)
    (S S' : Skeleton T) (t : Time T) :
    grid (gridTree N S) t = grid (gridTree N S') (σ t) := by
  have hin (s : Time T) : ⌊N * (s : ℝ)⌋₊ < ⌊N * T⌋₊ + 1 :=
    Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_left s.2.2 hN.le))
  have he (i : Fin (⌊N * T⌋₊ + 1)) (s : Time T) :
      gridKnot hT hN i ≤ s ↔ i.val ≤ ⌊N * (s : ℝ)⌋₊ := by
    change (i.val : ℝ) / N ≤ (s : ℝ) ↔ _
    rw [div_le_iff₀ hN]
    exact (show (i.val : ℝ) ≤ (s : ℝ) * N ↔ (i.val : ℝ) ≤ N * (s : ℝ) by
      simp only [mul_comm (s : ℝ) N]).trans (Nat.le_floor_iff (mul_nonneg hN.le s.2.1)).symm
  have hpair (i : Fin (⌊N * T⌋₊ + 1)) :
      i.val ≤ ⌊N * (t : ℝ)⌋₊ ↔ i.val ≤ ⌊N * (σ t : ℝ)⌋₊ := by
    rw [← he i t, ← he i (σ t)]
    conv_rhs => rw [← hσ i, OrderIso.le_iff_le]
  have hfloor : ⌊N * (t : ℝ)⌋₊ = ⌊N * (σ t : ℝ)⌋₊ := le_antisymm
    ((hpair ⟨_, hin t⟩).mp le_rfl) ((hpair ⟨_, hin (σ t)⟩).mpr le_rfl)
  simp [grid, gridTree, hfloor]

private theorem measurable_of_countable_cover {X Y I : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [Countable I] (s : I → Set X) (f : X → Y)
    (hcover : ∀ x, ∃ i, x ∈ s i) (hs : ∀ i, MeasurableSet (s i))
    (hf : ∀ i, Measurable fun x : s i => f x) : Measurable f := by
  intro U hU
  have he : f ⁻¹' U = ⋃ i, Subtype.val '' ((fun x : s i => f x) ⁻¹' U) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := hcover x
      exact mem_iUnion.mpr ⟨i, ⟨⟨x, hi⟩, hx, rfl⟩⟩
    · intro hx
      obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hx
      exact hy
  rw [he]
  exact MeasurableSet.iUnion fun i =>
    ((MeasurableEmbedding.subtype_coe (hs i)).measurableSet_image).2 (hf i hU)

private abbrev ShapeFiber (T : ℝ) (n : Finset Word) := {S : Skeleton T // S.nodes = n}

private abbrev EventLabel (n : Finset Word) (I : Type*) := Option (Option ((n ⊕ n) ⊕ I))

private def labeledEvent {T : ℝ} {n : Finset Word} {I : Type*} (K : I → Time T)
    (S : ShapeFiber T n) : EventLabel n I → ℝ
  | none => 0
  | some none => T
  | some (some (.inl u)) => skeletonEventTime S.1 (u.map Subtype.val Subtype.val)
  | some (some (.inr i)) => K i

private theorem labeledEvent_continuous {T : ℝ} {n : Finset Word} {I : Type*}
    (K : I → Time T) (u : EventLabel n I) :
    Continuous (fun S : ShapeFiber T n => labeledEvent K S u) := by
  have h := (skeletonCoords_isUniformInducing (T := T) n).uniformContinuous.continuous
  rcases u with (_ | (_ | ((u | u) | i)))
  · exact continuous_const
  · exact continuous_const
  · exact ((continuous_apply u).fst).comp h
  · exact ((continuous_apply u).snd.snd).comp h
  · exact continuous_const

private theorem labeledEvent_mem {T : ℝ} (hT : 0 ≤ T) {n : Finset Word} {I : Type*}
    (K : I → Time T) (S : ShapeFiber T n) (u : EventLabel n I) :
    labeledEvent K S u ∈ Icc 0 T := by
  rcases u with (_ | (_ | ((u | u) | i)))
  · exact ⟨le_rfl, hT⟩
  · exact ⟨hT, le_rfl⟩
  · exact eventTime_mem S.1 (.inl ⟨u, S.2.symm ▸ u.2⟩)
  · exact eventTime_mem S.1 (.inr ⟨u, S.2.symm ▸ u.2⟩)
  · exact (K i).2

private def orderPiece {T : ℝ} (n : Finset Word) {I : Type*} (K : I → Time T)
    (r : EventLabel n I → EventLabel n I → Bool) : Set (ShapeFiber T n) :=
  {S | ∀ u v, (labeledEvent K S u < labeledEvent K S v ↔ r u v = true)}

private theorem orderPiece_measurable {T : ℝ} {n : Finset Word} {I : Type*} [Finite I]
    [MeasurableSpace (ShapeFiber T n)] [BorelSpace (ShapeFiber T n)]
    (K : I → Time T) (r : EventLabel n I → EventLabel n I → Bool) :
    MeasurableSet (orderPiece n K r) := by
  classical
  unfold orderPiece
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun u => MeasurableSet.iInter fun v => ?_
  cases hr : r u v
  · simpa [hr] using measurableSet_le (labeledEvent_continuous K v).measurable
      (labeledEvent_continuous K u).measurable
  · simpa [hr] using measurableSet_lt (labeledEvent_continuous K u).measurable
      (labeledEvent_continuous K v).measurable

private theorem reconstruction_continuous_on_piece {T : ℝ} (n : Finset Word)
    {I : Type*} [Finite I] (K : I → Time T) (r : EventLabel n I → EventLabel n I → Bool)
    (a : Skeleton T → SampleTree) (p : Skeleton T → MassPath T)
    (hp : ∀ S (t : Time T), (p S).value t = population (a S) S t)
    (hclock : ∀ A B (σ : Time T ≃o Time T), (∀ i, σ (K i) = K i) →
      ∀ t : Time T, |grid (a A) t - grid (a B) (σ t)| ≤ |(σ t : ℝ) - t|) :
    Continuous (fun S : orderPiece n K r => p S.1.1) := by
  refine continuous_iff_continuousAt.2 fun B => Metric.tendsto_nhds.2 fun ε hε => ?_
  have hT := ((B.1.1.bounds [] B.1.1.plane.1).1.1).trans
    ((B.1.1.bounds [] B.1.1.plane.1).1.2)
  let δ := ε / 4
  have hδ : 0 < δ := div_pos hε (by norm_num)
  have hevent (u : EventLabel n I) :
      Continuous (fun S : orderPiece n K r => labeledEvent K S.1 u) :=
    (labeledEvent_continuous K u).comp continuous_subtype_val
  have hmass (u : n) :
      Continuous (fun S : orderPiece n K r => (cell S.1.1.data u).mass) :=
    ((continuous_apply u).snd.fst.comp
      (skeletonCoords_isUniformInducing (T := T) n).uniformContinuous.continuous).comp
      continuous_subtype_val
  have htδ : ∀ᶠ S in 𝓝 B, ∀ u, |labeledEvent K B.1 u - labeledEvent K S.1 u| ≤ δ :=
    eventually_all.2 fun u =>
      (Metric.tendsto_nhds.1 ((hevent u).tendsto B) δ hδ).mono fun S h => by
        rw [Real.dist_eq, abs_sub_comm] at h
        exact h.le
  have hmδ : ∀ᶠ S in 𝓝 B, ∀ u : n, |(cell S.1.1.data u).mass - (cell B.1.1.data u).mass| ≤ δ :=
    eventually_all.2 fun u =>
      (Metric.tendsto_nhds.1 ((hmass u).tendsto B) δ hδ).mono fun _ h => le_of_lt h
  filter_upwards [htδ, hmδ] with A htimes hmasses
  have ho (u v : EventLabel n I) :
      labeledEvent K A.1 u < labeledEvent K A.1 v ↔ labeledEvent K B.1 u < labeledEvent K B.1 v :=
    (A.2 u v).trans (B.2 u v).symm
  have hEq (u v : EventLabel n I) :
      labeledEvent K A.1 u = labeledEvent K A.1 v ↔ labeledEvent K B.1 u = labeledEvent K B.1 v := by
    simp only [eq_iff_le_not_lt, ← not_lt]
    exact and_congr (not_congr (ho v u)) (not_congr (ho u v))
  obtain ⟨σ, hσ, hd⟩ := align_closed_events hT hδ.le
    (labeledEvent K A.1) (labeledEvent K B.1) (labeledEvent_mem hT K A.1) (labeledEvent_mem hT K B.1)
    (fun i => hEq i none) (fun i => hEq i (some none)) ho htimes
  let castNode (u : A.1.1.nodes) : n := ⟨(u : Word),
    Eq.mp (congrArg (fun m : Finset Word => (u : Word) ∈ m) A.1.2) u.2⟩
  have hmatch (i : A.1.1.nodes ⊕ A.1.1.nodes) :
      (σ ⟨skeletonEventTime A.1.1 (i.map Subtype.val Subtype.val), eventTime_mem A.1.1 i⟩ : ℝ) =
        skeletonEventTime B.1.1 (i.map Subtype.val Subtype.val) := by
    cases i with
    | inl u => exact hσ (some (some (.inl (.inl (castNode u)))))
    | inr u => exact hσ (some (some (.inl (.inr (castNode u)))))
  have hfixed (i : I) : σ (K i) = K i := Subtype.ext (hσ (some (some (.inr i))))
  have hbound (t : Time T) : atomDist ((p A.1.1).value t) ((p B.1.1).value (σ t)) ≤ 3 * δ := by
    rw [hp, hp]
    have h := population_gap_of_alignment hδ.le hδ.le A.1.1 B.1.1 (a A.1.1) (a B.1.1)
      (A.1.2.trans B.1.2.symm) σ hmatch
      (fun u hu => htimes (some (some (.inl (.inl (castNode ⟨u, hu⟩))))))
      (fun u hu => hmasses (castNode ⟨u, hu⟩)) t
      ((hclock _ _ σ hfixed t).trans (hd t))
    linarith
  have hsmall : 3 * δ < ε := by dsimp [δ]; linarith
  have hsmall' : δ < ε := (le_of_lt (show δ < 3 * δ by linarith)).trans_lt hsmall
  exact (j1_le_timeChange_bounds hT _ _ σ hd hbound).trans_lt (max_lt hsmall' hsmall)

private theorem measurable_reconstruction_with_knots {T : ℝ} {I : Type*} [Finite I]
    (K : I → Time T) (a : Skeleton T → SampleTree) (p : Skeleton T → MassPath T)
    (hp : ∀ S (t : Time T), (p S).value t = population (a S) S t)
    (hclock : ∀ A B (σ : Time T ≃o Time T), (∀ i, σ (K i) = K i) →
      ∀ t : Time T, |grid (a A) t - grid (a B) (σ t)| ≤ |(σ t : ℝ) - t|) :
    @Measurable (Skeleton T) (MassPath T) (borel _) (borel _) p := by
  classical
  let : MeasurableSpace (Skeleton T) := borel _
  let : MeasurableSpace (MassPath T) := borel _
  let : BorelSpace (Skeleton T) := ⟨rfl⟩
  let : BorelSpace (MassPath T) := ⟨rfl⟩
  refine measurable_of_countable_cover (fun n => {S : Skeleton T | S.nodes = n})
    p (fun S => ⟨S.nodes, rfl⟩) (fun n => ?_) (fun n => ?_)
  · apply IsOpen.measurableSet
    refine Metric.isOpen_iff.2 fun S hS => ⟨1, zero_lt_one, fun A hA => ?_⟩
    change S.nodes = n at hS
    change skeletonDist A S < 1 at hA
    change A.nodes = n
    by_contra h
    have he : A.nodes ≠ S.nodes := fun he => h (he.trans hS)
    exact (lt_irrefl (1 : ℝ)) (skeletonDist_eq_one_of_nodes_ne he ▸ hA)
  · refine measurable_of_countable_cover (orderPiece n K) (fun S : ShapeFiber T n =>
      p S.1) (fun S => ?_) (orderPiece_measurable K) (fun r => ?_)
    · exact ⟨fun u v => decide (labeledEvent K S u < labeledEvent K S v), fun u v => by simp⟩
    · exact (reconstruction_continuous_on_piece n K r a p hp hclock).measurable

/-- The reconstructed continuum population is Borel measurable into the actual J₁
path topology, including on skeletons with simultaneous or endpoint events. -/
theorem measurable_reconstructPopulation (T : ℝ) :
    @Measurable (Skeleton T) (MassPath T) (borel _) (borel _) reconstructPopulation :=
  measurable_reconstruction_with_knots (I := Empty) (fun e => e.elim)
    continuumTree reconstructPopulation (fun _ _ => rfl) (fun _ _ σ _ t => by
      simp [grid, continuumTree, abs_sub_comm])

/-- At a fixed positive mesh scale the reconstructed population is Borel measurable.
The order pieces include the locations of the grid clock's jumps. -/
theorem measurable_reconstructGridPopulation {T N : ℝ} (hT : 0 ≤ T) (hN : 0 < N) :
    @Measurable (Skeleton T) (MassPath T) (borel _) (borel _) (reconstructGridPopulation hN) :=
  measurable_reconstruction_with_knots (gridKnot hT hN)
    (gridTree N) (reconstructGridPopulation hN) (fun _ _ => rfl) (fun A B σ hσ t => by
      rw [grid_eq_of_fixed_knots hT hN σ hσ A B, sub_self, abs_zero]
      exact abs_nonneg _)

/-! ## Endpoint and grid specializations -/

/-- At horizon zero the initial atom comparison suffices even for skeletons with divisions
at zero. For a fixed shape, only the leaves are alive, and all birth times are zero. -/
theorem finiteEvent_j1_tendsto_zero_horizon
    {α : Type*} {l : Filter α} (A : α → Skeleton 0) (B : Skeleton 0)
    (a : α → SampleTree) (b : SampleTree) (p : α → MassPath 0) (q : MassPath 0)
    (hp : ∀ k (t : Time 0), (p k).value t = population (a k) (A k) t)
    (hq : ∀ t : Time 0, q.value t = population b B t)
    (hn : ∀ᶠ k in l, (A k).nodes = B.nodes)
    (hmass : ∀ u : B.nodes, Tendsto (fun k => (cell (A k).data u).mass) l
      (𝓝 ((cell B.data u).mass))) :
    Tendsto (fun k => j1 (p k) q) l (𝓝 0) := by
  classical
  let t : Time 0 := ⟨0, by simp⟩
  rw [j1_tendsto_zero_iff_initial_tendsto]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hm : ∀ᶠ k in l, ∀ u : B.nodes,
      |(cell (A k).data u).mass - (cell B.data u).mass| ≤ ε / 2 :=
    eventually_all.2 fun u => (Metric.tendsto_nhds.1 (hmass u) _ (half_pos hε)).mono
      fun _ h => le_of_lt h
  have hb (S : Skeleton 0) {u : Word} (hu : u ∈ S.nodes) :
      (cell S.data u).birth = 0 :=
    le_antisymm (S.bounds u hu).1.2 (S.bounds u hu).1.1
  have hl (S : Skeleton 0) {u : Word} (hu : u ∈ S.nodes) :
      alive (cell S.data u) 0 ↔ 0 :: u ∉ S.nodes := by
    unfold alive
    rw [← division_some_iff hu, hb S hu]
    cases he : (cell S.data u).division with
    | none => simp
    | some r =>
      have h := (S.time_bounds u r he).2
      simp [not_lt_of_ge h]
  have hg (S : SampleTree) : grid S 0 = 0 := by
    cases h : S.scale <;> simp [grid, h]
  filter_upwards [hn, hm] with k hk hmk
  change dist (atomDist ((p k).value t) (q.value t)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (atomDist_nonneg _ _), hp k t, hq t]
  let L := B.nodes.filter fun u => 0 :: u ∉ B.nodes
  have hL (S : Skeleton 0) (hs : S.nodes = B.nodes) :
      S.nodes.filter (fun u => alive (cell S.data u) (t : ℝ)) = L := by
    ext u
    simp only [L, Finset.mem_filter, ← hs]
    exact and_congr_right (fun hu => hl S hu)
  unfold population
  rw [hL (A k) hk, hL B rfl]
  apply (atomDist_map_le L.val _ _ (half_pos hε).le ?_).trans_lt (half_lt_self hε)
  intro u hu
  have huB := (Finset.mem_filter.mp (Finset.mem_def.mpr hu)).1
  have huA : u ∈ (A k).nodes := hk.symm ▸ huB
  refine (toNNReal_gap _ _).trans ?_
  simpa only [show (t : ℝ) = 0 from rfl, hg, hb _ huA, hb _ huB, add_zero, sub_zero] using
    hmk ⟨u, huB⟩

/-- A grid-clock reconstruction converges in J₁ when the mesh tends to zero and the
limiting divisions are distinct and lie strictly inside the horizon. -/
theorem finiteEvent_grid_j1_tendsto {T : ℝ} (hT : 0 < T)
    {α : Type*} {l : Filter α} (A : α → Skeleton T) (B : Skeleton T)
    (a : α → SampleTree) (p : α → MassPath T)
    (hp : ∀ k (t : Time T), (p k).value t = population (a k) (A k) t)
    (N : α → ℝ) (hN : ∀ k, 0 < N k) (hscale : ∀ k, (a k).scale = some (N k))
    (hmesh : Tendsto (fun k => 1 / N k) l (𝓝 0))
    (hn : ∀ᶠ k in l, (A k).nodes = B.nodes)
    (hinterior : ∀ u : {u : Word // 0 :: u ∈ B.nodes},
      (cell B.data u).division.getD T ∈ Ioo 0 T)
    (hdistinct : Function.Injective (fun u : {u : Word // 0 :: u ∈ B.nodes} =>
      (cell B.data u).division.getD T))
    (hdivide : ∀ u : {u : Word // 0 :: u ∈ B.nodes},
      Tendsto (fun k => (cell (A k).data u).division.getD T) l
        (𝓝 ((cell B.data u).division.getD T)))
    (hmass : ∀ u : B.nodes, Tendsto (fun k => (cell (A k).data u).mass) l
      (𝓝 ((cell B.data u).mass))) :
    Tendsto (fun k => j1 (p k) (reconstructPopulation B)) l (𝓝 0) :=
  finiteEvent_j1_tendsto hT A B a (continuumTree B) p (reconstructPopulation B) hp
    (fun _ => rfl) _ hmesh (fun k t => grid_error_le (hscale k) (hN k) t.2.1)
    rfl hn hinterior hdistinct hdivide hmass

/-- Closing any separable family of mark tuples on each shape gives a Polish
restriction containing the corresponding edge skeleton observations. -/
theorem restrictedEdges_closure_polish {T : ℝ}
    (C : (n : Finset Word) → Set (n → UniformEdge)) (hs : ∀ n, IsSeparable (C n)) :
    PolishSpace (RestrictedEdges T (fun n => closure (C n))) :=
  restrictedEdges_polish _ (fun _ => isClosed_closure) fun n => (hs n).closure.separableSpace

/-- At continuum scale the normalized edge mark is affine in its lifetime fraction,
including the endpoint of a divided edge. -/
theorem edgeValue_continuum {a : SampleTree} (ha : a.scale = none)
    (T : ℝ) (v : Cell) (q : unitInterval) :
    edgeValue a T v q = v.mass + (q : ℝ) * (v.division.getD T - v.birth) := by
  unfold edgeValue
  split
  · rename_i h
    rw [h.1]
    simp [ha]; ring
  · simp only [grid, ha, Option.elim_none]
    ring

/-- Replacing the continuum clock by the floor clock perturbs a normalized edge mark
by at most one mesh width, including the divided parent's left endpoint value. -/
theorem edgeValue_grid_error_le {a b : SampleTree} {T N : ℝ}
    (ha : a.scale = some N) (hb : b.scale = none) (hN : 0 < N)
    (v : Cell) (hbirth : 0 ≤ v.birth) (hend : v.birth ≤ v.division.getD T)
    (q : unitInterval) :
    |edgeValue a T v q - edgeValue b T v q| ≤ 1 / N := by
  rw [edgeValue_continuum hb]
  unfold edgeValue
  split
  · rename_i h
    have hq : (q : ℝ) = 1 := congrArg (fun r : unitInterval => (r : ℝ)) h.1
    simp only [ha, Option.elim_some, hq, one_mul]
    rw [show v.mass + v.division.getD T - v.birth - 1 / N -
      (v.mass + (v.division.getD T - v.birth)) = -(1 / N) by ring]
    rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ 1 / N)]
  · let s := v.birth + (q : ℝ) * (v.division.getD T - v.birth)
    have hs : 0 ≤ s := add_nonneg hbirth (mul_nonneg q.2.1 (sub_nonneg.mpr hend))
    have he : v.mass + grid a s - v.birth -
        (v.mass + (q : ℝ) * (v.division.getD T - v.birth)) = grid a s - s := by
      dsimp [s]
      ring
    change |v.mass + grid a s - v.birth -
      (v.mass + (q : ℝ) * (v.division.getD T - v.birth))| ≤ 1 / N
    rw [he]
    exact grid_error_le ha hN hs

/-- A cell born at a mesh point has nonnegative mass on the floor clock throughout
its lifetime, including at its birth point. -/
theorem grid_mass_nonneg {a : SampleTree} {N t : ℝ} {v : Cell}
    (ha : a.scale = some N) (hN : 0 < N) (hy : 0 ≤ v.mass)
    (j : ℕ) (hbirth : v.birth = (j : ℝ) / N) (halive : alive v t) :
    0 ≤ v.mass + grid a t - v.birth := by
  have hj : (j : ℝ) ≤ N * t := by
    rw [mul_comm]
    exact (div_le_iff₀ hN).mp (hbirth ▸ halive.1)
  have htime : v.birth ≤ grid a t := by
    rw [hbirth]
    simp only [grid, ha, Option.elim_some]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_floor hj)) hN.le
  linarith

/-- Affine functions of the normalized lifetime fraction, with the uniform metric. -/
def affineUniformEdge (a : ℝ × ℝ) : UniformEdge :=
  BoundedContinuousFunction.mkOfDiscrete
    (fun q => a.1 + (WithTopology.ofTopology q : unitInterval).val * a.2) |a.2| fun q r => by
      let x := (WithTopology.ofTopology q : unitInterval)
      let y := (WithTopology.ofTopology r : unitInterval)
      change dist (a.1 + (x : ℝ) * a.2) (a.1 + (y : ℝ) * a.2) ≤ _
      rw [Real.dist_eq, show a.1 + (x : ℝ) * a.2 - (a.1 + (y : ℝ) * a.2) =
        ((x : ℝ) - y) * a.2 by ring, abs_mul]
      have h : |(x : ℝ) - y| ≤ 1 :=
        abs_le.mpr ⟨by linarith [x.2.1, y.2.2], by linarith [x.2.2, y.2.1]⟩
      exact (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans_eq (one_mul _)

private theorem affineUniformEdge_continuous : Continuous affineUniformEdge := by
  refine Metric.continuous_iff.2 fun a ε hε => ⟨ε / 2, half_pos hε, fun b h => ?_⟩
  have hd : dist (affineUniformEdge b) (affineUniformEdge a) ≤ 2 * dist b a := by
    apply (BoundedContinuousFunction.dist_le (by positivity)).2
    intro r
    let q := (WithTopology.ofTopology r : unitInterval)
    change |b.1 + (q : ℝ) * b.2 - (a.1 + (q : ℝ) * a.2)| ≤ 2 * dist b a
    rw [show b.1 + (q : ℝ) * b.2 - (a.1 + (q : ℝ) * a.2) =
      (b.1 - a.1) + (q : ℝ) * (b.2 - a.2) by ring]
    have h₁ : |b.1 - a.1| ≤ dist b a := le_max_left _ _
    have h₂ : |b.2 - a.2| ≤ dist b a := le_max_right _ _
    have hmul : |(q : ℝ) * (b.2 - a.2)| ≤ |b.2 - a.2| := by
      rw [abs_mul, abs_of_nonneg q.2.1]
      exact (mul_le_mul_of_nonneg_right q.2.2 (abs_nonneg _)).trans_eq (one_mul _)
    exact (abs_add_le _ _).trans (by linarith)
  exact hd.trans_lt (by linarith)

/-- The mark tuples of all affine edges on a fixed shape. -/
def affineEdgeMarks (n : Finset Word) : Set (n → UniformEdge) :=
  range (fun v : n → ℝ × ℝ => fun u => affineUniformEdge (v u))

/-- Every continuum edge observation belongs to the affine family on its shape. -/
theorem edgeMarks_mem_affine {T : ℝ} {S : EdgeSkeleton T} {a : SampleTree}
    (ha : a.scale = none) (h : IsEdges T a S) :
    edgeMarks S.nodes S ∈ affineEdgeMarks S.nodes := by
  refine ⟨fun u => ((cell S.data u).mass,
    (cell S.data u).division.getD T - (cell S.data u).birth), ?_⟩
  funext u
  apply BoundedContinuousFunction.ext
  intro q
  rw [show edgeMarks S.nodes S u q = S.path u (WithTopology.ofTopology q) by
    simp [edgeMarks, readEdge, u.2], h.2, edgeValue_continuum ha]
  rfl

/-- Closing the affine mark tuples together with any countable family of additional
marks on each shape gives a Polish space containing both families. -/
theorem affineAndCountableEdges_polish {T : ℝ}
    (C : (n : Finset Word) → Set (n → UniformEdge)) (hC : ∀ n, (C n).Countable) :
    PolishSpace (RestrictedEdges T (fun n => closure (affineEdgeMarks n ∪ C n))) := by
  apply restrictedEdges_closure_polish
  intro n
  refine IsSeparable.union ?_ (hC n).isSeparable
  exact isSeparable_range (continuous_pi fun u =>
    affineUniformEdge_continuous.comp (continuous_apply u))


/-- Under linear lifetime identification, a continuum edge and a grid edge differ
by at most the errors in birth mass, birth time, and end time plus one mesh width. -/
theorem edgeValue_grid_comparison {a b : SampleTree} {T N : ℝ}
    (ha : a.scale = some N) (hb : b.scale = none) (hN : 0 < N)
    (v w : Cell) (hbirth : 0 ≤ v.birth) (hend : v.birth ≤ v.division.getD T)
    (q : unitInterval) :
    |edgeValue a T v q - edgeValue b T w q| ≤
      |v.mass - w.mass| + |v.birth - w.birth| +
        |v.division.getD T - w.division.getD T| + 1 / N := by
  have hclock := edgeValue_grid_error_le ha hb hN v hbirth hend q
  have hdiff : |edgeValue b T v q - edgeValue b T w q| ≤
      |v.mass - w.mass| + (|v.birth - w.birth| + |v.division.getD T - w.division.getD T|) := by
    rw [edgeValue_continuum hb, edgeValue_continuum hb]
    let d := (v.division.getD T - w.division.getD T) - (v.birth - w.birth)
    rw [show v.mass + (q : ℝ) * (v.division.getD T - v.birth) -
      (w.mass + (q : ℝ) * (w.division.getD T - w.birth)) =
      (v.mass - w.mass) + (q : ℝ) * d by dsimp [d]; ring]
    have hd : |d| ≤ |v.division.getD T - w.division.getD T| + |v.birth - w.birth| := by
      dsimp [d]
      simpa only [abs_neg, ← sub_eq_add_neg] using
        abs_add_le (v.division.getD T - w.division.getD T) (-(v.birth - w.birth))
    have hq : |(q : ℝ) * d| ≤ |d| := by
      rw [abs_mul, abs_of_nonneg q.2.1]
      exact (mul_le_mul_of_nonneg_right q.2.2 (abs_nonneg d)).trans_eq (one_mul _)
    exact (abs_add_le _ _).trans (by linarith)
  have h := dist_triangle (edgeValue a T v q) (edgeValue b T v q) (edgeValue b T w q)
  simp only [Real.dist_eq] at h
  linarith


end DerridaRetaux.Genealogy
