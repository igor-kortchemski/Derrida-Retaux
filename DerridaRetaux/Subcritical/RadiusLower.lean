module

public import DerridaRetaux.Subcritical.Radius
public import Mathlib.Data.Nat.Log
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# The lower logarithmic rate at a finite moment radius

This file completes `lem:radius` (`eq:radius-rate`).  For a finite argument `s` above the
uniform moment radius, some generation `j` and some truncation level `M` make the bounded
variable `W = min(X_j, M) - 1/β` (with `β = m - 1`) satisfy `log E[s^W] > 0`.  Exponential
tilting and Chebyshev's inequality bound below the probability that `J` independent copies of
`W` have a sum above `J (a - δ)`.  Placing these copies on the first `J` leaves, in
lexicographic order, of a complete tree of logarithmic height `ℓ` loses at most `J/β + ℓ`
units of mass at the internal ancestors.  Finally `m^r` independent blocks at depth `r` amplify
the block probability.  Together with the upper bounds of `Radius.lean` this identifies both
logarithmic rates with `log (m / R)`.
-/

@[expose] public section

open scoped ENNReal NNReal Topology BigOperators

namespace DerridaRetaux

open Filter Set MeasureTheory ProbabilityTheory

/-! ### Lexicographic prefixes of a complete tree -/

/-- The lexicographic index of a word, the first letter being the most significant digit. -/
def lexIndex (m : ℕ) : (ℓ : ℕ) → (Fin ℓ → Fin m) → ℕ
  | 0, _ => 0
  | ℓ + 1, w => (w 0 : ℕ) * m ^ ℓ + lexIndex m ℓ (Fin.tail w)

@[simp] theorem lexIndex_zero (m : ℕ) (w : Fin 0 → Fin m) : lexIndex m 0 w = 0 := rfl

@[simp] theorem lexIndex_cons (m ℓ : ℕ) (c : Fin m) (w : Fin ℓ → Fin m) :
    lexIndex m (ℓ + 1) (Fin.cons c w) = (c : ℕ) * m ^ ℓ + lexIndex m ℓ w := by
  simp [lexIndex]

/-- Lexicographic indices of words of length `ℓ` lie in `[0, m^ℓ)`. -/
theorem lexIndex_lt (m : ℕ) : ∀ (ℓ : ℕ) (w : Fin ℓ → Fin m), lexIndex m ℓ w < m ^ ℓ
  | 0, _ => by simp
  | ℓ + 1, w => by
      have h := lexIndex_lt m ℓ (Fin.tail w)
      have hw : (w 0 : ℕ) + 1 ≤ m := (w 0).isLt
      simp only [lexIndex]
      calc (w 0 : ℕ) * m ^ ℓ + lexIndex m ℓ (Fin.tail w) < (w 0 : ℕ) * m ^ ℓ + m ^ ℓ := by
            omega
        _ = ((w 0 : ℕ) + 1) * m ^ ℓ := by ring
        _ ≤ m * m ^ ℓ := Nat.mul_le_mul_right _ hw
        _ = m ^ (ℓ + 1) := by ring

/-- The leaves of the first `J` words in lexicographic order. -/
abbrev LexPrefix (m ℓ J : ℕ) : Type := {w : Fin ℓ → Fin m // lexIndex m ℓ w < J}

/-- Splitting a sum over words of positive length according to the first letter. -/
theorem sum_leaf_split {β : Type*} [AddCommMonoid β] (m ℓ : ℕ)
    (f : (Fin (ℓ + 1) → Fin m) → β) :
    ∑ w, f w = ∑ c : Fin m, ∑ w : Fin ℓ → Fin m, f (Fin.cons c w) := by
  calc ∑ w, f w = ∑ jw : Fin m × (Fin ℓ → Fin m), f (Fin.cons jw.1 jw.2) :=
        (Fintype.sum_equiv (leafSplitEquiv m ℓ) _ _ (fun _ => rfl)).symm
    _ = ∑ c : Fin m, ∑ w : Fin ℓ → Fin m, f (Fin.cons c w) :=
        Fintype.sum_prod_type (fun jw : Fin m × (Fin ℓ → Fin m) => f (Fin.cons jw.1 jw.2))

/-- A prefix of length `J` meets the consecutive blocks of length `N` in `min (J - cN) N`
points, which sum to `min J (kN)` over the first `k` blocks. -/
theorem sum_range_min_sub_mul (J N : ℕ) : ∀ k : ℕ,
    ∑ c ∈ Finset.range k, min (J - c * N) N = min J (k * N)
  | 0 => by simp
  | k + 1 => by
      rw [Finset.sum_range_succ, sum_range_min_sub_mul J N k]
      have h : (k + 1) * N = k * N + N := by ring
      rw [h]
      generalize k * N = A
      omega

/-- The number of the first `J` words, for every `J`. -/
theorem sum_lexIndex_lt (m : ℕ) : ∀ (ℓ J : ℕ),
    ∑ w : Fin ℓ → Fin m, (if lexIndex m ℓ w < J then 1 else 0 : ℕ) = min J (m ^ ℓ)
  | 0, J => by
      have h : ∀ w : Fin 0 → Fin m, lexIndex m 0 w = 0 := fun _ => rfl
      simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        pow_zero, smul_eq_mul, one_mul]
      rcases Nat.eq_zero_or_pos J with hJ | hJ
      · subst hJ
        simp
      · rw [ite_eq_left hJ]
        omega
  | ℓ + 1, J => by
      rw [sum_leaf_split]
      simp only [lexIndex_cons]
      have hc : ∀ c : Fin m, ∑ w : Fin ℓ → Fin m,
          (if (c : ℕ) * m ^ ℓ + lexIndex m ℓ w < J then 1 else 0 : ℕ) =
            min (J - (c : ℕ) * m ^ ℓ) (m ^ ℓ) := by
        intro c
        rw [← sum_lexIndex_lt m ℓ (J - (c : ℕ) * m ^ ℓ)]
        apply Finset.sum_congr rfl
        intro w _
        split_ifs <;> omega
      simp only [hc]
      calc ∑ c : Fin m, min (J - (c : ℕ) * m ^ ℓ) (m ^ ℓ)
          = ∑ c ∈ Finset.range m, min (J - c * m ^ ℓ) (m ^ ℓ) :=
            Fin.sum_univ_eq_sum_range (fun c => min (J - c * m ^ ℓ) (m ^ ℓ)) m
        _ = min J (m * m ^ ℓ) := sum_range_min_sub_mul J (m ^ ℓ) m
        _ = min J (m ^ (ℓ + 1)) := by rw [pow_succ']

/-- A lexicographic prefix of length at most `m ^ ℓ` has exactly `J` leaves. -/
theorem card_lexPrefix (m ℓ J : ℕ) (hJ : J ≤ m ^ ℓ) : Fintype.card (LexPrefix m ℓ J) = J := by
  rw [Fintype.card_subtype, Finset.card_filter, sum_lexIndex_lt, min_eq_left hJ]

/-! ### Ancestor counts and the root loss -/

open Classical in
/-- The number of internal vertices having a selected leaf below them. -/
noncomputable def ancCount (m : ℕ) : (ℓ : ℕ) → ((Fin ℓ → Fin m) → Prop) → ℕ
  | 0, _ => 0
  | ℓ + 1, S => (if ∃ w, S w then 1 else 0) +
      ∑ c : Fin m, ancCount m ℓ (fun w => S (Fin.cons c w))

/-- Truncated subtraction of one loses at most one unit. -/
theorem natCast_sub_one_ge (a : ℕ) : (a : ℝ) - 1 ≤ ((a - 1 : ℕ) : ℝ) := by
  cases a with
  | zero => simp
  | succ a => simp

/-- Each internal vertex above a selected leaf removes at most one unit of mass. -/
theorem treeRoot_ge_sum_sub_ancCount (m : ℕ) : ∀ (ℓ : ℕ) (S : (Fin ℓ → Fin m) → Prop)
    (y : LeafArray m ℓ), (∀ w, ¬ S w → y w = 0) →
    (∑ w, (y w : ℝ)) - ancCount m ℓ S ≤ treeRoot m ℓ y
  | 0, S, y, _ => by
      have harg : (fun i : Fin 0 => Fin.elim0 i) = (default : Fin 0 → Fin m) :=
        Subsingleton.elim _ _
      simp [treeRoot_zero, ancCount, harg]
  | ℓ + 1, S, y, hy => by
      have hchild (c : Fin m) := treeRoot_ge_sum_sub_ancCount m ℓ
        (fun w => S (Fin.cons c w)) (fun w => y (Fin.cons c w)) (fun w hw => hy _ hw)
      simp only [treeRoot_succ, ancCount]
      rw [sum_leaf_split]
      by_cases hS : ∃ w, S w
      · rw [ite_eq_left hS]
        have h1 := natCast_sub_one_ge
          (∑ c : Fin m, treeRoot m ℓ (fun w => y (Fin.cons c w)))
        have h2 : (((∑ c : Fin m, treeRoot m ℓ (fun w => y (Fin.cons c w)) : ℕ)) : ℝ) =
            ∑ c : Fin m, (treeRoot m ℓ (fun w => y (Fin.cons c w)) : ℝ) := Nat.cast_sum _ _
        have h3 : (((1 + ∑ c : Fin m, ancCount m ℓ (fun w => S (Fin.cons c w)) : ℕ)) : ℝ) =
            1 + ∑ c : Fin m, (ancCount m ℓ (fun w => S (Fin.cons c w)) : ℝ) := by
          push_cast; ring
        have h4 := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => hchild c)
        rw [Finset.sum_sub_distrib] at h4
        rw [h3]
        linarith
      · rw [ite_eq_right hS]
        have hzero : ∀ w, y w = 0 := fun w => hy w (fun h => hS ⟨w, h⟩)
        have hL : (∑ c : Fin m, ∑ w : Fin ℓ → Fin m, (y (Fin.cons c w) : ℝ)) = 0 := by
          simp [hzero]
        rw [hL]
        have h0 : (0 : ℝ) ≤
            ((∑ c : Fin m, treeRoot m ℓ (fun w => y (Fin.cons c w)) - 1 : ℕ) : ℝ) :=
          Nat.cast_nonneg _
        have h1 : (0 : ℝ) ≤
            ((0 + ∑ c : Fin m, ancCount m ℓ (fun w => S (Fin.cons c w)) : ℕ) : ℝ) :=
          Nat.cast_nonneg _
        linarith

/-- The full complete tree has `(m^ℓ - 1)/(m - 1)` internal vertices. -/
theorem ancCount_true (m : ℕ) (hm : 0 < m) : ∀ ℓ : ℕ,
    ((m : ℝ) - 1) * ancCount m ℓ (fun _ => True) + 1 = (m : ℝ) ^ ℓ
  | 0 => by simp [ancCount]
  | ℓ + 1 => by
      have ih := ancCount_true m hm ℓ
      have hex : ∃ _w : Fin (ℓ + 1) → Fin m, True := ⟨fun _ => ⟨0, hm⟩, trivial⟩
      simp only [ancCount]
      rw [ite_eq_left hex]
      push_cast
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [pow_succ]
      linear_combination (m : ℝ) * ih

/-- No leaf selected, no ancestor. -/
theorem ancCount_false (m : ℕ) : ∀ ℓ : ℕ, ancCount m ℓ (fun _ => False) = 0
  | 0 => by simp [ancCount]
  | ℓ + 1 => by
      have ih := ancCount_false m ℓ
      simp [ancCount, ih]

/-- Summing child budgets along a lexicographic prefix. -/
theorem sum_range_prefix_le {F : ℕ → ℝ} {J N : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (hfull : ∀ c, c * N + N ≤ J → F c ≤ N)
    (hzero : ∀ c, J ≤ c * N → F c ≤ 0)
    (hpart : ∀ c, c * N < J → J < c * N + N → F c ≤ (J : ℝ) - ((c * N : ℕ) : ℝ) + L) :
    ∀ k : ℕ, ∑ c ∈ Finset.range k, F c ≤
      if k * N ≤ J then ((k * N : ℕ) : ℝ) else (J : ℝ) + L
  | 0 => by simp
  | k + 1 => by
      rw [Finset.sum_range_succ]
      have ih := sum_range_prefix_le hL hfull hzero hpart k
      have hk : (k + 1) * N = k * N + N := by ring
      rw [hk]
      by_cases h1 : k * N + N ≤ J
      · have h0 : k * N ≤ J := by omega
        rw [ite_eq_left h0] at ih
        rw [ite_eq_left h1]
        have := hfull k h1
        push_cast at ih this ⊢
        linarith
      · rw [ite_eq_right h1]
        by_cases h0 : k * N ≤ J
        · rw [ite_eq_left h0] at ih
          by_cases h2 : J ≤ k * N
          · have := hzero k h2
            have hJ : (J : ℝ) = ((k * N : ℕ) : ℝ) := by exact_mod_cast le_antisymm h2 h0
            linarith
          · have := hpart k (by omega) (by omega)
            linarith
        · rw [ite_eq_right h0] at ih
          have := hzero k (by omega)
          linarith

/-- The first `J` leaves have at most `J/β + ℓ` internal ancestors, with `β = m - 1`. -/
theorem ancCount_lexIndex_le (m : ℕ) (hm : 0 < m) : ∀ (ℓ J : ℕ),
    ((m : ℝ) - 1) * ancCount m ℓ (fun w => lexIndex m ℓ w < J) ≤ J + ((m : ℝ) - 1) * ℓ
  | 0, J => by simp [ancCount]
  | ℓ + 1, J => by
      have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      have hle : (ancCount m (ℓ + 1) (fun w => lexIndex m (ℓ + 1) w < J) : ℝ) ≤
          1 + ∑ c : Fin m,
            (ancCount m ℓ (fun w => (c : ℕ) * m ^ ℓ + lexIndex m ℓ w < J) : ℝ) := by
        simp only [ancCount, lexIndex_cons]
        push_cast
        split_ifs <;> linarith
      let F : ℕ → ℝ := fun c =>
        ((m : ℝ) - 1) * ancCount m ℓ (fun w => c * m ^ ℓ + lexIndex m ℓ w < J)
      have hfull : ∀ c, c * m ^ ℓ + m ^ ℓ ≤ J → F c ≤ ((m ^ ℓ : ℕ) : ℝ) := by
        intro c hc
        have hpred : (fun w : Fin ℓ → Fin m => c * m ^ ℓ + lexIndex m ℓ w < J) =
            fun _ => True := by
          funext w
          have := lexIndex_lt m ℓ w
          apply propext
          constructor
          · intro _; trivial
          · intro _; omega
        show ((m : ℝ) - 1) * ancCount m ℓ (fun w => c * m ^ ℓ + lexIndex m ℓ w < J) ≤ _
        rw [hpred]
        have := ancCount_true m hm ℓ
        push_cast
        linarith
      have hzero : ∀ c, J ≤ c * m ^ ℓ → F c ≤ 0 := by
        intro c hc
        have hpred : (fun w : Fin ℓ → Fin m => c * m ^ ℓ + lexIndex m ℓ w < J) =
            fun _ => False := by
          funext w
          apply propext
          constructor
          · intro h; omega
          · intro h; exact h.elim
        show ((m : ℝ) - 1) * ancCount m ℓ (fun w => c * m ^ ℓ + lexIndex m ℓ w < J) ≤ 0
        rw [hpred, ancCount_false]
        simp
      have hpart : ∀ c, c * m ^ ℓ < J → J < c * m ^ ℓ + m ^ ℓ →
          F c ≤ (J : ℝ) - ((c * m ^ ℓ : ℕ) : ℝ) + ((m : ℝ) - 1) * ℓ := by
        intro c hc1 hc2
        have hpred : (fun w : Fin ℓ → Fin m => c * m ^ ℓ + lexIndex m ℓ w < J) =
            fun w => lexIndex m ℓ w < J - c * m ^ ℓ := by
          funext w
          apply propext
          omega
        have ih := ancCount_lexIndex_le m hm ℓ (J - c * m ^ ℓ)
        show ((m : ℝ) - 1) * ancCount m ℓ (fun w => c * m ^ ℓ + lexIndex m ℓ w < J) ≤ _
        rw [hpred]
        rw [Nat.cast_sub hc1.le] at ih
        linarith
      have hL : 0 ≤ ((m : ℝ) - 1) * ℓ := mul_nonneg hm1 (Nat.cast_nonneg _)
      have hsum := sum_range_prefix_le (F := F) (J := J) (N := m ^ ℓ) hL hfull hzero hpart m
      have hsumF : ∑ c : Fin m, ((m : ℝ) - 1) *
          (ancCount m ℓ (fun w => (c : ℕ) * m ^ ℓ + lexIndex m ℓ w < J) : ℝ) =
            ∑ c ∈ Finset.range m, F c :=
        Fin.sum_univ_eq_sum_range F m
      have hbound : ∑ c ∈ Finset.range m, F c ≤ J + ((m : ℝ) - 1) * ℓ := by
        refine hsum.trans ?_
        split_ifs with h
        · have : ((m * m ^ ℓ : ℕ) : ℝ) ≤ J := by exact_mod_cast h
          linarith
        · exact le_rfl
      calc ((m : ℝ) - 1) * ancCount m (ℓ + 1) (fun w => lexIndex m (ℓ + 1) w < J)
          ≤ ((m : ℝ) - 1) * (1 + ∑ c : Fin m,
            (ancCount m ℓ (fun w => (c : ℕ) * m ^ ℓ + lexIndex m ℓ w < J) : ℝ)) :=
            mul_le_mul_of_nonneg_left hle hm1
        _ = ((m : ℝ) - 1) + ∑ c : Fin m, ((m : ℝ) - 1) *
            (ancCount m ℓ (fun w => (c : ℕ) * m ^ ℓ + lexIndex m ℓ w < J) : ℝ) := by
            rw [mul_add, mul_one, Finset.mul_sum]
        _ ≤ ((m : ℝ) - 1) + (J + ((m : ℝ) - 1) * ℓ) := by rw [hsumF]; linarith
        _ = J + ((m : ℝ) - 1) * ((ℓ + 1 : ℕ) : ℝ) := by push_cast; ring

/-- The ancestor count of the first `J` leaves, divided form: at most `J/β + ℓ`. -/
theorem ancCount_lexIndex_le_div {m : ℕ} (hm : 2 ≤ m) (ℓ J : ℕ) :
    (ancCount m ℓ (fun w => lexIndex m ℓ w < J) : ℝ) ≤ (J : ℝ) / ((m : ℝ) - 1) + ℓ := by
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hanc := ancCount_lexIndex_le m (by omega) ℓ J
  rw [div_add' _ _ _ hm1.ne', le_div_iff₀ hm1]
  linarith

/-- The manuscript's count: in the complete tree of height `ℓ = ⌈log_m J⌉`, which has at least
`J` leaves, the first `J` leaves in lexicographic order have at most `J/β + ℓ` internal
ancestors, with `β = m - 1`. -/
theorem ancCount_lexIndex_clog_le {m : ℕ} (hm : 2 ≤ m) (J : ℕ) :
    J ≤ m ^ Nat.clog m J ∧
      (ancCount m (Nat.clog m J) (fun w => lexIndex m (Nat.clog m J) w < J) : ℝ) ≤
        (J : ℝ) / ((m : ℝ) - 1) + Nat.clog m J :=
  ⟨Nat.le_pow_clog (by omega) J, ancCount_lexIndex_le_div hm (Nat.clog m J) J⟩

/-- The root of a tree is at least the truncated mass on the first `J` leaves minus
`J/β + ℓ`. -/
theorem treeRoot_ge_prefix_sum {m : ℕ} (hm : 2 ≤ m) (ℓ J M : ℕ) (x : LeafArray m ℓ) :
    (∑ i : LexPrefix m ℓ J, ((min (x i) M : ℕ) : ℝ)) - ((J : ℝ) / ((m : ℝ) - 1) + ℓ) ≤
      treeRoot m ℓ x := by
  let y : LeafArray m ℓ := fun w => if lexIndex m ℓ w < J then min (x w) M else 0
  have hyx : y ≤ x := by
    intro w
    show (if lexIndex m ℓ w < J then min (x w) M else 0) ≤ x w
    split_ifs
    · exact min_le_left _ _
    · exact Nat.zero_le _
  have hy0 : ∀ w, ¬ lexIndex m ℓ w < J → y w = 0 := by
    intro w hw
    show (if lexIndex m ℓ w < J then min (x w) M else 0) = 0
    rw [ite_eq_right hw]
  have hroot := treeRoot_ge_sum_sub_ancCount m ℓ (fun w => lexIndex m ℓ w < J) y hy0
  have hanc' := ancCount_lexIndex_le_div hm ℓ J
  have hmono : (treeRoot m ℓ y : ℝ) ≤ treeRoot m ℓ x := by
    exact_mod_cast treeRoot_mono m ℓ hyx
  have hsum : ∑ w, (y w : ℝ) = ∑ i : LexPrefix m ℓ J, ((min (x i) M : ℕ) : ℝ) := by
    have h1 : ∑ w, (y w : ℝ) =
        ∑ w, (if lexIndex m ℓ w < J then ((min (x w) M : ℕ) : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro w _
      show ((if lexIndex m ℓ w < J then min (x w) M else 0 : ℕ) : ℝ) = _
      split_ifs <;> simp
    rw [h1, ← Finset.sum_filter]
    exact Finset.sum_subtype _ (fun w => by simp) _
  rw [← hsum]
  linarith

/-! ### Elementary estimates -/

/-- The polynomial bound `m ^ clog_m J ≤ m J`. -/
theorem pow_clog_le_mul {m : ℕ} (hm : 2 ≤ m) {J : ℕ} (hJ : 1 ≤ J) :
    m ^ Nat.clog m J ≤ m * J := by
  rcases Nat.lt_or_ge 1 J with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (by omega : 1 < m) h
    have h2 := Nat.clog_pos (by omega : 1 < m) h
    obtain ⟨k, hk⟩ : ∃ k, Nat.clog m J = k + 1 := ⟨Nat.clog m J - 1, by omega⟩
    rw [hk] at h1 ⊢
    simp only [Nat.pred_eq_sub_one, Nat.add_sub_cancel] at h1
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ h1.le
  · have : J = 1 := by omega
    subst this
    simp [Nat.clog_one_right]
    omega

/-- Linear functions are eventually below any increasing exponential. -/
theorem eventually_linear_le_exp (A B : ℝ) {l : ℝ} (hl : 0 < l) :
    ∀ᶠ n : ℕ in atTop, A * n + B ≤ Real.exp (l * n) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (|A| + |B|) / l ^ 2)
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ l * n by positivity)
  have hK : 2 * (|A| + |B|) ≤ l ^ 2 * n := by
    have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < l ^ 2)).mp hN
    nlinarith [mul_le_mul_of_nonneg_right hnN (sq_nonneg l)]
  have hA : A * n ≤ |A| * n := mul_le_mul_of_nonneg_right (le_abs_self A) hn0
  have hB : B ≤ |B| * n := by nlinarith [le_abs_self B, abs_nonneg B]
  have hKn := mul_le_mul_of_nonneg_right hK hn0
  nlinarith [abs_nonneg A, abs_nonneg B, mul_nonneg hl.le hn0]

/-- The amplification inequality `1 - (1 - q)^N ≥ p/2` whenever `p ≤ min(1, N q)`. -/
theorem half_le_one_sub_one_sub_pow {q p : ℝ} {N : ℕ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpq : p ≤ N * q) :
    p / 2 ≤ 1 - (1 - q) ^ N := by
  have hB := one_add_mul_le_pow (show (-2 : ℝ) ≤ q by linarith) N
  have hprod : (1 - q) ^ N * (1 + q) ^ N ≤ 1 := by
    rw [← mul_pow]
    apply pow_le_one₀ <;> nlinarith
  have hy0 : 0 ≤ (1 - q) ^ N := pow_nonneg (by linarith) N
  have h1 : (1 - q) ^ N * (1 + N * q) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hB hy0) hprod
  have h2 : (1 - q) ^ N * (1 + p) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (show 1 + p ≤ 1 + N * q by linarith) hy0
    linarith
  by_contra hcon
  have h3 : (1 - p / 2) * (1 + p) < (1 - q) ^ N * (1 + p) :=
    mul_lt_mul_of_pos_right (by linarith [not_le.mp hcon]) (by linarith)
  nlinarith

/-! ### Exponential tilting of a bounded variable -/

/-- Integrability of bounded measurable functions under a finite measure. -/
theorem integrable_of_abs_le {α : Type*} [MeasurableSpace α] {ρ : Measure α} [IsFiniteMeasure ρ]
    {f : α → ℝ} (hf : Measurable f) {K : ℝ} (hK : ∀ x, |f x| ≤ K) : Integrable f ρ :=
  Integrable.of_bound hf.aestronglyMeasurable K (Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs] using hK x)

/-- Exponentials of a bounded measurable function are integrable under a finite measure. -/
theorem integrable_exp_mul_of_abs_le {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    [IsFiniteMeasure ρ] {W : α → ℝ} (hW : Measurable W) {C : ℝ} (hC : ∀ x, |W x| ≤ C)
    (b : ℝ) : Integrable (fun x => Real.exp (b * W x)) ρ := by
  apply integrable_of_abs_le (f := fun x => Real.exp (b * W x))
    (Real.measurable_exp.comp (hW.const_mul b)) (K := Real.exp (|b| * C))
  intro x
  rw [Real.abs_exp]
  apply Real.exp_le_exp.mpr
  calc b * W x ≤ |b * W x| := le_abs_self _
    _ = |b| * |W x| := abs_mul _ _
    _ ≤ |b| * C := mul_le_mul_of_nonneg_left (hC x) (abs_nonneg b)

/-- The logarithmic moment generating function `log E[e^{θ W}]`. -/
noncomputable def tiltLogMGF {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (θ : ℝ)
    (W : Ω → ℝ) : ℝ :=
  Real.log (∫ x, Real.exp (θ * W x) ∂ν)

/-- The mean of `W` under the exponential tilt `e^{θ W}`. -/
noncomputable def tiltMean {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (θ : ℝ)
    (W : Ω → ℝ) : ℝ :=
  ∫ x, W x ∂(ν.tilted fun x => θ * W x)

/-- Cramér's lower bound for a sum of `J` independent bounded variables: with `χ` the
logarithmic moment generating function at `θ` and `a` the tilted mean, the sum exceeds
`J (a - δ)` with probability at least `exp(J(χ - θ(a + δ)))/2`, once `J δ² ≥ 2 C²`. -/
theorem measure_pi_sum_gt_lower {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    (ν : Measure Ω) [IsProbabilityMeasure ν] {W : Ω → ℝ} (hW : Measurable W) {C : ℝ}
    (hC : ∀ x, |W x| ≤ C) {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hJ : 2 * C ^ 2 ≤ (Fintype.card ι : ℝ) * δ ^ 2) :
    ENNReal.ofReal (Real.exp ((Fintype.card ι : ℝ) *
        (tiltLogMGF ν θ W - θ * (tiltMean ν θ W + δ))) / 2) ≤
      Measure.pi (fun _ : ι => ν)
        {x | (Fintype.card ι : ℝ) * (tiltMean ν θ W - δ) < ∑ i, W (x i)} := by
  set J : ℝ := (Fintype.card ι : ℝ) with hJdef
  set T : Measure Ω := ν.tilted (fun x => θ * W x) with hTdef
  set a : ℝ := tiltMean ν θ W with hadef
  set Z : ℝ := ∫ x, Real.exp (θ * W x) ∂ν with hZdef
  have hint : Integrable (fun x => Real.exp (θ * W x)) ν := integrable_exp_mul_of_abs_le hW hC θ
  have : IsProbabilityMeasure T := isProbabilityMeasure_tilted hint
  have hZpos : 0 < Z := integral_exp_pos hint
  have hχ : tiltLogMGF ν θ W = Real.log Z := rfl
  have hJpos : 0 < J := by rw [hJdef]; exact_mod_cast Fintype.card_pos
  have hWT : Integrable W T := integrable_of_abs_le hW hC
  -- the mean of the sum under the product tilt
  have hmean : ∫ y, ∑ i, W (y i) ∂(Measure.pi fun _ : ι => T) = J * a := by
    rw [integral_finsetSum (f := fun i (y : ι → Ω) => W (y i)) _ (fun i _ =>
      (measurePreserving_eval (fun _ : ι => T) i).integrable_comp_of_integrable hWT)]
    have heval (i : ι) : ∫ y : ι → Ω, W (y i) ∂(Measure.pi fun _ : ι => T) = a :=
      integral_comp_eval (μ := fun _ : ι => T) hW.aestronglyMeasurable
    simp only [heval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hJdef]
  -- the variance of the sum under the product tilt
  have hmem : ∀ _ : ι, MemLp W 2 T := fun _ =>
    MemLp.of_bound hW.aestronglyMeasurable C (Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs] using hC x)
  have hvarW : variance W T ≤ C ^ 2 := by
    have h := variance_le_sq_of_bounded (μ := T) (a := -C) (b := C)
      (Eventually.of_forall fun x => abs_le.mp (hC x)) hW.aemeasurable
    calc variance W T ≤ ((C - -C) / 2) ^ 2 := h
      _ = C ^ 2 := by ring
  have hvar : variance (fun x : ι → Ω => ∑ i, W (x i)) (Measure.pi fun _ : ι => T) ≤
      J * C ^ 2 := by
    have hfun : (fun x : ι → Ω => ∑ i, W (x i)) = ∑ i, fun x : ι → Ω => W (x i) := by
      ext x
      simp [Finset.sum_apply]
    have hsum := variance_sum_pi (μ := fun _ : ι => T) (X := fun _ : ι => W) hmem
    beta_reduce at hsum
    rw [hfun, hsum]
    calc ∑ _i : ι, variance W T ≤ ∑ _i : ι, C ^ 2 := Finset.sum_le_sum fun i _ => hvarW
      _ = J * C ^ 2 := by simp [hJdef]
  -- Chebyshev under the product tilt
  have hcheb := measure_pi_good_event_lower (fun _ : ι => T) (fun _ : ι => W) (fun _ => hW)
    (C := fun _ => C) (fun _ x => hC x) (c := J * δ) (by positivity)
  beta_reduce at hcheb
  rw [hmean] at hcheb
  set E : Set (ι → Ω) := {x | |(∑ i, W (x i)) - J * a| < J * δ} with hEdef
  have hratio : variance (fun x : ι → Ω => ∑ i, W (x i)) (Measure.pi fun _ : ι => T) /
      (J * δ) ^ 2 ≤ 2⁻¹ := by
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ J * C ^ 2 := hvar
      _ ≤ 2⁻¹ * (J * δ) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hJ hJpos.le]
  have h2 : ENNReal.ofReal (2⁻¹ : ℝ) = 2⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos two_pos]
    simp
  have hPTE : (2⁻¹ : ℝ≥0∞) ≤ Measure.pi (fun _ : ι => T) E := by
    refine le_trans ?_ hcheb
    calc (2⁻¹ : ℝ≥0∞) = 1 - 2⁻¹ := ENNReal.one_sub_inv_two.symm
      _ ≤ 1 - ENNReal.ofReal (variance (fun x : ι → Ω => ∑ i, W (x i))
            (Measure.pi fun _ : ι => T) / (J * δ) ^ 2) := by
        apply tsub_le_tsub_left
        rw [← h2]
        exact ENNReal.ofReal_le_ofReal hratio
  -- measurability of the good event
  have hS : Measurable fun x : ι → Ω => ∑ i, W (x i) :=
    Finset.measurable_sum _ (fun i _ => hW.comp (measurable_pi_apply i))
  have hEmeas : MeasurableSet E :=
    measurableSet_lt (continuous_abs.measurable.comp (hS.sub_const _)) measurable_const
  -- change of measure
  have hintneg : ∀ _ : ι, Integrable (fun x => Real.exp (-(θ * W x))) T := fun _ => by
    simpa [neg_mul] using integrable_exp_mul_of_abs_le (ρ := T) hW hC (-θ)
  have hnorm : ∫ y, Real.exp ((-(fun x => θ * W x)) y) ∂T = Z⁻¹ := by
    rw [hTdef, integral_exp_tilted]
    simp [hZdef]
  have hc : ∀ x ∈ E, ENNReal.ofReal (Real.exp (J * (Real.log Z - θ * (a + δ)))) ≤
      ∏ i : ι, tiltDensity T (-(fun x => θ * W x)) (x i) := by
    intro x hx
    have hfac : ∀ i, tiltDensity T (-(fun x => θ * W x)) (x i) =
        ENNReal.ofReal (Real.exp (Real.log Z - θ * W (x i))) := by
      intro i
      rw [tiltDensity, hnorm]
      congr 1
      simp only [Pi.neg_apply]
      rw [div_inv_eq_mul, Real.exp_sub, Real.exp_log hZpos, Real.exp_neg]
      ring
    simp only [hfac]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hx' : |(∑ i, W (x i)) - J * a| < J * δ := hx
    have hlt := (abs_lt.mp hx').2
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, ← hJdef]
    nlinarith [mul_lt_mul_of_pos_left hlt hθ]
  have hsub : E ⊆ {x | J * (a - δ) < ∑ i, W (x i)} := by
    intro x hx
    have hx' : |(∑ i, W (x i)) - J * a| < J * δ := hx
    have := (abs_lt.mp hx').1
    show J * (a - δ) < ∑ i, W (x i)
    linarith
  have hchange := measure_pi_le_of_neg_tilted_density (fun _ : ι => ν)
    (fun _ : ι => fun x => θ * W x) (fun _ => hW.const_mul θ) (fun _ => hint)
    hintneg E hEmeas (J * (Real.log Z - θ * (a + δ))) hc
  calc ENNReal.ofReal (Real.exp (J * (tiltLogMGF ν θ W - θ * (a + δ))) / 2)
      = ENNReal.ofReal (Real.exp (J * (Real.log Z - θ * (a + δ)))) * 2⁻¹ := by
        rw [hχ, div_eq_mul_inv, ENNReal.ofReal_mul (Real.exp_pos _).le, h2]
    _ ≤ ENNReal.ofReal (Real.exp (J * (Real.log Z - θ * (a + δ)))) *
        Measure.pi (fun _ : ι => T) E := by gcongr
    _ ≤ Measure.pi (fun _ : ι => ν) E := hchange
    _ ≤ Measure.pi (fun _ : ι => ν) {x | J * (a - δ) < ∑ i, W (x i)} := measure_mono hsub

/-! ### The block estimate -/

/-- Restricting a product of probability measures to a subset of coordinates. -/
theorem measurePreserving_restrict_subtype {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (p : ι → Prop) [DecidablePred p] (ν : Measure α) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun (x : ι → α) (i : Subtype p) => x i)
      (Measure.pi fun _ : ι => ν) (Measure.pi fun _ : Subtype p => ν) :=
  measurePreserving_fst.comp (measurePreserving_piEquivPiSubtypeProd (fun _ : ι => ν) p)

/-- The truncated, recentred leaf variable `min k M - 1/β`, with `β = m - 1`. -/
noncomputable def truncCentered (m M : ℕ) (k : ℕ) : ℝ :=
  ((min k M : ℕ) : ℝ) - ((m : ℝ) - 1)⁻¹

/-- The truncated, recentred variable is bounded by `M + 1`. -/
theorem truncCentered_abs_le {m : ℕ} (hm : 2 ≤ m) (M k : ℕ) :
    |truncCentered m M k| ≤ (M : ℝ) + 1 := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hinv : 0 < ((m : ℝ) - 1)⁻¹ := inv_pos.mpr (by linarith)
  have hinv1 : ((m : ℝ) - 1)⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).mpr hm1
  have hmin : ((min k M : ℕ) : ℝ) ≤ M := by exact_mod_cast min_le_right k M
  have hmin0 : (0 : ℝ) ≤ ((min k M : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [truncCentered, abs_le]
  constructor <;> linarith

/-- The block estimate: `J` truncated copies on the first `J` leaves of a tree of height `ℓ`
produce a root mass at least `T` with the Cramér probability. -/
theorem block_tail_lower {m : ℕ} (hm : 2 ≤ m) (ν : PMF ℕ) (M ℓ J T : ℕ) (hJ1 : 1 ≤ J)
    (hJ : J ≤ m ^ ℓ) {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hJδ : 2 * ((M : ℝ) + 1) ^ 2 ≤ (J : ℝ) * δ ^ 2)
    (hT : (T : ℝ) + ℓ ≤ (J : ℝ) * (tiltMean ν.toMeasure θ (truncCentered m M) - δ)) :
    ENNReal.ofReal (Real.exp ((J : ℝ) * (tiltLogMGF ν.toMeasure θ (truncCentered m M) -
        θ * (tiltMean ν.toMeasure θ (truncCentered m M) + δ))) / 2) ≤
      ((step m)^[ℓ] ν).toMeasure {k | T ≤ k} := by
  have hcard : Fintype.card (LexPrefix m ℓ J) = J := card_lexPrefix m ℓ J hJ
  have : Nonempty (LexPrefix m ℓ J) := Fintype.card_pos_iff.mp (by omega)
  have hcr := measure_pi_sum_gt_lower (ι := LexPrefix m ℓ J) ν.toMeasure
    (measurable_of_countable (truncCentered m M)) (truncCentered_abs_le hm M) hθ hδ
    (by rw [hcard]; exact hJδ)
  rw [hcard] at hcr
  refine hcr.trans ?_
  set E : Set (LexPrefix m ℓ J → ℕ) := {y | (J : ℝ) *
      (tiltMean ν.toMeasure θ (truncCentered m M) - δ) <
        ∑ i, truncCentered m M (y i)} with hEdef
  have hmp : MeasurePreserving (fun (x : LeafArray m ℓ) (i : LexPrefix m ℓ J) => x i)
      (Measure.pi fun _ : Fin ℓ → Fin m => ν.toMeasure)
      (Measure.pi fun _ : LexPrefix m ℓ J => ν.toMeasure) :=
    measurePreserving_restrict_subtype _ _
  have hEmeas : MeasurableSet E := (Set.to_countable E).measurableSet
  rw [← hmp.measure_preimage hEmeas.nullMeasurableSet]
  have hlaw := treeRoot_law m (by omega) ν ℓ
  calc Measure.pi (fun _ : Fin ℓ → Fin m => ν.toMeasure)
        ((fun (x : LeafArray m ℓ) (i : LexPrefix m ℓ J) => x i) ⁻¹' E)
      ≤ Measure.pi (fun _ : Fin ℓ → Fin m => ν.toMeasure) (treeRoot m ℓ ⁻¹' {k | T ≤ k}) := by
        apply measure_mono
        intro x hx
        have hx' : (J : ℝ) * (tiltMean ν.toMeasure θ (truncCentered m M) - δ) <
            ∑ i : LexPrefix m ℓ J, truncCentered m M (x i) := hx
        have hroot := treeRoot_ge_prefix_sum hm ℓ J M x
        have hsumW : ∑ i : LexPrefix m ℓ J, truncCentered m M (x i) =
            (∑ i : LexPrefix m ℓ J, ((min (x i) M : ℕ) : ℝ)) - J * ((m : ℝ) - 1)⁻¹ := by
          simp only [truncCentered]
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
        have hTlt : (T : ℝ) < treeRoot m ℓ x := by
          rw [div_eq_mul_inv] at hroot
          linarith
        show T ≤ treeRoot m ℓ x
        exact_mod_cast hTlt.le
    _ = ((step m)^[ℓ] ν).toMeasure {k | T ≤ k} := by
        rw [← hlaw, Measure.map_apply (measurable_treeRoot m ℓ) MeasurableSet.of_discrete]

/-! ### Amplification by independent blocks -/

/-- Survival is the measure of the positive integers. -/
theorem extSurvival_eq_toMeasure (m : ℕ) (μ : PMF ℕ) (n : ℕ) :
    extSurvival m μ n = (iteratedLaw m μ n).toMeasure {k | 0 < k} := by
  have hset : {k : ℕ | 0 < k} = {0}ᶜ := by
    ext k
    simp [Nat.pos_iff_ne_zero]
  rw [hset, prob_compl_eq_one_sub (measurableSet_singleton 0),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 0)]
  rfl

/-- `m^r` independent blocks, each reaching mass `r + 1` with probability at least `q`, give a
positive root with probability at least `p/2` whenever `p ≤ min(1, m^r q)`. -/
theorem measure_pos_ge_of_tail {m : ℕ} (hm : 1 ≤ m) (ρ : PMF ℕ) (r : ℕ) {q p : ℝ}
    (hq : ENNReal.ofReal q ≤ ρ.toMeasure {k | r + 1 ≤ k})
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpq : p ≤ (m : ℝ) ^ r * q) :
    ENNReal.ofReal (p / 2) ≤ ((step m)^[r] ρ).toMeasure {k | 0 < k} := by
  have hlow := measure_treeRoot_pos_lower (H := r) hm ρ
  set A := ρ.toMeasure {k | r + 1 ≤ k} with hA
  have hAtop : A ≠ ∞ := measure_ne_top _ _
  have hA1 : A ≤ 1 := MeasureTheory.prob_le_one
  set q' := A.toReal with hq'
  have hqq' : q ≤ q' := (ENNReal.ofReal_le_iff_le_toReal hAtop).mp hq
  have hq'1 : q' ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top hA1
    simpa using this
  have hq'0 : 0 ≤ q' := ENNReal.toReal_nonneg
  have hcompl : ρ.toMeasure {k | k < r + 1} = ENNReal.ofReal (1 - q') := by
    have hset : {k : ℕ | k < r + 1} = {k | r + 1 ≤ k}ᶜ := by
      ext k
      simp
    rw [hset, prob_compl_eq_one_sub MeasurableSet.of_discrete, ENNReal.ofReal_sub _ hq'0,
      ENNReal.ofReal_one, hq', ENNReal.ofReal_toReal hAtop]
  rw [hcompl, ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (pow_nonneg (by linarith) _)] at hlow
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hlow
  apply half_le_one_sub_one_sub_pow hq'0 hq'1 hp0 hp1
  rw [Nat.cast_pow]
  exact hpq.trans (mul_le_mul_of_nonneg_left hqq' (by positivity))

/-! ### The lower bound above the radius -/

/-- Above the radius, a truncated generation has a tilted moment `E[s^W] > 1`. -/
theorem exists_trunc_integral_gt_one {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ) {s : ℝ} (hs : 1 < s)
    (hsR : momentRadius m μ < ENNReal.ofReal s) :
    ∃ j M : ℕ, 1 < ∫ k, Real.exp (Real.log s * truncCentered m M k)
      ∂(iteratedLaw m μ j).toMeasure := by
  obtain ⟨j, hj⟩ := exists_extPGF_gt_above_momentRadius hm μ hs hsR
  obtain ⟨M, hM⟩ := exists_map_min_extPGF_gt hj
  refine ⟨j, M, ?_⟩
  set ν := iteratedLaw m μ j with hν
  set c : ℝ := ((m : ℝ) - 1)⁻¹ with hcdef
  have hs0 : 0 < s := zero_lt_one.trans hs
  rw [extPGF_map] at hM
  have hterm_ne (k : ℕ) : ν k * ENNReal.ofReal s ^ min k M ≠ ∞ :=
    ENNReal.mul_ne_top (PMF.apply_ne_top ν k) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hsum_ne : ∑' k, ν k * ENNReal.ofReal s ^ min k M ≠ ∞ := by
    apply ne_top_of_le_ne_top (b := ENNReal.ofReal s ^ M)
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    calc ∑' k, ν k * ENNReal.ofReal s ^ min k M ≤ ∑' k, ν k * ENNReal.ofReal s ^ M := by
          apply ENNReal.tsum_le_tsum
          intro k
          gcongr
          all_goals first
            | exact ENNReal.one_le_ofReal.mpr hs.le
            | exact min_le_right k M
      _ = ENNReal.ofReal s ^ M := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hreal : s ^ c < ∑' k, (ν k).toReal * s ^ min k M := by
    have h1 := (ENNReal.ofReal_lt_iff_lt_toReal (Real.rpow_nonneg hs0.le c) hsum_ne).mp hM
    have h2 : (∑' k, ν k * ENNReal.ofReal s ^ min k M).toReal =
        ∑' k, (ν k).toReal * s ^ min k M := by
      rw [ENNReal.tsum_toReal_eq hterm_ne]
      congr 1
      ext k
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hs0.le]
    rwa [h2] at h1
  have hexp (k : ℕ) : Real.exp (Real.log s * truncCentered m M k) =
      s ^ min k M * Real.exp (-(Real.log s * c)) := by
    rw [truncCentered, mul_sub, Real.exp_sub, Real.exp_neg, div_eq_mul_inv]
    congr 1
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log hs0]
  have hint : Integrable (fun k => Real.exp (Real.log s * truncCentered m M k)) ν.toMeasure :=
    integrable_exp_mul_of_abs_le (measurable_of_countable _) (truncCentered_abs_le hm M) _
  rw [PMF.integral_eq_tsum ν _ hint]
  simp_rw [smul_eq_mul, hexp, ← mul_assoc]
  rw [tsum_mul_right]
  have hsc : s ^ c = Real.exp (Real.log s * c) := Real.rpow_def_of_pos hs0 c
  rw [hsc] at hreal
  rw [Real.exp_neg, ← div_eq_mul_inv, one_lt_div (Real.exp_pos _)]
  exact hreal

/-- One generation of the lower bound: a block of height `ℓ` carrying `J` truncated copies of
generation `j`, followed by `m^r` independent blocks. -/
theorem survival_ge_of_block {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ) (j M n J ℓ r : ℕ)
    {θ δ χ a p : ℝ} (hθ : 0 < θ) (hδ : 0 < δ)
    (hχdef : tiltLogMGF (iteratedLaw m μ j).toMeasure θ (truncCentered m M) = χ)
    (hadef : tiltMean (iteratedLaw m μ j).toMeasure θ (truncCentered m M) = a)
    (hJ1 : 1 ≤ J) (hJℓ : J ≤ m ^ ℓ) (hr : r + ℓ + j = n)
    (hJδ : 2 * ((M : ℝ) + 1) ^ 2 ≤ (J : ℝ) * δ ^ 2)
    (hT : (r : ℝ) + 1 + ℓ ≤ (J : ℝ) * (a - δ))
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hpq : p ≤ (m : ℝ) ^ r * (Real.exp ((J : ℝ) * (χ - θ * (a + δ))) / 2)) :
    ENNReal.ofReal (p / 2) ≤ extSurvival m μ n := by
  subst hχdef hadef
  have hT' : ((r + 1 : ℕ) : ℝ) + ℓ ≤ (J : ℝ) *
      (tiltMean (iteratedLaw m μ j).toMeasure θ (truncCentered m M) - δ) := by
    push_cast
    exact hT
  have hblock := block_tail_lower hm (iteratedLaw m μ j) M ℓ J (r + 1) hJ1 hJℓ hθ hδ hJδ hT'
  have hamp := measure_pos_ge_of_tail (by omega : 1 ≤ m)
    ((step m)^[ℓ] (iteratedLaw m μ j)) r hblock hp0 hp1 hpq
  have hiter : (step m)^[r] ((step m)^[ℓ] (iteratedLaw m μ j)) = iteratedLaw m μ n := by
    simp only [iteratedLaw]
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, ← hr, add_assoc]
  rw [extSurvival_eq_toMeasure, ← hiter]
  exact hamp

/-- For every finite `s` above the radius with `m ≤ s`, survival is eventually at least
`(m/s)^n / 2`.  No moment hypothesis is needed for this direction. -/
theorem eventually_survival_ge_of_radius_lt {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ) {s : ℝ}
    (hs : 1 < s) (hms : (m : ℝ) ≤ s) (hsR : momentRadius m μ < ENNReal.ofReal s) :
    ∀ᶠ n in atTop, ENNReal.ofReal (((m : ℝ) / s) ^ n / 2) ≤ extSurvival m μ n := by
  obtain ⟨j, M, hZ⟩ := exists_trunc_integral_gt_one hm μ hs hsR
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hθ : 0 < Real.log s := Real.log_pos hs
  have hχ : 0 < tiltLogMGF (iteratedLaw m μ j).toMeasure (Real.log s) (truncCentered m M) :=
    Real.log_pos hZ
  have ha : tiltLogMGF (iteratedLaw m μ j).toMeasure (Real.log s) (truncCentered m M) /
      Real.log s ≤ tiltMean (iteratedLaw m μ j).toMeasure (Real.log s) (truncCentered m M) :=
    tilt_integral_mean_lower _ (measurable_of_countable _) (truncCentered_abs_le hm M) hθ
  have hpow : ∀ n : ℕ, ((m : ℝ) / s) ^ n = Real.exp (n * (Real.log m - Real.log s)) := by
    intro n
    rw [Real.exp_nat_mul, Real.exp_sub, Real.exp_log hm0, Real.exp_log hs0]
  have hp0 : ∀ n : ℕ, 0 ≤ ((m : ℝ) / s) ^ n := fun n => by positivity
  have hp1 : ∀ n : ℕ, ((m : ℝ) / s) ^ n ≤ 1 := fun n =>
    pow_le_one₀ (by positivity) ((div_le_one hs0).mpr hms)
  have hL : 0 < Real.log m := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hmpow : ∀ r : ℕ, (m : ℝ) ^ r = Real.exp (r * Real.log m) := fun r => by
    rw [Real.exp_nat_mul, Real.exp_log hm0]
  have hlogpow : ∀ ℓ J : ℕ, 0 < J → m ^ ℓ ≤ m * J →
      (ℓ : ℝ) * Real.log m ≤ Real.log m + Real.log J := by
    intro ℓ J hJ hℓJ
    have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ
    have h1 : ((m : ℝ)) ^ ℓ ≤ m * J := by exact_mod_cast hℓJ
    have h2 := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow, Real.log_mul hm0.ne' hJpos.ne'] at h2
  -- from now on the tilt parameters are opaque
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, Real.log s = θ := ⟨_, rfl⟩
  rw [hθdef] at hθ hχ ha hpow
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, Real.log m = L := ⟨_, rfl⟩
  rw [hLdef] at hL hpow hmpow hlogpow
  obtain ⟨χ, hχdef⟩ : ∃ χ : ℝ,
      tiltLogMGF (iteratedLaw m μ j).toMeasure θ (truncCentered m M) = χ := ⟨_, rfl⟩
  rw [hχdef] at hχ ha
  obtain ⟨a, hadef⟩ : ∃ a : ℝ,
      tiltMean (iteratedLaw m μ j).toMeasure θ (truncCentered m M) = a := ⟨_, rfl⟩
  rw [hadef] at ha
  -- the fixed parameters
  have hapos : 0 < a := lt_of_lt_of_le (div_pos hχ hθ) ha
  have hθa : χ ≤ θ * a := by
    rw [div_le_iff₀ hθ] at ha
    linarith
  obtain ⟨δ, hδ, hδa, hθδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ a / 2 ∧ 4 * θ * δ ≤ χ := by
    refine ⟨min (a / 2) (χ / (4 * θ)), lt_min (half_pos hapos) (div_pos hχ (by positivity)),
      min_le_left _ _, ?_⟩
    have h := min_le_right (a / 2) (χ / (4 * θ))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = a - δ := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκdef]; linarith
  have hθδ' : 0 < θ * δ := mul_pos hθ hδ
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = θ * (a + δ) - χ := ⟨_, rfl⟩
  have hD : 0 < D := by
    rw [hDdef]
    nlinarith
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = θ - D / κ := ⟨_, rfl⟩
  have hDκ : D / κ = θ - γ := by rw [hγdef]; ring
  have hγ : 0 < γ := by
    have h1 : D < θ * κ := by
      rw [hDdef, hκdef]
      nlinarith
    have h2 : D / κ < θ := by rwa [div_lt_iff₀ hκ]
    linarith
  obtain ⟨γ', hγ', hγγ', hγL⟩ : ∃ γ' : ℝ, 0 < γ' ∧ γ' ≤ γ ∧ γ' ≤ L / 2 :=
    ⟨min γ (L / 2), lt_min hγ (half_pos hL), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨K, hK0, hKge⟩ : ∃ K : ℝ, 0 ≤ K ∧ j * L + L + θ - γ + D + Real.log 2 ≤ K :=
    ⟨max 0 (j * L + L + θ - γ + D + Real.log 2), le_max_left _ _, le_max_right _ _⟩
  have hev := eventually_linear_le_exp (Real.exp K / κ) (Real.exp K * (1 / κ + 1)) hγ'
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (κ * (2 * ((M : ℝ) + 1) ^ 2 / δ ^ 2))
  filter_upwards [hev, eventually_ge_atTop (N₁ + 2 * j + 2)] with n hexp hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnR : ((N₁ + 2 * j + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  push_cast at hnR
  have hN₁0 : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  -- the number of leaves used in a block
  obtain ⟨J, hJdef⟩ : ∃ J : ℕ, J = ⌈((n : ℝ) + 1) / κ⌉₊ := ⟨_, rfl⟩
  have hJlo : ((n : ℝ) + 1) / κ ≤ J := hJdef ▸ Nat.le_ceil _
  have hJhi : (J : ℝ) < ((n : ℝ) + 1) / κ + 1 := hJdef ▸ Nat.ceil_lt_add_one (by positivity)
  have hJpos : (0 : ℝ) < J := lt_of_lt_of_le (by positivity) hJlo
  have hJ1 : 1 ≤ J := by
    have : 0 < J := by exact_mod_cast hJpos
    omega
  have hJκ : (n : ℝ) + 1 ≤ J * κ := by rwa [div_le_iff₀ hκ] at hJlo
  -- the block height
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : ℕ, ℓ = Nat.clog m J := ⟨_, rfl⟩
  have hJℓ : J ≤ m ^ ℓ := hℓdef ▸ Nat.le_pow_clog (by omega) J
  have hℓJ : m ^ ℓ ≤ m * J := hℓdef ▸ pow_clog_le_mul hm hJ1
  have hlogJ : Real.log J ≤ γ' * n - K := by
    have hEK : Real.exp K * Real.exp (-K) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h1 : (J : ℝ) ≤ Real.exp (γ' * n - K) := by
      calc (J : ℝ) ≤ ((n : ℝ) + 1) / κ + 1 := hJhi.le
        _ = (Real.exp K / κ * n + Real.exp K * (1 / κ + 1)) * Real.exp (-K) := by
          have : (Real.exp K / κ * n + Real.exp K * (1 / κ + 1)) * Real.exp (-K) =
              (n / κ + (1 / κ + 1)) * (Real.exp K * Real.exp (-K)) := by ring
          rw [this, hEK]
          ring
        _ ≤ Real.exp (γ' * n) * Real.exp (-K) := by gcongr
        _ = Real.exp (γ' * n - K) := by rw [← Real.exp_add, ← sub_eq_add_neg]
    calc Real.log J ≤ Real.log (Real.exp (γ' * n - K)) := Real.log_le_log hJpos h1
      _ = γ' * n - K := Real.log_exp _
  have hℓL : (ℓ : ℝ) * L ≤ L + Real.log J := hlogpow ℓ J (by omega) hℓJ
  have hγLn : γ' * n ≤ L / 2 * n := mul_le_mul_of_nonneg_right hγL hn0
  have hℓn : ℓ + j ≤ n := by
    have h1 : (ℓ : ℝ) * L ≤ (1 + n / 2) * L := by
      linarith only [hℓL, hlogJ, hγLn, hK0]
    have h2 : (ℓ : ℝ) ≤ 1 + n / 2 := le_of_mul_le_mul_right h1 hL
    have h3 : (ℓ : ℝ) + j ≤ n := by linarith only [h2, hnR, hN₁0]
    exact_mod_cast h3
  -- the depth of the amplification tree
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r + ℓ + j = n := ⟨n - ℓ - j, by omega⟩
  have hrR : (r : ℝ) + ℓ + j = n := by exact_mod_cast hr
  -- the size condition for Chebyshev's inequality
  have hJδ : 2 * ((M : ℝ) + 1) ^ 2 ≤ (J : ℝ) * δ ^ 2 := by
    have h2 : 2 * ((M : ℝ) + 1) ^ 2 / δ ^ 2 ≤ J := by
      calc 2 * ((M : ℝ) + 1) ^ 2 / δ ^ 2 ≤ ((n : ℝ) + 1) / κ := by
            rw [le_div_iff₀ hκ]
            linarith only [hN₁, hnR, hj0]
        _ ≤ J := hJlo
    rwa [div_le_iff₀ (by positivity)] at h2
  have hT : (r : ℝ) + 1 + ℓ ≤ (J : ℝ) * (a - δ) := by
    rw [← hκdef]
    linarith only [hrR, hJκ, hj0]
  apply survival_ge_of_block hm μ j M n J ℓ r hθ hδ hχdef hadef hJ1 hJℓ hr hJδ hT
    (hp0 n) (hp1 n)
  -- the comparison of exponents
  have hq' : (m : ℝ) ^ r * (Real.exp ((J : ℝ) * (χ - θ * (a + δ))) / 2) =
      Real.exp (r * L + J * (χ - θ * (a + δ)) - Real.log 2) := by
    rw [hmpow r, Real.exp_sub, Real.exp_add, Real.exp_log two_pos]
    ring
  rw [hpow n, hq']
  apply Real.exp_le_exp.mpr
  have hJD : -((((n : ℝ) + 1) / κ + 1) * D) ≤ (J : ℝ) * (χ - θ * (a + δ)) := by
    have h1 : (J : ℝ) * (χ - θ * (a + δ)) = -(J * D) := by
      rw [hDdef]
      ring
    rw [h1]
    exact neg_le_neg (mul_le_mul_of_nonneg_right hJhi.le hD.le)
  have hexpand : (((n : ℝ) + 1) / κ + 1) * D = (n + 1) * (θ - γ) + D := by
    rw [add_mul, one_mul, div_mul_eq_mul_div, mul_div_assoc, hDκ]
  have hγn : (n : ℝ) * γ' ≤ n * γ := mul_le_mul_of_nonneg_left hγγ' hn0
  have hr' : (r : ℝ) = n - ℓ - j := by linarith only [hrR]
  rw [hr']
  linarith only [hℓL, hlogJ, hKge, hexpand, hJD, hγn]

/-- The lower exponential-growth rate of survival is at least `log (m / s)` above the radius. -/
theorem log_le_expGrowthInf_survival_of_radius_lt {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ) {s : ℝ}
    (hs : 1 < s) (hms : (m : ℝ) ≤ s) (hsR : momentRadius m μ < ENNReal.ofReal s) :
    ENNReal.log (ENNReal.ofReal ((m : ℝ) / s)) ≤ ExpGrowth.expGrowthInf (extSurvival m μ) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  rw [← ExpGrowth.expGrowthInf_pow]
  apply ExpGrowth.expGrowthInf_of_eventually_ge (b := 2⁻¹) (by simp)
  filter_upwards [eventually_survival_ge_of_radius_lt hm μ hs hms hsR] with n hn
  refine le_trans (le_of_eq ?_) hn
  rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_ofNat, ENNReal.div_eq_inv_mul]

/-- The lower rate of survival at the radius, given `m ≤ R < ∞`. -/
theorem log_le_expGrowthInf_survival_of_le_radius {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (hRm : (m : ℝ≥0∞) ≤ momentRadius m μ) (hRtop : momentRadius m μ ≠ ∞) :
    ENNReal.log ((m : ℝ≥0∞) / momentRadius m μ) ≤ ExpGrowth.expGrowthInf (extSurvival m μ) := by
  set R := momentRadius m μ with hRdef
  set r := R.toReal with hrdef
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hmr : (m : ℝ) ≤ r := by
    have := ENNReal.toReal_mono hRtop hRm
    simpa using this
  have hr0 : 0 < r := hm0.trans_le hmr
  have harg : (m : ℝ≥0∞) / R = ENNReal.ofReal ((m : ℝ) / r) := by
    rw [ENNReal.ofReal_div_of_pos hr0, ENNReal.ofReal_natCast, hrdef, ENNReal.ofReal_toReal hRtop]
  rw [harg, ENNReal.log_ofReal_of_pos (div_pos hm0 hr0)]
  apply EReal.ge_of_forall_gt_iff_ge.mp
  intro z hz
  have hz' : z < Real.log ((m : ℝ) / r) := by exact_mod_cast hz
  set s : ℝ := m * Real.exp (-z) with hsdef
  have hs0 : 0 < s := by positivity
  have hsr : r < s := by
    have h1 : Real.exp z < (m : ℝ) / r := by
      calc Real.exp z < Real.exp (Real.log ((m : ℝ) / r)) := Real.exp_lt_exp.mpr hz'
        _ = (m : ℝ) / r := Real.exp_log (div_pos hm0 hr0)
    rw [lt_div_iff₀ hr0] at h1
    have h2 : Real.exp z * r * Real.exp (-z) = r := by
      rw [mul_comm (Real.exp z) r, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        mul_one]
    have h3 := mul_lt_mul_of_pos_right h1 (Real.exp_pos (-z))
    rw [h2] at h3
    exact h3
  have hs1 : 1 < s := by linarith
  have hms : (m : ℝ) ≤ s := by linarith
  have hsR : R < ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_toReal hRtop]
    exact (ENNReal.ofReal_lt_ofReal_iff hs0).mpr hsr
  have hquo : (m : ℝ) / s = Real.exp z := by
    rw [hsdef, Real.exp_neg]
    field_simp
  have hlog : ENNReal.log (ENNReal.ofReal ((m : ℝ) / s)) = (z : EReal) := by
    rw [ENNReal.log_ofReal_of_pos (div_pos hm0 hs0), hquo, Real.log_exp]
  rw [← hlog]
  exact log_le_expGrowthInf_survival_of_radius_lt hm μ hs1 hms hsR

/-- Under the first-moment hypothesis, the mean dominates survival in exponential growth. -/
theorem expGrowthInf_survival_le_mean {m : ℕ} (hm : 1 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal) :
    ExpGrowth.expGrowthInf (extSurvival m μ) ≤ ExpGrowth.expGrowthInf (extMean m μ) := by
  apply ExpGrowth.expGrowthInf_monotone
  intro n
  rw [extSurvival_eq_ofReal, extMean_eq_ofReal hm μ h n]
  exact ENNReal.ofReal_le_ofReal (realSurvival_le_pmfMean (summable_mean_iteratedLaw hm μ h n))

/-- `lem:radius`, lower bound for survival at finite radius:
`liminf (1/n) log P(X_n > 0) ≥ log (m / R)`. -/
theorem log_le_expGrowthInf_survival_at_finite_radius {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal)
    (hd : iteratedDefect m μ 0 < 0) (hRtop : momentRadius m μ ≠ ∞) :
    ENNReal.log ((m : ℝ≥0∞) / momentRadius m μ) ≤ ExpGrowth.expGrowthInf (extSurvival m μ) :=
  log_le_expGrowthInf_survival_of_le_radius hm μ (momentRadius_ge_m hm μ h hd) hRtop

/-- `lem:radius`, lower bound for the mean at finite radius:
`liminf (1/n) log E X_n ≥ log (m / R)`. -/
theorem log_le_expGrowthInf_mean_at_finite_radius {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal)
    (hd : iteratedDefect m μ 0 < 0) (hRtop : momentRadius m μ ≠ ∞) :
    ENNReal.log ((m : ℝ≥0∞) / momentRadius m μ) ≤ ExpGrowth.expGrowthInf (extMean m μ) :=
  (log_le_expGrowthInf_survival_at_finite_radius hm μ h hd hRtop).trans
    (expGrowthInf_survival_le_mean (by omega) μ h)

/-- `lem:radius`, `eq:radius-rate` at finite radius: both extended logarithmic rates converge
to `log (m / R)`. -/
theorem tendsto_ext_log_rates_at_finite_radius {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal)
    (hd : iteratedDefect m μ 0 < 0) (hRtop : momentRadius m μ ≠ ∞) :
    Tendsto (fun n => ENNReal.log (extSurvival m μ n) / (n : EReal)) atTop
        (𝓝 (ENNReal.log ((m : ℝ≥0∞) / momentRadius m μ))) ∧
      Tendsto (fun n => ENNReal.log (extMean m μ n) / (n : EReal)) atTop
        (𝓝 (ENNReal.log ((m : ℝ≥0∞) / momentRadius m μ))) :=
  ⟨tendsto_of_le_liminf_of_limsup_le
      (log_le_expGrowthInf_survival_at_finite_radius hm μ h hd hRtop)
      (expGrowthSup_survival_le_log_at_finite_radius hm μ h hd hRtop),
    tendsto_of_le_liminf_of_limsup_le
      (log_le_expGrowthInf_mean_at_finite_radius hm μ h hd hRtop)
      (expGrowthSup_mean_le_log_at_finite_radius hm μ h hd hRtop)⟩

/-- `lem:radius`, `eq:radius-rate`, with `log 0 = -∞` and `m / ∞ = 0`: for every law with a
finite first tilted moment and a negative defect, both extended logarithmic rates converge to
`log (m / R)`, at finite and at infinite radius. -/
theorem tendsto_ext_log_rates {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal)
    (hd : iteratedDefect m μ 0 < 0) :
    Tendsto (fun n => ENNReal.log (extSurvival m μ n) / (n : EReal)) atTop
        (𝓝 (ENNReal.log ((m : ℝ≥0∞) / momentRadius m μ))) ∧
      Tendsto (fun n => ENNReal.log (extMean m μ n) / (n : EReal)) atTop
        (𝓝 (ENNReal.log ((m : ℝ≥0∞) / momentRadius m μ))) := by
  by_cases hR : momentRadius m μ = ∞
  · have hlog : ENNReal.log ((m : ℝ≥0∞) / momentRadius m μ) = ⊥ := by
      rw [hR, ENNReal.div_top, ENNReal.log_zero]
    rw [hlog]
    exact tendsto_ext_log_rates_of_infinite_radius hm μ h hd hR
  · exact tendsto_ext_log_rates_at_finite_radius hm μ h hd hR

/-- At finite radius, survival is positive from some generation on (positivity is a
consequence of the lower bound, not an input). -/
theorem eventually_realSurvival_pos_at_finite_radius {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal)
    (hd : iteratedDefect m μ 0 < 0) (hRtop : momentRadius m μ ≠ ∞) :
    ∀ᶠ n in atTop, 0 < realSurvival (iteratedLaw m μ n) := by
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hmr : (m : ℝ) ≤ (momentRadius m μ).toReal := by
    have := ENNReal.toReal_mono hRtop (momentRadius_ge_m hm μ h hd)
    simpa using this
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = (momentRadius m μ).toReal + 1 := ⟨_, rfl⟩
  have hs0 : 0 < s := by linarith
  have hsR : momentRadius m μ < ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_toReal hRtop]
    exact (ENNReal.ofReal_lt_ofReal_iff hs0).mpr (by linarith)
  filter_upwards [eventually_survival_ge_of_radius_lt hm μ (by linarith) (by linarith) hsR]
    with n hn
  have hpos : 0 < ENNReal.ofReal (((m : ℝ) / s) ^ n / 2) :=
    ENNReal.ofReal_pos.mpr (div_pos (pow_pos (div_pos hm0 hs0) n) two_pos)
  rw [extSurvival_eq_ofReal] at hn
  exact ENNReal.ofReal_pos.mp (hpos.trans_le hn)

/-- Real-valued specialization at finite radius: `(1/n) log P(X_n > 0)` and `(1/n) log E X_n`
both tend to `log (m / R)`.  No positivity hypothesis is needed: survival, hence the mean, is
eventually positive at finite radius, so this covers in particular every law with positive
survival at every generation. -/
theorem tendsto_real_log_rates_at_finite_radius {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ)
    (h : Summable fun k : ℕ => (k : ℝ) * (m : ℝ) ^ k * (μ k).toReal)
    (hd : iteratedDefect m μ 0 < 0) (hRtop : momentRadius m μ ≠ ∞) :
    Tendsto (fun n => Real.log (realSurvival (iteratedLaw m μ n)) / (n : ℝ)) atTop
        (𝓝 (Real.log ((m : ℝ) / (momentRadius m μ).toReal))) ∧
      Tendsto (fun n => Real.log (pmfMean (iteratedLaw m μ n)) / (n : ℝ)) atTop
        (𝓝 (Real.log ((m : ℝ) / (momentRadius m μ).toReal))) := by
  obtain ⟨HS, HM⟩ := tendsto_ext_log_rates_at_finite_radius hm μ h hd hRtop
  have hev := eventually_realSurvival_pos_at_finite_radius hm μ h hd hRtop
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hmr : (m : ℝ) ≤ (momentRadius m μ).toReal := by
    have := ENNReal.toReal_mono hRtop (momentRadius_ge_m hm μ h hd)
    simpa using this
  have hr0 : 0 < (momentRadius m μ).toReal := hm0.trans_le hmr
  have hlim : ENNReal.log ((m : ℝ≥0∞) / momentRadius m μ) =
      ((Real.log ((m : ℝ) / (momentRadius m μ).toReal) : ℝ) : EReal) := by
    rw [← ENNReal.log_ofReal_of_pos (div_pos hm0 hr0), ENNReal.ofReal_div_of_pos hr0,
      ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hRtop]
  rw [hlim] at HS HM
  constructor
  · apply EReal.tendsto_coe.mp
    apply HS.congr'
    filter_upwards [hev] with n hn
    rw [extSurvival_eq_ofReal, ENNReal.log_ofReal_of_pos hn]
    exact (EReal.coe_div _ _).symm
  · apply EReal.tendsto_coe.mp
    apply HM.congr'
    filter_upwards [hev] with n hn
    have hmean : 0 < pmfMean (iteratedLaw m μ n) :=
      hn.trans_le (realSurvival_le_pmfMean (summable_mean_iteratedLaw (by omega) μ h n))
    rw [extMean_eq_ofReal (by omega) μ h n, ENNReal.log_ofReal_of_pos hmean]
    exact (EReal.coe_div _ _).symm

end DerridaRetaux
