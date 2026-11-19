module

public import DerridaRetaux.Window.Matching

/-! # Pointwise bounds in the critical window -/

@[expose] public section

open scoped BigOperators
open Set

namespace DerridaRetaux

private def cubicTerms (b : ℕ → ℝ) (k : ℕ) : ℝ := (k : ℝ) ^ 3 * b k

/-- The unnormalized third moment of a coefficient sequence. -/
noncomputable def coefficientCubic (b : ℕ → ℝ) : ℝ := ∑' k : ℕ, (k : ℝ) ^ 3 * b k

private lemma cubicTerms_nonneg {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) (k : ℕ) :
    0 ≤ cubicTerms b k := mul_nonneg (by positivity) (hb k)

private lemma seqConv_eq_cauchyProduct (f g : ℕ → ℝ) :
    seqConv f g = cauchyProduct f g := by
  funext k
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f i * g j) k

private lemma summable_seqConv {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g)
    (hf₀ : ∀ k, 0 ≤ f k) (hg₀ : ∀ k, 0 ≤ g k) :
    Summable (seqConv f g) := by
  rw [seqConv_eq_cauchyProduct]
  exact summable_cauchyProduct_of_norm
    (hf.congr fun k => (Real.norm_of_nonneg (hf₀ k)).symm)
    (hg.congr fun k => (Real.norm_of_nonneg (hg₀ k)).symm)

private lemma tsum_seqConv {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g)
    (hf₀ : ∀ k, 0 ≤ f k) (hg₀ : ∀ k, 0 ≤ g k) :
    (∑' k, seqConv f g k) = (∑' k, f k) * ∑' k, g k := by
  rw [seqConv_eq_cauchyProduct]
  exact tsum_cauchyProduct_of_norm
    (hf.congr fun k => (Real.norm_of_nonneg (hf₀ k)).symm)
    (hg.congr fun k => (Real.norm_of_nonneg (hg₀ k)).symm)

private lemma convPow_nonneg_of_nonneg {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) (a k : ℕ) :
    0 ≤ convPow b a k := by
  induction a generalizing k with
  | zero => simp only [convPow_zero]; split_ifs <;> norm_num
  | succ a ih =>
    rw [convPow_succ]
    exact Finset.sum_nonneg fun ij _ => mul_nonneg (ih ij.1) (hb ij.2)

private lemma convPow_le_convPow {b u : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k)
    (hbu : ∀ k, b k ≤ u k) (a k : ℕ) : convPow b a k ≤ convPow u a k := by
  induction a generalizing k with
  | zero => simp
  | succ a ih =>
    simp only [convPow_succ]
    exact Finset.sum_le_sum fun ij _ =>
      mul_le_mul (ih ij.1) (hbu ij.2) (hb ij.2)
        (convPow_nonneg_of_nonneg (fun k => (hb k).trans (hbu k)) a ij.1)

private lemma convPow_one_eq (b : ℕ → ℝ) : convPow b 1 = b := by
  funext k
  rw [show convPow b 1 k = seqConv (convPow b 0) b k from rfl, seqConv_eq_cauchyProduct]
  simp [cauchyProduct]

private lemma cubic_add_le (x y s : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 < s) :
    (x + y) ^ 3 ≤ (s + 1) ^ 2 * (x ^ 3 / s ^ 2 + y ^ 3) := by
  apply (mul_le_mul_iff_left₀ (show 0 < s ^ 2 by positivity)).mp
  calc
    (x + y) ^ 3 * s ^ 2 ≤ (x + y) ^ 3 * s ^ 2 +
        (x - s * y) ^ 2 * ((2 * s + 1) * x + s * (s + 2) * y) :=
      le_add_of_nonneg_right (by positivity)
    _ = (s + 1) ^ 2 * (x ^ 3 / s ^ 2 + y ^ 3) * s ^ 2 := by
      field_simp [ne_of_gt hs]
      ring

private lemma cubicTerms_seqConv_le {f g : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hg : ∀ k, 0 ≤ g k) {s : ℝ} (hs : 0 < s) (k : ℕ) :
    cubicTerms (seqConv f g) k ≤ (s + 1) ^ 2 *
      (seqConv (cubicTerms f) g k / s ^ 2 + seqConv f (cubicTerms g) k) := by
  simp only [cubicTerms, seqConv, Finset.mul_sum, Finset.sum_div,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro ij hij
  rw [← Finset.mem_antidiagonal.mp hij, Nat.cast_add]
  calc
    ((ij.1 : ℝ) + ij.2) ^ 3 * (f ij.1 * g ij.2) ≤
        (s + 1) ^ 2 * ((ij.1 : ℝ) ^ 3 / s ^ 2 + (ij.2 : ℝ) ^ 3) *
          (f ij.1 * g ij.2) :=
      mul_le_mul_of_nonneg_right (cubic_add_le _ _ _ (by positivity) (by positivity) hs)
        (mul_nonneg (hf _) (hg _))
    _ = _ := by ring

/-- Convolution multiplies the total mass and satisfies the cubic bound (eq:B-conv). -/
theorem positive_convolution_cubic {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k)
    (hW : Summable b) (hB : Summable (fun k : ℕ => (k : ℝ) ^ 3 * b k))
    (a : ℕ) (ha : 1 ≤ a) :
    Summable (convPow b a) ∧ Summable (fun k : ℕ => (k : ℝ) ^ 3 * convPow b a k) ∧
      (∑' k, convPow b a k) = (∑' k, b k) ^ a ∧
      coefficientCubic (convPow b a) ≤
        (a : ℝ) ^ 3 * coefficientCubic b * (∑' k, b k) ^ (a - 1) := by
  change Summable (convPow b a) ∧ Summable (cubicTerms (convPow b a)) ∧ _
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases ha' : a = 0
    · subst a
      rw [show 0 + 1 = 1 from rfl, convPow_one_eq]
      exact ⟨hW, hB, by simp, by simp⟩
    have ha₁ : 1 ≤ a := by omega
    obtain ⟨hFa, hBa, hMass, hMoment⟩ := ih ha₁
    change Summable (cubicTerms b) at hB
    let f := convPow b a
    have hf := convPow_nonneg_of_nonneg hb a
    have hs : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have hL := summable_seqConv hBa hW (cubicTerms_nonneg hf) hb
    have hR := summable_seqConv hFa hB hf (cubicTerms_nonneg hb)
    -- First control each output coefficient, then sum the two Cauchy products.
    have hDom : Summable fun k => ((a : ℝ) + 1) ^ 2 *
        (seqConv (cubicTerms f) b k / (a : ℝ) ^ 2 + seqConv f (cubicTerms b) k) :=
      ((hL.div_const ((a : ℝ) ^ 2)).add hR).mul_left (((a : ℝ) + 1) ^ 2)
    have hBound := cubicTerms_seqConv_le hf hb hs
    have hS := Summable.of_nonneg_of_le
      (cubicTerms_nonneg (convPow_nonneg_of_nonneg hb (a + 1))) hBound hDom
    refine ⟨summable_seqConv hFa hW hf hb, hS, ?_, ?_⟩
    · change (∑' k, seqConv f b k) = _
      rw [tsum_seqConv hFa hW hf hb, hMass, pow_succ]
    have H := hS.tsum_le_tsum hBound hDom
    rw [tsum_mul_left, (hL.div_const _).tsum_add hR, tsum_div_const,
      tsum_seqConv hBa hW (cubicTerms_nonneg hf) hb, tsum_seqConv hFa hB hf
        (cubicTerms_nonneg hb), hMass] at H
    change coefficientCubic (convPow b (a + 1)) ≤ _ at H
    change coefficientCubic (convPow b (a + 1)) ≤ _
    rw [Nat.cast_succ, Nat.add_sub_cancel]
    have hPow : (∑' k, b k) ^ a = (∑' k, b k) ^ (a - 1) * (∑' k, b k) := by
      calc
        (∑' k, b k) ^ a = (∑' k, b k) ^ ((a - 1) + 1) := by rw [Nat.sub_add_cancel ha₁]
        _ = _ := pow_succ ..
    have hTerm : coefficientCubic (convPow b a) * (∑' k, b k) / (a : ℝ) ^ 2 ≤
        (a : ℝ) * coefficientCubic b * (∑' k, b k) ^ a := by
      apply (div_le_iff₀ (show (0 : ℝ) < (a : ℝ) ^ 2 by positivity)).2
      rw [hPow]
      exact (mul_le_mul_of_nonneg_right hMoment (tsum_nonneg hb)).trans_eq (by ring)
    calc
      _ ≤ _ := H
      _ ≤ ((a : ℝ) + 1) ^ 2 * ((a : ℝ) * coefficientCubic b * (∑' k, b k) ^ a +
          (∑' k, b k) ^ a * coefficientCubic b) :=
        mul_le_mul_of_nonneg_left (add_le_add hTerm le_rfl) (by positivity)
      _ = _ := by ring

private noncomputable def shiftRight (j : ℕ) (b : ℕ → ℝ) (k : ℕ) : ℝ :=
  if j ≤ k then b (k - j) else 0

private lemma shiftRight_add (i j : ℕ) (b : ℕ → ℝ) :
    shiftRight i (shiftRight j b) = shiftRight (i + j) b := by
  funext k
  by_cases h : i + j ≤ k
  · simp only [shiftRight, ite_eq_left h, ite_eq_left (show i ≤ k by omega),
      ite_eq_left (show j ≤ k - i by omega), Nat.sub_sub]
  · by_cases hi : i ≤ k
    · simp [shiftRight, h, hi, show ¬j ≤ k - i by omega]
    · simp [shiftRight, h, hi]

private lemma seqConv_shift_one (f g : ℕ → ℝ) :
    seqConv (shiftRight 1 f) g = shiftRight 1 (seqConv f g) := by
  funext k
  cases k with
  | zero => simp [seqConv, shiftRight]
  | succ k =>
    rw [seqConv, Finset.Nat.sum_antidiagonal_succ]
    simp [shiftRight, seqConv]

private lemma seqConv_shift_left (i : ℕ) (f g : ℕ → ℝ) :
    seqConv (shiftRight i f) g = shiftRight i (seqConv f g) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show i + 1 = 1 + i by omega, ← shiftRight_add, seqConv_shift_one, ih, shiftRight_add]

private lemma seqConv_comm_upper (f g : ℕ → ℝ) : seqConv f g = seqConv g f := by
  funext k
  unfold seqConv
  calc
    _ = ∑ ij ∈ Finset.antidiagonal k, f ij.2 * g ij.1 :=
      (Finset.Nat.sum_antidiagonal_swap (f := fun ij => f ij.1 * g ij.2)).symm
    _ = _ := Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma convPow_shiftRight (j : ℕ) (b : ℕ → ℝ) (a : ℕ) :
    convPow (shiftRight j b) a = shiftRight (a * j) (convPow b a) := by
  induction a with
  | zero =>
    funext k
    simp [shiftRight]
  | succ a ih =>
    change seqConv (convPow (shiftRight j b) a) (shiftRight j b) =
      shiftRight ((a + 1) * j) (seqConv (convPow b a) b)
    rw [ih, seqConv_shift_left, seqConv_comm_upper (convPow b a), seqConv_shift_left,
      seqConv_comm_upper b, shiftRight_add, Nat.add_mul, one_mul]

private lemma wPos_nonneg_upper {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    (p : ℝ) (n k : ℕ) : 0 ≤ wPos m Y p n k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [wPos_of_ne_zero m Y p n hk]
    exact coeff_nonneg (by have := hh.two_le; omega) Y p n k

private lemma wPos_summable_moment {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ) {q : ℕ} (hq : q ≤ 3) :
    Summable fun k : ℕ => (k : ℝ) ^ q * wPos m Y p n k := by
  apply (summable_nat_add_iff 1).mp
  exact (summable_tiltedMoment hh hp.1 hp.2 hq n).congr fun k => by
    rw [wPos_of_ne_zero m Y p n (Nat.succ_ne_zero k)]

private lemma summable_shiftRight {b : ℕ → ℝ} (hb : Summable b) (j : ℕ) :
    Summable (shiftRight j b) := by
  apply (summable_nat_add_iff j).mp
  simpa [shiftRight] using hb

private lemma tsum_shiftRight {b : ℕ → ℝ} (hb : Summable b) (j : ℕ) :
    (∑' k, shiftRight j b k) = ∑' k, b k := by
  rw [← (summable_shiftRight hb j).sum_add_tsum_nat_add j]
  have hzero : (∑ k ∈ Finset.range j, shiftRight j b k) = 0 :=
    Finset.sum_eq_zero fun k hk => ite_eq_right (not_le_of_gt (Finset.mem_range.mp hk))
  rw [hzero, zero_add]
  simp [shiftRight]

private lemma shiftRight_nonneg {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) (j k : ℕ) :
    0 ≤ shiftRight j b k := by
  unfold shiftRight
  split_ifs
  · exact hb _
  · exact le_rfl

private lemma cubic_shiftRight_bound {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k)
    (hW : Summable b) (hB : Summable (cubicTerms b)) (j : ℕ) :
    Summable (cubicTerms (shiftRight j b)) ∧
      coefficientCubic (shiftRight j b) ≤
        4 * (coefficientCubic b + (j : ℝ) ^ 3 * ∑' k, b k) := by
  let d (k : ℕ) := 4 * (cubicTerms b k + (j : ℝ) ^ 3 * b k)
  have hD : Summable d := (hB.add (hW.mul_left _)).mul_left _
  have hle (k : ℕ) : cubicTerms (shiftRight j b) k ≤ shiftRight j d k := by
    by_cases hj : j ≤ k
    · have hcast : (k : ℝ) = ((k - j : ℕ) : ℝ) + j := by
        exact_mod_cast (show k = k - j + j by omega)
      have H := cubic_add_le ((k - j : ℕ) : ℝ) j 1 (by positivity) (by positivity) (by norm_num)
      norm_num at H
      simp only [cubicTerms, shiftRight, ite_eq_left hj, d]
      rw [hcast]
      calc
        _ ≤ (4 * (((k - j : ℕ) : ℝ) ^ 3 + (j : ℝ) ^ 3)) * b (k - j) :=
          mul_le_mul_of_nonneg_right (by linarith only [H]) (hb _)
        _ = _ := by ring
    · simp [shiftRight, hj, cubicTerms]
  have hS := Summable.of_nonneg_of_le (cubicTerms_nonneg (shiftRight_nonneg hb j)) hle
    (summable_shiftRight hD j)
  refine ⟨hS, ?_⟩
  have H := hS.tsum_le_tsum hle (summable_shiftRight hD j)
  rw [tsum_shiftRight hD] at H
  change coefficientCubic (shiftRight j b) ≤ ∑' k, d k at H
  simp only [d, tsum_mul_left] at H
  rw [hB.tsum_add (hW.mul_left _), tsum_mul_left] at H
  exact H

private lemma shiftedTsum_le {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) (hS : Summable b) (s : ℕ) :
    (∑' k, b (k + s)) ≤ ∑' k, b k := by
  rw [← hS.sum_add_tsum_nat_add s]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun k _ => hb k)

private lemma shiftedCubic_le {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k)
    (hS : Summable (cubicTerms b)) (s : ℕ) :
    Summable (cubicTerms (fun k => b (k + s))) ∧
      coefficientCubic (fun k => b (k + s)) ≤ coefficientCubic b := by
  have hle (k : ℕ) : cubicTerms (fun l => b (l + s)) k ≤ cubicTerms b (k + s) := by
    unfold cubicTerms
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast Nat.le_add_right k s) 3) (hb _)
  have htail := (summable_nat_add_iff s).mpr hS
  have hS' := Summable.of_nonneg_of_le (cubicTerms_nonneg fun k => hb (k + s)) hle htail
  exact ⟨hS', (hS'.tsum_le_tsum hle htail).trans (shiftedTsum_le (cubicTerms_nonneg hb) hS s)⟩

/-- A finite set of distinct samples above a positive threshold is bounded by the cubic moment. -/
theorem distinct_block_convolution_samples {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k)
    (hB : Summable (fun k : ℕ => (k : ℝ) ^ 3 * b k)) {q a : ℕ} (hq : 0 < q)
    (ha : 2 ≤ a) (T : ℕ) :
    (∑ j ∈ Finset.range T, b (q + (a - 1) * j)) ≤ coefficientCubic b / (q : ℝ) ^ 3 := by
  let e : ℕ ↪ ℕ :=
    ⟨fun j => q + (a - 1) * j, fun i j h =>
      Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h)⟩
  apply (le_div_iff₀ (show 0 < (q : ℝ) ^ 3 by positivity)).2
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ j ∈ Finset.range T, cubicTerms b (e j) := by
      apply Finset.sum_le_sum
      intro j _
      have h : (q : ℝ) ≤ (e j : ℝ) := by
        exact_mod_cast (show q ≤ e j from Nat.le_add_right ..)
      unfold cubicTerms
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) h 3) (hb _)
    _ = ∑ j ∈ (Finset.range T).map e, cubicTerms b j := (Finset.sum_map ..).symm
    _ ≤ coefficientCubic b := Summable.sum_le_tsum _ (fun k _ => cubicTerms_nonneg hb k) hB


private lemma coefficientWeight_nonneg_upper {m : ℕ} (hm : 2 ≤ m) (a : ℕ) :
    0 ≤ coefficientWeight m a := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hβ : 0 ≤ (m : ℝ) - 1 := by linarith
  unfold coefficientWeight
  positivity

private noncomputable def blockErrors (m : ℕ) (b : ℕ → ℝ) (j k : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 2 m, coefficientWeight m a * convPow b a (k + (a - 1) * j)

private lemma blockErrors_nonneg {m : ℕ} (hm : 2 ≤ m) {b : ℕ → ℝ}
    (hb : ∀ k, 0 ≤ b k) (j k : ℕ) : 0 ≤ blockErrors m b j k :=
  Finset.sum_nonneg fun a _ =>
    mul_nonneg (coefficientWeight_nonneg_upper hm a) (convPow_nonneg_of_nonneg hb _ _)

private lemma moving_block_envelope_step {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    (p : ℝ) (r j k : ℕ) :
    shiftRight (j + 1) (wPos m Y p (r + (j + 1))) k ≤
      shiftRight j (wPos m Y p (r + j)) k +
        blockErrors m (shiftRight j (wPos m Y p (r + j))) j k := by
  let b := wPos m Y p (r + j)
  have hb : ∀ k, 0 ≤ b k := wPos_nonneg_upper hh p (r + j)
  by_cases hk : j + 1 < k
  · have hK : 1 ≤ k - (j + 1) := by omega
    have hsub : k - (j + 1) + 1 = k - j := by omega
    simp only [shiftRight, ite_eq_left (show j + 1 ≤ k by omega), ite_eq_left (show j ≤ k by omega)]
    rw [← Nat.add_assoc, wRecursion hh.two_le Y p (r + j) hK, hsub]
    have hp (a : ℕ) : (prob m Y p (r + j) 0) ^ a ≤ 1 :=
      pow_le_one₀ (prob_nonneg ..) (prob_le_one ..)
    refine add_le_add (mul_le_of_le_one_left (hb _) (hp _)) ?_
    apply Finset.sum_le_sum
    intro a ha
    have hj : a * j = (a - 1) * j + j := by
      have ha' : 1 ≤ a := by have := (Finset.mem_Icc.mp ha).1; omega
      nth_rewrite 1 [← Nat.sub_add_cancel ha']
      rw [Nat.add_mul, one_mul]
    rw [convPow_shiftRight, shiftRight, ite_eq_left (by omega : a * j ≤ k + (a - 1) * j),
      show k + (a - 1) * j - a * j = k - j by omega]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (coefficientWeight_nonneg_upper hh.two_le a) (hp _))
      (convPow_nonneg_of_nonneg hb a _)
  · have hzero : shiftRight (j + 1) (wPos m Y p (r + (j + 1))) k = 0 := by
      rcases eq_or_lt_of_le (show k ≤ j + 1 by omega) with rfl | h
      · simp [shiftRight]
      · simp [shiftRight, not_le_of_gt h]
    rw [hzero]
    exact add_nonneg (shiftRight_nonneg hb j k)
      (blockErrors_nonneg hh.two_le (shiftRight_nonneg hb j) j k)

private noncomputable def blockBudget (m : ℕ) (A : ℝ) : ℝ :=
  ∑ a ∈ Finset.Icc 2 m, coefficientWeight m a * ((a : ℝ) ^ 3 * A ^ a)

private lemma blockBudget_nonneg {m : ℕ} (hm : 2 ≤ m) {A : ℝ} (hA : 0 ≤ A) :
    0 ≤ blockBudget m A :=
  Finset.sum_nonneg fun a _ => mul_nonneg (coefficientWeight_nonneg_upper hm a) (by positivity)

private lemma convolution_block_scale {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k)
    (hW : Summable b) (hB : Summable (cubicTerms b)) {A R : ℝ}
    (hA : 0 ≤ A) (hR : 1 ≤ R)
    (hWle : (∑' k, b k) ≤ A / R) (hBle : coefficientCubic b ≤ A * R ^ 2)
    {a : ℕ} (ha : 2 ≤ a) :
    Summable (convPow b a) ∧ Summable (cubicTerms (convPow b a)) ∧
      (∑' k, convPow b a k) ≤ ((a : ℝ) ^ 3 * A ^ a) / R ^ 2 ∧
      coefficientCubic (convPow b a) ≤ ((a : ℝ) ^ 3 * A ^ a) * R := by
  obtain ⟨hWa, hBa, hmass, hcubic⟩ := positive_convolution_cubic hb hW hB a (by omega)
  have hRpos : 0 < R := by linarith
  have hW₀ : 0 ≤ ∑' k, b k := tsum_nonneg hb
  have hscale (e d : ℕ) (hed : d ≤ e) : (∑' k, b k) ^ e ≤ A ^ e / R ^ d := by
    calc
      _ ≤ (A / R) ^ e := pow_le_pow_left₀ hW₀ hWle _
      _ = A ^ e / R ^ e := div_pow ..
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hR hed)
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  refine ⟨hWa, hBa, ?_, hcubic.trans ?_⟩
  · rw [hmass]
    refine (hscale a 2 ha).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ haR) (pow_nonneg hA a)
  · have ha₁ : a - 1 + 1 = a := by omega
    calc
      _ ≤ (a : ℝ) ^ 3 * (A * R ^ 2) * (A ^ (a - 1) / R ^ 1) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hBle (by positivity))
          (hscale (a - 1) 1 (by omega)) (by positivity) (by positivity)
      _ = _ := by
        have hApow : A ^ a = A ^ (a - 1) * A := by
          calc
            A ^ a = A ^ (a - 1 + 1) := congrArg (A ^ ·) ha₁.symm
            _ = _ := pow_succ ..
        rw [hApow]
        field_simp [ne_of_gt hRpos]

private lemma blockErrors_moments {m : ℕ} (hm : 2 ≤ m) {b : ℕ → ℝ}
    (hb : ∀ k, 0 ≤ b k) (hW : Summable b) (hB : Summable (cubicTerms b)) {A R : ℝ}
    (hA : 0 ≤ A) (hR : 1 ≤ R) (hWle : (∑' k, b k) ≤ A / R)
    (hBle : coefficientCubic b ≤ A * R ^ 2) (j : ℕ) :
    Summable (blockErrors m b j) ∧ Summable (cubicTerms (blockErrors m b j)) ∧
      (∑' k, blockErrors m b j k) ≤ blockBudget m A / R ^ 2 ∧
      coefficientCubic (blockErrors m b j) ≤ blockBudget m A * R := by
  have hpow (a : ℕ) (ha : a ∈ Finset.Icc 2 m) :=
    convolution_block_scale hb hW hB hA hR hWle hBle (Finset.mem_Icc.mp ha).1
  let f (a k : ℕ) := convPow b a (k + (a - 1) * j)
  have hF (a : ℕ) (ha : a ∈ Finset.Icc 2 m) : Summable (f a) :=
    (summable_nat_add_iff _).mpr (hpow a ha).1
  have hFC (a : ℕ) (ha : a ∈ Finset.Icc 2 m) :=
    shiftedCubic_le (convPow_nonneg_of_nonneg hb a) (hpow a ha).2.1 ((a - 1) * j)
  have hfs (a : ℕ) (ha : a ∈ Finset.Icc 2 m) :=
    (hF a ha).mul_left (coefficientWeight m a)
  have hfcs (a : ℕ) (ha : a ∈ Finset.Icc 2 m) :=
    (hFC a ha).1.mul_left (coefficientWeight m a)
  have hEq (k : ℕ) : cubicTerms (blockErrors m b j) k =
      ∑ a ∈ Finset.Icc 2 m, coefficientWeight m a * cubicTerms (f a) k := by
    simp only [cubicTerms, blockErrors, Finset.mul_sum, f]
    exact Finset.sum_congr rfl fun a _ => by ring
  refine ⟨(hasSum_sum fun a ha => (hfs a ha).hasSum).summable,
    (hasSum_sum fun a ha => (hfcs a ha).hasSum).summable.congr (fun k => (hEq k).symm), ?_, ?_⟩
  · change (∑' k, ∑ a ∈ Finset.Icc 2 m, coefficientWeight m a * f a k) ≤ _
    rw [Summable.tsum_finsetSum hfs, blockBudget, Finset.sum_div]
    apply Finset.sum_le_sum
    intro a ha
    rw [tsum_mul_left, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      ((shiftedTsum_le (convPow_nonneg_of_nonneg hb a) (hpow a ha).1 _).trans (hpow a ha).2.2.1)
      (coefficientWeight_nonneg_upper hm a)
  · change (∑' k, cubicTerms (blockErrors m b j) k) ≤ _
    simp_rw [hEq]
    rw [Summable.tsum_finsetSum hfcs, blockBudget, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro a ha
    rw [tsum_mul_left, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hFC a ha).2.trans (hpow a ha).2.2.2)
      (coefficientWeight_nonneg_upper hm a)


private lemma shifted_profile_bounds {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) {C : ℝ} (hC : 0 ≤ C) {r j : ℕ}
    (hj : j ≤ r + 1)
    (hWle : (∑' k, wPos m Y p (r + j) k) ≤ C / ((r + j : ℕ) + 1 : ℝ))
    (hBle : coefficientCubic (wPos m Y p (r + j)) ≤ C * ((r + j : ℕ) + 1 : ℝ) ^ 2) :
    let b := shiftRight j (wPos m Y p (r + j))
    Summable b ∧ Summable (cubicTerms b) ∧
      (∑' k, b k) ≤ 20 * C / (r + 1 : ℝ) ∧
      coefficientCubic b ≤ 20 * C * (r + 1 : ℝ) ^ 2 := by
  dsimp only
  have hW : Summable (wPos m Y p (r + j)) := by
    simpa using wPos_summable_moment hh hp (r + j) (q := 0) (by omega)
  have hB : Summable (cubicTerms (wPos m Y p (r + j))) :=
    wPos_summable_moment hh hp (r + j) (by omega : 3 ≤ 3)
  obtain ⟨hSB, hShift⟩ := cubic_shiftRight_bound (wPos_nonneg_upper hh p _) hW hB j
  let R : ℝ := (r : ℝ) + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hjR : (j : ℝ) ≤ R := by dsimp [R]; exact_mod_cast hj
  have h₁ : R ≤ ((r + j : ℕ) + 1 : ℝ) := by
    push_cast
    dsimp [R]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have h₂ : ((r + j : ℕ) + 1 : ℝ) ≤ 2 * R := by push_cast; dsimp [R] at *; linarith
  have hMass := hWle.trans (div_le_div_of_nonneg_left hC hR h₁)
  refine ⟨summable_shiftRight hW j, hSB, ?_, hShift.trans ?_⟩
  · rw [tsum_shiftRight hW]
    exact hMass.trans (div_le_div_of_nonneg_right (by linarith) hR.le)
  · have hJ : (j : ℝ) ^ 3 * (∑' k, wPos m Y p (r + j) k) ≤ C * R ^ 2 := by
      calc
        _ ≤ R ^ 3 * (C / R) :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg j) hjR 3) hMass
            (tsum_nonneg (wPos_nonneg_upper hh p _)) (by positivity)
        _ = _ := by field_simp [ne_of_gt hR]
    have hB' := hBle.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h₂ 2) hC)
    change 4 * (coefficientCubic (wPos m Y p (r + j)) +
      (j : ℝ) ^ 3 * ∑' k, wPos m Y p (r + j) k) ≤ 20 * C * R ^ 2
    linarith only [hB', hJ]

private lemma le_telescope_profile {b D : ℕ → ℕ → ℝ} (T : ℕ)
    (hD : ∀ j k, 0 ≤ D j k) (hstep : ∀ j < T, ∀ k, b (j + 1) k ≤ b j k + D j k)
    {j : ℕ} (hj : j ≤ T) (k : ℕ) :
    b j k ≤ b 0 k + ∑ i ∈ Finset.range T, D i k := by
  have ht (u : ℕ) (hu : u ≤ T) : b u k ≤ b 0 k + ∑ i ∈ Finset.range u, D i k := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [Finset.sum_range_succ, ← add_assoc]
      exact (hstep u (by omega) k).trans (add_le_add (ih (by omega)) le_rfl)
  exact (ht j hj).trans (add_le_add le_rfl
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) fun i _ _ => hD i k))

private lemma summable_profile_le {b f : ℕ → ℝ} {D : ℕ → ℕ → ℝ} {T : ℕ}
    (hb : Summable b) (hD : ∀ j ∈ Finset.range T, Summable (D j))
    (hf : ∀ k, 0 ≤ f k) (hle : ∀ k, f k ≤ b k + ∑ j ∈ Finset.range T, D j k) :
    Summable f ∧ (∑' k, f k) ≤ (∑' k, b k) + ∑ j ∈ Finset.range T, ∑' k, D j k := by
  have hs : Summable (fun k => ∑ j ∈ Finset.range T, D j k) :=
    (hasSum_sum fun j hj => (hD j hj).hasSum).summable
  have hF := Summable.of_nonneg_of_le hf hle (hb.add hs)
  refine ⟨hF, ?_⟩
  have H := hF.tsum_le_tsum hle (hb.add hs)
  rw [hb.tsum_add hs, Summable.tsum_finsetSum hD] at H
  exact H

private lemma block_max_mass_cubic {m T : ℕ} (hm : 2 ≤ m) {A R : ℝ}
    (hA : 0 ≤ A) (hR : 1 ≤ R) (hTR : (T : ℝ) ≤ R) (b : ℕ → ℕ → ℝ)
    (hb : ∀ j k, 0 ≤ b j k)
    (hprofiles : ∀ j ≤ T, Summable (b j) ∧ Summable (cubicTerms (b j)) ∧
      (∑' k, b j k) ≤ A / R ∧ coefficientCubic (b j) ≤ A * R ^ 2)
    (hstep : ∀ j < T, ∀ k, b (j + 1) k ≤ b j k + blockErrors m (b j) j k) :
    ∃ U : ℕ → ℝ, (∀ k, 0 ≤ U k) ∧ (∀ j ≤ T, ∀ k, b j k ≤ U k) ∧
      Summable U ∧ Summable (cubicTerms U) ∧
      (∑' k, U k) ≤ (A + blockBudget m A) / R ∧
      coefficientCubic U ≤ (A + blockBudget m A) * R ^ 2 := by
  let D (j : ℕ) := blockErrors m (b j) j
  -- The step errors dominate the maximum through telescoping.
  let U (k : ℕ) := (Finset.range (T + 1)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
    (fun j => b j k)
  have hbU (j : ℕ) (hj : j ≤ T) (k : ℕ) : b j k ≤ U k :=
    Finset.le_sup' (fun j => b j k) (Finset.mem_range.mpr (by omega))
  have hU (k : ℕ) : 0 ≤ U k := (hb 0 k).trans (hbU 0 (Nat.zero_le _) k)
  have hD₀ (j k : ℕ) : 0 ≤ D j k := blockErrors_nonneg hm (hb j) j k
  have ht (k : ℕ) : U k ≤ b 0 k + ∑ j ∈ Finset.range T, D j k := by
    apply Finset.sup'_le
    intro j hj
    exact le_telescope_profile T hD₀ hstep (by have := Finset.mem_range.mp hj; omega) k
  have hD (j : ℕ) (hj : j ∈ Finset.range T) :
      Summable (D j) ∧ Summable (cubicTerms (D j)) ∧
        (∑' k, D j k) ≤ blockBudget m A / R ^ 2 ∧
        coefficientCubic (D j) ≤ blockBudget m A * R := by
    obtain ⟨hW, hB, hWle, hBle⟩ := hprofiles j (Finset.mem_range.mp hj).le
    exact blockErrors_moments hm (hb j) hW hB hA hR hWle hBle j
  have htc (k : ℕ) : cubicTerms U k ≤
      cubicTerms (b 0) k + ∑ j ∈ Finset.range T, cubicTerms (D j) k := by
    have H := mul_le_mul_of_nonneg_left (ht k) (show 0 ≤ (k : ℝ) ^ 3 by positivity)
    simpa only [cubicTerms, mul_add, Finset.mul_sum] using H
  obtain ⟨hW, hB, hWle, hBle⟩ := hprofiles 0 (Nat.zero_le _)
  obtain ⟨hUW, hUWle⟩ := summable_profile_le hW (fun j hj => (hD j hj).1) hU ht
  obtain ⟨hUB, hUBle⟩ := summable_profile_le hB (fun j hj => (hD j hj).2.1)
    (cubicTerms_nonneg hU) htc
  have hM := blockBudget_nonneg hm hA
  have hRpos : 0 < R := by linarith
  refine ⟨U, hU, hbU, hUW, hUB, hUWle.trans ?_, hUBle.trans ?_⟩
  · calc
      _ ≤ A / R + ∑ j ∈ Finset.range T, blockBudget m A / R ^ 2 :=
        add_le_add hWle (Finset.sum_le_sum fun j hj => (hD j hj).2.2.1)
      _ = A / R + (T : ℝ) * (blockBudget m A / R ^ 2) := by simp
      _ ≤ A / R + R * (blockBudget m A / R ^ 2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hTR (by positivity))
      _ = _ := by field_simp [ne_of_gt hRpos]
  · calc
      _ ≤ A * R ^ 2 + ∑ j ∈ Finset.range T, blockBudget m A * R :=
        add_le_add hBle (Finset.sum_le_sum fun j hj => (hD j hj).2.2.2)
      _ = A * R ^ 2 + (T : ℝ) * (blockBudget m A * R) := by simp
      _ ≤ A * R ^ 2 + R * (blockBudget m A * R) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hTR (by positivity))
      _ = _ := by ring

private lemma block_window_mono {m : ℕ} {Y : PMF ℕ} {p η : ℝ} {i n : ℕ}
    (hin : i ≤ n) (h : |p - criticalParameter m Y| * (n + 1 : ℝ) ^ 2 ≤ η) :
    |p - criticalParameter m Y| * (i + 1 : ℝ) ^ 2 ≤ η := by
  have hcast : (i : ℝ) ≤ n := by exact_mod_cast hin
  exact le_trans (by gcongr) h

private lemma single_block_of_moment_bounds {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) {C : ℝ} (hC : 0 ≤ C) {r T : ℕ}
    (hT : T ≤ r + 1)
    (hMoment : ∀ j ≤ T, ((∑' k, wPos m Y p (r + j) k) ≤ C / ((r + j : ℕ) + 1 : ℝ)) ∧
      coefficientCubic (wPos m Y p (r + j)) ≤ C * ((r + j : ℕ) + 1 : ℝ) ^ 2)
    {k : ℕ} (hk : 1 ≤ k) :
    wPos m Y p (r + T) k ≤ wPos m Y p r (k + T) +
      blockBudget m (20 * C + blockBudget m (20 * C)) * (r + 1 : ℝ) / (↑(k + T) : ℝ) ^ 3 := by
  let b (j : ℕ) := shiftRight j (wPos m Y p (r + j))
  let R : ℝ := (r : ℝ) + 1
  let A : ℝ := 20 * C
  let A' : ℝ := A + blockBudget m A
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hA' : 0 ≤ A' := add_nonneg hA (blockBudget_nonneg hh.two_le hA)
  have hR : 1 ≤ R := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) r]
  have hTR : (T : ℝ) ≤ R := by dsimp [R]; exact_mod_cast hT
  have hb (j k : ℕ) : 0 ≤ b j k := shiftRight_nonneg (wPos_nonneg_upper hh p _) j k
  have hstep (j : ℕ) (_ : j < T) (k : ℕ) :
      b (j + 1) k ≤ b j k + blockErrors m (b j) j k :=
    moving_block_envelope_step hh p r j k
  obtain ⟨U, hU, hbU, hUW, hUB, hUM, hUC⟩ :=
    block_max_mass_cubic hh.two_le hA hR hTR b hb
      (fun j hj => shifted_profile_bounds hh hp hC (hj.trans hT) (hMoment j hj).1 (hMoment j hj).2)
      hstep
  -- Each convolution order samples this same envelope at a distinct set of indices.
  let q := k + T
  have hq : 0 < q := by dsimp [q]; omega
  have hstepT := le_telescope_profile (b := b) T (fun j k => blockErrors_nonneg hh.two_le (hb j) j k)
    hstep le_rfl q
  have hent : b T q = wPos m Y p (r + T) k := by
    simp [b, q, shiftRight]
  have hout : b 0 q = wPos m Y p r q := by simp [b, shiftRight]
  rw [hent, hout] at hstepT
  refine hstepT.trans (add_le_add le_rfl ?_)
  calc
    _ ≤ ∑ j ∈ Finset.range T, blockErrors m U j q := by
      apply Finset.sum_le_sum
      intro j hj
      unfold blockErrors
      apply Finset.sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_left
        (convPow_le_convPow (hb j) (hbU j (Finset.mem_range.mp hj).le) _ _)
        (coefficientWeight_nonneg_upper hh.two_le a)
    _ = ∑ a ∈ Finset.Icc 2 m, coefficientWeight m a *
        ∑ j ∈ Finset.range T, convPow U a (q + (a - 1) * j) := by
      simp only [blockErrors]
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ ≤ ∑ a ∈ Finset.Icc 2 m, coefficientWeight m a *
        (((a : ℝ) ^ 3 * A' ^ a) * R / (q : ℝ) ^ 3) := by
      apply Finset.sum_le_sum
      intro a ha
      have ha' := (Finset.mem_Icc.mp ha).1
      obtain ⟨_, hBa, _, hBale⟩ :=
        convolution_block_scale hU hUW hUB hA' hR hUM hUC ha'
      exact mul_le_mul_of_nonneg_left
        ((distinct_block_convolution_samples (convPow_nonneg_of_nonneg hU a) hBa hq ha' T).trans
          (div_le_div_of_nonneg_right hBale (by positivity)))
        (coefficientWeight_nonneg_upper hh.two_le a)
    _ = _ := by
      change _ = blockBudget m A' * R / (q : ℝ) ^ 3
      simp only [blockBudget, Finset.sum_mul, Finset.sum_div]
      exact Finset.sum_congr rfl fun a _ => by ring

/-- The single-block inequality (eq:block), uniformly over blocks contained in the window. -/
theorem single_block_local_bound {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y) :
    ∃ η D : ℝ, 0 < η ∧ 0 ≤ D ∧
      ∀ (p : ℝ) (r T k : ℕ), p ∈ Icc (0 : ℝ) 1 →
        |p - criticalParameter m Y| * ((r + T : ℕ) + 1 : ℝ) ^ 2 ≤ η →
        1 ≤ T → T ≤ r + 1 → 1 ≤ k →
        wPos m Y p (r + T) k ≤ wPos m Y p r (k + T) +
          D * (r + 1 : ℝ) / (↑(k + T) : ℝ) ^ 3 := by
  obtain ⟨η, C, hη, hC, hMatch⟩ := matching hh
  have hA : 0 ≤ 20 * C := by linarith
  have hA' := add_nonneg hA (blockBudget_nonneg hh.two_le hA)
  refine ⟨η, _, hη, blockBudget_nonneg hh.two_le hA', ?_⟩
  intro p r T k hp hw _ hT hk
  refine single_block_of_moment_bounds hh hp (by linarith) hT (fun j hj => ?_) hk
  obtain ⟨_, _, _, _, _, _, _, _, hW, hB⟩ :=
    hMatch p (r + j) hp (block_window_mono (Nat.add_le_add_left hj r) hw)
  exact ⟨hW, hB⟩


private lemma dyadic_local_bound {m : ℕ} {Y : PMF ℕ} {η D : ℝ} (hD : 0 ≤ D)
    (hBlock : ∀ (p : ℝ) (r T k : ℕ), p ∈ Icc (0 : ℝ) 1 →
      |p - criticalParameter m Y| * ((r + T : ℕ) + 1 : ℝ) ^ 2 ≤ η →
      1 ≤ T → T ≤ r + 1 → 1 ≤ k →
      wPos m Y p (r + T) k ≤ wPos m Y p r (k + T) +
        D * (r + 1 : ℝ) / (↑(k + T) : ℝ) ^ 3)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    |p - criticalParameter m Y| * (n + 1 : ℝ) ^ 2 ≤ η →
    ∀ k : ℕ, 1 ≤ k →
      wPos m Y p n k ≤ wPos m Y p 0 (k + n) +
        16 * D * (n : ℝ) / (↑(k + n) : ℝ) ^ 3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hw k hk
    by_cases hn : n = 0
    · subst n
      simp
    -- The error uses at most twice the block length in its numerator.
    let r := n / 2
    let T := n - r
    have hr : r < n := by dsimp [r]; omega
    have hT : 1 ≤ T := by dsimp [T]; omega
    have hTr : T ≤ r + 1 := by dsimp [T, r]; omega
    have hrt : r + T = n := by dsimp [T]; omega
    have hnum : (r + 1 : ℝ) ≤ 2 * (T : ℝ) := by
      exact_mod_cast (show r + 1 ≤ 2 * T by dsimp [T, r]; omega)
    have hden : (↑(k + n) : ℝ) ≤ 2 * (↑(k + T) : ℝ) := by
      exact_mod_cast (show k + n ≤ 2 * (k + T) by dsimp [T, r]; omega)
    have hblock := hBlock p r T k hp (by simpa only [hrt] using hw) hT hTr hk
    rw [hrt] at hblock
    have hind := ih r hr (block_window_mono hr.le hw) (k + T) (by omega)
    rw [show k + T + r = k + n by omega] at hind
    have herr : D * (r + 1 : ℝ) / (↑(k + T) : ℝ) ^ 3 ≤
        16 * D * (T : ℝ) / (↑(k + n) : ℝ) ^ 3 := by
      have hpos : (0 : ℝ) < (↑(k + T) : ℝ) := by exact_mod_cast (show 0 < k + T by omega)
      have hpos' : (0 : ℝ) < (↑(k + n) : ℝ) := by exact_mod_cast (show 0 < k + n by omega)
      apply (div_le_div_iff₀ (pow_pos hpos 3) (pow_pos hpos' 3)).2
      have hpow := pow_le_pow_left₀ hpos'.le hden 3
      calc
        _ ≤ (D * (2 * (T : ℝ))) * (2 * (↑(k + T) : ℝ)) ^ 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnum hD) hpow (by positivity) (by positivity)
        _ = _ := by ring
    have hcast : (r : ℝ) + (T : ℝ) = n := by exact_mod_cast hrt
    calc
      _ ≤ wPos m Y p r (k + T) + D * (r + 1 : ℝ) / (↑(k + T) : ℝ) ^ 3 := hblock
      _ ≤ (wPos m Y p 0 (k + n) + 16 * D * (r : ℝ) / (↑(k + n) : ℝ) ^ 3) +
            16 * D * (T : ℝ) / (↑(k + n) : ℝ) ^ 3 := add_le_add hind herr
      _ = _ := by rw [← hcast]; ring

private lemma coefficient_le_cubic {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k)
    (hB : Summable (cubicTerms b)) {q : ℕ} (hq : 0 < q) :
    b q ≤ coefficientCubic b / (q : ℝ) ^ 3 := by
  apply (le_div_iff₀ (show 0 < (q : ℝ) ^ 3 by positivity)).2
  rw [mul_comm]
  exact hB.le_tsum q (fun k _ => cubicTerms_nonneg hb k)

/-- A uniform bound on the positive tilted coefficients implies an ordinary survival bound. -/
theorem survival_from_local_bound {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p A : ℝ} {n : ℕ}
    (hlocal : ∀ k : ℕ, 1 ≤ k → coeff m Y p n k ≤ A / (n + 1 : ℝ) ^ 2) :
    survival m Y p n ≤ (A / (n + 1 : ℝ) ^ 2) *
      (∑' k : ℕ, ((m : ℝ)⁻¹) ^ (k + 1)) := by
  have hm : (2 : ℝ) ≤ m := by exact_mod_cast hh.two_le
  have hm₀ : (0 : ℝ) < m := by linarith
  have hβ : 1 ≤ (m : ℝ) - 1 := by linarith
  have hgeom : Summable (fun k : ℕ => ((m : ℝ)⁻¹) ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr
      (summable_geometric_of_lt_one (inv_nonneg.mpr hm₀.le)
        ((inv_lt_one₀ hm₀).2 (by linarith)))
  rw [survival_eq_tsum, ← tsum_mul_left]
  refine ((summable_nat_add_iff 1).mpr (hasSum_prob m Y p n).summable).tsum_le_tsum
    (fun k => ?_) (hgeom.mul_left _)
  have hpow : (0 : ℝ) < (m : ℝ) ^ (k + 1) := pow_pos hm₀ _
  have h := hlocal (k + 1) (by omega)
  rw [coeff] at h
  rw [inv_pow, ← div_eq_mul_inv]
  apply (le_div_iff₀ hpow).2
  calc
    _ ≤ ((m : ℝ) - 1) * (m : ℝ) ^ (k + 1) * prob m Y p n (k + 1) := by
      have H := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hβ hpow.le) (prob_nonneg m Y p n (k + 1))
      simpa only [one_mul, mul_comm (prob m Y p n (k + 1))] using H
    _ ≤ _ := h

/-- Lemma 2.5 (lem:upper), with one window and constant for the coefficient and survival bounds. -/
theorem upper {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y) :
    ∃ η C : ℝ, 0 < η ∧ 1 ≤ C ∧
      ∀ (p : ℝ) (n : ℕ), p ∈ Icc (0 : ℝ) 1 →
        |p - criticalParameter m Y| * (n + 1 : ℝ) ^ 2 ≤ η →
        (∀ k : ℕ, 1 ≤ k → 0 ≤ coeff m Y p n k ∧
          coeff m Y p n k ≤ C * (n + 1 : ℝ) / ((n : ℝ) + k + 1) ^ 3) ∧
        (0 ≤ survival m Y p n ∧ survival m Y p n ≤ C / (n + 1 : ℝ) ^ 2) := by
  obtain ⟨η₁, D, hη₁, hD, hBlock⟩ := single_block_local_bound hh
  obtain ⟨η₂, C₀, hη₂, hC₀, hMatch⟩ := matching hh
  let η := min η₁ η₂
  let A := 8 * (C₀ + 16 * D)
  let S : ℝ := ∑' k : ℕ, ((m : ℝ)⁻¹) ^ (k + 1)
  let C := 1 + A + A * S
  have hA : 0 ≤ A := by dsimp [A]; linarith
  have hS : 0 ≤ S := tsum_nonneg fun _ => by positivity
  have hAS : 0 ≤ A * S := mul_nonneg hA hS
  have hAC : A ≤ C := by dsimp [C]; linarith
  have hSC : A * S ≤ C := by dsimp [C]; linarith
  refine ⟨η, C, lt_min hη₁ hη₂, by dsimp [C]; linarith, ?_⟩
  intro p n hp hw
  have hw₁ := hw.trans (min_le_left η₁ η₂)
  have hw₂ := hw.trans (min_le_right η₁ η₂)
  have hwzero := block_window_mono (Nat.zero_le n) hw₂
  obtain ⟨_, _, _, _, _, _, _, _, _, hB₀⟩ := hMatch p 0 hp hwzero
  have hCubic₀ : coefficientCubic (wPos m Y p 0) ≤ C₀ := by
    simpa only [coefficientCubic, Nat.cast_zero, zero_add, one_pow, mul_one] using hB₀
  have hlocal (k : ℕ) (hk : 1 ≤ k) :
      coeff m Y p n k ≤ A * (n + 1 : ℝ) / ((n : ℝ) + k + 1) ^ 3 := by
    rw [← wPos_of_ne_zero m Y p n (by omega : k ≠ 0)]
    let q : ℝ := ↑(k + n : ℕ)
    have hq : 0 < q := by dsimp [q]; exact_mod_cast (show 0 < k + n by omega)
    have hi := coefficient_le_cubic (wPos_nonneg_upper hh p 0)
      (wPos_summable_moment hh hp 0 (by omega : 3 ≤ 3)) (show 0 < k + n by omega)
    have hind := dyadic_local_bound hD hBlock hp n hw₁ k hk
    have hden : (n : ℝ) + k + 1 ≤ 2 * q := by
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      dsimp [q]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hnum : C₀ + 16 * D * (n : ℝ) ≤ (C₀ + 16 * D) * (n + 1 : ℝ) := by
      have hprod : 0 ≤ C₀ * (n : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg n)
      nlinarith only [hD, hprod]
    calc
      _ ≤ (C₀ + 16 * D * (n : ℝ)) / q ^ 3 := by
        have hbase := hi.trans (div_le_div_of_nonneg_right hCubic₀ (pow_nonneg hq.le 3))
        simpa only [add_div] using hind.trans (add_le_add hbase le_rfl)
      _ ≤ _ := by
        apply (div_le_div_iff₀ (pow_pos hq 3) (by positivity)).2
        have hpow := pow_le_pow_left₀ (by positivity) hden 3
        calc
          _ ≤ ((C₀ + 16 * D) * (n + 1 : ℝ)) * (2 * q) ^ 3 :=
            mul_le_mul hnum hpow (by positivity) (by positivity)
          _ = _ := by dsimp [A]; ring
  refine ⟨fun k hk => ⟨coeff_nonneg (by have := hh.two_le; omega) Y p n k,
    (hlocal k hk).trans (by gcongr)⟩, survival_nonneg m Y p n, ?_⟩
  have hflat (k : ℕ) (hk : 1 ≤ k) : coeff m Y p n k ≤ A / (n + 1 : ℝ) ^ 2 := by
    refine (hlocal k hk).trans ?_
    calc
      _ ≤ A * (n + 1 : ℝ) / (n + 1 : ℝ) ^ 3 := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k]) 3
      _ = _ := by have hn : (n + 1 : ℝ) ≠ 0 := by positivity
                  field_simp [hn]
  calc
    _ ≤ (A / (n + 1 : ℝ) ^ 2) * S := survival_from_local_bound hh hflat
    _ = (A * S) / (n + 1 : ℝ) ^ 2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hSC (by positivity)


end DerridaRetaux
