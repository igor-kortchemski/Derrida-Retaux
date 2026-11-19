module

public import DerridaRetaux.Window.Upper

/-! # Spatial and temporal moduli in the critical window -/

@[expose] public section

open scoped BigOperators
open Set

namespace DerridaRetaux

/-- Left shift on the positive indices, extended by zero at index zero. -/
noncomputable def positiveShift (b : ℕ → ℝ) : ℕ → ℝ :=
  fun k => if k = 0 then 0 else b (k + 1)

private lemma positiveShift_apply (b : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    positiveShift b k = b (k + 1) := by
  simp [positiveShift, show k ≠ 0 by omega]

private lemma seqConv_range (f g : ℕ → ℝ) (k : ℕ) :
    seqConv f g k = cauchyProduct f g k :=
  Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f i * g j) k

private lemma convPow_two_eq (b : ℕ → ℝ) : convPow b 2 = seqConv b b := by
  funext k
  rw [show (2 : ℕ) = 1 + 1 by rfl, convPow_succ]
  simp only [convPow_one, seqConv]

/-- Shifting both positive inputs removes the two distinct boundary pairs at
`(1,k+1)` and `(k+1,1)`. -/
theorem shifted_square_boundary (b : ℕ → ℝ) (hb : b 0 = 0) {k : ℕ} (hk : 1 ≤ k) :
    seqConv (positiveShift b) (positiveShift b) k =
      seqConv b b (k + 2) - 2 * b 1 * b (k + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [seqConv_range, cauchyProduct]
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  rw [Finset.sum_range_succ' (f := fun i => b i * b (k + 1 + 2 - i)),
    Finset.sum_range_succ]
  have hinner :
      (∑ i ∈ Finset.range k, positiveShift b (i + 1) * positiveShift b (k + 1 - (i + 1))) =
        ∑ i ∈ Finset.range k, b (i + 1 + 1) * b (k + 1 + 2 - (i + 1 + 1)) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_range] at hi
    rw [positiveShift_apply _ (by omega), positiveShift_apply _ (by omega)]
    congr 2
    omega
  rw [hinner, Finset.sum_range_succ', Finset.sum_range_succ]
  simp [positiveShift, hb,
    show k + 1 + 2 - (k + 1 + 1) = 1 by omega, show k + 1 + 2 - 1 = k + 1 + 1 by omega]
  ring

/-- A pointwise absolute bound together with a bound on the absolute mass. -/
structure CoefficientBounds (b : ℕ → ℝ) (point mass : ℝ) : Prop where
  summable_abs : Summable fun k => |b k|
  point_le : ∀ k, |b k| ≤ point
  mass_le : (∑' k, |b k|) ≤ mass

private lemma CoefficientBounds.mono {b : ℕ → ℝ} {P M P' M' : ℝ}
    (h : CoefficientBounds b P M) (hp : P ≤ P') (hm : M ≤ M') :
    CoefficientBounds b P' M' :=
  ⟨h.summable_abs, fun k => (h.point_le k).trans hp, h.mass_le.trans hm⟩

private lemma CoefficientBounds.of_majorant {b f : ℕ → ℝ} {P M : ℝ}
    (hs : Summable f) (hp : ∀ k, f k ≤ P) (hm : (∑' k, f k) ≤ M)
    (hf : ∀ k, |b k| ≤ f k) : CoefficientBounds b P M := by
  have hb := Summable.of_nonneg_of_le (fun k => abs_nonneg (b k)) hf hs
  exact ⟨hb, fun k => (hf k).trans (hp k), (hb.tsum_le_tsum hf hs).trans hm⟩

private lemma CoefficientBounds.shift {b : ℕ → ℝ} {P M : ℝ}
    (h : CoefficientBounds b P M) : CoefficientBounds (positiveShift b) P M := by
  have hs : Summable (fun k => |b (k + 1)|) := (summable_nat_add_iff 1).mpr h.summable_abs
  apply CoefficientBounds.of_majorant hs (fun k => h.point_le (k + 1)) _ _
  · exact (hs.tsum_le_tsum_of_inj (fun k : ℕ => k + 1) (by intro i j h; exact Nat.add_right_cancel h)
      (fun k _ => abs_nonneg (b k)) (fun _ => le_rfl) h.summable_abs).trans h.mass_le
  · intro k
    by_cases hk : k = 0
    · simp [positiveShift, hk]
    · simp [positiveShift, hk]

private lemma CoefficientBounds.scale {b : ℕ → ℝ} {P M : ℝ} (c : ℝ)
    (h : CoefficientBounds b P M) :
    CoefficientBounds (fun k => c * b k) (|c| * P) (|c| * M) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [abs_mul]
    exact h.summable_abs.mul_left _
  · intro k
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h.point_le k) (abs_nonneg _)
  · simp only [abs_mul, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left h.mass_le (abs_nonneg _)

private lemma CoefficientBounds.add {b f : ℕ → ℝ} {P M P' M' : ℝ}
    (hb : CoefficientBounds b P M) (hf : CoefficientBounds f P' M') :
    CoefficientBounds (fun k => b k + f k) (P + P') (M + M') := by
  apply CoefficientBounds.of_majorant (hb.summable_abs.add hf.summable_abs)
    (fun k => add_le_add (hb.point_le k) (hf.point_le k)) _ _
  · rw [hb.summable_abs.tsum_add hf.summable_abs]
    exact add_le_add hb.mass_le hf.mass_le
  · intro k
    exact abs_add_le _ _

private lemma coefficientBounds_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℝ) (P M : ι → ℝ) (h : ∀ i ∈ s, CoefficientBounds (f i) (P i) (M i)) :
    CoefficientBounds (fun k => ∑ i ∈ s, f i k) (∑ i ∈ s, P i) (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp, by simp⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma seqConv_point_abs_le {b f : ℕ → ℝ} {P M : ℝ}
    (hP : ∀ k, |b k| ≤ P) (hf : Summable fun k => |f k|)
    (hM : (∑' k, |f k|) ≤ M) (k : ℕ) : |seqConv b f k| ≤ P * M := by
  have hP₀ := (abs_nonneg (b 0)).trans (hP 0)
  rw [seqConv_range, cauchyProduct, ← Finset.sum_range_reflect]
  calc
    _ ≤ ∑ j ∈ Finset.range (k + 1), |b (k + 1 - 1 - j) * f (k - (k + 1 - 1 - j))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (k + 1), P * |f j| := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [show k - (k + 1 - 1 - j) = j by omega, abs_mul]
      exact mul_le_mul_of_nonneg_right (hP _) (abs_nonneg _)
    _ ≤ P * M := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((hf.sum_le_tsum _ (fun _ _ => abs_nonneg _)).trans hM) hP₀

private lemma CoefficientBounds.conv {b f : ℕ → ℝ} {P M P' M' : ℝ}
    (hb : CoefficientBounds b P M) (hf : CoefficientBounds f P' M') :
    CoefficientBounds (seqConv b f) (P * M') (M * M') := by
  have hbn : Summable fun k => ‖|b k|‖ :=
    hb.summable_abs.congr fun _ => (Real.norm_of_nonneg (abs_nonneg _)).symm
  have hfn : Summable fun k => ‖|f k|‖ :=
    hf.summable_abs.congr fun _ => (Real.norm_of_nonneg (abs_nonneg _)).symm
  have hdom : ∀ k, |seqConv b f k| ≤ cauchyProduct (fun k => |b k|) (fun k => |f k|) k := by
    intro k
    rw [seqConv_range, cauchyProduct, cauchyProduct]
    simpa only [abs_mul] using
      (Finset.abs_sum_le_sum_abs (fun j => b j * f (k - j)) (Finset.range (k + 1)))
  have hs := summable_cauchyProduct_of_norm hbn hfn
  have hbs := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hdom hs
  refine ⟨hbs, seqConv_point_abs_le hb.point_le hf.summable_abs hf.mass_le, ?_⟩
  calc
    _ ≤ ∑' k, cauchyProduct (fun j => |b j|) (fun j => |f j|) k :=
      hbs.tsum_le_tsum hdom hs
    _ = (∑' k, |b k|) * ∑' k, |f k| := tsum_cauchyProduct_of_norm hbn hfn
    _ ≤ M * M' := mul_le_mul hb.mass_le hf.mass_le (tsum_nonneg fun _ => abs_nonneg _)
      ((tsum_nonneg fun _ => abs_nonneg _).trans hb.mass_le)

private lemma CoefficientBounds.convPow_succ {b : ℕ → ℝ} {P M : ℝ}
    (h : CoefficientBounds b P M) (a : ℕ) :
    CoefficientBounds (convPow b (a + 1)) (P * M ^ a) (M ^ (a + 1)) := by
  induction a with
  | zero =>
    have he : convPow b 1 = b := funext (convPow_one b)
    simpa only [Nat.zero_add, he, pow_zero, mul_one, pow_one] using h
  | succ a ih =>
    change CoefficientBounds (seqConv (convPow b (a + 1)) b)
      (P * M ^ (a + 1)) (M ^ (a + 1 + 1))
    simpa only [pow_succ, mul_assoc] using (ih.conv h)

private lemma abs_pow_sub_one_le {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (a : ℕ) :
    |z ^ a - 1| ≤ (a : ℝ) * (1 - z) := by
  rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_one₀ hz hz'))]
  induction a with
  | zero => simp
  | succ a ih =>
    have h := mul_le_mul_of_nonneg_right (pow_le_one₀ hz hz' (n := a)) (sub_nonneg.mpr hz')
    push_cast
    rw [pow_succ]
    nlinarith only [ih, h]

/-- Error after removing unary transport and the shifted quadratic term. -/
noncomputable def binaryRecursionError (w w' : ℕ → ℝ) : ℕ → ℝ :=
  fun k => w' k - positiveShift w k - (1 / 2 : ℝ) * positiveShift (seqConv w w) k

/-- Error after removing unary transport alone. -/
noncomputable def unaryRecursionError (w w' : ℕ → ℝ) : ℕ → ℝ :=
  fun k => w' k - positiveShift w k

private lemma binaryRecursionError_eq {m : ℕ} (hm : 2 ≤ m) (Y : PMF ℕ) (p : ℝ) (j : ℕ) :
    let w := wPos m Y p j
    let z := prob m Y p j 0
    binaryRecursionError w (wPos m Y p (j + 1)) =
      fun k => (z ^ (m - 1) - 1) * positiveShift w k +
        ((z ^ (m - 2) - 1) / 2) * positiveShift (seqConv w w) k +
        ∑ a ∈ Finset.Icc 3 m,
          (coefficientWeight m a * z ^ (m - a)) * positiveShift (convPow w a) k := by
  dsimp only
  funext k
  rcases eq_or_ne k 0 with rfl | hk
  · simp [binaryRecursionError, positiveShift]
  · have hk' : 1 ≤ k := by omega
    have hsplit : Finset.Icc 2 m = insert 2 (Finset.Icc 3 m) := by
      ext a
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [binaryRecursionError, wRecursion hm Y p j hk', hsplit,
      Finset.sum_insert (by simp), coefficientWeight_two hm, convPow_two_eq]
    simp only [positiveShift_apply _ hk']
    ring

private lemma coefficientWeight_nonneg_modulus {m : ℕ} (hm : 2 ≤ m) (a : ℕ) :
    0 ≤ coefficientWeight m a := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  exact div_nonneg (by positivity) (mul_nonneg (by positivity) (pow_nonneg (by linarith) _))

/-- The binary and unary remainders have pointwise orders four and three, and
absolute mass orders three and two, respectively, at inverse time scale `t`. -/
theorem binary_recursion_with_error {m : ℕ} (hm : 2 ≤ m) {C : ℝ} (hC : 1 ≤ C) :
    ∃ D : ℝ, 1 ≤ D ∧
      ∀ (Y : PMF ℕ) (p : ℝ) (j : ℕ) (t : ℝ), 0 ≤ t → t ≤ 1 →
        CoefficientBounds (wPos m Y p j) (C * t ^ 2) (C * t) →
        survival m Y p j ≤ C * t ^ 2 →
        CoefficientBounds (binaryRecursionError (wPos m Y p j) (wPos m Y p (j + 1)))
          (D * t ^ 4) (D * t ^ 3) ∧
        CoefficientBounds (unaryRecursionError (wPos m Y p j) (wPos m Y p (j + 1)))
          (D * t ^ 3) (D * t ^ 2) := by
  let A : ℝ := (m : ℝ) * C ^ 2 + (m : ℝ) * C ^ 3 +
    ∑ a ∈ Finset.Icc 3 m, C ^ a
  have hC₀ : 0 ≤ C := by positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨1 + A + C ^ 2, by linarith [sq_nonneg C], ?_⟩
  intro Y p j t ht ht' hw hz
  let w := wPos m Y p j
  let z := prob m Y p j 0
  have hz₀ : 0 ≤ z := prob_nonneg _ _ _ _ _
  have hz₁ : z ≤ 1 := prob_le_one _ _ _ _ _
  have hz' : 1 - z ≤ C * t ^ 2 := hz
  have hdef (a : ℕ) (ha : a ≤ m) : |z ^ a - 1| ≤ (m : ℝ) * C * t ^ 2 := by
    have ha' : (a : ℝ) ≤ m := by exact_mod_cast ha
    calc
      _ ≤ (a : ℝ) * (1 - z) := abs_pow_sub_one_le hz₀ hz₁ a
      _ ≤ (m : ℝ) * (C * t ^ 2) := mul_le_mul ha' hz' (by linarith) (by positivity)
      _ = _ := by ring
  have hu := ((hw.shift).scale (z ^ (m - 1) - 1)).mono
    (P' := ((m : ℝ) * C ^ 2) * t ^ 4) (M' := ((m : ℝ) * C ^ 2) * t ^ 3)
    (calc
      _ ≤ ((m : ℝ) * C * t ^ 2) * (C * t ^ 2) :=
        mul_le_mul_of_nonneg_right (hdef _ (by omega)) (by positivity)
      _ = _ := by ring)
    (calc
      _ ≤ ((m : ℝ) * C * t ^ 2) * (C * t) :=
        mul_le_mul_of_nonneg_right (hdef _ (by omega)) (by positivity)
      _ = _ := by ring)
  have hv := (hw.conv hw).mono (P' := C ^ 2 * t ^ 3) (M' := C ^ 2 * t ^ 2)
    (by ring_nf; rfl) (by ring_nf; rfl)
  have hbcoef : |(z ^ (m - 2) - 1) / 2| ≤ (m : ℝ) * C * t ^ 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (div_le_self (abs_nonneg _) (by norm_num)).trans (hdef _ (by omega))
  have hb := (hv.shift.scale ((z ^ (m - 2) - 1) / 2)).mono
    (P' := ((m : ℝ) * C ^ 3) * t ^ 4) (M' := ((m : ℝ) * C ^ 3) * t ^ 3)
    (calc
      _ ≤ ((m : ℝ) * C * t ^ 2) * (C ^ 2 * t ^ 3) :=
        mul_le_mul_of_nonneg_right hbcoef (by positivity)
      _ = ((m : ℝ) * C ^ 3) * t ^ 5 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht ht' (by omega)) (by positivity))
    (calc
      _ ≤ ((m : ℝ) * C * t ^ 2) * (C ^ 2 * t ^ 2) :=
        mul_le_mul_of_nonneg_right hbcoef (by positivity)
      _ = ((m : ℝ) * C ^ 3) * t ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht ht' (by omega)) (by positivity))
  have hhigh :
      CoefficientBounds
        (fun k => ∑ a ∈ Finset.Icc 3 m,
          (coefficientWeight m a * z ^ (m - a)) * positiveShift (convPow w a) k)
        (∑ a ∈ Finset.Icc 3 m, C ^ a * t ^ 4)
        (∑ a ∈ Finset.Icc 3 m, C ^ a * t ^ 3) := by
    apply coefficientBounds_sum
    intro a ha
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_Icc.mp ha
    have hc₀ := coefficientWeight_nonneg_modulus hm a
    have hc : |coefficientWeight m a * z ^ (m - a)| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg hc₀ (pow_nonneg hz₀ _))]
      calc
        _ ≤ (1 / (a.factorial : ℝ)) * 1 :=
          mul_le_mul (coefficientWeight_le_inv_factorial (by omega) ha₂)
            (pow_le_one₀ hz₀ hz₁) (pow_nonneg hz₀ _) (by positivity)
        _ ≤ 1 := by
          rw [mul_one]
          exact (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.factorial_pos a)
    have he : a - 1 + 1 = a := by omega
    have haBounds := hw.convPow_succ (a - 1)
    rw [he] at haBounds
    apply (haBounds.shift.scale (coefficientWeight m a * z ^ (m - a))).mono
    · calc
        _ ≤ 1 * (C * t ^ 2 * (C * t) ^ (a - 1)) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
        _ = C ^ a * (t ^ 2 * t ^ (a - 1)) := by
          have hpow : C ^ a = C ^ (a - 1) * C := by
            calc
              _ = C ^ (a - 1 + 1) := congrArg (fun q : ℕ => C ^ q) he.symm
              _ = _ := pow_succ _ _
          rw [mul_pow, hpow]
          ring
        _ ≤ _ := by
          have ht2 : t ^ (a - 1) ≤ t ^ 2 := pow_le_pow_of_le_one ht ht' (by omega)
          calc
            _ ≤ C ^ a * (t ^ 2 * t ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht2 (by positivity)) (by positivity)
            _ = _ := by ring
    · calc
        _ ≤ 1 * (C * t) ^ a := mul_le_mul_of_nonneg_right hc (by positivity)
        _ = C ^ a * t ^ a := by rw [one_mul, mul_pow]
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht ht' ha₁) (by positivity)
  have he : CoefficientBounds (binaryRecursionError w (wPos m Y p (j + 1)))
      (A * t ^ 4) (A * t ^ 3) := by
    rw [binaryRecursionError_eq hm]
    simpa only [A, add_mul, Finset.sum_mul] using (hu.add hb).add hhigh
  refine ⟨he.mono ?_ ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg C]) (by positivity)
  · exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg C]) (by positivity)
  · have he' := he.mono (P' := A * t ^ 3) (M' := A * t ^ 2)
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht ht' (by omega)) hA)
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht ht' (by omega)) hA)
    have hv' := (hv.shift.scale (1 / 2 : ℝ)).mono
      (P' := C ^ 2 * t ^ 3) (M' := C ^ 2 * t ^ 2)
      (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; nlinarith [show 0 ≤ C ^ 2 * t ^ 3 by positivity])
      (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; nlinarith [show 0 ≤ C ^ 2 * t ^ 2 by positivity])
    have heq : unaryRecursionError w (wPos m Y p (j + 1)) =
        fun k => binaryRecursionError w (wPos m Y p (j + 1)) k +
          (1 / 2 : ℝ) * positiveShift (seqConv w w) k := by
      funext k
      unfold unaryRecursionError binaryRecursionError
      ring
    rw [heq]
    apply (he'.add hv').mono
    · rw [add_mul (1 + A), add_mul 1, one_mul]
      linarith [show 0 ≤ t ^ 3 by positivity]
    · rw [add_mul (1 + A), add_mul 1, one_mul]
      linarith [show 0 ≤ t ^ 2 by positivity]

private lemma seqConv_comm_modulus (b f : ℕ → ℝ) (k : ℕ) :
    seqConv b f k = seqConv f b k := by
  unfold seqConv
  rw [← Finset.Nat.sum_antidiagonal_swap (f := fun ij => b ij.1 * f ij.2)]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

/-- The boundary and signed convolution corrections to transport of the square. -/
noncomputable def squareTransportError (w e : ℕ → ℝ) (k : ℕ) : ℝ :=
  -2 * w 1 * positiveShift w k + 2 * seqConv (positiveShift w) e k + seqConv e e k

/-- The convolution square transports two units, with a pointwise error of order four. -/
theorem square_speed_two {w w' : ℕ → ℝ} (hw₀ : w 0 = 0) {C D t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hw : CoefficientBounds w (C * t ^ 2) (C * t))
    (he : CoefficientBounds (unaryRecursionError w w') (D * t ^ 3) (D * t ^ 2))
    {k : ℕ} (hk : 1 ≤ k) :
    let e := unaryRecursionError w w'
    seqConv w' w' k = seqConv w w (k + 2) + squareTransportError w e k ∧
      |squareTransportError w e k| ≤ (2 * C ^ 2 + 2 * C * D + D ^ 2) * t ^ 4 := by
  dsimp only
  let e := unaryRecursionError w w'
  let b := positiveShift w
  change seqConv w' w' k = seqConv w w (k + 2) + squareTransportError w e k ∧ _
  have hdecomp : w' = fun q => b q + e q := by
    funext q
    dsimp [e, b, unaryRecursionError]
    ring
  refine ⟨?_, ?_⟩
  · have hexpand : seqConv w' w' k =
        seqConv b b k + seqConv b e k + seqConv e b k + seqConv e e k := by
      conv_lhs => rw [hdecomp]
      simp only [seqConv, add_mul, mul_add, Finset.sum_add_distrib]
      ring
    rw [hexpand, seqConv_comm_modulus e b, squareTransportError,
      shifted_square_boundary w hw₀ hk, positiveShift_apply w hk]
    ring
  · have h1 := hw.point_le 1
    have hk' := hw.shift.point_le k
    have hCt : 0 ≤ C * t ^ 2 := (abs_nonneg _).trans h1
    have hbd : |-2 * w 1 * positiveShift w k| ≤ 2 * C ^ 2 * t ^ 4 := by
      calc
        _ = 2 * |w 1| * |positiveShift w k| := by norm_num [abs_mul]
        _ ≤ 2 * (C * t ^ 2) * (C * t ^ 2) := by gcongr
        _ = _ := by ring
    have hcross := seqConv_point_abs_le hw.shift.point_le he.summable_abs he.mass_le k
    have hee := seqConv_point_abs_le he.point_le he.summable_abs he.mass_le k
    have hee' : |seqConv e e k| ≤ D ^ 2 * t ^ 4 := by
      change |seqConv (unaryRecursionError w w') (unaryRecursionError w w') k| ≤ _
      calc
        _ ≤ (D * t ^ 3) * (D * t ^ 2) := hee
        _ = D ^ 2 * t ^ 5 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht ht' (by omega)) (sq_nonneg D)
    unfold squareTransportError
    calc
      _ ≤ (|-2 * w 1 * b k| + |2 * seqConv b e k|) + |seqConv e e k| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (2 * C ^ 2 * t ^ 4 + 2 * ((C * t ^ 2) * (D * t ^ 2))) + D ^ 2 * t ^ 4 := by
        rw [abs_mul (2 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact add_le_add (add_le_add hbd (mul_le_mul_of_nonneg_left hcross (by norm_num))) hee'
      _ = _ := by ring

private noncomputable def decay (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private lemma decay_pos (n : ℕ) : 0 < decay n := by unfold decay; positivity

private lemma decay_le_one (n : ℕ) : decay n ≤ 1 := by
  unfold decay
  exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])

private lemma decay_antitone : Antitone decay := by
  intro i n h
  have h' : (i : ℝ) ≤ n := by exact_mod_cast h
  unfold decay
  exact inv_anti₀ (by positivity) (by linarith)

private lemma decay_four_le (j : ℕ) : decay j ^ 4 ≤ 2 * (decay j ^ 3 - decay (j + 1) ^ 3) := by
  let x : ℝ := (j : ℝ) + 1
  have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hx₀ : 0 < x := by linarith
  have hx₁ : 0 < x + 1 := by positivity
  have hcast : ((j + 1 : ℕ) : ℝ) + 1 = x + 1 := by simp [x]
  rw [decay, decay, hcast]
  change x⁻¹ ^ 4 ≤ 2 * (x⁻¹ ^ 3 - (x + 1)⁻¹ ^ 3)
  have hcomp : (x + 1)⁻¹ ^ 3 ≤ x⁻¹ ^ 2 * (x + 1)⁻¹ := by
    have hinv : (x + 1)⁻¹ ≤ x⁻¹ := inv_anti₀ hx₀ (by linarith)
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hinv 2) (by positivity)
  calc
    _ ≤ 2 * (x⁻¹ ^ 3 - x⁻¹ ^ 2 * (x + 1)⁻¹) := by
      field_simp [hx₀.ne', hx₁.ne']
      nlinarith only [hx]
    _ ≤ _ := by linarith

private lemma sum_decay_four {r n : ℕ} (hr : r ≤ n) :
    ∑ j ∈ Finset.Ico r n, decay j ^ 4 ≤ 2 * decay r ^ 3 := by
  calc
    _ ≤ ∑ j ∈ Finset.Ico r n, 2 * (decay j ^ 3 - decay (j + 1) ^ 3) :=
      Finset.sum_le_sum fun j _ => decay_four_le j
    _ = 2 * (decay r ^ 3 - decay n ^ 3) := by
      rw [← Finset.mul_sum]
      have h := Finset.sum_Ico_sub (fun j => -(decay j ^ 3)) hr
      simp only [neg_sub_neg] at h
      rw [h]
    _ ≤ _ := by linarith [pow_nonneg (decay_pos n).le 3]

private lemma abs_sum_transport_le {f : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A) {r n : ℕ}
    (hr : r ≤ n) (h : ∀ j ∈ Finset.Ico r n, |f j| ≤ A * decay j ^ 4) :
    |∑ j ∈ Finset.Ico r n, f j| ≤ 2 * A * decay r ^ 3 := by
  calc
    _ ≤ ∑ j ∈ Finset.Ico r n, |f j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.Ico r n, A * decay j ^ 4 := Finset.sum_le_sum h
    _ ≤ _ := by rw [← Finset.mul_sum, mul_comm 2 A, mul_assoc]; gcongr; exact sum_decay_four hr

/-- The quadratic contribution accumulated along unary transport from generation `r`. -/
noncomputable def binaryAccumulation (v : ℕ → ℕ → ℝ) (r n k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j ∈ Finset.Ico r n, v j (k + (n - j))

/-- Iterating unary transport retains the binary accumulation and the signed
sum of the higher-order errors. -/
theorem unary_transport_accumulates_binary {w v E : ℕ → ℕ → ℝ} {r n k : ℕ}
    (hr : r ≤ n) (hk : 1 ≤ k)
    (h : ∀ j ∈ Finset.Ico r n, ∀ q, 1 ≤ q →
      w (j + 1) q = w j (q + 1) + (1 / 2 : ℝ) * v j (q + 1) + E j q) :
    w n k = w r (k + (n - r)) + binaryAccumulation v r n k +
      ∑ j ∈ Finset.Ico r n, E j (k + (n - (j + 1))) := by
  let F := fun j => w j (k + (n - j))
  have hdiff : ∀ j ∈ Finset.Ico r n, F (j + 1) - F j =
      (1 / 2 : ℝ) * v j (k + (n - j)) + E j (k + (n - (j + 1))) := by
    intro j hj
    have hjn := (Finset.mem_Ico.mp hj).2
    have hind : k + (n - (j + 1)) + 1 = k + (n - j) := by omega
    dsimp only [F]
    rw [h j hj _ (by omega), hind]
    ring
  have hs := Finset.sum_Ico_sub F hr
  rw [Finset.sum_congr rfl hdiff, Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  simpa [F, binaryAccumulation, sub_eq_iff_eq_add, add_comm, add_left_comm, add_assoc] using hs.symm

/-- Adjacent increments of the binary accumulation telescope along the
speed-two transport characteristic. -/
theorem binary_accumulation_increment {v Q : ℕ → ℕ → ℝ} {r n k : ℕ}
    (hr : r ≤ n) (hk : 1 ≤ k)
    (h : ∀ j ∈ Finset.Ico r n, ∀ q, 1 ≤ q → v (j + 1) q = v j (q + 2) + Q j q) :
    2 * (binaryAccumulation v r n (k + 1) - binaryAccumulation v r n k) =
      v n k - v r (k + (n - r)) - ∑ j ∈ Finset.Ico r n, Q j (k + (n - (j + 1))) := by
  let F := fun j => v j (k + (n - j))
  have hdiff : ∀ j ∈ Finset.Ico r n,
      v j (k + 1 + (n - j)) - v j (k + (n - j)) =
        F (j + 1) - F j - Q j (k + (n - (j + 1))) := by
    intro j hj
    have hjn := (Finset.mem_Ico.mp hj).2
    have hind : k + (n - (j + 1)) + 2 = k + 1 + (n - j) := by omega
    dsimp only [F]
    rw [h j hj _ (by omega), hind]
    ring
  unfold binaryAccumulation
  rw [show ∀ x y : ℝ, 2 * (1 / 2 * x - 1 / 2 * y) = x - y by intros; ring,
    ← Finset.sum_sub_distrib, Finset.sum_congr rfl hdiff, Finset.sum_sub_distrib,
    Finset.sum_Ico_sub F hr]
  simp [F]

private lemma abs_increment_le {f : ℕ → ℝ} {B : ℝ}
    (h : ∀ q : ℕ, 1 ≤ q → |f (q + 1) - f q| ≤ B) {k : ℕ} (hk : 1 ≤ k) (l : ℕ) :
    |f (k + l) - f k| ≤ (l : ℝ) * B := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [show k + (l + 1) = k + l + 1 by omega]
    calc
      _ ≤ |f (k + l + 1) - f (k + l)| + |f (k + l) - f k| := abs_sub_le _ _ _
      _ ≤ B + (l : ℝ) * B := add_le_add (h _ (by omega)) ih
      _ = _ := by push_cast; ring


private lemma spatial_transport_bound {w v E Q : ℕ → ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    {r n k : ℕ} (hr : r ≤ n) (hk : 1 ≤ k) (l : ℕ)
    (hrec : ∀ j ∈ Finset.Ico r n, ∀ q, 1 ≤ q →
      w (j + 1) q = w j (q + 1) + (1 / 2 : ℝ) * v j (q + 1) + E j q)
    (hsquare : ∀ j ∈ Finset.Ico r n, ∀ q, 1 ≤ q → v (j + 1) q = v j (q + 2) + Q j q)
    (hE : ∀ j ∈ Finset.Ico r n, ∀ q, 1 ≤ q → |E j q| ≤ A * decay j ^ 4)
    (hQ : ∀ j ∈ Finset.Ico r n, ∀ q, 1 ≤ q → |Q j q| ≤ A * decay j ^ 4)
    (hV : ∀ j, j ≤ n → ∀ q, |v j q| ≤ A * decay j ^ 3)
    (hupper : ∀ q, 1 ≤ q → |w r q| ≤ A * ((r : ℝ) + 1) / ((r : ℝ) + q + 1) ^ 3) :
    |w n (k + l) - w n k| ≤
      4 * A * (((r : ℝ) + 1) / ((n : ℝ) + k + 1) ^ 3 + ((l : ℝ) + 1) * decay r ^ 3) := by
  let accumulation := binaryAccumulation v r n
  let error := fun q => ∑ j ∈ Finset.Ico r n, E j (q + (n - (j + 1)))
  have herr (q : ℕ) (hq : 1 ≤ q) : |error q| ≤ 2 * A * decay r ^ 3 :=
    abs_sum_transport_le hA hr (fun j hj => hE j hj _ (by omega))
  have hinc (q : ℕ) (hq : 1 ≤ q) :
      |accumulation (q + 1) - accumulation q| ≤ 2 * A * decay r ^ 3 := by
    have h := congrArg abs (binary_accumulation_increment hr hq hsquare)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    change 2 * |accumulation (q + 1) - accumulation q| = _ at h
    have hvn : |v n q| ≤ A * decay r ^ 3 := (hV n le_rfl q).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (decay_pos n).le (decay_antitone hr) 3) hA)
    have hvr := hV r hr (q + (n - r))
    have hqsum := abs_sum_transport_le hA hr
      (fun j hj => hQ j hj (q + (n - (j + 1))) (by omega))
    have hsum := (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hvn hvr)) hqsum)
    linarith only [h, hsum]
  have hincL := abs_increment_le hinc hk l
  have hstart (a : ℕ) (ha : k ≤ a) :
      |w r (a + (n - r))| ≤ A * ((r : ℝ) + 1) / ((n : ℝ) + k + 1) ^ 3 := by
    have ht : (r : ℝ) + ((a + (n - r) : ℕ) : ℝ) + 1 = (n : ℝ) + a + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hr]
      ring
    have h := hupper (a + (n - r)) (by omega)
    rw [ht] at h
    refine h.trans ?_
    have ha' : (k : ℝ) ≤ a := by exact_mod_cast ha
    gcongr
  have hstartL := (abs_sub _ _).trans (add_le_add (hstart (k + l) (by omega)) (hstart k le_rfl))
  have herrL := (abs_sub _ _).trans (add_le_add (herr (k + l) (by omega)) (herr k hk))
  have hw (a : ℕ) (ha : 1 ≤ a) :
      w n a = w r (a + (n - r)) + accumulation a + error a :=
    unary_transport_accumulates_binary hr ha hrec
  rw [hw (k + l) (by omega), hw k hk]
  have heq :
      (w r (k + l + (n - r)) + accumulation (k + l) + error (k + l)) -
        (w r (k + (n - r)) + accumulation k + error k) =
      (w r (k + l + (n - r)) - w r (k + (n - r))) +
        (accumulation (k + l) - accumulation k) + (error (k + l) - error k) := by ring
  rw [heq]
  calc
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add hstartL hincL) herrL
    _ ≤ _ := by
      let X := ((r : ℝ) + 1) / ((n : ℝ) + k + 1) ^ 3
      let Z := decay r ^ 3
      have hX : 0 ≤ A * X := by dsimp [X]; positivity
      have hZ : 0 ≤ A * Z := mul_nonneg hA (pow_nonneg (decay_pos r).le 3)
      calc
        _ = 2 * (A * X) + (2 * (l : ℝ) + 4) * (A * Z) := by dsimp [X, Z]; ring
        _ ≤ 4 * (A * X) + (4 * ((l : ℝ) + 1)) * (A * Z) :=
          add_le_add (mul_le_mul_of_nonneg_right (by norm_num) hX)
            (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) l]) hZ)
        _ = _ := by dsimp [X, Z]; ring

/-- Balancing the spatial estimate at the integer floor preserves the quarter-power
modulus, with the mesh allowance `l+1`. -/
private lemma balance_spatial_modulus {w : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (l : ℕ)
    (hsup : ∀ q, 1 ≤ q → |w q| ≤ A * decay n ^ 2)
    (h : ∀ r : ℕ, r ≤ n → |w (k + l) - w k| ≤
      4 * A * (((r : ℝ) + 1) / ((n : ℝ) + k + 1) ^ 3 + ((l : ℝ) + 1) * decay r ^ 3)) :
    (n : ℝ) ^ 2 * |w (k + l) - w k| ≤ 12 * A * (((l : ℝ) + 1) / n) ^ (1 / 4 : ℝ) := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  let x : ℝ := ((l : ℝ) + 1) / n
  let f : ℝ := x ^ (1 / 4 : ℝ)
  have hx : 0 < x := by dsimp [x]; positivity
  have hf : 0 < f := Real.rpow_pos_of_pos hx _
  have hf4 : f ^ 4 = x := by
    dsimp [f]
    rw [← Real.rpow_mul_natCast hx.le (1 / 4 : ℝ) 4]
    norm_num
  change (n : ℝ) ^ 2 * |w (k + l) - w k| ≤ 12 * A * f
  by_cases hl : l < n
  · have hl' : (l : ℝ) + 1 ≤ n := by exact_mod_cast (show l + 1 ≤ n by omega)
    have hx₁ : x ≤ 1 := (div_le_one hn₀).mpr hl'
    have hf₁ : f ≤ 1 := Real.rpow_le_one hx.le hx₁ (by norm_num)
    let u : ℝ := (n : ℝ) * f
    have hu : 0 < u := mul_pos hn₀ hf
    have hu_n : u ≤ n := mul_le_of_le_one_right hn₀.le hf₁
    have hid : u ^ 3 * f = (n : ℝ) ^ 2 * ((l : ℝ) + 1) := by
      calc
        _ = (n : ℝ) ^ 3 * f ^ 4 := by dsimp [u]; ring
        _ = _ := by rw [hf4]; dsimp [x]; field_simp
    have hu₁ : 1 ≤ u := by
      have huf : u ^ 4 = (n : ℝ) ^ 3 * ((l : ℝ) + 1) := by
        calc
          _ = (n : ℝ) * (u ^ 3 * f) := by dsimp [u]; ring
          _ = _ := by rw [hid]; ring
      have hpow : (1 : ℝ) ≤ u ^ 4 := by
        rw [huf]
        calc
          1 = (1 : ℝ) ^ 3 * 1 := by norm_num
          _ ≤ _ := mul_le_mul (pow_le_pow_left₀ zero_le_one hn₁ 3)
            (by linarith [Nat.cast_nonneg (α := ℝ) l]) zero_le_one (by positivity)
      by_contra! hh
      have hlt : u ^ 4 < (1 : ℝ) ^ 4 := by gcongr
      norm_num at hlt
      linarith
    let r := ⌊u⌋₊
    have hr : r ≤ n := Nat.floor_le_of_le hu_n
    have hru : u ≤ (r : ℝ) + 1 := (Nat.lt_floor_add_one u).le
    have hur : (r : ℝ) + 1 ≤ 2 * u := by linarith [Nat.floor_le hu.le]
    have hfirst : (n : ℝ) ^ 2 * (((r : ℝ) + 1) / ((n : ℝ) + k + 1) ^ 3) ≤ 2 * f := by
      calc
        _ ≤ (n : ℝ) ^ 2 * ((2 * u) / (n : ℝ) ^ 3) := by gcongr; linarith [Nat.cast_nonneg (α := ℝ) k]
        _ = _ := by dsimp [u]; field_simp
    have hsecond : (n : ℝ) ^ 2 * (((l : ℝ) + 1) * decay r ^ 3) ≤ f := by
      have hinv : decay r ≤ u⁻¹ := inv_anti₀ hu hru
      have hd := (decay_pos r).le
      calc
        _ ≤ (n : ℝ) ^ 2 * (((l : ℝ) + 1) * u⁻¹ ^ 3) := by gcongr
        _ = _ := by rw [← mul_assoc, ← hid]; field_simp
    exact (mul_le_mul_of_nonneg_left (h r hr) (by positivity)).trans (by
      calc
        _ = 4 * A * ((n : ℝ) ^ 2 * (((r : ℝ) + 1) / ((n : ℝ) + k + 1) ^ 3) +
            (n : ℝ) ^ 2 * (((l : ℝ) + 1) * decay r ^ 3)) := by ring
        _ ≤ 4 * A * (2 * f + f) := mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) (by positivity)
        _ = _ := by ring)
  · have hl' : (n : ℝ) ≤ (l : ℝ) + 1 := by exact_mod_cast (show n ≤ l + 1 by omega)
    have hx₁ : 1 ≤ x := (le_div_iff₀ hn₀).mpr (by simpa using hl')
    have hf₁ : 1 ≤ f := Real.one_le_rpow hx₁ (by norm_num)
    have hinv : decay n ≤ (n : ℝ)⁻¹ := inv_anti₀ hn₀ (by change (n : ℝ) ≤ (n : ℝ) + 1; linarith)
    have hd := (decay_pos n).le
    have hpoint := (abs_sub _ _).trans
      (add_le_add (hsup (k + l) (by omega)) (hsup k hk))
    calc
      _ ≤ (n : ℝ) ^ 2 * (A * decay n ^ 2 + A * decay n ^ 2) :=
        mul_le_mul_of_nonneg_left hpoint (by positivity)
      _ ≤ (n : ℝ) ^ 2 * (A * (n : ℝ)⁻¹ ^ 2 + A * (n : ℝ)⁻¹ ^ 2) := by gcongr
      _ = 2 * A := by field_simp; ring
      _ ≤ 12 * A * f := by nlinarith only [hA, mul_nonneg hA (sub_nonneg.mpr hf₁)]

private lemma time_modulus_from_shift {w : ℕ → ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (n i k : ℕ) (hk : 1 ≤ k)
    (h : ∀ j ∈ Finset.Ico n (n + i), ∀ q, 1 ≤ q →
      |w (j + 1) q - w j (q + 1)| ≤ A * decay j ^ 3) :
    |w (n + i) k - w n (k + i)| ≤ (i : ℝ) * A * decay n ^ 3 := by
  let F := fun j => w j (k + (n + i - j))
  have htel := Finset.sum_Ico_sub F (by omega : n ≤ n + i)
  have hends : F (n + i) - F n = w (n + i) k - w n (k + i) := by simp [F]
  rw [← hends, ← htel]
  calc
    _ ≤ ∑ j ∈ Finset.Ico n (n + i), |F (j + 1) - F j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.Ico n (n + i), A * decay n ^ 3 := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hjn, hji⟩ := Finset.mem_Ico.mp hj
      have hind : k + (n + i - (j + 1)) + 1 = k + (n + i - j) := by omega
      dsimp only [F]
      rw [← hind]
      exact (h j hj _ (by omega)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (decay_pos j).le (decay_antitone hjn) 3) hA)
    _ = _ := by simp [mul_assoc]


/-- **Lemma `lem:modulus`** (`eq:spatial` and `eq:time-modulus`).
The scaled coefficients have a uniform spatial quarter-power modulus and a
time modulus obtained by adding the cost of unary transport. -/
theorem modulus {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y) :
    ∃ η C : ℝ, 0 < η ∧ 1 ≤ C ∧
      ∀ (p : ℝ) (n : ℕ), p ∈ Icc (0 : ℝ) 1 → 1 ≤ n →
        |p - criticalParameter m Y| * (n + 1 : ℝ) ^ 2 ≤ η →
        ∀ k : ℕ, 1 ≤ k →
          (∀ l : ℕ, (n : ℝ) ^ 2 * |coeff m Y p n (k + l) - coeff m Y p n k| ≤
            C * (((l : ℝ) + 1) / n) ^ (1 / 4 : ℝ)) ∧
          (∀ i : ℕ, |p - criticalParameter m Y| * ((n + i : ℕ) + 1 : ℝ) ^ 2 ≤ η →
            (n : ℝ) ^ 2 * |coeff m Y p (n + i) k - coeff m Y p n k| ≤
              C * ((i : ℝ) / n + (((i : ℝ) + 1) / n) ^ (1 / 4 : ℝ))) := by
  obtain ⟨η₁, C₁, hη₁, hC₁, hUpper⟩ := upper hh
  obtain ⟨η₂, C₂, hη₂, _, hMatch⟩ := matching hh
  let η := min η₁ η₂
  let C := max C₁ C₂
  have hC : 1 ≤ C := hC₁.trans (le_max_left _ _)
  have hC₀ : 0 ≤ C := by linarith
  obtain ⟨D, hD, hErrors⟩ := binary_recursion_with_error hh.two_le hC
  have hD₀ : 0 ≤ D := by linarith
  let S := 2 * C ^ 2 + 2 * C * D + D ^ 2
  have hS : 0 ≤ S := by dsimp [S]; positivity
  let A := C + D + C ^ 2 + S
  have hCA : C ≤ A := by dsimp [A]; linarith [sq_nonneg C]
  have hDA : D ≤ A := by dsimp [A]; linarith [sq_nonneg C]
  have hVA : C ^ 2 ≤ A := by dsimp [A]; linarith
  have hSA : S ≤ A := by dsimp [A]; linarith [sq_nonneg C]
  have hA : 0 ≤ A := hC₀.trans hCA
  refine ⟨η, 13 * A, lt_min hη₁ hη₂, by linarith [hC.trans hCA], ?_⟩
  intro p n hp hn hwin k hk
  let w := wPos m Y p
  let v := fun j => seqConv (w j) (w j)
  let E := fun j => binaryRecursionError (w j) (w (j + 1))
  let e := fun j => unaryRecursionError (w j) (w (j + 1))
  let Q := fun j => squareTransportError (w j) (e j)
  let window := fun j : ℕ => |p - criticalParameter m Y| * (j + 1 : ℝ) ^ 2 ≤ η
  have hBelow {a b : ℕ} (hab : a ≤ b) (hb : window b) : window a := by
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    exact le_trans (by gcongr) hb
  have hlocal {j : ℕ} (hj : window j) :
      (∀ q : ℕ, 1 ≤ q → |w j q| ≤ C * ((j : ℝ) + 1) / ((j : ℝ) + q + 1) ^ 3) ∧
      CoefficientBounds (w j) (C * decay j ^ 2) (C * decay j) ∧
      survival m Y p j ≤ C * decay j ^ 2 := by
    obtain ⟨hu, hz⟩ := hUpper p j hp (hj.trans (min_le_left _ _))
    have hlocal' (q : ℕ) (hq : 1 ≤ q) :
        |w j q| ≤ C * ((j : ℝ) + 1) / ((j : ℝ) + q + 1) ^ 3 := by
      have hq₀ : q ≠ 0 := by omega
      dsimp only [w]
      rw [wPos_of_ne_zero _ _ _ _ hq₀, abs_of_nonneg (hu q hq).1]
      exact (hu q hq).2.trans (by gcongr; exact le_max_left _ _)
    have hw₀ (q : ℕ) : 0 ≤ w j q := by
      rcases eq_or_ne q 0 with rfl | hq
      · exact (wPos_zero m Y p j).ge
      · dsimp only [w]
        rw [wPos_of_ne_zero _ _ _ _ hq]
        exact (hu q (by omega)).1
    have hs : Summable (w j) := by
      apply (summable_nat_add_iff 1).mp
      refine (summable_tiltedMoment hh hp.1 hp.2 (j := 0) (by omega) j).congr ?_
      intro q
      simp [w, wPos_of_ne_zero _ _ _ _ (Nat.succ_ne_zero q)]
    obtain ⟨_, _, _, _, _, _, _, _, hmass, _⟩ :=
      hMatch p j hp (hj.trans (min_le_right _ _))
    refine ⟨hlocal', ⟨hs.congr (fun q => (abs_of_nonneg (hw₀ q)).symm), ?_, ?_⟩, ?_⟩
    · intro q
      rcases eq_or_ne q 0 with rfl | hq
      · change |wPos m Y p j 0| ≤ _
        rw [wPos_zero, abs_zero]
        exact mul_nonneg hC₀ (sq_nonneg _)
      · calc
          _ ≤ C * ((j : ℝ) + 1) / ((j : ℝ) + q + 1) ^ 3 := hlocal' q (by omega)
          _ ≤ C * ((j : ℝ) + 1) / ((j : ℝ) + 1) ^ 3 := by
            gcongr
            linarith [Nat.cast_nonneg (α := ℝ) q]
          _ = _ := by unfold decay; field_simp
    · simp only [abs_of_nonneg (hw₀ _)]
      simpa only [decay, div_eq_mul_inv] using
        (hmass.trans (by gcongr; exact le_max_right C₁ C₂) : _ ≤ C / (j + 1 : ℝ))
    · simpa only [decay, inv_pow, ← div_eq_mul_inv] using
        (hz.2.trans (by gcongr; exact le_max_left C₁ C₂) : _ ≤ C / (j + 1 : ℝ) ^ 2)
  have hstep {j : ℕ} (hj : window j) :=
    hErrors Y p j (decay j) (decay_pos j).le (decay_le_one j) (hlocal hj).2.1 (hlocal hj).2.2
  have hV {j : ℕ} (hj : window j) (q : ℕ) : |v j q| ≤ A * decay j ^ 3 := by
    have hb := (hlocal hj).2.1
    calc
      _ ≤ (C * decay j ^ 2) * (C * decay j) := (hb.conv hb).point_le q
      _ = C ^ 2 * decay j ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hVA (pow_nonneg (decay_pos j).le 3)
  have hSquare {j q : ℕ} (hj : window j) (hq : 1 ≤ q) :
      v (j + 1) q = v j (q + 2) + Q j q ∧ |Q j q| ≤ A * decay j ^ 4 := by
    obtain ⟨heq, hbd⟩ := square_speed_two (wPos_zero m Y p j) (decay_pos j).le
      (decay_le_one j) (hlocal hj).2.1 (hstep hj).2 hq
    exact ⟨heq, hbd.trans (mul_le_mul_of_nonneg_right hSA (by positivity))⟩
  have hSpatial (l : ℕ) :
      (n : ℝ) ^ 2 * |w n (k + l) - w n k| ≤ 12 * A * (((l : ℝ) + 1) / n) ^ (1 / 4 : ℝ) := by
    apply balance_spatial_modulus hA hn hk l
    · intro q _
      exact ((hlocal hwin).2.1.point_le q).trans (mul_le_mul_of_nonneg_right hCA (sq_nonneg _))
    · intro r hr
      have hjwin (j : ℕ) (hj : j ∈ Finset.Ico r n) : window j :=
        hBelow (Finset.mem_Ico.mp hj).2.le hwin
      apply spatial_transport_bound (v := v) (E := E) (Q := Q) hA hr hk l
      · intro j _ q hq
        dsimp only [E, v, binaryRecursionError]
        rw [positiveShift_apply _ hq, positiveShift_apply _ hq]
        ring
      · exact fun j hj q hq => (hSquare (hjwin j hj) hq).1
      · intro j hj q _
        exact ((hstep (hjwin j hj)).1.point_le q).trans
          (mul_le_mul_of_nonneg_right hDA (by positivity))
      · exact fun j hj q hq => (hSquare (hjwin j hj) hq).2
      · exact fun j hj q => hV (hBelow hj hwin) q
      · intro q hq
        exact ((hlocal (hBelow hr hwin)).1 q hq).trans (by gcongr)
  have hCoeff (j q : ℕ) (hq : 1 ≤ q) : w j q = coeff m Y p j q :=
    wPos_of_ne_zero _ _ _ _ (by omega)
  constructor
  · intro l
    rw [← hCoeff n (k + l) (by omega), ← hCoeff n k hk]
    exact (hSpatial l).trans (by gcongr; linarith)
  · intro i hi
    have hTransport := time_modulus_from_shift (w := w) hA n i k hk (by
      intro j hj q hq
      have hj' : window j := hBelow (Finset.mem_Ico.mp hj).2.le hi
      have hbd := (hstep hj').2.point_le q
      rw [unaryRecursionError, positiveShift_apply _ hq] at hbd
      exact hbd.trans (mul_le_mul_of_nonneg_right hDA (pow_nonneg (decay_pos j).le 3)))
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hinv : decay n ≤ (n : ℝ)⁻¹ := inv_anti₀ hn₀ (by change (n : ℝ) ≤ (n : ℝ) + 1; linarith)
    have hscale : (n : ℝ) ^ 2 * ((i : ℝ) * A * decay n ^ 3) ≤ A * ((i : ℝ) / n) := by
      calc
        _ ≤ (n : ℝ) ^ 2 * ((i : ℝ) * A * (n : ℝ)⁻¹ ^ 3) := by
          have hd := (decay_pos n).le
          gcongr
        _ = _ := by field_simp
    rw [← hCoeff (n + i) k hk, ← hCoeff n k hk]
    calc
      _ ≤ (n : ℝ) ^ 2 * (|w (n + i) k - w n (k + i)| + |w n (k + i) - w n k|) :=
        mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (by positivity)
      _ ≤ A * ((i : ℝ) / n) + 12 * A * (((i : ℝ) + 1) / n) ^ (1 / 4 : ℝ) := by
        rw [mul_add]
        exact add_le_add ((mul_le_mul_of_nonneg_left hTransport (by positivity)).trans hscale) (hSpatial i)
      _ ≤ (13 * A) * ((i : ℝ) / n) + (13 * A) * (((i : ℝ) + 1) / n) ^ (1 / 4 : ℝ) := by
        have hLinear : A ≤ 13 * A := by linarith only [hA]
        have hRoot : 12 * A ≤ 13 * A := by linarith only [hA]
        exact add_le_add (mul_le_mul_of_nonneg_right hLinear (by positivity))
          (mul_le_mul_of_nonneg_right hRoot (by positivity))
      _ = _ := by ring


end DerridaRetaux

