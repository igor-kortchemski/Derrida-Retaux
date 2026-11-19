module

public import DerridaRetaux.Window.Matching
import Mathlib.Analysis.Calculus.MeanValue

/-! # Uniform cubic tails in the critical window

The series for the right derivatives of `h` are dominated by the tilted third
moment. The damped cubic recurrence then controls the loss from damping
generation by generation. Stochastic order gives the same tail bound below
criticality.
-/

@[expose] public section

namespace DerridaRetaux

open Filter Set
open scoped Topology

private lemma hasDerivWithinAt_sum_Ici {f f' : ℕ → ℝ → ℝ} {A : ℕ → ℝ}
    (hA : Summable A) (hs : ∀ x ≥ 0, Summable (fun k => f k x))
    (hd : ∀ k x, 0 ≤ x → HasDerivWithinAt (f k) (f' k x) (Ici 0) x)
    (hb : ∀ k x, 0 ≤ x → |f' k x| ≤ A k) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (fun y => ∑' k, f k y) (∑' k, f' k x) (Ici 0) x := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hbound : ∀ᶠ y in 𝓝[Ici 0 \ {x}] x, ∀ k, ‖slope (f k) x y‖ ≤ A k := by
    filter_upwards [self_mem_nhdsWithin] with y hy k
    have H := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => hd k z hz) (fun z hz => by simpa only [Real.norm_eq_abs] using hb k z hz)
      hx hy.1
    simp only [slope, vsub_eq_sub, smul_eq_mul, norm_mul, norm_inv]
    have hne : y - x ≠ 0 := sub_ne_zero.mpr (fun he => hy.2 (mem_singleton_iff.mpr he))
    calc
      _ ≤ ‖y - x‖⁻¹ * (A k * ‖y - x‖) := mul_le_mul_of_nonneg_left H (by positivity)
      _ = _ := by field_simp [norm_ne_zero_iff.mpr hne]
  have ht := tendsto_tsum_of_dominated_convergence hA
    (fun k => hasDerivWithinAt_iff_tendsto_slope.mp (hd k x hx)) hbound
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  symm
  simp only [slope, vsub_eq_sub, smul_eq_mul]
  rw [← (hs y hy.1).tsum_sub (hs x hx), tsum_mul_left]

private lemma beta_ge_one {m : ℕ} (hm : 2 ≤ m) : 1 ≤ (m : ℝ) - 1 := by
  have : (2 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

private noncomputable def jetCoeff (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | r + 1 => jetCoeff a r * (-a - r)

private noncomputable def jetTerm (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n r k : ℕ) (v : ℝ) : ℝ :=
  let x := (k : ℝ) + 1
  let a := ((m : ℝ) - 1) * x - 1
  jetCoeff a r * (m : ℝ) ^ (k + 1) * prob m Y p n (k + 1) * (1 + v) ^ (-a - r)

private noncomputable def jetSum (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n r : ℕ) (v : ℝ) : ℝ :=
  ∑' k, jetTerm m Y p n r k v

private lemma jetTerm_deriv (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n r k : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    HasDerivAt (jetTerm m Y p n r k) (jetTerm m Y p n (r + 1) k v) v := by
  have H := ((hasDerivAt_id v).const_add 1).rpow_const
    (p := -(((m : ℝ) - 1) * ((k : ℝ) + 1) - 1) - r)
    (Or.inl (by linarith : 1 + v ≠ 0))
  convert H.const_mul (jetCoeff (((m : ℝ) - 1) * ((k : ℝ) + 1) - 1) r *
    (m : ℝ) ^ (k + 1) * prob m Y p n (k + 1)) using 1
  · rfl
  simp only [jetTerm, jetCoeff, Nat.cast_succ, id_eq]
  rw [show -(((m : ℝ) - 1) * ((k : ℝ) + 1) - 1) - ((r : ℝ) + 1) =
    -(((m : ℝ) - 1) * ((k : ℝ) + 1) - 1) - r - 1 by ring]
  ring

private lemma jetTerm_bound {m : ℕ} (hm : 2 ≤ m) (Y : PMF ℕ) (p : ℝ) (n k : ℕ)
    {r : ℕ} (hr : r ≤ 3) {v : ℝ} (hv : 0 ≤ v) :
    |jetTerm m Y p n r k v| ≤
      ((m : ℝ) + 3) ^ 3 * ((k : ℝ) + 1) ^ 3 * (m : ℝ) ^ (k + 1) *
        prob m Y p n (k + 1) := by
  let x : ℝ := (k : ℝ) + 1
  let a : ℝ := ((m : ℝ) - 1) * x - 1
  let L : ℝ := ((m : ℝ) + 3) * x
  have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have ha : 0 ≤ a := by
    dsimp [a]
    exact sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le (beta_ge_one hm) hx)
  have hL : 1 ≤ L := by dsimp [L]; exact one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) m]) hx
  have hc : ∀ i ≤ 3, |jetCoeff a i| ≤ L ^ i := by
    intro i
    induction i with
    | zero => simp [jetCoeff]
    | succ i ih =>
      intro hi
      have hi' : (i : ℝ) ≤ 3 := by exact_mod_cast (show i ≤ 3 by omega)
      have hfactor : |(-a - i : ℝ)| ≤ L := by
        rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) i])]
        dsimp [a, L]
        linarith
      rw [jetCoeff, abs_mul, pow_succ]
      exact mul_le_mul (ih (by omega)) hfactor (abs_nonneg _) (by positivity)
  have hd : (1 + v : ℝ) ^ (-a - r) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) r])
  change |jetCoeff a r * (m : ℝ) ^ (k + 1) * prob m Y p n (k + 1) *
    (1 + v) ^ (-a - r)| ≤ _
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) ^ (k + 1)),
    abs_of_nonneg (prob_nonneg ..), abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  calc
    _ ≤ L ^ 3 * (m : ℝ) ^ (k + 1) * prob m Y p n (k + 1) * 1 := by
      have hc' := (hc r hr).trans (pow_le_pow_right₀ hL hr)
      have hprob := prob_nonneg m Y p n (k + 1)
      gcongr
    _ = _ := by simp [L, x, mul_pow]

private lemma summable_jetTerm {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc 0 1) (n : ℕ) {r : ℕ} (hr : r ≤ 3) {v : ℝ} (hv : 0 ≤ v) :
    Summable fun k => jetTerm m Y p n r k v := by
  have H := (((summable_nat_add_iff 1).mpr (summable_tilted_third_law hh hp.1 hp.2 n)).mul_left
    (((m : ℝ) + 3) ^ 3))
  apply Summable.of_norm_bounded H
  intro k
  simpa only [Real.norm_eq_abs, Nat.cast_add, Nat.cast_one, mul_assoc] using
    jetTerm_bound hh.two_le Y p n k hr hv

private lemma jetSum_deriv {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc 0 1) (n : ℕ) {r : ℕ} (hr : r < 3) {v : ℝ} (hv : 0 ≤ v) :
    HasDerivWithinAt (jetSum m Y p n r) (jetSum m Y p n (r + 1) v) (Ici 0) v := by
  refine hasDerivWithinAt_sum_Ici
    ((((summable_nat_add_iff 1).mpr (summable_tilted_third_law hh hp.1 hp.2 n)).mul_left
      (((m : ℝ) + 3) ^ 3))) (fun _ hx => summable_jetTerm hh hp n hr.le hx)
    (fun k _ hx => (jetTerm_deriv m Y p n r k hx).hasDerivWithinAt) (fun k x hx => ?_) hv
  simpa only [Nat.cast_add, Nat.cast_one, mul_assoc] using
    jetTerm_bound hh.two_le Y p n k (show r + 1 ≤ 3 by omega) hx

private lemma h_eq_jetSum {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc 0 1) (n : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    h m Y p n v = prob m Y p n 0 * (1 + v) + jetSum m Y p n 0 v := by
  let z := (m : ℝ) * (1 + v) ^ (-((m : ℝ) - 1))
  have hbase : 0 < 1 + v := by linarith
  have hz₀ : 0 ≤ z := by dsimp [z]; positivity
  have hz₁ : z ≤ m := by
    exact mul_le_of_le_one_right (Nat.cast_nonneg m)
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith [beta_ge_one hh.two_le]))
  change (1 + v) * (∑' k, z ^ k * prob m Y p n k) = _
  rw [(summable_pgf hh hp.1 hp.2 hz₀ hz₁ n).tsum_eq_zero_add, mul_add]
  simp only [pow_zero, one_mul]
  rw [mul_comm (1 + v) (prob m Y p n 0), add_right_inj, jetSum, ← tsum_mul_left]
  apply tsum_congr
  intro k
  have he : (-((m : ℝ) - 1)) * ((k + 1 : ℕ) : ℝ) + 1 =
      -(((m : ℝ) - 1) * ((k : ℝ) + 1) - 1) - ((0 : ℕ) : ℝ) := by push_cast; ring
  simp only [jetTerm, jetCoeff, one_mul]
  rw [← he, Real.rpow_add_one hbase.ne', Real.rpow_mul_natCast hbase.le]
  simp only [z, mul_pow]
  ring

private noncomputable def hOne (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) (v : ℝ) : ℝ :=
  prob m Y p n 0 + jetSum m Y p n 1 v

private lemma h_deriv {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc 0 1) (n : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    HasDerivWithinAt (h m Y p n) (hOne m Y p n v) (Ici 0) v := by
  have H := (((hasDerivAt_id v).const_add 1).const_mul (prob m Y p n 0)).hasDerivWithinAt
    (s := Ici (0 : ℝ))
  have J := jetSum_deriv hh hp n (r := 0) (by decide) hv
  have D := H.add J
  simp only [mul_one] at D
  exact D.congr_of_mem (fun w hw => h_eq_jetSum hh hp n hw) hv

private lemma hOne_deriv {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc 0 1) (n : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    HasDerivWithinAt (hOne m Y p n) (jetSum m Y p n 2 v) (Ici 0) v :=
  (jetSum_deriv hh hp n (r := 1) (by decide) hv).const_add _

private lemma derivWithin_h_eq_jet {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc 0 1) (n : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    derivWithin (h m Y p n) (Ici 0) v = hOne m Y p n v :=
  (h_deriv hh hp n hv).derivWithin (uniqueDiffOn_Ici 0 v hv)

private lemma derivWithin_h_two_eq_jet {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc 0 1) (n : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    derivWithin (derivWithin (h m Y p n) (Ici 0)) (Ici 0) v = jetSum m Y p n 2 v :=
  ((hOne_deriv hh hp n hv).congr_of_mem
    (fun _ hw => derivWithin_h_eq_jet hh hp n hw) hv).derivWithin (uniqueDiffOn_Ici 0 v hv)

private lemma derivWithin_h_three_eq_jet {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc 0 1) (n : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    derivWithin (derivWithin (derivWithin (h m Y p n) (Ici 0)) (Ici 0)) (Ici 0) v =
      jetSum m Y p n 3 v :=
  ((jetSum_deriv hh hp n (r := 2) (by decide) hv).congr_of_mem
    (fun _ hw => derivWithin_h_two_eq_jet hh hp n hw) hv).derivWithin (uniqueDiffOn_Ici 0 v hv)

/-- The factor `(1+v)^(-βk-1)` in the cubic moment. -/
noncomputable def cubicDamping (m k : ℕ) (v : ℝ) : ℝ :=
  (1 + v) ^ (-(((m : ℝ) - 1) * k) - 1)

/-- The damped cubic moment of the (n)-th law, with damping parameter (v). -/
noncomputable def dampedCubic (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) (v : ℝ) : ℝ :=
  ∑' k, cubicWeight m (law m Y p n) k * cubicDamping m k v

private lemma cubicWeight_nonneg_all {m : ℕ} (hm : 2 ≤ m) (μ : PMF ℕ) (k : ℕ) :
    0 ≤ cubicWeight m μ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · exact cubicWeight_nonneg hm hk

private lemma summable_cubic_atoms {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc 0 1) (n : ℕ) :
    Summable (cubicWeight m (law m Y p n)) :=
  by
    refine Summable.of_nonneg_of_le (cubicWeight_nonneg_all hh.two_le _) ?_
      ((summable_tilted_third_law hh hp.1 hp.2 n).mul_left (2 * (m : ℝ)))
    intro k
    cases k with
    | zero => simp
    | succ k =>
      have hx : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hβ := beta_ge_one hh.two_le
      have hlin : 0 ≤ ((m : ℝ) - 1) * ((k : ℝ) + 1) - 1 :=
        sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hβ hx)
      have hlin' : ((m : ℝ) - 1) * ((k : ℝ) + 1) - 1 ≤ (m : ℝ) * ((k : ℝ) + 1) := by
        linarith
      have hp0 := prob_nonneg m Y p n (k + 1)
      simp only [cubicWeight, Nat.cast_succ, prob] at hp0 ⊢
      calc
        _ ≤ ((k : ℝ) + 1) * (2 * ((k : ℝ) + 1)) * ((m : ℝ) * ((k : ℝ) + 1)) *
            (m : ℝ) ^ (k + 1) * (law m Y p n (k + 1)).toReal := by
          gcongr
          linarith
        _ = _ := by ring

private lemma damping_mem_Icc {m : ℕ} (hm : 2 ≤ m) (k : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    cubicDamping m k v ∈ Icc (0 : ℝ) 1 := by
  have H := mul_nonneg (show 0 ≤ (m : ℝ) - 1 by linarith [beta_ge_one hm]) (Nat.cast_nonneg k)
  exact ⟨Real.rpow_nonneg (by linarith) _, Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
    (by linarith)⟩

private lemma summable_damped_atoms {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc 0 1) (n : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    Summable fun k => cubicWeight m (law m Y p n) k * cubicDamping m k v :=
  Summable.of_nonneg_of_le
    (fun k => mul_nonneg (cubicWeight_nonneg_all hh.two_le _ k) (damping_mem_Icc hh.two_le k hv).1)
    (fun k => mul_le_of_le_one_right (cubicWeight_nonneg_all hh.two_le _ k)
      (damping_mem_Icc hh.two_le k hv).2)
    (summable_cubic_atoms hh hp n)

private lemma damped_operator_eq {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc 0 1) (n : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    ((m : ℝ) - 2) * jetSum m Y p n 2 v - (1 + v) * jetSum m Y p n 3 v =
      ((m : ℝ) - 1) ^ 2 * dampedCubic m Y p n v := by
  unfold jetSum dampedCubic
  rw [(summable_damped_atoms hh hp n hv).tsum_eq_zero_add]
  simp only [cubicWeight_zero, zero_mul, zero_add]
  rw [← tsum_mul_left, ← tsum_mul_left, ←
    ((summable_jetTerm hh hp n (r := 2) (by decide) hv).mul_left _).tsum_sub
      ((summable_jetTerm hh hp n (r := 3) (by decide) hv).mul_left _), ← tsum_mul_left]
  apply tsum_congr
  intro k
  let x : ℝ := (k : ℝ) + 1
  let a : ℝ := ((m : ℝ) - 1) * x - 1
  have he : -a - (2 : ℝ) = -(((m : ℝ) - 1) * x) - 1 := by dsimp [a]; ring
  have hb : 0 < 1 + v := by linarith
  have hr : (1 + v : ℝ) ^ (-a - 2) = (1 + v) ^ (-a - 3) * (1 + v) := by
    rw [← Real.rpow_add_one hb.ne']
    congr 1
    ring
  simp only [jetTerm, jetCoeff, Nat.cast_ofNat, Nat.cast_zero, zero_add, one_mul, cubicWeight, cubicDamping, Nat.cast_succ, prob]
  change _ * ((-a - 0) * (-a - 1) * (m : ℝ) ^ (k + 1) * prob m Y p n (k + 1) *
    (1 + v) ^ (-a - 2)) - _ * (((-a - 0) * (-a - 1) * (-a - 2)) *
    (m : ℝ) ^ (k + 1) * prob m Y p n (k + 1) * (1 + v) ^ (-a - 3)) =
    _ * (x * (x + 1) * a * (m : ℝ) ^ (k + 1) * prob m Y p n (k + 1) *
      (1 + v) ^ (-(((m : ℝ) - 1) * x) - 1))
  rw [← he, hr]
  dsimp [a]
  ring

/-- The damped cubic series is the cubic differential operator on the right derivatives of `h`. -/
theorem damped_cubic_series {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc 0 1) (n : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    let h₂ := derivWithin (derivWithin (h m Y p n) (Ici 0)) (Ici 0)
    dampedCubic m Y p n v = (((m : ℝ) - 1) ^ 2)⁻¹ *
      (((m : ℝ) - 2) * h₂ v - (1 + v) * derivWithin h₂ (Ici 0) v) := by
  dsimp only
  rw [derivWithin_h_two_eq_jet hh hp n hv, derivWithin_h_three_eq_jet hh hp n hv,
    damped_operator_eq hh hp n hv, ← mul_assoc, inv_mul_cancel₀, one_mul]
  have H := beta_ge_one hh.two_le
  positivity

/-- The cubic series written with the positive-support coefficients (w_n(k)). -/
theorem dampedCubic_eq_wPos_tsum {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    (p v : ℝ) (n : ℕ) :
    dampedCubic m Y p n v = ((m : ℝ) - 1)⁻¹ *
      ∑' k : ℕ, wPos m Y p n k * (k : ℝ) * (k + 1) * (((m : ℝ) - 1) * k - 1) *
        cubicDamping m k v := by
  have hβ : (m : ℝ) - 1 ≠ 0 := by linarith [beta_ge_one hh.two_le]
  rw [dampedCubic, ← tsum_mul_left]
  apply tsum_congr
  intro k
  rcases eq_or_ne k 0 with rfl | hk
  · simp [wPos_zero]
  · rw [wPos_of_ne_zero m Y p n hk]
    simp only [cubicWeight, coeff, prob]
    field_simp

@[simp] theorem dampedCubic_zero (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) :
    dampedCubic m Y p n 0 = P m Y p n := by
  simp [dampedCubic, cubicDamping, P, cubicWeight, prob]

/-- Damping decreases the nonnegative cubic moment. -/
theorem dampedCubic_mem_Icc {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p v : ℝ} (hp : p ∈ Icc 0 1) (hv : 0 ≤ v) (n : ℕ) :
    dampedCubic m Y p n v ∈ Icc (0 : ℝ) (P m Y p n) := by
  refine ⟨tsum_nonneg (fun k => mul_nonneg (cubicWeight_nonneg_all hh.two_le _ k)
    (damping_mem_Icc hh.two_le k hv).1), ?_⟩
  exact (summable_damped_atoms hh hp n hv).tsum_le_tsum
    (fun k => mul_le_of_le_one_right (cubicWeight_nonneg_all hh.two_le _ k)
      (damping_mem_Icc hh.two_le k hv).2) (summable_cubic_atoms hh hp n)

private lemma hasDerivWithinAt_power_first {m : ℕ} {f u : ℝ → ℝ} {v : ℝ}
    (hf : HasDerivWithinAt f (u v) (Ici 0) v) :
    HasDerivWithinAt (fun x => f x ^ m) ((m : ℝ) * f v ^ (m - 1) * u v) (Ici 0) v :=
  hf.pow m

private lemma hasDerivWithinAt_power_second {m : ℕ} (hm : 2 ≤ m) {f u w : ℝ → ℝ} {v : ℝ}
    (hf : HasDerivWithinAt f (u v) (Ici 0) v)
    (hu : HasDerivWithinAt u (w v) (Ici 0) v) :
    HasDerivWithinAt (fun x => (m : ℝ) * f x ^ (m - 1) * u x)
      ((m : ℝ) * ((m : ℝ) - 1) * f v ^ (m - 2) * u v ^ 2 +
       (m : ℝ) * f v ^ (m - 1) * w v) (Ici 0) v := by
  convert ((hf.pow (m - 1)).const_mul (m : ℝ)).mul hu using 1
  simp only [Pi.pow_apply]
  rw [show m - 1 - 1 = m - 2 by omega, Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
  ring

private lemma hasDerivWithinAt_power_third {m : ℕ} (hm : 2 ≤ m) {f u w t : ℝ → ℝ} {v : ℝ}
    (hf : HasDerivWithinAt f (u v) (Ici 0) v)
    (hu : HasDerivWithinAt u (w v) (Ici 0) v)
    (hw : HasDerivWithinAt w (t v) (Ici 0) v) :
    HasDerivWithinAt (fun x => (m : ℝ) * ((m : ℝ) - 1) * f x ^ (m - 2) * u x ^ 2 +
        (m : ℝ) * f x ^ (m - 1) * w x)
      ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * f v ^ (m - 3) * u v ^ 3 +
       3 * (m : ℝ) * ((m : ℝ) - 1) * f v ^ (m - 2) * u v * w v +
       (m : ℝ) * f v ^ (m - 1) * t v) (Ici 0) v := by
  convert (((hf.pow (m - 2)).const_mul ((m : ℝ) * ((m : ℝ) - 1))).mul (hu.pow 2)).add
    (((hf.pow (m - 1)).const_mul (m : ℝ)).mul hw) using 1
  rw [show m - 2 - 1 = m - 3 by omega, show m - 1 - 1 = m - 2 by omega,
    Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_sub hm, Nat.cast_one]
  norm_num
  ring

private lemma damped_product_jet {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc 0 1) (j : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    let H := h m Y p j v
    let U := hOne m Y p j v
    let W := jetSum m Y p j 2 v
    dampedCubic m Y p (j + 1) v = H ^ (m - 1) * dampedCubic m Y p j v +
      ((m : ℝ) - 1)⁻¹ * (((m : ℝ) - 2) * H ^ (m - 2) * U ^ 2 -
        3 * (1 + v) * H ^ (m - 2) * U * W -
        ((m : ℝ) - 2) * (1 + v) * H ^ (m - 3) * U ^ 3) := by
  let f := h m Y p j
  let u := hOne m Y p j
  let w := jetSum m Y p j 2
  let t := jetSum m Y p j 3
  let c := prob m Y p j 0 ^ m
  let M : ℝ := m
  let B : ℝ := M - 1
  let A : ℝ := M - 2
  let z (x : ℝ) := 1 + x
  let R₁ (x : ℝ) := M⁻¹ * (M * f x ^ (m - 1) * u x + c * (M - M * z x ^ (m - 1)))
  let R₂ (x : ℝ) := M⁻¹ * (M * B * f x ^ (m - 2) * u x ^ 2 +
    M * f x ^ (m - 1) * w x - c * (M * B * z x ^ (m - 2)))
  let R₃ (x : ℝ) := M⁻¹ * (M * B * A * f x ^ (m - 3) * u x ^ 3 +
    3 * M * B * f x ^ (m - 2) * u x * w x + M * f x ^ (m - 1) * t x -
    c * (M * B * A * z x ^ (m - 3)))
  have hz (x : ℝ) : HasDerivWithinAt z 1 (Ici 0) x := (hasDerivAt_id x).const_add 1 |>.hasDerivWithinAt
  have hz₀ (x : ℝ) : HasDerivWithinAt (fun _ : ℝ => (1 : ℝ)) 0 (Ici 0) x :=
    (hasDerivAt_const x 1).hasDerivWithinAt
  have D₁ (x : ℝ) (hx : 0 ≤ x) : HasDerivWithinAt (h m Y p (j + 1)) (R₁ x) (Ici 0) x := by
    have hf := hasDerivWithinAt_power_first (m := m) (h_deriv hh hp j hx)
    have hg := (((hz x).const_mul M).sub (hasDerivWithinAt_power_first (m := m) (u := fun _ => 1) (hz x))).const_mul c
    have HD := ((hf.add hg).const_mul M⁻¹).congr_of_mem
      (fun y hy => h_identity hh hp.1 hp.2 j hy) hx
    refine HD.congr_deriv ?_
    dsimp [R₁, f, u, M]
    ring
  have E₁ (x : ℝ) (hx : 0 ≤ x) : hOne m Y p (j + 1) x = R₁ x := by
    rw [← derivWithin_h_eq_jet hh hp (j + 1) hx]
    exact (D₁ x hx).derivWithin (uniqueDiffOn_Ici 0 x hx)
  have D₂ (x : ℝ) (hx : 0 ≤ x) : HasDerivWithinAt R₁ (R₂ x) (Ici 0) x := by
    have hf := hasDerivWithinAt_power_second hh.two_le (h_deriv hh hp j hx) (hOne_deriv hh hp j hx)
    have hg := ((hasDerivWithinAt_power_second hh.two_le (u := fun _ => 1) (w := fun _ => 0) (hz x) (hz₀ x)).const_sub M).const_mul c
    convert (hf.add hg).const_mul M⁻¹ using 1
    · funext y
      simp only [R₁, f, u, M, Pi.add_apply]
      ring
    · dsimp [R₂, f, u, w, B, M]
      ring
  have E₂ (x : ℝ) (hx : 0 ≤ x) : jetSum m Y p (j + 1) 2 x = R₂ x := by
    exact ((hOne_deriv hh hp (j + 1) hx).derivWithin (uniqueDiffOn_Ici 0 x hx)).symm.trans
      (((D₂ x hx).congr_of_mem E₁ hx).derivWithin (uniqueDiffOn_Ici 0 x hx))
  have D₃ : HasDerivWithinAt R₂ (R₃ v) (Ici 0) v := by
    have hf := hasDerivWithinAt_power_third hh.two_le (h_deriv hh hp j hv) (hOne_deriv hh hp j hv)
      (jetSum_deriv hh hp j (r := 2) (by decide) hv)
    have hg := hasDerivWithinAt_power_third hh.two_le (u := fun _ => 1)
      (w := fun _ => 0) (t := fun _ => 0) (hz v) (hz₀ v)
      ((hasDerivAt_const v (0 : ℝ)).hasDerivWithinAt)
    convert (hf.sub (hg.const_mul c)).const_mul M⁻¹ using 1
    · funext y
      simp only [R₂, f, u, w, B, M, Pi.sub_apply]
      ring
    · dsimp [R₃, f, u, w, t, A, B, M]
      ring
  have E₃ : jetSum m Y p (j + 1) 3 v = R₃ v := by
    exact ((jetSum_deriv hh hp (j + 1) (r := 2) (by decide) hv).derivWithin
      (uniqueDiffOn_Ici 0 v hv)).symm.trans
        (((D₃.congr_of_mem E₂ hv).derivWithin (uniqueDiffOn_Ici 0 v hv)))
  have hM : M ≠ 0 := by dsimp [M]; linarith [beta_ge_one hh.two_le]
  have hB : B ≠ 0 := by dsimp [B, M]; linarith [beta_ge_one hh.two_le]
  have hm := hh.two_le
  have hzpow : A * z v ^ (m - 2) = A * z v ^ (m - 3) * z v := by
    by_cases he : m = 2
    · simp [A, M, he]
    · rw [show m - 2 = (m - 3) + 1 by omega, pow_succ]
      ring
  have H := damped_operator_eq hh hp (j + 1) hv
  change A * _ - (1 + v) * _ = B ^ 2 * _ at H
  rw [E₂ v hv, E₃] at H
  have H' := damped_operator_eq hh hp j hv
  change A * w v - (1 + v) * t v = B ^ 2 * _ at H'
  change _ = f v ^ (m - 1) * _ + B⁻¹ *
    (A * f v ^ (m - 2) * u v ^ 2 - 3 * (1 + v) * f v ^ (m - 2) * u v * w v -
      A * (1 + v) * f v ^ (m - 3) * u v ^ 3)
  have HR₂ : R₂ v = B * f v ^ (m - 2) * u v ^ 2 +
      f v ^ (m - 1) * w v - c * (B * z v ^ (m - 2)) := by
    dsimp only [R₂]
    field_simp [hM]
  have HR₃ : R₃ v = B * A * f v ^ (m - 3) * u v ^ 3 +
      3 * B * f v ^ (m - 2) * u v * w v + f v ^ (m - 1) * t v -
      c * (B * A * z v ^ (m - 3)) := by
    dsimp only [R₃]
    field_simp [hM]
  rw [HR₂, HR₃] at H
  change A * z v ^ (m - 2) = A * z v ^ (m - 3) * (1 + v) at hzpow
  apply (mul_right_inj' (pow_ne_zero 2 hB)).mp
  rw [mul_add]
  have hcancel (x : ℝ) : B ^ 2 * (B⁻¹ * x) = B * x := by field_simp [hB]
  rw [hcancel]
  linear_combination -H + f v ^ (m - 1) * H' - c * B * hzpow

/-- The finite-power recurrence for the damped cubic moment, including (m=2). -/
theorem damped_finite_power_rule {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc 0 1) (j : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    let H := h m Y p j v
    let U := derivWithin (h m Y p j) (Ici 0) v
    let W := derivWithin (derivWithin (h m Y p j) (Ici 0)) (Ici 0) v
    dampedCubic m Y p (j + 1) v = H ^ (m - 1) * dampedCubic m Y p j v +
      ((m : ℝ) - 1)⁻¹ * (((m : ℝ) - 2) * H ^ (m - 2) * U ^ 2 -
        3 * (1 + v) * H ^ (m - 2) * U * W -
        ((m : ℝ) - 2) * (1 + v) * H ^ (m - 3) * U ^ 3) := by
  dsimp only
  rw [derivWithin_h_eq_jet hh hp j hv, derivWithin_h_two_eq_jet hh hp j hv]
  exact damped_product_jet hh hp j hv

/-- For binary branching, only the mixed derivative correction survives. -/
theorem damped_finite_power_rule_two {Y : PMF ℕ} (hh : StandingHyp 2 Y)
    {p : ℝ} (hp : p ∈ Icc 0 1) (j : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    let U := derivWithin (h 2 Y p j) (Ici 0)
    dampedCubic 2 Y p (j + 1) v = h 2 Y p j v * dampedCubic 2 Y p j v -
      3 * (1 + v) * U v * derivWithin U (Ici 0) v := by
  have H := damped_finite_power_rule hh hp j hv
  dsimp only at H ⊢
  norm_num [sub_eq_add_neg] at H ⊢
  exact H

private lemma h_zero_eq_g (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) :
    h m Y p n 0 = g m Y p n := by simp [h, g]

private lemma hOne_zero {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc 0 1) (j : ℕ) :
    hOne m Y p j 0 = -d m Y p j := by
  rw [← derivWithin_h_eq_jet hh hp j (le_refl 0)]
  exact (hasDerivWithinAt_h_zero hh hp.1 hp.2 j).derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)

private lemma jetTwo_zero {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc 0 1) (j : ℕ) :
    jetSum m Y p j 2 0 = ((m : ℝ) - 1) * K m Y p j := by
  rw [← derivWithin_h_two_eq_jet hh hp j (le_refl 0)]
  exact (hasDerivWithinAt_derivWithin_h_zero hh hp.1 hp.2 j).derivWithin
    (uniqueDiffOn_Ici 0 0 le_rfl)

private lemma jetTerm_exponent_nonpos {m : ℕ} (hm : 2 ≤ m) (k r : ℕ) :
    -(((m : ℝ) - 1) * ((k : ℝ) + 1) - 1) - (r : ℝ) ≤ 0 := by
  have H := one_le_mul_of_one_le_of_one_le (beta_ge_one hm)
    (show (1 : ℝ) ≤ (k : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) k])
  linarith [Nat.cast_nonneg (α := ℝ) r]

private lemma jet_bounds {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc 0 1) (j : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    jetSum m Y p j 2 v ∈ Icc (0 : ℝ) (((m : ℝ) - 1) * K m Y p j) ∧
    |jetSum m Y p j 3 v| ≤ ((m : ℝ) - 1) ^ 2 * P m Y p j := by
  have H₂ (k : ℕ) : 0 ≤ jetTerm m Y p j 2 k v ∧
      jetTerm m Y p j 2 k v ≤ jetTerm m Y p j 2 k 0 := by
    have hA := jetTerm_exponent_nonpos hh.two_le k 0
    have hB := jetTerm_exponent_nonpos hh.two_le k 1
    have hAB := mul_nonneg_of_nonpos_of_nonpos hA hB
    have hbase : 0 ≤ 1 + v := by linarith
    have hr := Real.rpow_le_one_of_one_le_of_nonpos (by linarith : 1 ≤ 1 + v)
      (jetTerm_exponent_nonpos hh.two_le k 2)
    simp only [jetTerm, jetCoeff, one_mul, add_zero, Real.one_rpow]
    exact ⟨mul_nonneg (mul_nonneg (mul_nonneg hAB (by positivity)) (prob_nonneg ..))
      (Real.rpow_nonneg hbase _), mul_le_mul_of_nonneg_left hr
        (mul_nonneg (mul_nonneg hAB (by positivity)) (prob_nonneg ..))⟩
  have h₂₀ : 0 ≤ jetSum m Y p j 2 v := tsum_nonneg (fun k => (H₂ k).1)
  refine ⟨⟨h₂₀, ?_⟩, ?_⟩
  · rw [← jetTwo_zero hh hp j]
    exact (summable_jetTerm hh hp j (r := 2) (by decide) hv).tsum_le_tsum
      (fun k => (H₂ k).2) (summable_jetTerm hh hp j (by decide) le_rfl)
  · have H₃ (k : ℕ) : jetTerm m Y p j 3 k v ≤ 0 := by
      have hAB := mul_nonneg_of_nonpos_of_nonpos (jetTerm_exponent_nonpos hh.two_le k 0)
        (jetTerm_exponent_nonpos hh.two_le k 1)
      have hC := jetTerm_exponent_nonpos hh.two_le k 2
      simp only [jetTerm, jetCoeff, one_mul]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hAB hC)
            (by positivity)) (prob_nonneg ..)) (Real.rpow_nonneg (by linarith) _)
    have h₃ : jetSum m Y p j 3 v ≤ 0 := tsum_nonpos H₃
    have hM : 0 ≤ (m : ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast hh.two_le)
    rw [abs_of_nonpos h₃]
    have H := damped_operator_eq hh hp j hv
    have hD := (dampedCubic_mem_Icc hh hp hv j).2
    nlinarith [mul_nonneg hM h₂₀, mul_nonpos_of_nonneg_of_nonpos hv h₃,
      mul_le_mul_of_nonneg_left hD (sq_nonneg ((m : ℝ) - 1))]

private lemma abs_sub_zero_le_of_hasDeriv {f f' : ℝ → ℝ} {v B : ℝ} (hv : 0 ≤ v)
    (hd : ∀ x ≥ 0, HasDerivWithinAt f (f' x) (Ici 0) x)
    (hb : ∀ x ∈ Icc 0 v, |f' x| ≤ B) :
    |f v - f 0| ≤ v * B := by
  rw [mul_comm v B]
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hv] using
    (convex_Icc 0 v).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hd x hx.1).mono (fun _ hy => hy.1))
      (fun x hx => by simpa only [Real.norm_eq_abs] using hb x hx)
      ⟨le_rfl, hv⟩ ⟨hv, le_rfl⟩

private lemma derivative_differences {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc 0 1) (j : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    |hOne m Y p j v - hOne m Y p j 0| ≤ v * (((m : ℝ) - 1) * K m Y p j) ∧
    |jetSum m Y p j 2 v - jetSum m Y p j 2 0| ≤ v * (((m : ℝ) - 1) ^ 2 * P m Y p j) := by
  constructor
  · apply abs_sub_zero_le_of_hasDeriv hv (fun _ hx => hOne_deriv hh hp j hx)
    intro x hx
    have H := (jet_bounds hh hp j hx.1).1
    rw [abs_of_nonneg H.1]
    exact H.2
  · exact abs_sub_zero_le_of_hasDeriv hv
      (fun _ hx => jetSum_deriv hh hp j (r := 2) (by decide) hx)
      (fun _ hx => (jet_bounds hh hp j hx.1).2)

/-- The second and third right derivatives and the first two derivative increments are
controlled by the undamped tilted moments. -/
theorem damped_derivative_bounds {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc 0 1) (j : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    let β := (m : ℝ) - 1
    let U := derivWithin (h m Y p j) (Ici 0)
    let W := derivWithin U (Ici 0)
    W v ∈ Icc 0 (β * K m Y p j) ∧
    |derivWithin W (Ici 0) v| ≤ β ^ 2 * P m Y p j ∧
    |U v + d m Y p j| ≤ v * (β * K m Y p j) ∧
    |W v - β * K m Y p j| ≤ v * (β ^ 2 * P m Y p j) := by
  dsimp only
  rw [derivWithin_h_eq_jet hh hp j hv, derivWithin_h_two_eq_jet hh hp j hv,
    derivWithin_h_three_eq_jet hh hp j hv]
  obtain ⟨h₂, h₃⟩ := jet_bounds hh hp j hv
  obtain ⟨h₁', h₂'⟩ := derivative_differences hh hp j hv
  rw [hOne_zero hh hp j, sub_neg_eq_add] at h₁'
  rw [jetTwo_zero hh hp j] at h₂'
  exact ⟨h₂, h₃, h₁', h₂'⟩

/-- Separate bounds on magnitude and change in a factor of the recurrence. -/
private structure Perturbation (v x y M D : ℝ) : Prop where
  value : |x| ≤ M
  initial : |y| ≤ M
  difference : |x - y| ≤ v * D

private lemma Perturbation.widen {v x y M D M' D' : ℝ} (H : Perturbation v x y M D)
    (hv : 0 ≤ v) (hm : M ≤ M') (hd : D ≤ D') : Perturbation v x y M' D' :=
  ⟨H.value.trans hm, H.initial.trans hm, H.difference.trans (mul_le_mul_of_nonneg_left hd hv)⟩

private lemma Perturbation.const (v x : ℝ) : Perturbation v x x |x| 0 :=
  ⟨le_rfl, le_rfl, by simp⟩

private lemma Perturbation.mul {v x y X D a b A E : ℝ}
    (H : Perturbation v x y X D) (G : Perturbation v a b A E) :
    Perturbation v (x * a) (y * b) (X * A) (X * E + D * A) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul]
    exact mul_le_mul H.value G.value (abs_nonneg _) ((abs_nonneg _).trans H.value)
  · rw [abs_mul]
    exact mul_le_mul H.initial G.initial (abs_nonneg _) ((abs_nonneg _).trans H.initial)
  · calc
      |x * a - y * b| = |x * (a - b) + (x - y) * b| := by ring_nf
      _ ≤ |x| * |a - b| + |x - y| * |b| := by simpa only [abs_mul] using abs_add_le (x * (a - b)) ((x - y) * b)
      _ ≤ X * (v * E) + (v * D) * A := by
        have hX := H.value
        have hA := G.initial
        have hd := H.difference
        exact add_le_add (mul_le_mul hX G.difference (abs_nonneg _) ((abs_nonneg _).trans hX))
          (mul_le_mul hd hA (abs_nonneg _) ((abs_nonneg _).trans hd))
      _ = _ := by ring

private lemma Perturbation.mul_uniform {v x y X a b A : ℝ}
    (H : Perturbation v x y X X) (G : Perturbation v a b A A) (hv : 0 ≤ v) :
    Perturbation v (x * a) (y * b) (2 * X * A) (2 * X * A) := by
  have hX := (abs_nonneg _).trans H.value
  have hA := (abs_nonneg _).trans G.value
  exact (H.mul G).widen hv (by nlinarith [mul_nonneg hX hA]) (by ring_nf; rfl)

private lemma abs_sub_bound (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)

private lemma Perturbation.sub {v x y X D a b A E : ℝ}
    (H : Perturbation v x y X D) (G : Perturbation v a b A E) :
    Perturbation v (x - a) (y - b) (X + A) (D + E) := by
  refine ⟨(abs_sub_bound ..).trans (add_le_add H.value G.value),
    (abs_sub_bound ..).trans (add_le_add H.initial G.initial), ?_⟩
  rw [show x - a - (y - b) = (x - y) - (a - b) by ring, mul_add]
  exact (abs_sub_bound ..).trans (add_le_add H.difference G.difference)

private lemma Perturbation.pow {v x y X D : ℝ} (H : Perturbation v x y X D) (r : ℕ) :
    Perturbation v (x ^ r) (y ^ r) (X ^ r) (D * (r : ℝ) * X ^ (r - 1)) := by
  have hX := (abs_nonneg _).trans H.value
  refine ⟨by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) H.value _,
    by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) H.initial _, ?_⟩
  calc
    _ ≤ |x - y| * (r : ℝ) * max |x| |y| ^ (r - 1) := abs_pow_sub_pow_le x y r
    _ ≤ (v * D) * (r : ℝ) * X ^ (r - 1) := by
      have hm : max |x| |y| ≤ X := max_le H.value H.initial
      have hd := H.difference
      have hmax : 0 ≤ max |x| |y| := (abs_nonneg _).trans (le_max_left ..)
      have hD := (abs_nonneg _).trans hd
      gcongr
    _ = _ := by ring

private lemma Perturbation.pow_uniform {v x y B : ℝ} (H : Perturbation v x y B B)
    (hv : 0 ≤ v) (hB : 1 ≤ B) {r m : ℕ} (hr : r ≤ m) :
    Perturbation v (x ^ r) (y ^ r) ((m + 1 : ℝ) * B ^ (m + 1))
      ((m + 1 : ℝ) * B ^ (m + 1)) := by
  have hm : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hr' : (r : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (show r ≤ m + 1 by omega)
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  apply (H.pow r).widen hv
  · exact (pow_le_pow_right₀ hB (show r ≤ m + 1 by omega)).trans (le_mul_of_one_le_left
      (pow_nonneg hB₀ _) hm)
  · calc
      _ = (r : ℝ) * B ^ ((r - 1) + 1) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul hr' (pow_le_pow_right₀ hB (by omega)) (by positivity) (by linarith)

private lemma cubic_bracket_bound {m : ℕ} {v H H₀ U U₀ W W₀ P A S : ℝ}
    (hv : 0 ≤ v) (hP : 0 ≤ P) (hS : 1 ≤ S)
    (hsA : Perturbation v A A S S) (hs3 : Perturbation v 3 3 S S)
    (hs1 : Perturbation v (1 + v) 1 S S)
    (hp₂ : Perturbation v (H ^ (m - 2)) (H₀ ^ (m - 2)) S S)
    (hp₃ : Perturbation v (H ^ (m - 3)) (H₀ ^ (m - 3)) S S)
    (hu₂ : Perturbation v (U ^ 2) (U₀ ^ 2) (S * P) (S * P))
    (hu₃ : Perturbation v (U ^ 3) (U₀ ^ 3) (S * P) (S * P))
    (hUW : Perturbation v (U * W) (U₀ * W₀) (S * P) (S * P)) :
    |(A * H₀ ^ (m - 2) * U₀ ^ 2 - 3 * H₀ ^ (m - 2) * U₀ * W₀ -
        A * H₀ ^ (m - 3) * U₀ ^ 3) -
      (A * H ^ (m - 2) * U ^ 2 - 3 * (1 + v) * H ^ (m - 2) * U * W -
        A * (1 + v) * H ^ (m - 3) * U ^ 3)| ≤ v * (20 * S ^ 4 * P) := by
  have h₁ := (hsA.mul_uniform hp₂ hv).mul_uniform hu₂ hv
  have h₂ := ((hs3.mul_uniform hs1 hv).mul_uniform hp₂ hv).mul_uniform hUW hv
  have h₃ := ((hsA.mul_uniform hs1 hv).mul_uniform hp₃ hv).mul_uniform
    hu₃ hv
  have HB := ((h₁.sub h₂).sub h₃).difference
  rw [abs_sub_comm]
  change |(A * H ^ (m - 2) * U ^ 2 - 3 * (1 + v) * H ^ (m - 2) * U * W -
    A * (1 + v) * H ^ (m - 3) * U ^ 3) -
    (A * H₀ ^ (m - 2) * U₀ ^ 2 - 3 * H₀ ^ (m - 2) * U₀ * W₀ -
      A * H₀ ^ (m - 3) * U₀ ^ 3)| ≤ v * (20 * S ^ 4 * P)
  calc
    _ ≤ v * (2 * (2 * S * S) * (S * P) + 2 * (2 * (2 * S * S) * S) * (S * P) +
      2 * (2 * (2 * S * S) * S) * (S * P)) := by
      simpa only [mul_one, mul_assoc] using HB
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hv
      have hSp : 0 ≤ 4 * S ^ 3 * P := by positivity
      have hCmp := mul_le_mul_of_nonneg_right hS hSp
      nlinarith only [hCmp]

private noncomputable def cubicStepScale (m : ℕ) (B C : ℝ) : ℝ :=
  let β := (m : ℝ) - 1
  let A := (m : ℝ) - 2
  4 + A + ((m : ℝ) + 1) * B ^ (m + 1) + B ^ 3 * C +
    3 * B ^ 2 * β * (C + 2) + B * β * (C + 2) + (B + 2) * β ^ 2

set_option maxHeartbeats 800000 in
private lemma cubic_step_algebra {m : ℕ} (hm : 2 ≤ m) {v H H₀ U U₀ W W₀ P B C : ℝ}
    (hv : 0 ≤ v) (hv₁ : v ≤ 1) (hB : 2 ≤ B) (hC : 1 ≤ C) (hP : 0 ≤ P) (hCP : 1 ≤ C * P)
    {K : ℝ} (_hK : 0 ≤ K) (hKP : K ≤ (C + 2) * P) (hKsq : K ^ 2 ≤ 2 * P)
    (hH : Perturbation v H H₀ B B)
    (hU : Perturbation v U U₀ B (((m : ℝ) - 1) * K))
    (hW : Perturbation v W W₀ (((m : ℝ) - 1) * K) (((m : ℝ) - 1) ^ 2 * P)) :
    let A := (m : ℝ) - 2
    let S := cubicStepScale m B C
    |H₀ ^ (m - 1) - H ^ (m - 1)| ≤ v * S ∧
    |(A * H₀ ^ (m - 2) * U₀ ^ 2 - 3 * H₀ ^ (m - 2) * U₀ * W₀ -
        A * H₀ ^ (m - 3) * U₀ ^ 3) -
      (A * H ^ (m - 2) * U ^ 2 - 3 * (1 + v) * H ^ (m - 2) * U * W -
        A * (1 + v) * H ^ (m - 3) * U ^ 3)| ≤ v * (20 * S ^ 4 * P) := by
  dsimp only
  let β := (m : ℝ) - 1
  let A := (m : ℝ) - 2
  let T := ((m : ℝ) + 1) * B ^ (m + 1)
  let L₀ := B ^ 3 * C
  let L₁ := 3 * B ^ 2 * β * (C + 2)
  let L₂ := B * β * (C + 2)
  let L₃ := (B + 2) * β ^ 2
  let S := 4 + A + T + L₀ + L₁ + L₂ + L₃
  have hβ : 0 ≤ β := by dsimp [β]; linarith [beta_ge_one hm]
  have hA : 0 ≤ A := sub_nonneg.mpr (by exact_mod_cast hm)
  have hB₁ : 1 ≤ B := by linarith
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hL₀ : 0 ≤ L₀ := by dsimp [L₀]; positivity
  have hL₁ : 0 ≤ L₁ := by dsimp [L₁]; positivity
  have hL₂ : 0 ≤ L₂ := by dsimp [L₂]; positivity
  have hL₃ : 0 ≤ L₃ := by dsimp [L₃]; positivity
  have hS : 1 ≤ S := by dsimp only [S]; linarith
  have hST : T ≤ S := by dsimp only [S]; linarith
  have hpow (r : ℕ) (hr : r ≤ m) : Perturbation v (H ^ r) (H₀ ^ r) S S :=
    (hH.pow_uniform hv hB₁ hr).widen hv hST hST
  constructor
  · rw [abs_sub_comm]
    exact (hpow _ (by omega)).difference
  have hU' (r : ℕ) (hr₁ : r ≤ 3) :
      Perturbation v (U ^ r) (U₀ ^ r) (S * P) (S * P) := by
    apply (hU.pow r).widen hv
    · calc
        _ ≤ B ^ 3 := pow_le_pow_right₀ hB₁ hr₁
        _ ≤ L₀ * P := by
          have H := mul_le_mul_of_nonneg_left hCP (pow_nonneg (by positivity : 0 ≤ B) 3)
          dsimp [L₀]
          nlinarith only [H]
        _ ≤ S * P := mul_le_mul_of_nonneg_right (by dsimp only [S]; linarith) hP
    · have hr' : (r : ℝ) ≤ 3 := by exact_mod_cast hr₁
      calc
        _ ≤ (β * ((C + 2) * P)) * 3 * B ^ 2 := by
          have hpowB := pow_le_pow_right₀ hB₁ (show r - 1 ≤ 2 by omega)
          gcongr
        _ = L₁ * P := by dsimp [L₁]; ring
        _ ≤ S * P := mul_le_mul_of_nonneg_right (by dsimp only [S]; linarith) hP
  have hUW : Perturbation v (U * W) (U₀ * W₀) (S * P) (S * P) := by
    apply (hU.mul hW).widen hv
    · calc
        _ ≤ B * (β * ((C + 2) * P)) := by gcongr
        _ = L₂ * P := by dsimp [L₂]; ring
        _ ≤ S * P := mul_le_mul_of_nonneg_right (by dsimp only [S]; linarith) hP
    · calc
        _ = B * (β ^ 2 * P) + β ^ 2 * K ^ 2 := by ring
        _ ≤ B * (β ^ 2 * P) + β ^ 2 * (2 * P) := by gcongr
        _ = L₃ * P := by dsimp [L₃]; ring
        _ ≤ S * P := mul_le_mul_of_nonneg_right (by dsimp only [S]; linarith) hP
  have hsA : Perturbation v A A S S :=
    (Perturbation.const v A).widen hv (by rw [abs_of_nonneg hA]; dsimp only [S]; linarith)
      (by linarith)
  have hs3 : Perturbation v 3 3 S S :=
    (Perturbation.const v 3).widen hv (by rw [abs_of_nonneg (by norm_num)]; dsimp only [S]; linarith)
      (by linarith)
  have hB' : B ≤ T := calc
    B ≤ B ^ (m + 1) := by simpa using pow_le_pow_right₀ hB₁ (show 1 ≤ m + 1 by omega)
    _ ≤ T := le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hs1 : Perturbation v (1 + v) 1 S S := by
    have hSB := hB'.trans hST
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_one]
      exact hS
    · simpa [abs_of_nonneg hv] using mul_le_mul_of_nonneg_left hS hv
  exact cubic_bracket_bound hv hP hS hsA hs3 hs1 (hpow _ (by omega)) (hpow _ (by omega))
    (hU' 2 (by decide)) (hU' 3 (by decide)) hUW

/-- The loss from damping the cubic moment. -/
noncomputable def cubicDeficit (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) (v : ℝ) : ℝ :=
  P m Y p n - dampedCubic m Y p n v

set_option maxHeartbeats 800000 in
/-- In the two-sided small window the one-generation deficit is bounded by its transported
value plus a cubic-moment error of order (v). -/
theorem one_step_damped_deficit {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ (p : ℝ) (n : ℕ), p ∈ Icc 0 1 → 1 ≤ n →
        |p - criticalParameter m Y| * (n + 1 : ℝ) ^ 2 ≤ η →
        ∀ j < n, ∀ v ∈ Icc (0 : ℝ) (1 / (n : ℝ)),
          0 ≤ cubicDeficit m Y p (j + 1) v ∧
          cubicDeficit m Y p (j + 1) v ≤ g m Y p j ^ (m - 1) * cubicDeficit m Y p j v +
            C * v * P m Y p j := by
  obtain ⟨η₁, C, hη₁, hC, H⟩ := matching hh
  obtain ⟨η₂, _, _, D, hη₂, _, _, hD, G⟩ := window_basic_matching hh
  let β := (m : ℝ) - 1
  let A := (m : ℝ) - 2
  let E := 1 + β * C
  let B := 1 + D + E
  let S := cubicStepScale m B C
  have hβ : 1 ≤ β := beta_ge_one hh.two_le
  have hA : 0 ≤ A := sub_nonneg.mpr (by exact_mod_cast hh.two_le)
  have hE : 1 ≤ E := by dsimp [E]; nlinarith [mul_nonneg (by linarith : 0 ≤ β) (by linarith : 0 ≤ C)]
  have hB : 2 ≤ B := by dsimp [B]; linarith
  have hS : 0 < S := by dsimp only [S, cubicStepScale]; positivity
  refine ⟨min η₁ η₂, S + 20 * S ^ 4, lt_min hη₁ hη₂, by positivity, ?_⟩
  intro p n hp hn hw j hj v hv
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have hv₁ : v ≤ 1 := hv.2.trans (div_le_self zero_le_one hnR)
  have hjn : (j + 1 : ℝ) ≤ n := by exact_mod_cast (show j + 1 ≤ n by omega)
  have hj₁ : (1 : ℝ) ≤ (j + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hwj : |p - criticalParameter m Y| * (j + 1 : ℝ) ^ 2 ≤ min η₁ η₂ :=
    le_trans (by gcongr) hw
  obtain ⟨_, _, _, hK, hKhi, hPlo, _, _, _, _⟩ :=
    H p j hp (hwj.trans (min_le_left ..))
  obtain ⟨_, _, _, _, _, hd, hg⟩ := G p j hp (hwj.trans (min_le_right ..))
  obtain ⟨_, hP, hcs⟩ := K_sq_le_defect_mul_P hh hp j
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hCP : 1 ≤ C * P m Y p j := by
    have hhP : C⁻¹ ≤ P m Y p j := le_trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hj₁)) hPlo
    simpa [hC₀.ne'] using mul_le_mul_of_nonneg_left hhP hC₀.le
  have hKsq : K m Y p j ^ 2 ≤ 2 * P m Y p j :=
    hcs.trans (mul_le_mul_of_nonneg_right
      (by linarith [prob_le_one m Y p j 0, (le_abs_self _).trans hd]) hP)
  have hKP : K m Y p j ≤ (C + 2) * P m Y p j := by
    nlinarith only [hCP, hKsq, sq_nonneg (K m Y p j - 1)]
  have hgB : |g m Y p j| ≤ 1 + D := by
    rw [abs_of_pos (g_pos hh hp.1 hp.2 j)]
    linarith [hg.trans (div_le_self (show 0 ≤ D by linarith) hj₁)]
  have hu₀ : |hOne m Y p j 0| ≤ 1 := by simpa [hOne_zero hh hp j] using hd
  have hu (x : ℝ) (hx : x ∈ Icc (0 : ℝ) (1 / (n : ℝ))) : |hOne m Y p j x| ≤ E := by
    have hxN : x * (n : ℝ) ≤ 1 := (le_div_iff₀ hn₀).mp hx.2
    have hK' : K m Y p j ≤ C * n :=
      hKhi.trans (mul_le_mul_of_nonneg_left hjn hC₀.le)
    calc
      _ ≤ |hOne m Y p j x - hOne m Y p j 0| + |hOne m Y p j 0| := by
        simpa only [sub_add_cancel] using
          abs_add_le (hOne m Y p j x - hOne m Y p j 0) (hOne m Y p j 0)
      _ ≤ x * (β * K m Y p j) + 1 :=
        add_le_add (derivative_differences hh hp j hx.1).1 hu₀
      _ ≤ β * C + 1 := by
        calc
          _ ≤ x * (β * (C * n)) + 1 := add_le_add
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK' (show 0 ≤ β from zero_le_one.trans hβ)) hx.1) le_rfl
          _ = β * C * (x * n) + 1 := by ring
          _ ≤ _ := by
            have H := mul_le_mul_of_nonneg_left hxN (show 0 ≤ β * C by positivity)
            linarith only [H]
      _ = E := by dsimp [E]; ring
  have hhdiff : |h m Y p j v - h m Y p j 0| ≤ v * E :=
    abs_sub_zero_le_of_hasDeriv hv.1 (fun _ hx => h_deriv hh hp j hx)
      (fun x hx => hu x ⟨hx.1, hx.2.trans hv.2⟩)
  have hH : Perturbation v (h m Y p j v) (h m Y p j 0) B B := by
    have h₀ : |h m Y p j 0| ≤ 1 + D := by simpa [h_zero_eq_g] using hgB
    refine ⟨?_, h₀.trans (by dsimp [B]; linarith), hhdiff.trans (by
      exact mul_le_mul_of_nonneg_left (by dsimp [B]; linarith) hv.1)⟩
    calc
      _ ≤ |h m Y p j v - h m Y p j 0| + |h m Y p j 0| := by
        simpa only [sub_add_cancel] using abs_add_le (h m Y p j v - h m Y p j 0) (h m Y p j 0)
      _ ≤ v * E + (1 + D) := add_le_add hhdiff h₀
      _ ≤ B := by dsimp only [B]; nlinarith [mul_le_mul_of_nonneg_right hv₁ (show 0 ≤ E by linarith)]
  have hU : Perturbation v (hOne m Y p j v) (hOne m Y p j 0) B (β * K m Y p j) :=
    ⟨(hu v hv).trans (by dsimp [B]; linarith), hu₀.trans (by linarith),
      (derivative_differences hh hp j hv.1).1⟩
  have hW : Perturbation v (jetSum m Y p j 2 v) (jetSum m Y p j 2 0)
      (β * K m Y p j) (β ^ 2 * P m Y p j) := by
    have hvb := (jet_bounds hh hp j hv.1).1
    have h₀b := (jet_bounds hh hp j (le_refl 0)).1
    exact ⟨by rw [abs_of_nonneg hvb.1]; exact hvb.2, by rw [abs_of_nonneg h₀b.1]; exact h₀b.2,
      (derivative_differences hh hp j hv.1).2⟩
  obtain ⟨hLead, hBracket⟩ := cubic_step_algebra hh.two_le hv.1 hv₁ hB hC hP hCP hK hKP hKsq hH hU hW
  have hLead' : (h m Y p j 0 ^ (m - 1) - h m Y p j v ^ (m - 1)) * dampedCubic m Y p j v
      ≤ v * S * P m Y p j := by
    have hDb := dampedCubic_mem_Icc hh hp hv.1 j
    exact mul_le_mul ((le_abs_self _).trans hLead) hDb.2 hDb.1 (mul_nonneg hv.1 hS.le)
  constructor
  · exact sub_nonneg.mpr (dampedCubic_mem_Icc hh hp hv.1 (j + 1)).2
  · unfold cubicDeficit
    have H₀ := damped_product_jet hh hp j (le_refl (0 : ℝ))
    dsimp only at H₀
    simp only [dampedCubic_zero, add_zero, mul_one] at H₀
    rw [H₀, damped_product_jet hh hp j hv.1, ← h_zero_eq_g]
    let F := A * h m Y p j 0 ^ (m - 2) * hOne m Y p j 0 ^ 2 -
      3 * h m Y p j 0 ^ (m - 2) * hOne m Y p j 0 * jetSum m Y p j 2 0 -
      A * h m Y p j 0 ^ (m - 3) * hOne m Y p j 0 ^ 3
    let F' := A * h m Y p j v ^ (m - 2) * hOne m Y p j v ^ 2 -
      3 * (1 + v) * h m Y p j v ^ (m - 2) * hOne m Y p j v * jetSum m Y p j 2 v -
      A * (1 + v) * h m Y p j v ^ (m - 3) * hOne m Y p j v ^ 3
    have hErr₀ : 0 ≤ v * (20 * S ^ 4 * P m Y p j) := mul_nonneg hv.1 (by positivity)
    have hBracket' : β⁻¹ * (F - F') ≤ v * (20 * S ^ 4 * P m Y p j) :=
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hBracket) (by positivity : 0 ≤ β⁻¹)).trans
        (mul_le_of_le_one_left hErr₀ (inv_le_one_of_one_le₀ hβ))
    change h m Y p j 0 ^ (m - 1) * P m Y p j + β⁻¹ * F -
      (h m Y p j v ^ (m - 1) * dampedCubic m Y p j v + β⁻¹ * F') ≤ _
    nlinarith only [hLead', hBracket']

private lemma cubic_transport_le {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc 0 1) (hpcp : criticalParameter m Y ≤ p) (j : ℕ) :
    g m Y p j ^ (m - 1) * P m Y p j ≤ P m Y p (j + 1) := by
  have hd : 0 ≤ d m Y p j := by
    rw [d_eq_criticalParameter_mul_tiltedPi hh hp.1 hp.2]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hpcp)
      (tiltedPi_pos_of_standing hh hp.1 hp.2 j).le) (criticalParameter_pos hh).le
  have hK := (K_sq_le_defect_mul_P hh hp j).1
  have hg := (g_pos hh hp.1 hp.2 j).le
  have hβ : 0 ≤ (m : ℝ) - 1 := by linarith [beta_ge_one hh.two_le]
  by_cases hm : m = 2
  · subst m
    rw [P_succ_two hh hp.1 hp.2]
    simpa using le_add_of_nonneg_right (a := g 2 Y p j * P 2 Y p j) (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hd) hK)
  · have h₂ := hh.two_le
    have h₃ : 3 ≤ m := by omega
    have hA : 0 ≤ (m : ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast h₂)
    rw [P_succ_of_three_le hh h₃ hp.1 hp.2, add_assoc]
    apply le_add_of_nonneg_right
    positivity

private lemma initial_cubic_mass_pos {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y) :
    0 < ∑' k, cubicWeight m Y k := by
  have hpc := criticalParameter_pos hh
  have H := P_zero hh hpc.le hh.criticalParameter_lt_one.le
  rw [P_zero_critical hh] at H
  exact pos_of_mul_pos_right (H ▸ cubicConstant_pos hh) hpc.le

private lemma P_pos_above_critical {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc 0 1) (hpcp : criticalParameter m Y ≤ p) (j : ℕ) :
    0 < P m Y p j := by
  induction j with
  | zero =>
    rw [P_zero hh hp.1 hp.2]
    exact mul_pos ((criticalParameter_pos hh).trans_le hpcp) (initial_cubic_mass_pos hh)
  | succ j ih =>
    exact (mul_pos (pow_pos (g_pos hh hp.1 hp.2 j) _) ih).trans_le
      (cubic_transport_le hh hp hpcp j)

/-- Above criticality the relative cubic deficit accumulates at most linearly in (nv). -/
theorem supercritical_deficit_iteration {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ (p : ℝ) (n : ℕ), p ∈ Icc 0 1 → criticalParameter m Y ≤ p → 1 ≤ n →
        |p - criticalParameter m Y| * (n + 1 : ℝ) ^ 2 ≤ η →
        ∀ v ∈ Icc (0 : ℝ) (1 / (n : ℝ)),
          cubicDeficit m Y p n v / P m Y p n ≤
            cubicDeficit m Y p 0 v / P m Y p 0 + C * (n : ℝ) * v := by
  obtain ⟨η, C, hη, hC, H⟩ := one_step_damped_deficit hh
  refine ⟨η, C, hη, hC, ?_⟩
  intro p n hp hpcp hn hw v hv
  have Ppos := P_pos_above_critical hh hp hpcp
  let ψ (j : ℕ) := cubicDeficit m Y p j v / P m Y p j
  have hψ₀ (j : ℕ) : 0 ≤ ψ j := div_nonneg
    (sub_nonneg.mpr (dampedCubic_mem_Icc hh hp hv.1 j).2) (Ppos j).le
  have Hstep (j : ℕ) (hj : j < n) : ψ (j + 1) ≤ ψ j + C * v := by
    have htr := cubic_transport_le hh hp hpcp j
    have hgj := one_le_pow₀ (one_le_g hh hp.1 hp.2 j) (n := m - 1)
    have hPn : P m Y p j ≤ P m Y p (j + 1) :=
      (le_mul_of_one_le_left (Ppos j).le hgj).trans htr
    change cubicDeficit m Y p (j + 1) v / P m Y p (j + 1) ≤ _
    calc
      _ ≤ (g m Y p j ^ (m - 1) * cubicDeficit m Y p j v +
           C * v * P m Y p j) / P m Y p (j + 1) :=
        div_le_div_of_nonneg_right (H p n hp hn hw j hj v hv).2 (Ppos (j + 1)).le
      _ = (g m Y p j ^ (m - 1) * P m Y p j / P m Y p (j + 1)) * ψ j +
          (C * v) * (P m Y p j / P m Y p (j + 1)) := by
        dsimp [ψ]
        field_simp [(Ppos j).ne', (Ppos (j + 1)).ne']
      _ ≤ 1 * ψ j + (C * v) * 1 := add_le_add
        (mul_le_mul_of_nonneg_right ((div_le_one₀ (Ppos (j + 1))).mpr htr) (hψ₀ j))
        (mul_le_mul_of_nonneg_left ((div_le_one₀ (Ppos (j + 1))).mpr hPn) (mul_nonneg hC.le hv.1))
      _ = _ := by ring
  change ψ n ≤ ψ 0 + C * (n : ℝ) * v
  have Hsum (j : ℕ) (hj : j ≤ n) : ψ j ≤ ψ 0 + C * (j : ℝ) * v := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j < n := by omega
      have H' := Hstep j hj'
      have H'' := ih (Nat.le_of_lt hj')
      rw [Nat.cast_succ]
      linarith only [H', H'']
  exact Hsum n le_rfl

/-- The initial relative cubic deficit, expressed directly in terms of the law of (Y). -/
noncomputable def initialCubicDeficit (m : ℕ) (Y : PMF ℕ) (v : ℝ) : ℝ :=
  1 - (∑' k, cubicWeight m Y k * cubicDamping m k v) / (∑' k, cubicWeight m Y k)

/-- The initial relative deficit cancels the mixing parameter. -/
theorem initial_deficit_modulus {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc 0 1) (hp₀ : 0 < p) (v : ℝ) :
    cubicDeficit m Y p 0 v / P m Y p 0 = initialCubicDeficit m Y v := by
  have hD : dampedCubic m Y p 0 v = p * ∑' k, cubicWeight m Y k * cubicDamping m k v := by
    rw [dampedCubic, ← tsum_mul_left]
    apply tsum_congr
    intro k
    cases k with
    | zero => simp
    | succ k =>
      simp only [cubicWeight, law, Function.iterate_zero, id_eq]
      rw [initLaw_toReal_apply_succ Y hp.1 hp.2]
      ring
  rw [cubicDeficit, P_zero hh hp.1 hp.2, hD, initialCubicDeficit]
  field_simp [hp₀.ne', (initial_cubic_mass_pos hh).ne']

/-- The initial modulus is nondecreasing for nonnegative damping. -/
theorem initialCubicDeficit_monotoneOn {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y) :
    MonotoneOn (initialCubicDeficit m Y) (Ici 0) := by
  have hs (v : ℝ) (hv : 0 ≤ v) : Summable fun k => cubicWeight m Y k * cubicDamping m k v :=
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg (cubicWeight_nonneg_all hh.two_le Y k)
        (damping_mem_Icc hh.two_le k hv).1)
      (fun k => mul_le_of_le_one_right (cubicWeight_nonneg_all hh.two_le Y k)
        (damping_mem_Icc hh.two_le k hv).2) (summable_cubicWeight_of_standing hh)
  intro x hx y hy hxy
  unfold initialCubicDeficit
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (initial_cubic_mass_pos hh).le
  apply (hs y hy).tsum_le_tsum _ (hs x hx)
  intro k
  apply mul_le_mul_of_nonneg_left _ (cubicWeight_nonneg_all hh.two_le Y k)
  unfold cubicDamping
  have hx' : 0 ≤ x := hx
  have hβ : 0 ≤ (m : ℝ) - 1 := by linarith [beta_ge_one hh.two_le]
  exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith)
    (by linarith [mul_nonneg hβ (Nat.cast_nonneg (α := ℝ) k)])

@[simp] theorem initialCubicDeficit_zero {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y) :
    initialCubicDeficit m Y 0 = 0 := by
  simp [initialCubicDeficit, cubicDamping, (initial_cubic_mass_pos hh).ne']

/-- The initial relative deficit tends to zero from the right by third-moment domination. -/
theorem initialCubicDeficit_tendsto_zero {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y) :
    Tendsto (initialCubicDeficit m Y) (𝓝[Ici 0] 0) (𝓝 0) := by
  have H : Tendsto (fun v : ℝ => ∑' k, cubicWeight m Y k * cubicDamping m k v)
      (𝓝[Ici 0] 0) (𝓝 (∑' k, cubicWeight m Y k)) := by
    apply tendsto_tsum_of_dominated_convergence (summable_cubicWeight_of_standing hh)
    · intro k
      have hc : ContinuousAt (cubicDamping m k) 0 := by
        apply (continuous_const.add continuous_id).continuousAt.rpow_const
        exact Or.inl (by norm_num)
      have Hk := hc.continuousWithinAt (s := Ici (0 : ℝ)) |>.tendsto
      simpa [cubicDamping] using Hk.const_mul (cubicWeight m Y k)
    · filter_upwards [self_mem_nhdsWithin] with v hv k
      have hD := damping_mem_Icc hh.two_le k hv
      have hw := cubicWeight_nonneg_all hh.two_le Y k
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw hD.1)]
      exact mul_le_of_le_one_right hw hD.2
  unfold initialCubicDeficit
  simpa [(initial_cubic_mass_pos hh).ne'] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub (H.div_const (∑' k, cubicWeight m Y k))


/-- The cubic coefficient mass strictly above a real cutoff. -/
noncomputable def cubicTail (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑' k : ℕ, if t < (k : ℝ) then (k : ℝ) ^ 3 * wPos m Y p n k else 0

private noncomputable def cubicTest (m : ℕ) (t : ℝ) (k : ℕ) : ℝ :=
  if t < (k : ℝ) then (k : ℝ) ^ 3 * (m : ℝ) ^ k else 0

private lemma cubicTest_nonneg (m : ℕ) (t : ℝ) (k : ℕ) : 0 ≤ cubicTest m t k := by
  unfold cubicTest
  split <;> positivity

private lemma cubicTest_mono {m : ℕ} (hm : 2 ≤ m) (t : ℝ) :
    Monotone (cubicTest m t) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  intro a b hab
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  by_cases ha : t < (a : ℝ)
  · simp only [cubicTest, ite_eq_left ha, ite_eq_left (ha.trans_le hab')]
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg a) hab' _)
      (pow_le_pow_right₀ hm' hab) (by positivity) (by positivity)
  · simpa only [cubicTest, ite_eq_right ha] using cubicTest_nonneg m t b

private lemma summable_cubicTest {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc 0 1) (n : ℕ) (t : ℝ) :
    Summable fun k => cubicTest m t k * prob m Y p n k := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (cubicTest_nonneg m t k) (prob_nonneg ..))
    (fun k => ?_) (summable_tilted_third_law hh hp.1 hp.2 n)
  unfold cubicTest
  split
  · exact le_rfl
  · rw [zero_mul]
    exact mul_nonneg (by positivity) (prob_nonneg ..)

private lemma cubicTail_eq_expectation (m : ℕ) (Y : PMF ℕ) (p : ℝ) (n : ℕ) (t : ℝ) :
    cubicTail m Y p n t = ((m : ℝ) - 1) * ∑' k, cubicTest m t k * prob m Y p n k := by
  rw [cubicTail, ← tsum_mul_left]
  apply tsum_congr
  intro k
  by_cases hk : k = 0
  · subst k
    simp [cubicTest]
  · rw [wPos_of_ne_zero m Y p n hk]
    unfold cubicTest coeff
    split <;> ring

private lemma summable_cubicTail {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc 0 1) (n : ℕ) (t : ℝ) :
    Summable fun k : ℕ => if t < (k : ℝ) then (k : ℝ) ^ 3 * wPos m Y p n k else 0 := by
  apply ((summable_cubicTest hh hp n t).mul_left ((m : ℝ) - 1)).congr
  intro k
  by_cases hk : k = 0
  · subst k
    simp [cubicTest]
  · rw [wPos_of_ne_zero m Y p n hk]
    unfold cubicTest coeff
    split <;> ring

private lemma cubicDeficit_eq_sum {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc 0 1) (n : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    cubicDeficit m Y p n v =
      ∑' k, cubicWeight m (law m Y p n) k * (1 - cubicDamping m k v) := by
  change (∑' k, cubicWeight m (law m Y p n) k) -
    (∑' k, cubicWeight m (law m Y p n) k * cubicDamping m k v) = _
  rw [← (summable_cubic_atoms hh hp n).tsum_sub (summable_damped_atoms hh hp n hv)]
  apply tsum_congr
  intro k
  ring

private lemma cubicTail_factor_pos : 0 < (1 - Real.exp (-(1 / 2 : ℝ))) / 2 := by
  have H := Real.exp_lt_exp.mpr (by norm_num : -(1 / 2 : ℝ) < 0)
  rw [Real.exp_zero] at H
  linarith

/-- A cutoff of (tge1), with damping (v=1/t), converts a cubic deficit
into a bound on the cubic coefficient tail. -/
theorem damping_controls_cubic_tail {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p : ℝ} (hp : p ∈ Icc 0 1) (n : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    ((1 - Real.exp (-(1 / 2 : ℝ))) / 2) * cubicTail m Y p n t ≤
      cubicDeficit m Y p n (1 / t) := by
  let v := 1 / t
  let c := (1 - Real.exp (-(1 / 2 : ℝ))) / 2
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hv : 0 < v := div_pos zero_lt_one ht₀
  have hv₁ : v ≤ 1 := div_le_self zero_le_one ht
  have hb : 0 < 1 + v := by linarith
  have hlog : v / 2 ≤ Real.log (1 + v) := by
    refine le_trans ((le_div_iff₀ (by linarith : 0 < v + 2)).mpr ?_)
      (Real.le_log_one_add_of_nonneg hv.le)
    nlinarith [mul_nonneg hv.le (sub_nonneg.mpr hv₁)]
  change c * cubicTail m Y p n t ≤ cubicDeficit m Y p n v
  rw [cubicTail, cubicDeficit_eq_sum hh hp n hv.le, ← tsum_mul_left]
  refine ((summable_cubicTail hh hp n t).mul_left c).tsum_le_tsum ?_ ?_
  · intro k
    have hW := cubicWeight_nonneg_all hh.two_le (law m Y p n) k
    have hD := (damping_mem_Icc hh.two_le k hv.le).2
    split_ifs with hk
    · have hk₁ : (1 : ℝ) < k := lt_of_le_of_lt ht hk
      have hk₂ : (2 : ℝ) ≤ k := by
        exact_mod_cast (show 2 ≤ k from (show 1 < k by exact_mod_cast hk₁))
      have hk₀ : k ≠ 0 := by
        have : 2 ≤ k := by exact_mod_cast hk₂
        omega
      let β := (m : ℝ) - 1
      have hβ : 1 ≤ β := beta_ge_one hh.two_le
      have hkβ : (k : ℝ) ≤ β * k + 1 := by
        have H := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) k) hβ
        linarith
      have hkv : 1 ≤ (k : ℝ) * v := by
        dsimp [v]
        rw [mul_one_div]
        exact (one_le_div ht₀).mpr hk.le
      have hlog' : (1 / 2 : ℝ) ≤ (β * k + 1) * Real.log (1 + v) := by
        calc
          _ ≤ (k : ℝ) * (v / 2) := by linarith only [hkv]
          _ ≤ _ := mul_le_mul hkβ hlog (by positivity) (by linarith)
      have hD' : cubicDamping m k v ≤ Real.exp (-(1 / 2 : ℝ)) := by
        rw [cubicDamping, Real.rpow_def_of_pos hb, Real.exp_le_exp]
        nlinarith only [hlog']
      have hcW : (k : ℝ) ^ 3 * wPos m Y p n k / 2 ≤ cubicWeight m (law m Y p n) k := by
        rw [wPos_of_ne_zero m Y p n hk₀]
        have hlin : β * (k : ℝ) / 2 ≤ β * k - 1 := by
          nlinarith [mul_le_mul_of_nonneg_left hk₂ (show 0 ≤ β by linarith)]
        have hp₀ := prob_nonneg m Y p n k
        calc
          _ = (k : ℝ) * k * (β * k / 2) * (m : ℝ) ^ k * prob m Y p n k := by
            unfold coeff
            dsimp [β]
            ring
          _ ≤ _ := by
            change _ ≤ (k : ℝ) * (k + 1) * (β * k - 1) * (m : ℝ) ^ k * prob m Y p n k
            have hlin₀ : 0 ≤ β * (k : ℝ) / 2 := by positivity
            gcongr
            linarith
      have hExp : 0 ≤ 1 - Real.exp (-(1 / 2 : ℝ)) := by
        have H := cubicTail_factor_pos
        linarith
      calc
        _ = ((k : ℝ) ^ 3 * wPos m Y p n k / 2) * (1 - Real.exp (-(1 / 2 : ℝ))) := by
          dsimp [c]
          ring
        _ ≤ _ := mul_le_mul hcW (sub_le_sub_left hD' 1) hExp hW
    · simp only [mul_zero]
      exact mul_nonneg hW (sub_nonneg.mpr hD)
  · apply ((summable_cubic_atoms hh hp n).sub (summable_damped_atoms hh hp n hv.le)).congr
    intro k
    ring

private lemma expectation_tail_sum {f : ℕ → ℝ} (hf : Monotone f) (hf₀ : f 0 = 0)
    (μ : PMF ℕ) (hs : Summable fun k => f k * (μ k).toReal) :
    (Summable fun k => (f (k + 1) - f k) * realTail μ k) ∧
      (∑' k, f k * (μ k).toReal) = ∑' k, (f (k + 1) - f k) * realTail μ k := by
  let F (x k : ℕ) := if k < x then (f (k + 1) - f k) * (μ x).toReal else 0
  have hF (x k : ℕ) : 0 ≤ F x k := by
    unfold F
    split_ifs
    · exact mul_nonneg (sub_nonneg.mpr (hf (Nat.le_succ _))) ENNReal.toReal_nonneg
    · exact le_rfl
  have hsupport (x k : ℕ) (hk : k ∉ Finset.range x) : F x k = 0 :=
    ite_eq_right (fun h => hk (Finset.mem_range.mpr h))
  have hrow (x : ℕ) : Summable (F x) := summable_of_ne_finset_zero (hsupport x)
  have hroweq (x : ℕ) : (∑' k, F x k) = f x * (μ x).toReal := by
    rw [tsum_eq_sum (hsupport x)]
    calc
      _ = ∑ k ∈ Finset.range x, (f (k + 1) - f k) * (μ x).toReal :=
        Finset.sum_congr rfl (fun _ hk => ite_eq_left (Finset.mem_range.mp hk))
      _ = _ := by rw [← Finset.sum_mul, Finset.sum_range_sub, hf₀, sub_zero]
  have hprod : Summable (fun xk : ℕ × ℕ => F xk.1 xk.2) :=
    (summable_prod_of_nonneg (fun xk => hF xk.1 xk.2)).2 ⟨hrow, hs.congr fun x => (hroweq x).symm⟩
  have hswap : Summable (fun kx : ℕ × ℕ => F kx.2 kx.1) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hprod
  obtain ⟨hcol, hsum⟩ := (summable_prod_of_nonneg (fun kx => hF kx.2 kx.1)).1 hswap
  have hcoleq (k : ℕ) : (∑' x, F x k) = (f (k + 1) - f k) * realTail μ k := by
    rw [← (hcol k).sum_add_tsum_nat_add (k + 1), realTail_eq_tsum]
    have hzero : ∑ x ∈ Finset.range (k + 1), F x k = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      apply ite_eq_right
      have := Finset.mem_range.mp hx
      omega
    rw [hzero, zero_add, ← tsum_mul_left]
    exact tsum_congr fun _ => ite_eq_left (by omega)
  refine ⟨hsum.congr hcoleq, ?_⟩
  simp_rw [← hcoleq, ← (hprod.tsum_comm' hrow hcol).symm, hroweq]

private lemma cubicTail_parameter_mono {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y)
    {p p' : ℝ} (hp : p ∈ Icc 0 1) (hp' : p' ∈ Icc 0 1) (hpp' : p ≤ p') (n : ℕ) (t : ℝ) :
    cubicTail m Y p n t ≤ cubicTail m Y p' n t := by
  have hf := cubicTest_mono hh.two_le t
  have hf₀ : cubicTest m t 0 = 0 := by simp [cubicTest]
  obtain ⟨hs, he⟩ := expectation_tail_sum hf hf₀ (law m Y p n) (summable_cubicTest hh hp n t)
  obtain ⟨hs', he'⟩ := expectation_tail_sum hf hf₀ (law m Y p' n) (summable_cubicTest hh hp' n t)
  rw [cubicTail_eq_expectation, cubicTail_eq_expectation]
  simp only [prob]
  rw [he, he']
  apply mul_le_mul_of_nonneg_left _ (by linarith [beta_ge_one hh.two_le])
  exact hs.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left
    (parameter_stochastic_order hh.two_le Y hp hp' hpp' n (k + 1))
    (sub_nonneg.mpr (hf (Nat.le_succ _)))) hs'


/-- Lemma `lem:cubic-tail` (`eq:UI`). One nonincreasing modulus depending on
((m,Y)) controls every normalized cubic tail in a two-sided small window. -/
theorem uniform_cubic_tail_modulus {m : ℕ} {Y : PMF ℕ} (hh : StandingHyp m Y) :
    ∃ η : ℝ, 0 < η ∧ ∃ ϖ : ℝ → ℝ, AntitoneOn ϖ (Ici 1) ∧
      Tendsto ϖ atTop (𝓝 0) ∧ (∀ q ≥ 1, 0 ≤ ϖ q) ∧
      ∀ (q p : ℝ) (n : ℕ), 1 ≤ q → p ∈ Icc 0 1 → 1 ≤ n →
        |p - criticalParameter m Y| * (n + 1 : ℝ) ^ 2 ≤ η →
        cubicTail m Y p n (q * n) / (n : ℝ) ^ 2 ≤ ϖ q := by
  obtain ⟨η₁, C, hη₁, hC, H⟩ := supercritical_deficit_iteration hh
  obtain ⟨η₂, M, hη₂, hM, G⟩ := matching hh
  let η := min η₁ η₂
  let c := (1 - Real.exp (-(1 / 2 : ℝ))) / 2
  let b := initialCubicDeficit m Y
  let ϖ (q : ℝ) := (4 * M / c) * (b (1 / q) + C * (1 / q))
  have hη : 0 < η := lt_min hη₁ hη₂
  have hc : 0 < c := cubicTail_factor_pos
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hbmono := initialCubicDeficit_monotoneOn hh
  have hb₀ : b 0 = 0 := initialCubicDeficit_zero hh
  have hb (v : ℝ) (hv : 0 ≤ v) : 0 ≤ b v := hb₀ ▸ hbmono (by exact le_rfl) hv hv
  have hinv : Tendsto (fun q : ℝ => 1 / q) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun q : ℝ => q⁻¹) atTop (𝓝 0))
  have hinv' : Tendsto (fun q : ℝ => 1 / q) atTop (𝓝[Ici 0] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hinv ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with q hq
    exact div_nonneg zero_le_one (zero_le_one.trans hq)
  refine ⟨η, hη, ϖ, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have hx₀ : 0 < x := zero_lt_one.trans_le hx
    have hy₀ : 0 < y := zero_lt_one.trans_le hy
    have hrec := one_div_le_one_div_of_le hx₀ hxy
    exact mul_le_mul_of_nonneg_left
      (add_le_add (hbmono (by positivity : 0 ≤ 1 / y) (by positivity : 0 ≤ 1 / x) hrec)
        (mul_le_mul_of_nonneg_left hrec hC.le)) (by positivity)
  · simpa [ϖ] using (((initialCubicDeficit_tendsto_zero hh).comp hinv').add
      (hinv.const_mul C)).const_mul (4 * M / c)
  · intro q hq
    have hq₀ : 0 ≤ q := zero_le_one.trans hq
    have ht : 0 ≤ 1 / q := div_nonneg zero_le_one hq₀
    exact mul_nonneg (by positivity) (add_nonneg (hb _ ht) (mul_nonneg hC.le ht))
  have hup (q p : ℝ) (n : ℕ) (hq : 1 ≤ q) (hp : p ∈ Icc 0 1) (hn : 1 ≤ n)
      (hpcp : criticalParameter m Y ≤ p)
      (hw : |p - criticalParameter m Y| * (n + 1 : ℝ) ^ 2 ≤ η) :
      cubicTail m Y p n (q * n) / (n : ℝ) ^ 2 ≤ ϖ q := by
    let t := q * (n : ℝ)
    let v := 1 / t
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hnR
    have hq₀ : 0 < q := zero_lt_one.trans_le hq
    have ht : 1 ≤ t := one_le_mul_of_one_le_of_one_le hq hnR
    have hv₀ : 0 ≤ v := by dsimp [v, t]; positivity
    have hvN : v ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hn₀
      (le_mul_of_one_le_left hn₀.le hq)
    have hvQ : v ≤ 1 / q := one_div_le_one_div_of_le hq₀
      (le_mul_of_one_le_right hq₀.le hnR)
    have hnv : (n : ℝ) * v = 1 / q := by
      dsimp [v, t]
      field_simp [hq₀.ne', hn₀.ne']
    have Hψ := H p n hp hpcp hn (hw.trans (min_le_left ..)) v ⟨hv₀, hvN⟩
    rw [initial_deficit_modulus hh hp ((criticalParameter_pos hh).trans_le hpcp)] at Hψ
    have Hb := hbmono hv₀ (show 0 ≤ 1 / q by positivity) hvQ
    have hUpper : cubicDeficit m Y p n v / P m Y p n ≤ b (1 / q) + C * (1 / q) := by
      calc
        _ ≤ b v + C * (n : ℝ) * v := Hψ
        _ = b v + C * (1 / q) := by rw [mul_assoc, hnv]
        _ ≤ _ := add_le_add Hb le_rfl
    have hP := P_pos_above_critical hh hp hpcp n
    have hDef := (div_le_iff₀ hP).mp hUpper
    have htail := damping_controls_cubic_tail hh hp n ht
    have hPu := (G p n hp (hw.trans (min_le_right ..))).2.2.2.2.2.2.1
    have hPu' : P m Y p n ≤ 4 * M * (n : ℝ) ^ 2 := by
      calc
        _ ≤ M * (n + 1 : ℝ) ^ 2 := hPu
        _ ≤ M * (2 * (n : ℝ)) ^ 2 := by
          have hnp : (n : ℝ) + 1 ≤ 2 * n := by linarith
          gcongr
        _ = _ := by ring
    have hx : 0 ≤ b (1 / q) + C * (1 / q) :=
      add_nonneg (hb _ (by positivity)) (by positivity)
    apply (div_le_iff₀ (pow_pos hn₀ 2)).mpr
    calc
      cubicTail m Y p n t ≤ ((b (1 / q) + C * (1 / q)) * P m Y p n) / c := by
        apply (le_div_iff₀ hc).mpr
        rw [mul_comm]
        exact htail.trans hDef
      _ ≤ ((b (1 / q) + C * (1 / q)) * (4 * M * (n : ℝ) ^ 2)) / c :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPu' hx) hc.le
      _ = ϖ q * (n : ℝ) ^ 2 := by dsimp [ϖ]; ring
  intro q p n hq hp hn hw
  by_cases hpcp : criticalParameter m Y ≤ p
  · exact hup q p n hq hp hn hpcp hw
  · have hcpar : criticalParameter m Y ∈ Icc (0 : ℝ) 1 :=
      ⟨(criticalParameter_pos hh).le, hh.criticalParameter_lt_one.le⟩
    have hmono := cubicTail_parameter_mono hh hp hcpar (le_of_not_ge hpcp) n (q * n)
    apply (div_le_div_of_nonneg_right hmono (sq_nonneg (n : ℝ))).trans
    exact hup q (criticalParameter m Y) n hq hcpar hn le_rfl (by simpa using hη.le)

end DerridaRetaux

