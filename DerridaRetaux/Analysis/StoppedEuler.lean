module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.MeanValue
public import DerridaRetaux.Analysis.StoppedEulerAux

/-!
# Stopped Euler schemes on a real mesh (roadmap task U01)

Used by the manuscript in `eq:scalar-Euler`, `eq:moment-Euler` and `eq:dual-euler` (§5–§6:
geometric trajectories, continuation of Theorem 1.1, the subcritical scalar limit). A scheme
`yᵢ` on the mesh `tᵢ = t₀ + i h` is compared with a reference curve `z` solving `z' = H(t, z)`.
Only a tube of radius `ρ` around the reference is used: `H` is `K`-Lipschitz in the space
variable there, and the scheme's one-step defect is controlled only from points inside the
tube. No global Lipschitz bound and no global existence of solutions is assumed: the explicit
reference curve is given.
-/

@[expose] public section

namespace DerridaRetaux

/-- Discrete stopped Euler bound. On the mesh `tᵢ = t₀ + i h` (`h > 0`, `n` steps), let the
reference `z` have one-step defects at most `h ω`, let `H(tᵢ, ·)` be `K`-Lipschitz on the
ball of radius `ρ` around `z(tᵢ)`, and let the scheme `y` have one-step defects at most `h η`
from every point of that ball, with `η, ω ≥ 0`. If `E = e^{K n h} (e₀ + n h (η + ω)) < ρ` with
`‖y₀ - z(t₀)‖ ≤ e₀`, then every `yᵢ`, `i ≤ n`, stays within `E` of `z(tᵢ)` (so the scheme
never leaves the tube). -/
theorem stopped_euler {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ℝ → E → E} {z : ℝ → E} {y : ℕ → E} {t₀ h K ρ η ω e₀ : ℝ} {n : ℕ}
    (hh : 0 < h) (hK : 0 ≤ K) (hη : 0 ≤ η) (hω : 0 ≤ ω)
    (hz : ∀ i < n, ‖z (t₀ + (i + 1) * h) - z (t₀ + i * h) - h • H (t₀ + i * h) (z (t₀ + i * h))‖
      ≤ h * ω)
    (hLip : ∀ i < n, ∀ x, ‖x - z (t₀ + i * h)‖ ≤ ρ →
      ‖H (t₀ + i * h) x - H (t₀ + i * h) (z (t₀ + i * h))‖ ≤ K * ‖x - z (t₀ + i * h)‖)
    (hy : ∀ i < n, ‖y i - z (t₀ + i * h)‖ ≤ ρ →
      ‖y (i + 1) - y i - h • H (t₀ + i * h) (y i)‖ ≤ h * η)
    (he₀ : ‖y 0 - z t₀‖ ≤ e₀)
    (hE : Real.exp (K * (n * h)) * (e₀ + n * h * (η + ω)) < ρ) :
    ∀ i ≤ n, ‖y i - z (t₀ + i * h)‖ ≤ Real.exp (K * (n * h)) * (e₀ + n * h * (η + ω)) := by
  have he₀_nonneg : 0 ≤ e₀ := (norm_nonneg _).trans he₀
  have hc : 0 ≤ η + ω := add_nonneg hη hω
  intro i hi
  have hmain : ∀ i ≤ n, ‖y i - z (t₀ + i * h)‖ ≤
      Real.exp (K * (i * h)) * (e₀ + i * h * (η + ω)) := by
    intro i hi
    induction i with
    | zero => simpa using he₀
    | succ i ih =>
      have hi' : i ≤ n := (Nat.le_succ i).trans hi
      have hin : i < n := (Nat.lt_succ_self i).trans_le hi
      have hprev := ih hi'
      have hAi_nonneg : 0 ≤ e₀ + (i : ℝ) * h * (η + ω) := by positivity
      have hexp : Real.exp (K * ((i : ℝ) * h)) ≤ Real.exp (K * ((n : ℝ) * h)) := by
        apply Real.exp_le_exp.mpr
        have hin_real : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi'
        gcongr
      have hbase : e₀ + (i : ℝ) * h * (η + ω) ≤ e₀ + (n : ℝ) * h * (η + ω) := by
        have hin_real : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi'
        gcongr
      have hAi : Real.exp (K * ((i : ℝ) * h)) * (e₀ + (i : ℝ) * h * (η + ω)) ≤
          Real.exp (K * ((n : ℝ) * h)) * (e₀ + (n : ℝ) * h * (η + ω)) :=
        mul_le_mul hexp hbase hAi_nonneg (Real.exp_nonneg _)
      have htube : ‖y i - z (t₀ + (i : ℝ) * h)‖ ≤ ρ :=
        hprev.trans (hAi.trans hE.le)
      have hdefect_y := hy i hin htube
      have hdefect_z := hz i hin
      have hLip_i := hLip i hin (y i) htube
      have hscaled : ‖h • (H (t₀ + (i : ℝ) * h) (y i) -
          H (t₀ + (i : ℝ) * h) (z (t₀ + (i : ℝ) * h)))‖ ≤
          h * (K * ‖y i - z (t₀ + (i : ℝ) * h)‖) := by
        rw [norm_smul_of_nonneg hh.le]
        exact mul_le_mul_of_nonneg_left hLip_i hh.le
      have hrec : ‖y (i + 1) - z (t₀ + ((i + 1 : ℕ) : ℝ) * h)‖ ≤
          (1 + K * h) * ‖y i - z (t₀ + (i : ℝ) * h)‖ + h * (η + ω) := by
        push_cast
        calc
          ‖y (i + 1) - z (t₀ + ((i : ℝ) + 1) * h)‖ =
              ‖(y (i + 1) - y i - h • H (t₀ + (i : ℝ) * h) (y i)) +
                (y i - z (t₀ + (i : ℝ) * h)) +
                h • (H (t₀ + (i : ℝ) * h) (y i) -
                  H (t₀ + (i : ℝ) * h) (z (t₀ + (i : ℝ) * h))) -
                (z (t₀ + ((i : ℝ) + 1) * h) - z (t₀ + (i : ℝ) * h) -
                  h • H (t₀ + (i : ℝ) * h) (z (t₀ + (i : ℝ) * h)))‖ := by
                    congr 1
                    module
          _ ≤ ‖(y (i + 1) - y i - h • H (t₀ + (i : ℝ) * h) (y i)) +
                (y i - z (t₀ + (i : ℝ) * h)) +
                h • (H (t₀ + (i : ℝ) * h) (y i) -
                  H (t₀ + (i : ℝ) * h) (z (t₀ + (i : ℝ) * h)))‖ +
              ‖z (t₀ + ((i : ℝ) + 1) * h) - z (t₀ + (i : ℝ) * h) -
                h • H (t₀ + (i : ℝ) * h) (z (t₀ + (i : ℝ) * h))‖ := norm_sub_le _ _
          _ ≤ (‖y (i + 1) - y i - h • H (t₀ + (i : ℝ) * h) (y i)‖ +
                ‖y i - z (t₀ + (i : ℝ) * h)‖) +
              ‖h • (H (t₀ + (i : ℝ) * h) (y i) -
                H (t₀ + (i : ℝ) * h) (z (t₀ + (i : ℝ) * h)))‖ +
              ‖z (t₀ + ((i : ℝ) + 1) * h) - z (t₀ + (i : ℝ) * h) -
                h • H (t₀ + (i : ℝ) * h) (z (t₀ + (i : ℝ) * h))‖ := by
                  apply add_le_add_left
                  exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
          _ ≤ (h * η + ‖y i - z (t₀ + (i : ℝ) * h)‖) +
                h * (K * ‖y i - z (t₀ + (i : ℝ) * h)‖) + h * ω := by
                  gcongr
          _ = (1 + K * h) * ‖y i - z (t₀ + (i : ℝ) * h)‖ + h * (η + ω) := by ring
      calc
        ‖y (i + 1) - z (t₀ + ((i + 1 : ℕ) : ℝ) * h)‖ ≤
            (1 + K * h) * ‖y i - z (t₀ + (i : ℝ) * h)‖ + h * (η + ω) := hrec
        _ ≤ (1 + K * h) *
              (Real.exp (K * ((i : ℝ) * h)) * (e₀ + (i : ℝ) * h * (η + ω))) +
            h * (η + ω) :=
            add_le_add_left (mul_le_mul_of_nonneg_left hprev (by positivity)) _
        _ ≤ Real.exp (K * h) *
              (Real.exp (K * ((i : ℝ) * h)) * (e₀ + (i : ℝ) * h * (η + ω))) +
            h * (η + ω) :=
            add_le_add_left (mul_le_mul_of_nonneg_right
              (by simpa [add_comm] using Real.add_one_le_exp (K * h)) (by positivity)) _
        _ ≤ Real.exp (K * h) *
              (Real.exp (K * ((i : ℝ) * h)) * (e₀ + (i : ℝ) * h * (η + ω))) +
            Real.exp (K * (((i + 1 : ℕ) : ℝ) * h)) * (h * (η + ω)) := by
              apply add_le_add_right
              simpa using mul_le_mul_of_nonneg_right
                (Real.one_le_exp (by positivity)) (show 0 ≤ h * (η + ω) by positivity)
        _ = Real.exp (K * (((i + 1 : ℕ) : ℝ) * h)) *
              (e₀ + ((i + 1 : ℕ) : ℝ) * h * (η + ω)) := by
              push_cast
              rw [show K * (((i : ℝ) + 1) * h) = K * ((i : ℝ) * h) + K * h by ring,
                Real.exp_add]
              ring_nf
  exact (hmain i hi).trans <| by
    apply mul_le_mul
    · apply Real.exp_le_exp.mpr
      have hin_real : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi
      gcongr
    · have hin_real : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi
      gcongr
    · positivity
    · exact Real.exp_nonneg _

/-- One-step defect of a `C¹` reference curve. If `z' = H(s, z(s))` on `[a, b]` and
`s ↦ H(s, z(s))` varies by at most `ω` over any two points of `[a, b]` at distance at most `δ`,
then `‖z(t + h) - z(t) - h H(t, z(t))‖ ≤ h ω` whenever `0 ≤ h ≤ δ` and `[t, t + h] ⊆ [a, b]`. -/
theorem reference_step_defect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ℝ → E → E} {z : ℝ → E} {a b δ ω : ℝ}
    (hderiv : ∀ s ∈ Set.Icc a b, HasDerivWithinAt z (H s (z s)) (Set.Icc a b) s)
    (hmod : ∀ s ∈ Set.Icc a b, ∀ s' ∈ Set.Icc a b, |s - s'| ≤ δ →
      ‖H s (z s) - H s' (z s')‖ ≤ ω)
    {t h : ℝ} (hh : 0 ≤ h) (hhδ : h ≤ δ) (ht : a ≤ t) (hth : t + h ≤ b) :
    ‖z (t + h) - z t - h • H t (z t)‖ ≤ h * ω := by
  let v : E := H t (z t)
  let g : ℝ → E := fun s => z s - s • v
  have hsub : Set.Icc t (t + h) ⊆ Set.Icc a b := Set.Icc_subset_Icc ht hth
  have hg : ∀ s ∈ Set.Icc t (t + h),
      HasDerivWithinAt g (H s (z s) - v) (Set.Icc t (t + h)) s := by
    intro s hs
    have hz' := (hderiv s (hsub hs)).mono hsub
    have hs' : HasDerivWithinAt (fun u : ℝ => u • v) v (Set.Icc t (t + h)) s := by
      simpa using ((hasDerivAt_id s).smul_const v).hasDerivWithinAt
    change HasDerivWithinAt (z - fun u : ℝ => u • v) (H s (z s) - v) (Set.Icc t (t + h)) s
    exact hz'.sub hs'
  have hg_bound : ∀ s ∈ Set.Icc t (t + h), ‖H s (z s) - v‖ ≤ ω := by
    intro s hs
    have hst : |s - t| ≤ δ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith [hs.2]
    exact hmod s (hsub hs) t ⟨ht, by linarith⟩ hst
  have hmean := (convex_Icc t (t + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hg hg_bound (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
  have hvec : g (t + h) - g t = z (t + h) - z t - h • H t (z t) := by
    dsimp [g, v]
    rw [add_smul]
    abel
  rw [hvec] at hmean
  simpa [Real.norm_eq_abs, abs_of_nonneg hh, mul_comm] using hmean

end DerridaRetaux
