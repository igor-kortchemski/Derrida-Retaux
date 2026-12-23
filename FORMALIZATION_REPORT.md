# Formalization report

## Scope and version

- **Paper:** *The critical window of the Derrida–Retaux model*, by Igor Kortchemski,
  manuscript of 19 November 2026 (SHA-256 of the TeX source
  `1f71757558455aa568d7f2dd5104d6f6684abc8a8957359957032c62eff85c5f`).
  The formalization was built from the manuscript of 18 November 2026, then titled
  *Critical windows, free energy and genealogies of the Derrida–Retaux model* (SHA-256
  `42bea830fc46411c6f27ed9d80a9cbccffa447fdf031add65d8cc868883352f2`). The two versions have the
  same 35 numbered statements and the same 135 labelled equations, word for word; they differ in
  citations and in details of some proofs.
- **Public preprint:** [hexagon:2612.02330v2](https://hexagonmath.org/2612.02330v2) preserves the
  numbering of all 35 results and 135 labelled equations. The source lines in the correspondence
  table refer to the 19 November manuscript. The selected statements were rechecked against v2
  on 23 December 2026 (TeX SHA-256 `9cdf44a1ff756aca2f91247e3a7f117e6a52d3e4089db984d714983eafda6fba`).
- **Scope:** the whole paper — every theorem, proposition, lemma, corollary and remark of §1–§7
  (35 numbered results), including the general transfer theorem of §7.
- **Lean and Mathlib:** Lean `v4.35.0`, Mathlib `v4.35.0` (commit `56a00585`), as pinned in
  `lean-toolchain` and `lake-manifest.json`.

A paper result counts as covered only by a proved Lean declaration with the same mathematical
content, or by a checked specialization of a proved, more general one.

## Hexagon v2 statement audit

Codex reviewed the 22 declarations in `comparator.json`, including their shared hypotheses and
definitions in `Challenge.lean`. The v2 source retains the statements of Theorems 1.1 and 1.3 and
Corollary 1.2. Theorem 1.4 now explicitly calls the `k_N` positive integers, as Lean already does.

| v2 reference | Checked declarations | Correspondence |
| --- | ---: | --- |
| Theorem 1.1, pp. 2–3 | 6 | Uniform convergence on compact triples, the moving-parameter local limit, local uniform survival and mean limits, and convergence or divergence of moments through order three on the respective sides of the half-pole. |
| Corollary 1.2, p. 3 | 8 | Uniformity over all positive masses, survival, mean, tilted mass, the generating function, the geometric conditional law and its positive moments, and higher tilted moments under the stated integrability hypothesis. |
| Theorem 1.3, p. 4 | 2 | Existence of free energy and its right-hand asymptotic, and the common positive subcritical survival and mean rate with its left-hand asymptotic, under the extra exponential moment. |
| Theorem 1.4, pp. 4–5 and §7.1 | 6 | For each conditioning, the finite `J₁`, skeleton and edge-path limits, rooted Gromov–Hausdorff convergence, and the full result including the closed incident-mass graph. The exact-root limits start at `x`, and the survival limits start at zero. |

In Theorem 1.4 the finite claims cover `0 ≤ T < h`. The complete claims use the completion of
the chronological tree and the closure of its incident-mass graph. Lean also states eventual
positivity of the conditioning events. The cited identification with the Hu–Mallein–Pain system
at `c = 0, h = 1` is outside the Lean scope.

## Result correspondence

| Paper result | Source lines | Lean declarations | Status | Proof route | Notes |
| --- | --- | --- | --- | --- | --- |
| Theorem 1.1 (`thm:window`), six exports | l. 121–153; proof l. 1587–1690 | `signed_local_limit_uniform`, `signed_local_limit_sequence`, `signed_survival_limit`, `signed_mean_limit`, `signed_tilted_moments`, `signed_tilted_moments_diverge` (`Main/Window.lean`), proofs in `Window/Continuation.lean` | Proved | Same main strategy; whole-family convergence by filters instead of subsequence-of-subsequence; restart time depends on `t` | Statements fixed before the proofs |
| Corollary 1.2 (`cor:critical`, `cor:higher-moments`) | l. 171–197; proof l. 1391–1465 | `critical_local_limit`, `critical_survival`, `critical_mean`, `critical_tilted_mass`, `critical_pgf`, `critical_conditional_tv`, `critical_conditional_moments`, `critical_higher_tilted_moments` (`Main/Critical.lean`), proofs in `Critical/Consequences.lean`, `Critical/HigherMoments.lean` | Proved | Same main strategy; total variation by dominated convergence instead of Scheffé | Higher moments under `E[Y^{max(3,r)} m^Y] < ∞` only |
| Theorem 1.3 (`thm:energy`) | l. 241–256 | `free_energy_constant`, `subcritical_rate` (`Main/Energy.lean`), proofs in `FreeEnergy/Transfer.lean`, `Subcritical/Rate.lean` | Proved | Same main strategy | The remark at l. 257–258 (product `2π log m`): `energy_constants_product` (`Coverage/Standalone.lean`) |
| Theorem 1.4 (`thm:tree`), six staged exports | l. 290–316; §7 | `genealogies_root_finite`, `genealogies_survival_finite`, `genealogies_root_unmarked`, `genealogies_survival_unmarked`, `genealogies_root`, `genealogies_survival` (`Main/GenealogyFinite.lean`, `Main/Genealogy.lean`), proofs in `Genealogy/Assembly.lean`, `Genealogy/MarkedTransfer.lean` | Proved | Same main strategy (local-limit family, common-seed coupling, finite-event J₁, two-truncation approximation, terminal mass decay, survival mixing) | Checked by Comparator against `Challenge.lean` |
| `lem:identities` | l. 430–457 | `pgf_law_recurrence`, `extPGF_law_recurrence` (`Model/PGF.lean`); `h_identity`, derivatives of `h` at 0, `d_succ`, `K_succ`, `P_succ_two`, `P_succ_of_three_le`, `d_eq_criticalParameter_mul_tiltedPi`, `P_critical_eq_cubicConstant_mul_tiltedPi` (`Discrete/Identities.lean`); `summable_tilted_third_law` (`Model/Moments.lean`) | Proved | Same main strategy | — |
| `lem:representation` | l. 490–497 | `freeEnergy_exists` (`FreeEnergy/Basic.lean`); `criticalParameter_pos`, `cubicConstant_ge_two_mul_one_sub`, `two_mul_one_sub_criticalParameter_pos`, `cubicConstant_pos`, `criticalLaw_representation`, `critical_point_mass_representation`, `criticalLaw_pure_eq_two_one`, `criticalParameter_two_pure_one` (`Model/CriticalData.lean`) | Proved | Same main strategy | — |
| `lem:matching` (`eq:nu-transport`, `eq:killed-mass`, `eq:parameter-derivative`, `eq:matching`, `eq:matching-P`) | l. 516–679 | `matching`, `normalizedTail_succ`, `half_block_survival`, `integrate_tail_derivatives_g/d` (`Window/Matching.lean`) | Proved | Same main strategy; backward survival kernel instead of the forward walk `eq:nu-walk` | Coarse bounds `eq:coarse` (CDHLS) proved in Lean: `critical_coarse_bounds` (`Imported/CoarseBounds.lean`) |
| `lem:w` | l. 680–697 | `wRecursion`, `coefficientWeight_two`, `coefficientWeight_eq_prod`, `coefficientWeight_le_inv_factorial` (`Discrete/Coefficients.lean`) | Proved | Same main strategy, through generating functions | Holds for every real `p` |
| `lem:upper` | l. 699–749 | `upper` (`Window/Upper.lean`) | Proved | Same main strategy | Window statements carry `p ∈ [0, 1]` (the paper's `p` is a probability) |
| `lem:modulus` | l. 797–862 | `modulus` (`Window/Modulus.lean`) | Proved | Same main strategy | Real exponent `1/4` checked |
| `lem:cubic-tail` | l. 863–934 | `uniform_cubic_tail_modulus`, `supercritical_deficit_iteration` (`Window/CubicTail.lean`) | Proved | Same main strategy | Only the tilted third moment |
| `lem:compact` | l. 764–791; proof l. 945–1083 | `compact` (`Window/Compact.lean`) | Proved | Same main strategy | Constructs the entrance contract `EntranceLimitData` |
| `prop:entrance` | l. 1088–1093, 1222–1266 | `compact` + `entrance_profile_eq` (`Entrance/ProfileIdentification.lean`), `tendsto_correctedXi`, `identified_corrected_moments`, `identified_entrance_laplace` (`Entrance/Identification.lean`); `short_signed_local_limit` (`Window/ShortLimit.lean`) | Proved | Same main strategy; Riccati uniqueness by an integrating factor; Laplace uniqueness by compactification and Weierstrass | — |
| `lem:corrected` | §4 | `Entrance/Corrected.lean` (`hasDerivAt_correctedSecondMoment`, `hasDerivAt_correctedThirdMoment`, `correctedXi_mem`, `defect_eq_two_c_div_three_mul_correctedThirdMoment`, …) | Proved | Same main strategy | — |
| `lem:regular` | §4 | `Entrance/Regular.lean` (`regularGamma`, `regularPhi`, `regularPsi`, `regular_volterra_on_closed_interval`, entrance values) | Proved | Same main strategy | — |
| `lem:analytic-bounds` (i), (ii) | l. 1209–1247 | `volterra_existsUnique`, `volterra_entire`, `volterra_growth` (`Analysis/Volterra.lean`); `norm_le_of_minimalType_halfPlane` (`Analysis/HalfPlane.lean`) | Proved | (i) L¹ approximation, energy estimate and Grönwall; (ii) Phragmén–Lindelöf | For every measurable coefficient with positive bounds |
| `lem:polynomial` | l. 1248–1351 | `regularB_entire`, `regularB_polynomial_degree_bound`, `regular_polynomial_rigidity` (`Entrance/Polynomial.lean`) | Proved | Same main strategy | One degree bound for all densities and times |
| `lem:F` | §5 | `freeEnergy_spec`, `freeEnergy_restart`, `freeEnergy_sub_bounds_of_coupling`, `freeEnergy_mono_of_pmfCdf`, `freeEnergy_truncatedLaw_bounds`, `truncationRemainder_iterated_bound` (`FreeEnergy/Comparison.lean`) | `eq:truncation-error` as  | Same main strategy | — |
| `lem:geometric` | l. 1510–1587 | `geometric_trajectories`, `geometric_cone_sandwich`, `geometric_law_large_real_scale` (`FreeEnergy/Geometric.lean`) | Proved | Same main strategy | Both signs of `b`; constants uniform over initial laws |
| `lem:transfer` | l. 1667–1770 | `geometric_profile_transfer`, `seed_dominates_half_scale`, `seed_exit_energy`, `geometric_pole_asymptotics` (`FreeEnergy/Transfer.lean`); seed `SeedFamily.exists_free_energy_pos` (`Imported/SeedFamily.lean`) with the CDHLS criterion proved in Lean (`free_energy_pos_of_positive_defect`, `Imported/Positivity.lean`) | Proved | Same main strategy | Real scales `R` (stronger) |
| `lem:radius` (`eq:radius-rate`) | l. 1774–1858 | `momentRadius`, `momentRadius_ge_m`, … (`Subcritical/Radius.lean`); `tendsto_ext_log_rates`, `tendsto_real_log_rates_at_finite_radius` (`Subcritical/RadiusLower.lean`) | Proved | Same main strategy | Extended values (`log 0 = −∞`, infinite radius) |
| `lem:critical-derivatives` (with `lem:subcritical-bounds`, `eq:dual-exp-entrance`) | l. 1859–1897 | `critical_mixture_derivatives` (`Imported/DerivativeBounds.lean`); `subcritical_all_generation_bounds` (`Subcritical/Shrinking.lean`) | Proved | Proved from scratch along Chen–Shi §2, with a different counting argument in the proof of their Lemma 2.7 | One constant for all orders and generations |
| `lem:dual-scalar` | l. 1885–1933 | `dual_scalar_locally_uniform`, `dual_reference_drift`, `dual_reference_no_pole`, `dual_reference_pole` (`Subcritical/DualScalar.lean`) | Proved | Same main strategy | The explicit `csch²`/`coth` form of `f_{−κ²}` (l. 1896) is carried by `dualAmplitude`, `dualSlope` |
| `lem:trap-escape` | l. 1942–1983 | `trap_from_one_generation`, `persistent_threshold_unbounded`, `escape_drift_all_future_generations` (`Subcritical/Rate.lean`) | Proved | Same main strategy | Escape estimate valid for every excess value |
| Remark `rem:extra-moment` | l. 1985–1991 | `heavy_tail_common_rate_zero`, `momentRadius_eq_m_of_above_tilt_infinite` (`Subcritical/HeavyTailExample.lean`) | Proved | Same argument | — |
| `lem:tree-skeleton` (aliases `lem:tree-chrono`, `lem:tree-compare`) | §7.1, l. 1998–2090 | `skeleton_polish`, `atoms_polish`, `atomDist_metrizes_weak`, `finiteEvent_j1_tendsto`, `measurable_reconstructPopulation` (`SkeletonPolish.lean`); `discreteSkeletonOf`, `discrete_skeleton_reconstruction` (`SkeletonOf.lean`); `discrete_chronology_reconstruction`, `Chronology.same_shape_gh`, `Chronology.same_shape_decorated` (`Chronology.lean`); `classDist_eq_manuscript_infimum`, `classDist_triangle`, `classDist_separates_classes` (`ClassMetric.lean`) | Proved | Same main strategy | — |
| `thm:tree-transfer` (Theorem 7.2, general profile) | l. 2105–2119; proof l. 2287–2319 | `tree_transfer_root`, `tree_transfer_survival`, `tree_transfer_rate_zero` (`Genealogy/GeneralTransfer.lean`) for an arbitrary `LocalLimitFamily`; `finite_transfer` (`FiniteTransfer.lean`); kernel and rate facts in `CellSystem.lean` | Proved | Same main strategy | Real scales read row `⌊N⌋` of the triangular family; survival under the theorem's small-root hypothesis |
| `prop:tree-construction` (with `lem:tree-limit-kernel`, `eq:tree-generation-bound`) | l. 2143–2174 | `generalCells`, `generalCells_ae_eq_limitCells`, `generation_expectation_bound`, `generation_conditional_independence`, `generalTruncatedSkeleton_law_unique`, `reducedEvent_tv_continuous` (`CellSystem.lean`) | Proved | Pathwise exponential domination for the generation bound | — |
| `lem:tree-kernel` (aliases `lem:tree-stopping`, `lem:tree-chain`, `lem:tree-generations`) | l. 2176–2206 | `positiveChildren_count_formula_conv` (`TreeKernel.lean`); `vertexChildMasses_cond_law`, `red_posSlots_count_formula_conv`, `discrete_unary_chain_ordered_probability`, `discrete_array_conditional_on_skeleton`, `discrete_cell_generations_ordered_probability` (`TreeBlocks.lean`) and `discrete_trace_measure` (`CouplingLaw.lean`) | Proved | Same main strategy; prefixes partitioned by physical start configurations | — |
| `lem:tree-bounds` (`lem:tree-riemann`, `lem:tree-population`) | l. 2209–2240 | `division_rates_and_three_given_multi`, `uniform_division_riemann_estimates` (`DivisionEstimates.lean`); `population_expectation_and_maximum`, `no_high_arity_before_T` (`Population.lean`) | Proved | Same main strategy | Two-daughter test point `(i/N, (k−i)/N)` instead of `(k+1−i)/N`, equivalent up to `1/N` |
| `lem:tree-survival` | l. 2245–2260 | `unary_survival_riemann_limit` (`DivisionEstimates.lean`), `cell_unary_survival_limit` (`Population.lean`) | Proved | Same main strategy | — |
| `prop:tree-coupling` | l. 2263–2284 | `seeded_coupling_ae` (`Coupling.lean`); `map_seededCells_eq_rootConditioned`, `seeded_coupling_has_marginals`, `seeded_coupling_complete_arrays` (`CouplingLaw.lean`) | Proved | Same main strategy | Marginals on a deterministic tail of rows |
| `lem:tree-terminal-behaviour` | l. 2319–2339 | `terminal_behaviour_limitCells`, `shifted_profile_kernel_uniform` (`Terminal.lean`); shifted example `shifted_LocalLimitFamily`, `Genealogy.finite_expected_births_before_h` (`ShiftedExample.lean`) | Proved | Same main strategy | — |
| `prop:tree-max` (`eq:tree-max-compensator`) | l. 2344–2387 | `tree_max`, `tree_max_compensator` (`Terminal.lean`) | Proved | Same main strategy; the compensator identity by a finite-generation stop and dominated convergence | — |
| `lem:tree-graph` (`lem:tree-truncation`, `lem:tree-terminal-marks`) | l. 2389–2412 | `terminal_graph_compact_and_interior`, `terminal_graph_zero_fibres`, `limiting_marked_truncation_bound`, `discrete_marked_truncation_bound`, `uniform_discrete_terminal_marks` (`TerminalGraph.lean`) | Proved | Same main strategy | Zero terminal fibres from `tree_max`, not by definition |
| Support: entire functions of polynomial growth are polynomials | used in `lem:polynomial` | `exists_polynomial_of_norm_le_pow` (`Analysis/Liouville.lean`) | Proved | Cauchy estimates | Not in Mathlib at the pinned revision |
| Support: stopped Euler on a real mesh | §5–§6 | `stopped_euler`, `reference_step_defect` (`Analysis/StoppedEuler.lean`) | Proved | Discrete Grönwall in a tube | Requires `η, ω ≥ 0` |
| Support: Laplace uniqueness for finite measures on `[0, ∞)` | used in `prop:entrance` | `finite_measure_laplace_unique`, `density_eq_of_laplace_eq` (`Analysis/LaplaceUniqueness.lean`) | Proved | Compactification, Weierstrass | Not in Mathlib in this form |

Paths are relative to `DerridaRetaux/`. "Same main strategy" means that the Lean proof follows the
paper's argument; the listed variants are local adaptations of it.

## Proof routes

The Lean proofs follow the paper's arguments, with these differences:

- **Different proofs of a whole result.** `lem:analytic-bounds` (i) by an L¹ polynomial
  approximation of the coefficient, an energy estimate and Grönwall's inequality, and (ii) by
  damping with `e^(−εz)` and Mathlib's Phragmén–Lindelöf theorem; the generation bound of
  `prop:tree-construction` by pathwise domination with exponential clocks.
- **Cited results proved in Lean.** The coarse critical bounds `eq:coarse` and the positive-energy
  criterion of Chen, Derrida, Hu, Lifshits and Shi (arXiv:1705.04787), and the all-order
  derivative bound of Chen and Shi (arXiv:2006.06140, Theorem 1.2), used in Lemma 6.2: the latter
  along their §2, with a different counting argument in the proof of their Lemma 2.7. Standard
  facts absent from Mathlib are proved locally: entire functions of polynomial growth are
  polynomials, Laplace uniqueness for finite measures on `[0, ∞)`, and a stopped Euler scheme.
- **Local adaptations.** Whole-family limits through filters instead of subsequences of
  subsequences (Theorem 1.1); total variation by dominated convergence (Corollary 1.2); a
  backward survival kernel instead of the forward walk `eq:nu-walk` (`lem:matching`); the
  law of the coupled tables by partitioning each prefix by its starting configurations
  (`prop:tree-coupling`); the compensator identity of `prop:tree-max` by stopping at a finite
  generation.
- **Steps made explicit.** The supremum of `λ_N` over a real-indexed family is restricted to an
  eventually bounded tail; Borel observations are constructed for every convergence in law; the
  terminal marks of the completed tree are shown to vanish (from `prop:tree-max`) rather than set
  to zero; the limits `N → ∞` and then `T → h` are taken in this order.

## Conventions

- The parameter `p` is clamped to `[0, 1]` in the initial law; statements assume `p ∈ [0, 1]`
  where the paper's `p` is a probability.
- Statements with `log 0 = −∞` or an infinite radius use extended values (`EReal`, `ℝ≥0∞`).
- Theorem 1.4 is stated in three stages (finite times, unmarked completed trees, full), each under
  exact-root and survival conditioning, and asserts eventual positivity of the conditioning events.
- Several statements are slightly stronger than the paper's (real scales, constants uniform over
  larger ranges, weaker hypotheses); each implies the paper's.

## Corrections to the paper

No mathematical error was found in the paper within the formalized scope.

## Verification

Checked on 19 November 2026, on this candidate:

- **Build:** `lake build DerridaRetaux Challenge Solution` succeeds; the library has 84 files and
  about 71,000 lines, with no `sorry`, `admit`, `axiom`, `native_decide` or `bv_decide`.
- **Axioms:** the 22 main statements depend only on `propext`, `Classical.choice`, `Quot.sound`.
- **Statements:** `Challenge.lean` (856 lines, Mathlib imports only) states the 22 main results
  with their definitions; a local Comparator run found that `Solution` proves exactly these
  statements from the permitted axioms, with kernel replay by `leanchecker` and `nanoda`. This is
  not an official Palomar report. On 20 December 2026, `comparator.json` stopped selecting 12
  compiler-generated auxiliary lemmas (`X._proof_N`), which are now compared in full, proofs
  included; the build and the local Comparator run, with the same kernel replay, passed again.
- **Fidelity:** independent reviewers compared every numbered result with the paper clause by
  clause, and a reviewer without access to the paper wrote out the 22 main statements from the
  Lean alone, then compared with the paper; no mismatch was found.

## How the formalization was produced

AI agents in Claude Code, coordinated by Claude Opus 5.5, wrote the Lean code. Proofs: GPT-6.2 Sol,
GPT-6 Luna and Kimi K3.1 Pro (through the Codex CLI), and Claude Opus. Proof plans and research:
GPT-6.2 Astra, checked by Claude Opus. Statement, coverage and proof reviews: Claude Sonnet and
Claude Opus. The paper's author approved the main statements before proof work; they were then
kept fixed and checked by hashes. There has been no human line-by-line review of the proofs.

## Not formalized

Results the paper only cites (the identification with the Hu–Mallein–Pain cell system, the
Brownian-tree remark) and heuristic commentary. Four facts are proved inside other proofs but not
stated separately: `F_∞(p) > 0` exactly when `p > p_c` (introduction), continuity in `t` of the
complex transform in `lem:corrected`, `lem:transfer` for integer-indexed families (it is stated
for real-indexed ones), and `eq:tree-terminal-marks` for the conditionings of Theorem 1.4 (stated
under a fixed-time convergence hypothesis, discharged in the proof of Theorem 1.4).
