# The critical window of the Derrida–Retaux model

**Preprint** · [hexagon:2612.02330v2](https://hexagonmath.org/2612.02330v2)

This Lean 4 and Mathlib formalization of Igor Kortchemski’s November manuscript was completed
on 19 November 2026. The 22 statements selected by Comparator have been checked against
Hexagon v2, which preserves the numbering of all 35 results and 135 labelled equations.

**All main results of the paper are proved in Lean — Theorems 1.1, 1.3, 1.4 and Corollary 1.2,
together with every numbered lemma, proposition and remark — using only the axioms
`propext`, `Classical.choice` and `Quot.sound`, with no `sorry` outside `Challenge.lean`.**

Links: [statements](Challenge.lean) · [correspondence record](FORMALIZATION_REPORT.md) ·
[verification](#verify)

## Main results

The model is the Derrida–Retaux recursion `X_{n+1} = (X_n^{(1)} + … + X_n^{(m)} − 1)⁺` with
initial law `(1 − p)δ₀ + p·L(Y)`, critical parameter `p_c` and constant `κ`.

| Paper | Lean (in `DerridaRetaux/Main/`) | Statement |
| --- | --- | --- |
| Theorem 1.1 | `Window.lean`: `signed_local_limit_uniform`, … (6 statements) | In the window `p = p_c + λN⁻²`, `N² w_{⌊Nt⌋}(1+⌊Nx⌋)` converges to the signed-sine profile `f_{κ²λ}(t, x)`, with survival, mean and tilted moments |
| Corollary 1.2 | `Critical.lean`: `critical_local_limit`, … (8 statements) | At `p_c`: local limit, `P(X_n>0) ∼ 4/(β²n²)`, `E X_n ∼ 4m/(β³n²)`, PGF, conditional law and higher tilted moments |
| Theorem 1.3 | `Energy.lean`: `free_energy_constant`, `subcritical_rate` | `√(p−p_c) log F_∞(p) → −π log m/κ`; subcritical decay rate `r(p)` with `r(p)/√(p_c−p) → 2κ` |
| Theorem 1.4 | `GenealogyFinite.lean`, `Genealogy.lean` (6 statements) | Conditioned genealogies converge to a growth-fragmentation cell system: mass process (J₁), skeletons and edge paths, and completed trees, unmarked (Gromov–Hausdorff) and with mass marks |

All 35 numbered results are listed with their Lean declarations in
[FORMALIZATION_REPORT.md](FORMALIZATION_REPORT.md), which also records where the Lean proofs
take a different route from the paper. Results the paper cites from Chen–Derrida–Hu–Lifshits–
Shi and from Chen–Shi are proved in Lean, not assumed. No error in the paper was found within
the formalized scope.

## Proof outline

The Lean development follows the strategy of the paper, section by section. Where a Lean proof
takes a different route, the report says so in its *Proof route* column.

1. **Window estimates and compactness** (§2–3; [`Model/`](DerridaRetaux/Model),
   [`Discrete/`](DerridaRetaux/Discrete), [`Window/`](DerridaRetaux/Window)). The tilted moments
   of `X_n` satisfy explicit recursions; at `p_c` they carry the cubic invariant of
   Collet–Eckmann–Glaser–Martin [CEGM84] (`m = 2`) and Chen–Derrida–Hu–Lifshits–Shi [CDHLS19]
   (general `m`). Coupling the Bernoulli choices that select the nonzero leaf masses and
   differentiating in `p` compares nearby parameters through a walk killed at zero (in Lean, a
   backward survival kernel). This gives estimates uniform in the window `|p − p_c|(n+1)² ≤ η`.

   The rescaled weights `N² w_{⌊Nt⌋}(1+⌊Nx⌋)` can jump at mesh boundaries. For bounded `λ`
   and sufficiently small `T > 0`, fix a strip `[a,T] × [0,∞)` with `0 < a < T`. For large
   `N` and two points at sup distance `r` in this strip, the discrete estimates bound differences
   between the corner values of their mesh cells by `ωₐ(r + 3/N)`, where `ωₐ(u) = Cₐ(u + u^(1/4))`.
   [Bilinear interpolation](DerridaRetaux/Window/Compact.lean) gives continuous, uniformly
   bounded functions with the same oscillation bound. Along any sequence with `N → ∞`, this
   bound controls the tail for each tolerance, and uniform continuity on compact sets handles
   the finitely many earlier interpolants. Arzelà–Ascoli yields a subsequence converging
   uniformly on compact subsets of `(0,T) × [0,∞)`. The interpolation error on each strip
   is at most `ωₐ(3/N) → 0`, so the original weights converge to the same limit along that
   subsequence. Uniform control of the cubic tails then lets the moment recursions pass to
   the limit.
2. **The entrance profile** (§4; [`Entrance/`](DerridaRetaux/Entrance),
   [`Analysis/`](DerridaRetaux/Analysis), [`Critical/`](DerridaRetaux/Critical)). Corrected
   second and third moments turn the Riccati equation of the Laplace transform into a linear
   equation with a bounded coefficient. An entire-function argument reduces its solution to a
   polynomial (an entire function of polynomial growth is a polynomial; this is proved in
   `Analysis/Liouville.lean`, as the pinned Mathlib lacks it), leaving a scalar equation that
   identifies the profile near `t = 0` as the signed sine `f_{κ²λ}`. Corollary 1.2, at `p =
   p_c`, is derived at the end of §4.
3. **Geometric comparison and the free energy** (§5;
   [`Window/Continuation.lean`](DerridaRetaux/Window/Continuation.lean),
   [`FreeEnergy/`](DerridaRetaux/FreeEnergy)). Exponential barriers extend the local limit to
   all admissible times in Theorem 1.1. Near the pole, repeated halving of the scale gives a
   lower bound on the free energy by comparison with a fixed law of positive free energy.
   For the matching upper bound, the proof truncates the law at restart. Before the pole,
   an exponential barrier bounds the mean of the resulting process and hence its free energy
   via `m⁻ⁿ E X_n`. The generating function `E[m^X]` of the original restart law bounds the
   error from the discarded tail. Together these bounds give `−π log m/κ` in Theorem 1.3.
   Lean also proves the monotone bounds on `m⁻ⁿ E X_n` [HS18, CDHLS19] and the positivity
   criterion [CEGM84, CDHLS19] (`FreeEnergy/Basic.lean`, `Imported/`). The exit-time argument
   goes back to Derrida–Retaux [DR14].
4. **The subcritical rate** (§6; [`Subcritical/`](DerridaRetaux/Subcritical)). Generations of
   order `(p_c − p)^{−1/2}` are linked to the rate at fixed `p` through the radius of
   exponential moments bounded over all generations. The critical derivative bounds of Chen–Shi
   [CS21, Theorem 1.2] extend the local limit to a small exponential tilt; they are proved in
   `Imported/DerivativeBounds.lean` along §2 of [CS21], with a different counting argument for
   their Lemma 2.7. A contraction estimate of Chen–Hu–Shi [CHS22, Lemma 4.5] and trapping and
   escape for a scalar recursion locate the radius, giving `r(p)/√(p_c − p) → 2κ`.
5. **Genealogies** (§7; [`Genealogy/`](DerridaRetaux/Genealogy)). The genealogy is cut into
   cells, maximal unary chains of vertices with positive mass. Theorem 7.2 uses two uniform
   limits over generations `ηN ≤ n ≤ ⌊Nh⌋` for each `η > 0`. The rescaled tilted coefficients
   `N² w_n(k)` approach a positive continuous profile `f(n/N, k/N)` uniformly for `1 ≤ k ≤ RN`
   with `R > 0` fixed, and `P(X_n = 0)` tends uniformly to one. In the critical window,
   the second limit follows from the survival estimate in Theorem 1.1. Both limits enter
   the estimates for the conditional offspring kernels.

   Conditional independence over successive divisions [HMP20, Lemma 4.2 and proof of
   Theorem 4.5] and population bounds give convergence on finite truncations. Theorem 7.2
   also gives convergence of the unmarked completed trees. Under survival conditioning it
   requires the rescaled root mass to tend to zero in probability, which follows in the
   window from the conditional mean bound. For Theorem 1.4, control of the largest mass
   near the terminal height gives convergence with mass marks. Chen–Dagard–Derrida–Shi
  [CDDS20] derived the continuum lifetime and splitting laws formally. Lean proves convergence
  to the cell system defined by (1.14). At `c = 0` and `h = 1`, the paper identifies that limit
  with the Hu–Mallein–Pain cell system [HMP20]. This cited identification is outside the Lean scope.

**References.**

- [CDDS20] X. Chen, V. Dagard, B. Derrida, Z. Shi, [*The critical behaviors and the scaling functions of a coalescence equation*](https://doi.org/10.1088/1751-8121/ab8134), J. Phys. A 53 (2020).
- [CDHLS19] X. Chen, B. Derrida, Y. Hu, M. Lifshits, Z. Shi, [*A max-type recursive model: some properties and open questions*](https://doi.org/10.1007/978-981-15-0302-3_6), Springer Proc. Math. Stat. 300 (2019).
- [CEGM84] P. Collet, J.-P. Eckmann, V. Glaser, A. Martin, [*Study of the iterations of a mapping associated to a spin glass model*](https://doi.org/10.1007/BF01224830), Comm. Math. Phys. 94 (1984).
- [CHS22] X. Chen, Y. Hu, Z. Shi, [*The sustainability probability for the critical Derrida–Retaux model*](https://doi.org/10.1007/s00440-021-01091-z), Probab. Theory Related Fields 182 (2022).
- [CS21] X. Chen, Z. Shi, [*The stable Derrida–Retaux system at criticality*](https://doi.org/10.1007/978-3-030-60754-8_12), Progr. Probab. 77 (2021).
- [DR14] B. Derrida, M. Retaux, [*The depinning transition in presence of disorder: a toy model*](https://doi.org/10.1007/s10955-014-1006-y), J. Stat. Phys. 156 (2014).
- [HMP20] Y. Hu, B. Mallein, M. Pain, [*An exactly solvable continuous-time Derrida–Retaux model*](https://doi.org/10.1007/s00220-019-03465-w), Comm. Math. Phys. 375 (2020).
- [HS18] Y. Hu, Z. Shi, [*The free energy in the Derrida–Retaux recursive model*](https://doi.org/10.1007/s10955-018-2066-1), J. Stat. Phys. 172 (2018).

## Where to start

- [`Challenge.lean`](Challenge.lean): the 22 main statements with their definitions, depending
  only on Mathlib.
- [`DerridaRetaux/Defs.lean`](DerridaRetaux/Defs.lean): the model, the constants, the signed
  sine and the genealogy objects the statements use.
- [`DerridaRetaux/Main/`](DerridaRetaux/Main): the main statements, each proved by the modules
  described in the [proof outline](#proof-outline).
- [`Solution.lean`](Solution.lean): the exports compared with the Challenge.

## Verify

Requirements: [Lean](https://leanprover-community.github.io/install/project.html) via `elan`
(the toolchain `leanprover/lean4:v4.35.0` is pinned in `lean-toolchain`). Then:

```sh
git clone https://github.com/igor-kortchemski/Derrida-Retaux.git
cd Derrida-Retaux
lake exe cache get          # Mathlib v4.35.0 build cache
lake build DerridaRetaux Challenge Solution
```

To check the axioms of a main statement, open a file with `import DerridaRetaux.Main.Window`
(and the other `Main` modules) and run `#print axioms DerridaRetaux.signed_local_limit_uniform`.
Comparator (`lake comparator`, see
[Challenges and External Checkers](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/))
with [`comparator.json`](comparator.json) checks that `Solution` proves exactly the statements
of `Challenge.lean` from the permitted axioms. It selects the 22 main statements; every other
declaration they reach, compiler-generated auxiliary lemmas included, is compared in full. A local
comparison passed on 19 November 2026, and again on 20 December 2026 with the present
`comparator.json`, which no longer selects 12 such auxiliary lemmas; both runs had kernel replay
by `leanchecker` and `nanoda`. These are not official Palomar reports.

## How it was made

The formalization was produced by AI agents in Claude Code, coordinated by Claude Opus 5.5:
proofs by GPT-6.2 Sol, GPT-6 Luna and Kimi K3.1 Pro (through the Codex CLI) and by Claude
Opus; proof plans by GPT-6.2 Astra; statement, coverage and proof reviews by Claude Sonnet and
Claude Opus. The paper's author approved the main statements before the proofs; they were then
kept fixed. Independent reviewers compared every numbered result with the paper, including a
blind read-back of the main statements. There has been no human line-by-line review of the
proofs. See [FORMALIZATION_REPORT.md](FORMALIZATION_REPORT.md#how-the-formalization-was-produced).

## License and citation

The Lean code is released under the [Apache License 2.0](LICENSE); the license does not cover
the paper. Cite [the paper](https://hexagonmath.org/2612.02330v2) for its mathematics and
this repository for the formalization.
Issues and pull requests are welcome.
