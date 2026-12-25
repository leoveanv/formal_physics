# Formal Physics

Mathematical physics and quantum computing research, accompanied by machine-verified proofs in Lean 4.

Results are grouped by field. Each includes an article, its LaTeX sources, a standalone Lean package, and a guide linking the article to the proof.

## A brief note

First of all, pardon any slop—I'm not a mathematician by craft, but insofar as Lean bridges the gap between me and the broader mathematical community, I've tried to hold myself to its standards (Scott Armstrong's online resources were particularly helpful).

Second of all, I'm not a physicist. I did, however, briefly pursue electrical engineering before dropping out. In the words of the great Terry Davis, "Everybody knows electrical is higher in the engineering pecking order than [computer systems] because it requires real math." For what it's worth, I found that to be true.

My motivation here is not to flood the web with more AI slop. I've been working on research automation since 2023, well before it was cool (see [[1](https://github.com/ExtensityAI/benchmark/blob/main/src/evals/eval_computation_graphs.py#L574), [2](https://github.com/ExtensityAI/ai-research-scientist/blob/master/src/func.py#L99), [3](https://github.com/ExtensityAI/primality_test), [4](https://github.com/ExtensityAI/demo-molecular-dynamics), [5](https://github.com/ExtensityAI/gr_qm)]), and it's the area in which I feel I have the most to contribute.

But that answers the question of what I can do. It says very little about why. What drives me is an obsession with physics that I could scarcely put into words.

Today, we stand at the edge of a precipice, gazing into the vast unknown. It's only natural that the sight should inspire some terror. It's difficult to reconcile the notion of a "stochastic parrot" with an intellect so eclectic that it's shaking the very foundations of human thought. Expertise comes with its own biases. We AI folks have ours, too. Many of us could see where the more conservative voices across disciplines had gone wrong in their assumptions about AI. We'd be foolish to assume we're immune to the same fate. Still, I find something fundamentally perverse about standing in the way of a technology capable of elevating human thought. We ought to remain vigilant, but there's also something comforting about the nature of the road ahead.

“Now is the time to understand more, so that we may fear less.”

## Results

### Complexity theory · Quantum gap amplification

These companion papers start with a uniform list of bounded-locality, bounded-overlap
projectors on qubits. Both preserve zero energy exactly and produce checks on at most
two sites. They differ in what they amplify. Each paper and Lean package stands alone.

A ✓ means the kernel accepted the full Lean export, including unused imports.

| Paper | Article (PDF) | Proof | Source commit | Lean default | Lean paranoid | lean4lean | con-leche | con-ron | Nanoda |
| --- | --- | --- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| I | [Locality-Preserving Quantum Gap Amplification with Combinatorial Soundness](complexity_theory/combinatorial_soundness/paper.pdf) | [Overview](complexity_theory/combinatorial_soundness/README.md) · [Lean](complexity_theory/combinatorial_soundness/src/CombinatorialSoundness/Main.lean) · [Correspondence](complexity_theory/combinatorial_soundness/CORRESPONDENCE.md) | [`90077352`](https://github.com/leoveanv/formal_physics/commit/9007735269555f5be0b3c32d72e4afd6a6d217fa) | ✓ | ✓ | ✓ | ✓ | ✓ | OOM\* |
| II | [Locality-Preserving Quantum Gap Amplification with Spectral Soundness](complexity_theory/spectral_soundness/paper.pdf) | [Overview](complexity_theory/spectral_soundness/README.md) · [Lean](complexity_theory/spectral_soundness/src/SpectralSoundness/Main.lean) · [Correspondence](complexity_theory/spectral_soundness/CORRESPONDENCE.md) | [`77181a26`](https://github.com/leoveanv/formal_physics/commit/77181a2671c34505d2bd037c5747673d3d4ce55d) | ✓ | ✓ | ✓ | ✓ | ✓ | OOM+ |

**Paper I:** The full check predates Corollary 2.5. All six kernels separately
accepted the corollary and its dependencies at the linked revision.

**Paper II:** All five selected kernels from `lake check --paranoid` accepted the
full export of the Lean sources at the linked commit. **OOM+** records Nanoda’s earlier result;
we did not rerun it on this revision.

\* Nanoda ran out of memory on earlier full exports of both papers, even with a
92 GiB limit per run. We reproduced the memory problem in [Nanoda issue #44](https://github.com/ammkrn/nanoda_lib/issues/44)
using only Lean’s standard library. The cause of the two full-run failures remains unconfirmed.

Write $u$ for the ground energy per input term and $n\ge3$ for the number of input qubits.

**I · Violated weight.** The [swap sampler](complexity_theory/combinatorial_soundness/paper.pdf#page=4)
uses permutation symmetry to recover one witness for many overlapping tests.
Every unit output state violates checks of total weight at least
$\min\lbrace g\thinspace u(\log n)^\alpha,1/25344\rbrace$ for constants $g,\alpha\gt 0$.
A check counts in full whenever its rejection probability is positive, however small.
[Corollary 2.5](complexity_theory/combinatorial_soundness/paper.pdf#page=2) strengthens
the bound by replacing $u$ with the minimum input violated weight. The
[Lean proof](complexity_theory/combinatorial_soundness/src/CombinatorialSoundness/ViolatedWeightAmplification.lean#L29)
uses the same reduction and constants.
The output has at most $10n$ sites, overlap degree at most $38$ and local dimension
$\exp(O(\log^2 n))$.

**II · Ground energy.** The [packet walk](complexity_theory/spectral_soundness/paper.pdf#page=4)
separates the cost of deleted checks from residual energy on the surviving checks.
For every fixed power of two $G\ge2$, the output ground energy is at least
$c\min(Gu,1)$, where $c\gt 0$ depends only on the input locality and overlap bounds.
The output has at most $4n$ sites. Its overlap and local dimension are independent
of $n$ at fixed $G$, but can be very large. On nonempty supports,
[Theorem 2.3](complexity_theory/spectral_soundness/paper.pdf#page=2) also bounds
the output energy above by a constant times $u$. This gives
[any fixed factor](complexity_theory/spectral_soundness/src/SpectralSoundness/FixedFactor.lean#L34)
in one step on the $n^{-6}$ versus $n^{-3}$ promise. The paper proves this input
promise QMA-hard in [Appendix H](complexity_theory/spectral_soundness/paper.pdf#page=37).
The gap still tends to zero.

The formalizations use Lean and Mathlib v4.36.0 and only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

### Research atlas

**[Interactive atlas](complexity_theory/atlas.html)** *(self-contained HTML; download and open locally)*

The papers above only show what survived. This atlas is a redacted export of the ongoing working record behind them: the hypotheses, intermediate lemmas, constructions, counterexamples, obstructions, controls, and internal audits accumulated while working on quantum gap amplification and related open questions. Private workspace paths and local artifacts are redacted; the mathematical claims, negative results, and review verdicts remain intact.

I will keep updating this export as the work moves forward. Unlike the Lean proofs above, entries in the atlas are working research notes—including dead ends and open directions—not finished or machine-verified claims unless explicitly marked as such.

## Citation and licenses

[Article citations](CITATION.cff) · [Paper I software](complexity_theory/combinatorial_soundness/src/CITATION.cff) · [Paper II software](complexity_theory/spectral_soundness/src/CITATION.cff)

The articles, their LaTeX sources and figures are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The Lean libraries and verifiers are licensed under [GPL-3.0-only](complexity_theory/combinatorial_soundness/src/LICENSE). See [license scope](LICENSE).
