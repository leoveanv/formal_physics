# Locality-Preserving Quantum Gap Amplification with Combinatorial Soundness

**Leoveanu-Condrei Claudiu** · [Formal Physics](../../README.md) · Complexity theory · Paper I

[Article (PDF)](paper.pdf) · [LaTeX](paper/main.tex) · [Paper to Lean](CORRESPONDENCE.md) · [Spectral companion](../spectral_soundness/README.md) · [Research atlas](../atlas.html)

Suppose one test reads qubits $A,B$ and another reads $B,C$. Each test might accept a different state. Why must the two tests be reading the **same witness**? In the swap sampler, local symmetries let us move the data for either test to one site. We choose the logical state *before* choosing which test to perform.

## What the theorem says

Let $H=M^{-1}\sum_{i=1}^{M}h_i$ be the average of $M\ge1$ local projectors on $n\ge3$ qubits. The terms may repeat and need not commute. Fix the locality bound $k$, an upper bound $\Delta$ on the number of other terms overlapping any one term, and a language of local projector descriptions. Write $u=\lambda_{\min}(H)$ for the input ground energy per term.

A single polynomial-time algorithm, not given $u$, produces a compact description of projector checks $P_r$ with weights $w_r$ summing to one. The output Hamiltonian is $K=\sum_r w_rP_r$.

- **Resources.** At most $10n$ sites of local dimension $q$ with $\log q=O(\log^2 n)$. Each check acts on at most two sites and overlaps at most 38 other checks.
- **Exact completeness.** If $u=0$, then $\lambda_{\min}(K)=0$.
- **Combinatorial soundness.** If $u\gt 0$, every unit output state $\psi$ satisfies

$$
\sum_{r:\thinspace P_r\psi\ne 0} w_r \ge
\min\left\lbrace g\thinspace u(\log n)^\alpha,\frac{1}{25344}\right\rbrace.
$$

Here $g\gt 0$ depends only on $k,\Delta$ and $\alpha\gt 0$ is universal. The [public theorem](src/CombinatorialSoundness/Main.lean) quantifies over constants; its [proof](src/CombinatorialSoundness/SwapSampler/Guarantees.lean) supplies the values in [Resources](src/CombinatorialSoundness/SwapSampler/Resources.lean) and [Schedule](src/CombinatorialSoundness/SwapSampler/Schedule.lean).

**Input violated weight.** [Corollary 2.5](paper.pdf#page=2) gives the same bound with $u$ replaced by $\nu_{\mathrm{in}}$, the minimum fraction of input occurrences violated by a unit vector. For the two equally weighted qubit projectors in Figure 1 with kernel lines at angle $\theta$, this fraction is $1/2$ even as $u=\sin^2(\theta/2)$ tends to zero. The [Lean corollary](src/CombinatorialSoundness/ViolatedWeightAmplification.lean#L29) uses the same generator and constants. Its [proof](CORRESPONDENCE.md#from-the-active-witness-to-the-input-minimum) bounds the [minimum](src/CombinatorialSoundness/Hamiltonian/InputMinimumViolatedWeight.lean#L25) by counting the occurrences that reject one common witness ([§F.4](paper.pdf#page=22)).

**Why this is not spectral soundness.** A check contributes its entire weight whenever $P_r\psi\ne0$, even if the rejection probability $\lVert P_r\psi\rVert^2$ is tiny. The theorem does not give the same bound on $\sum_r w_r\lVert P_r\psi\rVert^2$. The [discussion in §7.3](paper.pdf#page=12) explains why a rare selector setting is enough for exact kernels but not for energy.

**What runs in polynomial time.** The [input language](src/CombinatorialSoundness/Reduction/LocalLiteralLanguage.lean) has a polynomial-time recognizer and assigns an exact projector to each valid positive-arity word. The [generator](src/CombinatorialSoundness/SwapSampler/Generator/Correctness.lean) writes a compact bit stream in time polynomial in the encoded input length. Lean proves that it [parses](src/CombinatorialSoundness/Reduction/ParseHamiltonianSpec.lean) and [decodes](src/CombinatorialSoundness/SwapSampler/Decode.lean) to the claimed checks. It need not print dense matrices or compute arbitrary projector entries from their descriptions.

## Verify in Lean

With Git and [elan](https://lean-lang.org/install/) installed, run from this directory in a fresh checkout:

```sh
cd src
lake exe cache get
lake --wfail build CombinatorialSoundness
lake env lean --run Verify.lean
```

Lean and Mathlib are pinned to **v4.36.0**. The proof uses only `propext`, `Classical.choice` and `Quot.sound`.

## Where to read the proof

Start with [Theorem 2.4](paper.pdf#page=2). The [proof map](paper.pdf#page=4) connects the construction to the seven appendices. [Figure 3](paper.pdf#page=5) tracks one amplitude through two overlapping tests, and [Lemma 3.2](paper.pdf#page=6) explains how to extract the common witness. The [correspondence table](CORRESPONDENCE.md) identifies the Lean declarations behind each statement.

- [Completeness](src/CombinatorialSoundness/SwapSampler/Host/Completeness.lean): why decoding honest shares preserves superpositions.
- [Symmetry](src/CombinatorialSoundness/SwapSampler/Host/Symmetry.lean) and [witness recovery](src/CombinatorialSoundness/SwapSampler/Host/WitnessRecovery.lean): how exact local swaps give one nonzero vector in the kernel of every accessible input term.
- [Sampling](src/CombinatorialSoundness/SwapSampler/Host/Sampling.lean) and [soundness](src/CombinatorialSoundness/SwapSampler/Host/Soundness.lean): how expander walks bound the terms that can still contribute energy. The [Fourier estimate](src/CombinatorialSoundness/Expanders/AffineSquare/Fourier.lean) is proved inside the library.

## Rebuild the article

The [LaTeX source](paper/main.tex) uses `amsart`, Computer Modern and [editable TikZ figures](paper/figures/). With a full TeX Live installation, run from this directory:

```sh
cd paper
latexmk -pdf -outdir=build main.tex
```

This produces `paper/build/main.pdf` without overwriting [paper.pdf](paper.pdf). The [formalization and disclosure note](paper.pdf#page=12) describes the scope of the Lean proof and the assistance of GPT 6.2 Astra.

## Errata and deviations

Mitali Bafna, Quynh T. Nguyen and Tina Zhang formulated the quantitative target in [Theorem 9.3 of arXiv:2610.04952v1](https://arxiv.org/html/2610.04952v1). This is a separate swap-sampler proof, not a formalization of their fault-tolerant protocol. The construction gives exact completeness even for noncommuting terms and a constant cap without a quantum locally testable code assumption.

[Comparison with BNZ](docs/ERRATA-AND-DEVIATIONS.md): 0 errata asserted, 5 differences in formulation, guarantees and proof method. The [comparison corollary](src/CombinatorialSoundness/BNZBridge.lean) uses the main theorem, not conversely.

## Citation and licenses

Leoveanu-Condrei Claudiu. *Locality-Preserving Quantum Gap Amplification with Combinatorial Soundness*. 2026.
[Formal Physics](https://github.com/leoveanv/formal_physics), `complexity_theory/combinatorial_soundness/`.
See the [article metadata](../../CITATION.cff) and [software citation](src/CITATION.cff).

Article, LaTeX source and figures: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
Lean library and verifier: [GPL-3.0-only](src/LICENSE). See [license scope](../../LICENSE).
