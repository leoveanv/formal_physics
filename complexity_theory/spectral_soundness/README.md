# Locality-Preserving Quantum Gap Amplification with Spectral Soundness

**Leoveanu-Condrei Claudiu** · [Formal Physics](../../README.md) · Complexity theory · Paper II

[Article (PDF)](paper.pdf) · [LaTeX](paper/main.tex) · [Paper to Lean](CORRESPONDENCE.md) · [Combinatorial companion](../combinatorial_soundness/README.md)

A corrupted word can give two different qubits when read from two different sets of
shares. The packet walk does not assume these answers agree. It arranges that a local
test sometimes reads exactly the shares chosen by a single decoder. The probability
of this event determines how many copies must be stored at each site.

## The result

Fix a locality bound $k\ge2$ and an overlap bound $\Delta$. The input is a nonempty
explicit uniform list of $M$ orthogonal reject projectors on $n\ge3$ qubits.
Each occurrence has at most $k$ distinct ordered ports and meets at most $\Delta$
other occurrences. Repetitions, scalar terms, idle qubits and noncommutation are allowed.

There is a rational $c=c(k,\Delta)\gt 0$ chosen **before** the gain. For every fixed
power of two $G\ge2$, a deterministic polynomial-time producer gives a compact
description of a weighted ensemble of orthogonal projectors on at most two sites
per check. For

$$
u=\frac{\lambda_{\min}(\sum_i h_i)}{M},\qquad
v=\lambda_{\min}(K),\qquad K=\sum_r w_r P_r^{[t]},
$$

the same output satisfies

$$
u=0\ \Longrightarrow\ v=0,\qquad v\ge c\min(Gu,1).
$$

Here $P_r^{[t]}$ rejects if any of the $t$ copies fails check $r$. The weights
are positive rationals summing to one, including the auxiliary checks.
The minimum is over the entire physical space. It is not the excitation gap or a
count of checks rejected with nonzero probability.

Choose $G\ge2/c$ once. A promise of zero versus $b$ with $0\lt b\le c/2$ becomes zero
versus $c\min(Gb,1)\ge2b$. The actual input energy may be much larger than $b$.

## What grows

There are at most $4n$ sites. Write $J=\Delta+2$, let $d$ be the least power of two
at least $2(8+(k-1)(\Delta+1))$, and put $F=Gd^G$. The concrete output has at most
$4n(J+F^2)$ occurrences and overlap at most $2(J+F^2)$. The number of qubits per
site is [explicit](src/SpectralSoundness/Amplification/Parameters.lean) and independent
of $n$ at fixed parameters. It is extremely large. A site is not a qubit.

The theorem is one step. The output need not be a valid new input. It does not give
a constant gap from inverse-polynomial gaps, positive YES thresholds, arbitrary
binary-weighted inputs or a proof of the quantum PCP conjecture.

## How to read the proof

[Theorem 2.1 and Corollary 2.2](paper.pdf#page=2) give the guarantee and doubling regime.
The [proof map](paper.pdf#page=4) connects the construction to the seven appendices.
[Section 3.1](paper.pdf#page=5) explains the separation
$u\le A_0\delta/G+C_G\varepsilon$.
[Figure 4](paper.pdf#page=6) shows why the local and global decoders must see the
same shares. The [correspondence table](CORRESPONDENCE.md) links each numbered
definition and result to Lean.

* [Main theorem](src/SpectralSoundness/Main.lean#L67) and [assembly](src/SpectralSoundness/Proofs/Main.lean).
  The machine is chosen before the input and witness.
* [Exact completeness](src/SpectralSoundness/Completeness.lean#L34).
  Coherent placement of whole packets gives a common zero.
* [Deletion](src/SpectralSoundness/Deletion.lean#L39).
  One normalized decoded state is charged to deleted weight divided by $G$
  and surviving energy at its original weights.
* [Common reserve](src/SpectralSoundness/Reserve/Common.lean#L35).
  Repeat the same occurrence across copies without increasing its support.
* [Local access](src/SpectralSoundness/Generator/Access.lean#L69).
  Exact checks refer to input words. Scalar words are bits. Numerical access to
  positive-arity literals needs a uniform [input reader](src/SpectralSoundness/Reduction/LiteralClock.lean).
  Work is polynomial in the **original explicit input length** and the precision.
  The clocked producer and separate construction and evaluation bounds are not
  a single compiled numerical interpreter.

## Verify in Lean

With Git and [elan](https://lean-lang.org/install/) installed, run from this directory in a fresh checkout:

```sh
cd src
lake exe cache get
lake --wfail build SpectralSoundness
lake env lean --run Verify.lean
```

Lean and Mathlib are pinned to **v4.36.0**. The proof uses only `propext`, `Classical.choice` and `Quot.sound`.

## Rebuild the article

The [LaTeX source](paper/main.tex) uses `amsart`, Computer Modern and
[editable TikZ figures](paper/figures/). With a full TeX Live installation, run from this directory:

```sh
cd paper
latexmk -pdf -outdir=build main.tex
```

This produces `paper/build/main.pdf` without overwriting [paper.pdf](paper.pdf).
The [formalization and disclosure note](paper.pdf#page=14) describes the scope of the
Lean proof and the assistance of GPT 6.3 Astra.

## Errata and deviations

The [comparison record](docs/ERRATA-AND-DEVIATIONS.md) asserts **no errata**.
It counts two deviations from Bafna, Nguyen and Zhang and one each from
Bergamaschi et al., Aharonov et al., Cleve et al. and Hoory et al.

* The packet walk compares ground energies, not violated weight. Its gain is
  fixed, rather than growing with the number of input qubits.
* Repetition applies one physical check across copies. The walk determines
  where the packets go, not which sequence of checks to perform.

## Citation and licenses

Leoveanu-Condrei Claudiu. *Locality-Preserving Quantum Gap Amplification with Spectral Soundness*. 2026.
[Formal Physics](https://github.com/leoveanv/formal_physics), `complexity_theory/spectral_soundness/`.
See the [article metadata](../../CITATION.cff) and [software citation](src/CITATION.cff).

Article, LaTeX source and figures: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
Lean library and verifier: [GPL-3.0-only](src/LICENSE). See [license scope](../../LICENSE).
