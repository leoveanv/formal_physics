# Locality-Preserving Quantum Gap Amplification with Spectral Soundness

**Leoveanu-Condrei Claudiu** · [Formal Physics](../../README.md) · Complexity theory · Paper II

[Article (PDF)](paper.pdf) · [LaTeX](paper/main.tex) · [Paper to Lean](CORRESPONDENCE.md) · [Combinatorial companion](../combinatorial_soundness/README.md) · [Research atlas](../atlas.html)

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

## Positive YES energy

For input rows with nonempty declared supports, the same output obeys
$v\le Uu$ with $U=tF^2/2$. Here $F$ is the field size and $t$ the number
of repeated blocks. For each row and seed, two sites cannot both hold
a majority of the same requested packets. This limits the cost of the
honest encoding even when no witness passes every input test.

Fix any factor $R\gt 1$. Choose a power of two $G$ with $cG\ge R+1$.
For every integer $\sigma\gt 3$ and all sufficiently large $n$, the input
promise $a=n^{-\sigma}$ versus $b=n^{-3}$ becomes $A=Ua$ versus $B=cGb$.
Since $Ua\le b$ and $Gb\le1$, we have $B-A\ge R(b-a)$.

[Appendix H](paper.pdf#page=37) gives a QMA-hard family with $\sigma=6$,
locality at most six and overlap at most 42. The [Lean reduction](src/SpectralSoundness/HardSource.lean#L35)
starts from a [uniform circuit verifier](src/SpectralSoundness/Verifier/Model.lean#L79).
It produces both the explicit input list and its compact amplification from
the same classical instance. The two thresholds use the qubit count of that
list, including its padding.

## What grows

There are at most $4n$ sites. Write $J=\Delta+2$, let $d$ be the least power of two
at least $2(8+(k-1)(\Delta+1))$, and put $F=Gd^G$. The concrete output has at most
$4n(J+F^2)$ occurrences and overlap at most $2(J+F^2)$. The number of qubits per
site is [explicit](src/SpectralSoundness/Amplification/Parameters.lean) and independent
of $n$ at fixed parameters. It is extremely large. A site is not a qubit.

A scalar identity among many scalar zeros can trigger the original weight-one
identity output. To use the positive-YES estimate, first give every scalar a
[private port](src/SpectralSoundness/Positive/PromotionLayout.lean#L130).
The site bound then becomes $4(n+M)$. The [preprocessor](src/SpectralSoundness/ClockedPromotion.lean#L36)
reads the original tape. One polynomial in its length pays for both promotion
and the ordinary compiler on the promoted list. A [tagged reader](src/SpectralSoundness/TaggedReader.lean#L30)
handles the new literals without changing the precision requested of the old reader.

The output need not be a valid new input. This one step does not give a
constant gap from inverse-polynomial gaps, cover arbitrary binary-weighted
inputs or resolve the quantum PCP conjecture.

## How to read the proof

[Theorem 2.1 and Corollary 2.2](paper.pdf#page=2) give the guarantee and doubling regime.
[Theorem 2.3 and Corollary 2.4](paper.pdf#page=2) handle small positive YES thresholds.
The [proof map](paper.pdf#page=4) connects the construction to the eight appendices.
[Section 3.1](paper.pdf#page=5) explains the separation
$u\le A_0\delta/G+C_G\varepsilon$.
[Figure 4](paper.pdf#page=6) shows why the local and global decoders must see the
same shares. The [correspondence table](CORRESPONDENCE.md) links each numbered
definition and result to Lean.

* [Main theorem](src/SpectralSoundness/Main.lean#L67) and [assembly](src/SpectralSoundness/Proofs/Main.lean).
  The machine is chosen before the input and witness.
* [Exact completeness](src/SpectralSoundness/Completeness.lean#L34).
  Coherent placement of whole packets gives a common zero.
* [Two-sided comparison](src/SpectralSoundness/PositiveCompleteness.lean#L36)
  and [fixed-factor promise](src/SpectralSoundness/FixedFactor.lean#L34).
  The gain and size cutoff are chosen before the input or the YES exponent.
* [Deletion](src/SpectralSoundness/Deletion.lean#L39).
  One normalized decoded state is charged to deleted weight divided by $G$
  and surviving energy at its original weights.
* [Common reserve](src/SpectralSoundness/Reserve/Common.lean#L35).
  Repeat the same occurrence across copies without increasing its support.
* [Local access](src/SpectralSoundness/NumericalAccess.lean#L38).
  The compact bits determine the ordered supports and exact rational weights.
  Given a uniform [input reader](src/SpectralSoundness/Reduction/LiteralClock.lean#L120),
  one clocked bit-RAM takes those bits, a check index and a precision $p$.
  It returns the local reject matrix and its reflection, each to operator norm
  error at most $2^{-p}$. The time bound is polynomial in the **original explicit
  input length** plus $p$; the request need not supply that length.
  [Scalar exits](src/SpectralSoundness/Evaluation/Scalar.lean#L84) are exact
  and need no reader.

## Verify in Lean

With Git and [elan](https://lean-lang.org/install/) installed, run from this directory in a fresh checkout:

```sh
cd src
lake exe cache get
lake --wfail build SpectralSoundness
lake env lean --run Verify.lean
```

Lean and Mathlib are pinned to **v4.36.0**. The [verifier](src/Verify.lean)
checks the library inventory, audits the axioms of every declaration and replays
all 450 submodules in Lean’s kernel. The only permitted axioms are `propext`,
`Classical.choice` and `Quot.sound`. The earlier multi-kernel checks described
in the [collection](../../README.md) predate the appendix proofs.

## Rebuild the article

The [LaTeX source](paper/main.tex) uses `amsart`, Computer Modern and
[editable TikZ figures](paper/figures/). With a full TeX Live installation, run from this directory:

```sh
cd paper
latexmk -pdf -outdir=build main.tex
```

This produces `paper/build/main.pdf` without overwriting [paper.pdf](paper.pdf).
The [formalization and disclosure note](paper.pdf#page=14) identifies the results
checked in Lean and describes the assistance of GPT 6.3 Astra. The [correspondence
table](CORRESPONDENCE.md) links those results to their proofs, including §§C.6, G and H.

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
