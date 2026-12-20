# Errata and deviations

This is an original reduction, not a transcription of another proof.
An erratum would assert a defect in a cited text. We assert none, including
no claim about editorial misprints. A deviation is a mathematical choice
that changes the comparison, counted once per numbered item. Locations
use the linked versions. No correction to another source is needed for
`general_spectral_amplification`, `packet_deletion` or `packet_completeness`.
Their axioms are `propext`, `Classical.choice` and `Quot.sound`.

| Source | Errata | Deviations |
| --- | ---: | ---: |
| Bafna, Nguyen and Zhang | 0 | 2 |
| Bergamaschi, Metger, Vidick and Zhang | 0 | 1 |
| Aharonov, Arad, Landau and Vazirani | 0 | 1 |
| Cleve, Gottesman and Lo | 0 | 1 |
| Hoory, Linial and Wigderson | 0 | 1 |
| **Total** | **0** | **6** |

## Bafna, Nguyen and Zhang

[Gap Amplification for Local Hamiltonians with Combinatorial Soundness, v1](https://arxiv.org/html/2610.04952v1)

### Errata

None.

### Deviations

1. **Section 9, Assumption 9.1 — input convention.** The noncommuting case uses a
   fixed set of constant-bit projectors. Our
   [`InputHamiltonianSpec`](../src/SpectralSoundness/Hamiltonian/InputHamiltonianSpec.lean)
   uses an explicit uniform occurrence list over a fixed language. Denotation
   suffices for the symbolic result. Efficient numerical interpretation requires
   access to promised input entries. The raw minimum is divided by the original count.
2. **Definition 9.2 and Theorem 9.3 — guarantee.** The target is combinatorial
   soundness with polylogarithmic amplification up to a ceiling, and a small
   completeness error in general (zero for commuting inputs). The constant-ceiling
   clause invokes Assumption 4.2.
   [`general_spectral_amplification`](../src/SpectralSoundness/Main.lean)
   uses minimum energy at both ends, exact completeness and a fixed gain parameter.
   It does not assert their growing gain or their degree and alphabet tradeoff.

## Bergamaschi, Metger, Vidick and Zhang

[Derandomised tensor product gap amplification for quantum Hamiltonians, v1](https://arxiv.org/html/2510.01333v1)

### Errata

None.

### Deviations

1. **Theorem 1.2 and Definitions 1.6, 1.9 — which test is repeated.**
   Their tensor product construction samples a sequence within a commuting
   layer, with locality $2tk$ for their $2t$ copies.
   [`repeatedEnsemble`](../src/SpectralSoundness/Repetition/Regroup.lean)
   repeats one occurrence at unchanged weight on the same sites. Keeping these
   sites fixed increases their dimension.

## Aharonov, Arad, Landau and Vazirani

[The Detectability Lemma and Quantum Gap Amplification, v1](https://arxiv.org/html/0811.3412v1)

### Errata

None.

### Deviations

1. **Section 7, Lemma 7.2 — where the walk runs.** The powered constraint
   estimate assumes an expanding interaction graph. Here
   [`CoSupport.multiplicity`](../src/SpectralSoundness/Walk/Augment.lean)
   builds an auxiliary graph even for disconnected inputs. Its walk distributes
   packets, not a sequence of measured clauses.

## Cleve, Gottesman and Lo

[How to share a quantum secret, v1](https://arxiv.org/html/quant-ph/9901025v1)

### Errata

None.

### Deviations

1. **Proof of Theorem 5 — field.** The paper chooses a prime field. We use a
   binary extension field of the prescribed size. Every binary mask then denotes
   a field element. [`recovery_shareWord`](../src/SpectralSoundness/ShareCode/Recovery.lean)
   uses the coefficient of degree $G-1$ as secret. That coefficient may be zero.

## Hoory, Linial and Wigderson

[Expander graphs and their applications, Bulletin of the AMS 43, 439–561](https://doi.org/10.1090/S0273-0979-06-01126-8)

### Errata

None.

### Deviations

1. **Section 8, Construction 8.1 and Theorem 8.2 — expansion.** They present
   the degree-eight coefficient-two affine graph and a stronger spectral bound.
   [`hlwAffineExpander`](../src/SpectralSoundness/Expanders/AffineSquare/Fourier.lean)
   proves the one-sided normalized bound $15/16$.
   [`square_gap`](../src/SpectralSoundness/Walk/Square.lean)
   compares those moves with unit shears and translations before padding.

## Proof route and scope

Bafna, Nguyen and Zhang formulated the quantitative combinatorial target.
The packet walk and [common reserve](../src/SpectralSoundness/Reserve/Common.lean)
are not their construction. The result is a single spectral step, not a full
upgrade of that target. [Dinur's classical proof](https://doi.org/10.1145/1236457.1236459)
is cited for context only. No external theorem is a standing axiom of this library.

The binary field and interpolation code adapt the author's
[earlier field](../../combinatorial_soundness/src/CombinatorialSoundness/SwapSampler/ShareCode/BinaryField.lean)
and [interpolation](../../combinatorial_soundness/src/CombinatorialSoundness/SwapSampler/ShareCode/Interpolation.lean)
modules. Matrix, arithmetic and Fourier infrastructure also share that provenance.
No spectral conclusion is drawn from the earlier combinatorial theorem.
