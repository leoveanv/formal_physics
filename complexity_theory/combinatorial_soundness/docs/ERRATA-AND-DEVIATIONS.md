# Errata and deviations

This record compares the [swap-sampler theorem](../src/CombinatorialSoundness/Main.lean) with the quantitative target of Bafna, Nguyen and Zhang (BNZ). It is not a review of the correctness of their proof. An erratum would assert an error in the paper. A deviation here means a different formulation, bound or proof, counted once per numbered item. Locations refer to [arXiv:2610.04952v1](https://arxiv.org/html/2610.04952v1).

| Source | Errata asserted | Deviations |
| --- | ---: | ---: |
| BNZ, *Gap Amplification for Local Hamiltonians with Combinatorial Soundness* | 0 | 5 |

## BNZ, Theorem 9.3

### Errata

None asserted. No correction to BNZ is used to prove `CombinatorialSoundness.combinatorialSoundness`. Its axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`.

### Deviations

1. **Input presentation (§9, Assumption 9.1).** BNZ use a fixed set of constant-bit projectors for their noncommuting analysis. The [Lean input](../src/CombinatorialSoundness/Hamiltonian/InputHamiltonianSpec.lean) uses a fixed [language](../src/CombinatorialSoundness/Reduction/LocalLiteralLanguage.lean) with polynomial-time recognition and a specified interpretation, without assuming a finite alphabet. There are two scalar literals. Degree counts other terms whose declared supports overlap. The input sum is unweighted; the energy density divides its lowest eigenvalue by the original number of terms.
2. **Uniformity and output (§9, Theorem 9.3).** The printed procedure is quantified after the positive energy parameter. Here one [clocked generator](../src/CombinatorialSoundness/SwapSampler/Generator/Correctness.lean) works for every density. It emits a compact specification, not a list of dense matrices. The [decoder](../src/CombinatorialSoundness/SwapSampler/Decode.lean) gives this specification its mathematical meaning. A runtime for computing arbitrary matrix entries is not part of the conclusion.
3. **Resources (§9, Theorem 9.3, item 1).** BNZ give different upper bounds on degree and log dimension below and above the scale $1/\log n$. The [construction here](../src/CombinatorialSoundness/SwapSampler/Resources.lean) has at most $10n$ sites, term-overlap degree at most $38$ and $\log q=O(\log^2 n)$ in both regimes. These compare upper bounds, not necessary costs.
4. **Completeness and cap (§9, Theorem 9.3, items 2–3 and final clauses).** BNZ state near-perfect completeness in general, exact completeness for commuting inputs and a constant cap under their Assumption 4.2 with good parameters. The [swap-sampler proof](../src/CombinatorialSoundness/SwapSampler/Guarantees.lean) gives exact completeness and cap $1/25344$ without either assumption. The cap truncates a density-dependent lower bound; the bound is on [violated weight](../src/CombinatorialSoundness/Hamiltonian/ViolatedWeight.lean), not expected rejection probability.
5. **Proof route (§§2 and 9).** BNZ use a fault-tolerant distributed protocol and a circuit-to-Hamiltonian construction. The alternative here derives exact permutation symmetry from local checks, extracts [one common witness](../src/CombinatorialSoundness/SwapSampler/Host/WitnessRecovery.lean) and uses [expander sampling](../src/CombinatorialSoundness/SwapSampler/Host/Sampling.lean) to bound how many terms can miss it.

## Scope

[The comparison corollary](../src/CombinatorialSoundness/BNZBridge.lean) derives four branches of a formal quantitative target from the main theorem. It does not formalize BNZ's protocol or establish equivalence between arbitrary input or output encodings. In particular, the appearance of a qLTC interface in that corollary adds no premise to the main theorem. Neither spectral soundness nor a resolution of quantum PCP is claimed.
