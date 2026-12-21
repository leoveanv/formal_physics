# From the article to the Lean proof

[Article](paper.pdf) · [Editable source](paper/main.tex)

Start with [Theorem 2.1](paper.pdf#page=2) and
[`SpectralSoundness.general_spectral_amplification`](src/SpectralSoundness/Main.lean#L67).
For the step where a local measurement constrains one common state, read
[Appendix E](paper.pdf#page=28) alongside
[`Physical/Repair/Light.lean`](src/SpectralSoundness/Physical/Repair/Light.lean).

## Reading the result

* **Input.** [`InputHamiltonianSpec`](src/SpectralSoundness/Hamiltonian/InputHamiltonianSpec.lean#L29) has the original count, arities, injective ordered placements and literal words.
  The last natural parameter of this type is $n$. Overlap counts other occurrences.
  [`inputHamiltonian`](src/SpectralSoundness/Hamiltonian/InputHamiltonian.lean#L40) is a **sum**, not an average: divide [`groundEnergy`](src/SpectralSoundness/Hamiltonian/GroundEnergy.lean#L31) by $M$ once.
  In contrast, [`Output.energy`](src/SpectralSoundness/Reduction/Output.lean#L42) uses the weights already in the output.
* **Quantifiers.** Fix $k,\Delta$ before the rational ceiling [`cap`](src/SpectralSoundness/Amplification/Parameters.lean#L62) and
  [`doublingExponent`](src/SpectralSoundness/Amplification/Parameters.lean#L65). Each positive exponent $j$ selects $G=2^j$. A machine precedes the
  language, size, list and lower threshold. On the input [`encodeInput`](src/SpectralSoundness/Reduction/EncodeInput.lean#L44) it yields bits
  with a fixed [`interpret`](src/SpectralSoundness/Generator/Interpret.lean#L37) at these parameters. The spectral inequality is independent
  of the choice of approximation precision. Scalar inputs are handled by [`scalar_guarantees`](src/SpectralSoundness/Reduction/Scalar.lean#L79).
* **Constants.** The field cardinality is $F$ in the article, often $B$ in the
  generic Lean files. Width $W$ is [`dataWidth`](src/SpectralSoundness/Amplification/Parameters.lean#L92), so the dimension bound is $2^W$.
  The [schedule](src/SpectralSoundness/Amplification/Parameters.lean) fixes $C_G$
  as an integer, $s=GC_G$ and $t=1+\chi s$. The arity, width and overlap bounds
  are in the theorem. Check count ([`generated_count_le`](src/SpectralSoundness/Generator/OutputResources.lean#L97)) and the exact list of rational weights
  concern the concrete generated output, not every possible existential witness.
* **States.** A matrix of amplitudes indexes a basis word by row and a reference
  coordinate by column. Mass is the sum of squared moduli. A partial trace in the
  article corresponds to adding expectations over reference columns. [`mass_uniformDecode`](src/SpectralSoundness/Physical/Decode.lean#L96)
  keeps discarded data and the common seed. The proof does not assert that a
  successful postselection has appreciable probability.
* **Assembly.** [`le_amplify_of_repair`](src/SpectralSoundness/Physical/Transfer.lean#L73) accepts a comparison for every sufficiently cheap deletion.
  The two inequalities in the deletion export give [the two-loss estimate (2)](paper.pdf#page=5) by transitivity.
  [`spectral_bound_of_repair`](src/SpectralSoundness/Repetition/Transfer.lean#L37) converts the selected reserve to the capped spectral estimate.
  The common input denominator is preserved when the scalar zeros move to the end.

## Numbered statements and definitions

Each article link goes to the first page of the item. Names in the final column
link to declaration lines, including private helpers when the paper uses an
intermediate bound. An article statement can combine several formal results.

| Article | Meaning and scope | Lean declarations |
| --- | --- | --- |
| [Theorem 2.1](paper.pdf#page=2) · [Proof](paper.pdf#page=32) | One choice of machine, bytes and interpreted ensemble supplies all conclusions. The ceiling is rational, independent of the gain exponent. The concrete program and rational weights are proved witnesses, not restrictions on every possible producer. | [`general_spectral_amplification`](src/SpectralSoundness/Main.lean#L67) · [`general_spectral_amplification`](src/SpectralSoundness/Proofs/Main.lean#L82) · [`compiled_output`](src/SpectralSoundness/Generator/Interpret.lean#L86) · [`generated_resources`](src/SpectralSoundness/Generator/OutputResources.lean#L49) · [`generated_weight`](src/SpectralSoundness/Generator/Weights.lean#L92) |
| [Corollary 2.2](paper.pdf#page=2) | The main result specifies the doubling exponent and the rational window $0\lt b\le c/2$. The order form uses the actual rational threshold, including saturation. | [`promise_double`](src/SpectralSoundness/Amplification/Budget.lean#L130) · [`threshold_order`](src/SpectralSoundness/Amplification/Promise.lean#L64) · [`binaryThreshold_value`](src/SpectralSoundness/Amplification/Endpoint.lean#L53) |
| [Theorem 2.3](paper.pdf#page=2) · [§C.5](paper.pdf#page=24) | Two bounds on the very same generated ensemble, assuming each input occurrence has a declared port. This does not require the projector to be nonzero. | [`positive_packet_amplification`](src/SpectralSoundness/PositiveCompleteness.lean#L36) · [assembly](src/SpectralSoundness/Proofs/PositiveCompleteness.lean#L45) · [`packet_upper`](src/SpectralSoundness/Positive/Upper.lean#L75) |
| [Corollary 2.4](paper.pdf#page=2) | The chosen gain and cutoff precede the YES exponent, size and input. Only the NO threshold must lie below saturation, not the actual energy. | [`fixed_factor_amplification`](src/SpectralSoundness/FixedFactor.lean#L34) · [`exists_factor_schedule`](src/SpectralSoundness/Positive/Window.lean#L44) · [`inverse_power_window`](src/SpectralSoundness/Positive/Window.lean#L71) · [`transfer_window`](src/SpectralSoundness/Positive/Window.lean#L103) |
| [Definition 4.1](paper.pdf#page=7) | The source and site views of the integer slot counts are bijective, and the column sum determines the full local dimension. The label is the high digit of a packet. | [`slotCount_eq`](src/SpectralSoundness/Physical/Input.lean#L40) · [`card_siteSlots`](src/SpectralSoundness/Packets/Layout.lean#L67) · [`packetEquiv_val`](src/SpectralSoundness/Packets/Alphabet.lean#L36) · [`dimension`](src/SpectralSoundness/Physical/Plan.lean#L72) · [`regroupEquiv`](src/SpectralSoundness/Packets/Regroup.lean#L57) |
| [Definition 4.2](paper.pdf#page=8) | A physical occurrence is a tagged vertex or supported unordered pair. Its ordered ports and reject matrix use one or two sites. A loop and vertex keep separate weights. | [`PacketRow`](src/SpectralSoundness/Walk/Prices.lean#L69) · [`rowPrice`](src/SpectralSoundness/Walk/Prices.lean#L73) · [`localCheck`](src/SpectralSoundness/Physical/Checks.lean#L64) · [`packetCheck`](src/SpectralSoundness/Physical/Block.lean#L39) · [`packetOutput`](src/SpectralSoundness/Physical/Block.lean#L46) |
| [Proposition 5.1](paper.pdf#page=9) · [Appendix C](paper.pdf#page=21) | The total weight and incidence statements apply to the unrepeated list. The common encoded state is nonzero and passes every check. The export already includes aligned repetition. | [`sum_walkLaw_rowPrice`](src/SpectralSoundness/Walk/Integration.lean#L53) · [`walkLaw_incident_le`](src/SpectralSoundness/Walk/Integration.lean#L46) · [`isOrthogonalProjector_vertexReject`](src/SpectralSoundness/Physical/Vertex.lean#L86) · [`encoded_ne_zero`](src/SpectralSoundness/Physical/Encoding.lean#L109) · [`encoded_kernel`](src/SpectralSoundness/Physical/Acceptance.lean#L106) · [`packet_completeness`](src/SpectralSoundness/Completeness.lean#L34) |
| [Lemma 6.1](paper.pdf#page=9) · [Appendix A](paper.pdf#page=15) | Regrouping gives the same check in every copy. The proof uses coarse deletion outcomes directly. Fine probes give the same conditional moments on the reserve. Sole-failure symmetry bounds its residual cost. | [`reindex_sampledHamiltonian_repeatedEnsemble`](src/SpectralSoundness/Repetition/Regroup.lean#L138) · [`conditional_reserve_moment`](src/SpectralSoundness/Proofs/Reserve/Coarsening.lean#L144) · [`conditional_rejection`](src/SpectralSoundness/Proofs/Reserve/Coarsening.lean#L161) · [`sum_mass_soleFailure_le`](src/SpectralSoundness/Proofs/Reserve/Sole.lean#L64) · [`common_reserve`](src/SpectralSoundness/Reserve/Common.lean#L35) · [`exists_survivor`](src/SpectralSoundness/Repetition/Survivor.lean#L80) |
| [Lemma 6.2](paper.pdf#page=10) · [Appendix B](paper.pdf#page=17) | The reference affine moves are compared to unit shears and translations before adding edges and loops. For the split average, apply the stationary second moment at every total length. | [`moveEnergy_pair_le`](src/SpectralSoundness/Walk/Displacement.lean#L66) · [`square_gap`](src/SpectralSoundness/Walk/Square.lean#L33) · [`kernel_centered_contraction`](src/SpectralSoundness/Walk/Kernel.lean#L133) · [`stationarySum_sq_le`](src/SpectralSoundness/Walk/Moments.lean#L101) · [`cesaro_variance_le`](src/SpectralSoundness/Walk/Variance.lean#L110) · [`wireDamage_variance_le`](src/SpectralSoundness/Walk/DamageBound.lean#L125) |
| [Lemma 6.3](paper.pdf#page=11) · [Appendix D](paper.pdf#page=25) | The ordered damage mass includes endpoint marking. Only the heavy count needs the deletion cutoff. A first step to a common port supplies a common submeasure; the proof chooses a site independently of the state. | [`walkLaw_damageMass_le`](src/SpectralSoundness/Walk/DamageBound.lean#L117) · [`heavyWires_fraction_le`](src/SpectralSoundness/Walk/DamageBound.lean#L150) · [`one_sub_damage_le_largestComponent_mass`](src/SpectralSoundness/Walk/Components.lean#L220) · [`exists_walk_common_site`](src/SpectralSoundness/Walk/Integration.lean#L114) · [`commonSite_survives`](src/SpectralSoundness/Physical/Sites.lean#L120) |
| [Lemma 6.4](paper.pdf#page=12) · [§D.2](paper.pdf#page=26) | The squared norm of the failed projection is charged to a union of checks. The cost of the same exchange can be reused in a triangle inequality, but a check is counted only once in the union. | [`mass_one_sub_packetAccept_le_of_subprojectors`](src/SpectralSoundness/Packets/Soft.lean#L213) · [`mass_component_le_of_pair_checks`](src/SpectralSoundness/Physical/Symmetry.lean#L222) · [`loss`](src/SpectralSoundness/Physical/Projection.lean#L61) · [`loss_le`](src/SpectralSoundness/Physical/Loss.lean#L44) |
| [Lemma 6.5](paper.pdf#page=12) · [Appendix E](paper.pdf#page=28) | One isometry with recorded branches gives a state of mass one. The exported light-row bound already substitutes Lemma 6.4. For the displayed form, average over the common seed and use the projected cost with the budget in the last helper set to $L_i$ itself. | [`repairedState`](src/SpectralSoundness/Physical/Block.lean#L76) · [`mass_repairedState`](src/SpectralSoundness/Physical/Block.lean#L84) · [`decodeWire_isometry`](src/SpectralSoundness/Physical/DecodeWire.lean#L263) · [`affine_erasure`](src/SpectralSoundness/Packets/Erasure.lean#L36) · [`unavailable_average_le`](src/SpectralSoundness/Physical/Unavailable.lean#L81) · [`logicalCost_repairedState_le_of_light`](src/SpectralSoundness/Physical/Repair/Light.lean#L99) · [`average_le_missing_add`](src/SpectralSoundness/Physical/Repair/Light.lean#L37) · [`decodedRowCost_le_missing_add`](src/SpectralSoundness/Physical/Repair/Light.lean#L66) · [`projected_cost_le`](src/SpectralSoundness/Physical/Target.lean#L77) · [`loss_add_projected_le`](src/SpectralSoundness/Physical/Repair/Light.lean#L51) |
| [Lemma 6.6](paper.pdf#page=13) · [Appendix F](paper.pdf#page=31) | The average uses the original count. Heavy and missing charges use damage; projection and exposed-test charges use the residual weights. The deletion export is a joint-state inequality, not a rowwise minimization. | [`vertexRow_uses_le`](src/SpectralSoundness/Physical/Uses.lean#L64) · [`symmetryRows_uses_le`](src/SpectralSoundness/Physical/Uses.lean#L73) · [`packet_accounting`](src/SpectralSoundness/Packets/Accounting.lean#L95) · [`cost_sum_of_row_bounds`](src/SpectralSoundness/Physical/Sum.lean#L60) · [`packet_deletion`](src/SpectralSoundness/Deletion.lean#L39) |
| [Proposition 7.1](paper.pdf#page=14) · [§G.3](paper.pdf#page=35) | The bit-RAM emits the compact stream. At each active index the integer caches give exactly the charged syntax. The paper uses one common precision guard; Lean gives separate parameter-only guards for the test and reflection. The compiled bit-RAM returns both approximations on each unpadded request. | [`tableCompiler_output`](src/SpectralSoundness/Generator/Correctness.lean#L95) · [`compiled_geometry`](src/SpectralSoundness/Generator/InterpreterCost.lean#L246) · [`indexedRun_cached`](src/SpectralSoundness/Generator/SymbolicWork.lean#L189) · [`local_access`](src/SpectralSoundness/Generator/Access.lean#L69) · [`numerical_access`](src/SpectralSoundness/NumericalAccess.lean#L38) · [`call_trace`](src/SpectralSoundness/Reduction/Work.lean#L186) · [`binaryThreshold_cost`](src/SpectralSoundness/Amplification/Endpoint.lean#L69) · [`packetGuard`](src/SpectralSoundness/Physical/LocalAccuracy.lean#L32) · [`packetReflectionGuard`](src/SpectralSoundness/Physical/Evaluation.lean#L49) |
| [Lemma B.1](paper.pdf#page=17) | The first bound is the intermediate forward sum divided by four; the exported estimate uses the weaker normalized constant $15/16$. The side parameter in the affine estimate is one less than the side length. | [`forward_bound`](src/SpectralSoundness/Expanders/AffineSquare/Fourier.lean#L434) · [`eight_steps`](src/SpectralSoundness/Expanders/AffineSquare/Fourier.lean#L456) · [`hlwAffineExpander`](src/SpectralSoundness/Expanders/AffineSquare/Fourier.lean#L466) |
| [Lemma C.1](paper.pdf#page=22) | A matrix isometry on the field alphabet specializes to the qubit inclusion. The complementary evaluations and the omitted physical shares agree in an entangled state independent of the secret. | [`recovery_shareWord`](src/SpectralSoundness/ShareCode/Recovery.lean#L93) · [`encoder_conjTranspose_mul_self`](src/SpectralSoundness/ShareCode/Isometry.lean#L137) · [`encoder_recoverWord_symm`](src/SpectralSoundness/ShareCode/Isometry.lean#L93) · [`encoder_mul_recoverWord_symm`](src/SpectralSoundness/ShareCode/Isometry.lean#L156) |
| [Lemma E.1](paper.pdf#page=30) | The equality is between rejected squared norms. The formal counting argument permutes fibers of the placement record while transporting spectator coordinates. | [`sortedPayload_permuteCloud`](src/SpectralSoundness/Physical/Exposure/Permutation.lean#L124) · [`successCost_permuteWord`](src/SpectralSoundness/Physical/Exposure/Reference.lean#L130) · [`available_eq_prod_mul_exposed`](src/SpectralSoundness/Physical/Hit.lean#L96) |
| [Lemma E.2](paper.pdf#page=30) | The displayed factorization is expressed in coordinates: the passing subspace contributes zero in each fixed exterior slice. Multiplying by the complementary reject thus leaves the exposed rejected amplitude unchanged. | [`cloudSector_reference`](src/SpectralSoundness/Physical/Matching/Readout.lean#L96) · [`sum_matchedEntry_vertexSlice`](src/SpectralSoundness/Physical/Matching/Kernel.lean#L100) · [`exposed_le_vertex`](src/SpectralSoundness/Physical/Match.lean#L89) · [`projected_cost_le`](src/SpectralSoundness/Physical/Target.lean#L77) |
| [Lemma G.1](paper.pdf#page=33) | The ordered integer keys and weights agree. The paper scans for shared supports directly. Lean also accounts for rebuilding neighborhoods; its work polynomial need not equal the paper’s tape estimate. | [`compile_tables`](src/SpectralSoundness/Generator/Correctness.lean#L76) · [`groundEnergy_canonicalInput`](src/SpectralSoundness/Generator/Canonical.lean#L160) · [`walkTables_slots`](src/SpectralSoundness/Generator/CountTable.lean#L223) · [`priceTable_agrees`](src/SpectralSoundness/Generator/PriceTable.lean#L291) · [`interpreterWork_le`](src/SpectralSoundness/Generator/InterpreterCost.lean#L226) · [`scannedAdjacency`](src/SpectralSoundness/Generator/SupportScan.lean#L227) |
| [Lemma G.2](paper.pdf#page=34) | The scanned order is bounded by the first-port filter. The paper uses a direct node count; the formal schedule instead bounds width and unary nodes separately, then counts all generated nodes. | [`length_factorScan_le`](src/SpectralSoundness/Generator/TemplateScan.lean#L179) · [`scanRecovery_eq`](src/SpectralSoundness/Generator/TemplateScan.lean#L235) · [`eval_colorRun`](src/SpectralSoundness/Generator/TemplateCost.lean#L144) · [`eval_symbolicRun`](src/SpectralSoundness/Generator/SymbolicWork.lean#L210) · [`unaryCount_symbolicRun_le`](src/SpectralSoundness/Generator/SymbolicWork.lean#L230) · [`canonical_symbolicWork_le`](src/SpectralSoundness/Generator/SymbolicWork.lean#L325) |

## Why a logical rejection is charged only once

1. [`mass_encoded`](src/SpectralSoundness/Positive/Mass.lean#L96) and
   [`mass_chargedCopy`](src/SpectralSoundness/Positive/Mass.lean#L104) compare the
   unit trial with the vector obtained by rejecting just one logical occurrence
   on one seed before encoding. The latter has exactly the original row cost.
2. [`activatedReject_mul_encoded_eq_chargedCopy`](src/SpectralSoundness/Positive/Recovery.lean#L69)
   proves an amplitude identity at fixed labels and spectator coordinates. The
   color test preserves these sectors. No sector probability is divided out.
3. [`word_active_unique`](src/SpectralSoundness/Positive/Unique.lean#L73) uses
   the first port. Two sites cannot both hold a majority of its requested packets.
   [`sum_color_mass_le`](src/SpectralSoundness/Positive/Sectors.lean#L136) sums
   the disjoint charges, then [`weighted_encoded_cost`](src/SpectralSoundness/Positive/Prices.lean#L42)
   restores the original occurrence prices, including zero-cost symmetry checks.
4. The article repeats the trial state. Lean first bounds the one-block minimum
   with [`exists_encoded_trial`](src/SpectralSoundness/Positive/Upper.lean#L40),
   then repeats a ground state of that block in
   [`groundEnergy_repeatedEnsemble_le`](src/SpectralSoundness/Positive/Repetition.lean#L88).
   Both arguments give the same upper multiplier.

The original scalar shortcut is not used in Theorem 2.3.
[`promoteScalars`](src/SpectralSoundness/Positive/PromotionLayout.lean#L130)
adds one available wire per row and gives a distinct unary port to each scalar.
[`normalizedEnergy_promoteScalars`](src/SpectralSoundness/Positive/Promotion.lean#L89)
and [`promoted_packet_bounds`](src/SpectralSoundness/Positive/Adapted.lean#L32)
preserve the density and compare the output on the enlarged list.

## Appendix proofs

The [formalization and disclosure note](paper.pdf#page=14) summarizes the three results below.

**§C.6 · Scalar promotion.** [`clocked_scalar_promotion`](src/SpectralSoundness/ClockedPromotion.lean#L36)
starts on the **original** tape. The [row scan](src/SpectralSoundness/Adapter/Rows.lean#L201)
preserves port order and raw literal bits behind the new tag.
The [guarded loop](src/SpectralSoundness/Adapter/Clock.lean#L289) also halts on malformed input.
The unchanged table compiler runs on the exact promoted bits. One polynomial
bounds the two clocks together. [Serial composition](src/SpectralSoundness/Compute/Calls.lean#L55)
also gives a single clocked program. The [tagged reader](src/SpectralSoundness/TaggedReader.lean#L30)
rebuilds the original query without its tag at unchanged precision, or answers
a promoted scalar directly with an exact zero or identity entry.

### Appendix H · From a verifier to both output tapes

[`uniform_hard_source`](src/SpectralSoundness/HardSource.lean#L35) proves the
[Appendix H](paper.pdf#page=37) reduction for $k=6$, $\Delta=42$ and $\sigma=6$.
The source is the [circuit definition of QMA](src/SpectralSoundness/Verifier/Model.lean#L79):
one polynomial-time program prints the verifier with its classical input fixed.
The [gate list](src/SpectralSoundness/Verifier/Alphabet.lean#L28) includes an idle
step with no work operands. No equivalence to another verifier model is assumed.

1. [Reversible majority](src/SpectralSoundness/Verifier/Compression.lean#L134)
   realizes the majority effect of disjoint copies. The [exponential bound](src/SpectralSoundness/Verifier/Exponential.lean#L177)
   and the [dyadic bound](src/SpectralSoundness/MajorityTail.lean#L33) control
   arbitrary joint NO witnesses. On YES one good product witness suffices.
2. [Fresh SWAPs](src/SpectralSoundness/Verifier/RouteClean.lean#L152) preserve
   the clean computation. A work wire meets [at most three gates](src/SpectralSoundness/Verifier/RouteCount.lean#L247).
   The [ordered list](src/SpectralSoundness/History/Layout.lean#L82) has overlap
   at most 42. Its literals come from a fixed finite algebraic catalog with
   a [clocked entry reader](src/SpectralSoundness/History/Reader.lean#L97).
3. [`form_identity`](src/SpectralSoundness/History/Identity.lean#L35) identifies
   the sum of those projectors with the guarded history form. The
   [legal estimate](src/SpectralSoundness/LegalHistory.lean#L35) extends to the
   [full clock space](src/SpectralSoundness/History/Lower.lean#L98).
   The [forward trial](src/SpectralSoundness/History/Upper.lean#L73) gives the other direction.
   With the [chosen repetition count](src/SpectralSoundness/Verifier/Schedule.lean#L107),
   [YES](src/SpectralSoundness/Verifier/Promises.lean#L75) and
   [NO](src/SpectralSoundness/Verifier/Promises.lean#L91) use the same padded
   qubit count $n=8(T+1)$ and divide by the actual number of occurrences.
4. [`compiled_history`](src/SpectralSoundness/Verifier/Compiler.lean#L40)
   constructs the [exact list bytes](src/SpectralSoundness/Verifier/Transcript.lean#L57).
   [`reduce_of_printer`](src/SpectralSoundness/Verifier/Lift.lean#L64) supplies
   both clocked programs on the original instance. Corollary 2.4 then
   applies to that very list. The gain is fixed before the verifier;
   the resulting gap still tends to zero.

### Appendix G · From compact bits to local matrices

[`numerical_access`](src/SpectralSoundness/NumericalAccess.lean#L38) gives
the end-to-end bit bound in Proposition 7.1. The [request](src/SpectralSoundness/Access/Interface.lean#L42)
contains a zero-based index, precision $p$ and the compact description.
Both counters use terminated unary. No original tape or extra length field
is supplied. The bound uses the original explicit length $L$, since a single
count can stand for many omitted scalar zeros.

1. Before choosing a literal language, [static programs](src/SpectralSoundness/Access/Static.lean#L77)
   recover the [ordered supports and integer prices](src/SpectralSoundness/Access/Interface.lean#L47).
   The scalar tags give [both exact matrices](src/SpectralSoundness/Evaluation/Scalar.lean#L45)
   without a reader. An empty response to the active tag is not a matrix.
   The compact producer uses canonical scalar bits. For a different scalar
   presentation, [`scalarBit_correct`](src/SpectralSoundness/Reduction/ScalarAccess.lean#L91)
   assumes a sufficiently accurate approximation.
2. Given a uniform [reader](src/SpectralSoundness/Reduction/LiteralClock.lean#L120)
   for the original positive-arity words, the [query printer](src/SpectralSoundness/Access/Prefetch.lean#L110)
   requests the basis entries in two batches, one per guard. It preserves
   duplicate occurrences. The [consumer](src/SpectralSoundness/Proofs/NumericalAccess.lean#L38)
   sees only the framed responses and the request, not the reader’s code.
3. [Symmetry](src/SpectralSoundness/Access/OrbitProgram.lean#L78) compares whole
   packets using a joint source pattern across the selected sites.
   [Color checks](src/SpectralSoundness/Access/SectorProgram.lean#L125) use
   [computed entries](src/SpectralSoundness/Access/DecisionProgram.lean#L130)
   in [scan order](src/SpectralSoundness/Access/ProductProgram.lean#L73);
   the computation does not use a commutativity assumption for the approximations.
   [Dense output](src/SpectralSoundness/Access/DenseProgram.lean#L88)
   preserves the order and applies repetition and reflection at their own guards.
4. The [compiled protocol](src/SpectralSoundness/Access/Protocol.lean#L96)
   simulates the actual reader. The [clock bound](src/SpectralSoundness/Access/Budget.lean#L104)
   includes the compiler, geometry, printer, reader clocks with multiplicity,
   consumer and combined machine. It is polynomial in $L+p$ for fixed parameters
   and reader. This is a uniform existence theorem, not a practical runtime estimate.

The two matrices each have operator norm error at most $2^{-p}$.
The approximate reject need not be a projector. The two guards are chosen
separately, so the second answer need not equal the exact reflection formula
applied to the first. The [operator norm estimate](src/SpectralSoundness/Reduction/Precision.lean#L165)
also covers [identity spectators](src/SpectralSoundness/Reduction/Reflection.lean#L89).
[`weighted_error`](src/SpectralSoundness/Access/Average.lean#L60) transfers the
reject error to the weighted sum without any factor for the number of terms.
[`endpoint_machine`](src/SpectralSoundness/Access/Endpoint.lean#L29) computes the
[capped threshold](src/SpectralSoundness/Access/Endpoint.lean#L49) on binary fractions.
These are separate consequences, not hypotheses of the access theorem.

The [binary stack](src/SpectralSoundness/StackAccess.lean#L34) also gives an
aggregate schedule bound over all active indices.
[`execute_dense`](src/SpectralSoundness/Evaluation/Program.lean#L28) writes
the exact rational records in row-major order with work at most three times
the recursive charge. This charge and the compiled machine clock are different
bounds. The formalization proves polynomial time without requiring the same
tape simulation or polynomial as the article.

## Explanatory material

The three introductory examples (a padded contradiction, the angle between two
kernel lines and a corrupted three-share word), the decimal size illustration,
the asymptotic restatement of the width and the diagrams are explanatory.
They are not separately exported theorems. In particular the exposed placement
in [Figure 4](paper.pdf#page=6) forces the same choice of roles; arbitrary decoders need not agree off the code.
See [source comparisons](docs/ERRATA-AND-DEVIATIONS.md) for the literature.
The kernel does not certify the text of this map.
