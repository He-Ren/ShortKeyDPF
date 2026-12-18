# Proof and experiment index

[Hexagon 2612.03547](https://hexagonmath.org/2612.03547) · [Manuscript PDF](paper/shortkeys.pdf) · [71 Lean 4 modules](https://github.com/He-Ren/ShortKeyDPF/tree/main/lean) · [Replay instructions](README.md)

Numbering follows [Hexagon v1](https://hexagonmath.org/2612.03547v1). In the formalization, d counts parties after the first two, n counts address bits, κ counts seed bits, q counts query bits, B counts answer bits, and k is a positive integer controlling the exponent. An occurrence of d local to a combinatorial bound may instead denote a maximum group size. The manuscript calls that maximum D₀.

## Main statements

| Paper | File and declaration | Checked content |
|---|---|---|
| Definition 1 | [Lift](lean/Lift.lean), LiftPIR.Scheme | Queries from one tape, binary linear answer maps, reconstruction on every tape and a permutation for every missing party |
| Theorem 2 | [Short](lean/Short.lean), Paper.short_two, Paper.short and Paper.short_at | For each d and k a constant is fixed before the database size. The proof supplies its own designs, including the Bellman–Ford witness. |
| Theorem 2, converse | [LiftDomain](lean/LiftDomain.lean), LiftPIR.Available.lower and AvailableAt.lower | The table of all possible replies is injective, including for an arbitrary number of database bits. |
| Definition 3, Theorem 4 | [EdgeResult](lean/EdgeResult.lean), EdgeResult.full, Verified and Guarantees | Encoded DPF, one-call dealer, exact reconstruction and length, the polynomial-cap length inequality and joint privacy for every fixed missing role |
| Theorem 5 | [Final](lean/Final.lean), Verified.exists_scheme and exact_scheme, [Budget](lean/Budget.lean), Budget.key_exact and Budget.key_bound, [RootPaper](lean/RootPaper.lean), RootPaper.wire_advantage | Finite field existence, actual keys, packed common word, reconstruction, length and security with repair |
| Corollary 6, Algorithm 1 | [EdgeRetrieve](lean/EdgeRetrieve.lean), EdgeRetrieve.pir and communication, [EdgeResult](lean/EdgeResult.lean), EdgeResult.pir_privacy | One Boolean reply, total transcript length and privacy with fixed payload |
| Corollary 6, Algorithm 2 | [RootPaper](lean/RootPaper.lean), RootPaper.pir_correct_wire and pir_advantage, [Final](lean/Final.lean), Verified.pir_bits | Local decoding by known role, reconstruction from one-bit answers, privacy and exact transcript length |

## Intermediate claims

| Paper | Entry points | What to inspect |
|---|---|---|
| Lemma 7 | [Parity](lean/Parity.lean), Cells.witness_from and witness, [Owners](lean/Owners.lean), Cells.feasible and hist_ext | Prescribed wins turn into strict comparisons. Equality on all upper sets implies equality of histograms. |
| Lemma 8 | [TieBound](lean/TieBound.lean), ShiftPIR.ranked_bound and offsets | The largest ranked edge admits a cut. |
| Lemma 9 | [Cells](lean/Cells.lean), Cells.split_exists, sum_regions and sample | The rational-cell argument is expressed by a certified list of representatives for all relevant predicates. |
| Equation (8) | [ShiftCone](lean/ShiftCone.lean), Cells.direct_eq and direct_pir, [ShiftBellman](lean/ShiftBellman.lean), Cells.BF.correct, weight_eq and witness | Boolean inversion and finite synchronous relaxation for integral strict constraints. [ShiftSparse](lean/ShiftSparse.lean) bounds the legal table size. |
| Lemma 10 | [ShiftMajority](lean/ShiftMajority.lean), ShiftPIR.majority_delta, [ShiftDelta](lean/ShiftDelta.lean), residual_degree and shift_identity | The statement needed for decoding is equality on all binary inputs, together with explicit coefficient extraction and the residual size bound. |
| Lemma 11 | [ShiftPIR](lean/ShiftPIR.lean), ShiftPIR.pir_correct, pir_private, query_bits and answer_bits | Actual translated queries and shifted coefficients, together with privacy and message cardinalities |
| Lemma 12 | [LiftCover](lean/LiftCover.lean), LiftPIR.Cover.count_witnesses and cover_width, [LiftBinomial](lean/LiftBinomial.lean), choose_bound and answer_budget, [LiftFamily](lean/LiftFamily.lean), design_family | Counting proof over sampled tables and an integer binomial bound, with a separate small-address case |
| Lemma 13 | [Lift](lean/Lift.lean), LiftPIR.Scheme.splitServer and privacy_test, [LiftBounds](lean/LiftBounds.lean), exponent_step | Both missing-party cases, virtual columns and the parameter recurrence |
| Lemma 14 | [VectorTree](lean/VectorTree.lean), VectorTree.correct, [VectorSecurity](lean/VectorSecurity.lean), VectorSecurity.single_key, scale and reduction_range | Exact one-sided signed gap, averaging over q+1 test positions and range of the resulting test |
| Corollary 15 | [EdgeStretch](lean/EdgeStretch.lean), EdgeStretch.exact_gap and privacy | Truncated output from R+1 ordinary expansions and the multiplied finite security loss |
| Lemma 16 | [Nested](lean/Nested.lean), NestedDPF.correct and [Tree](lean/Tree.lean), NestedDPF.Tree.nested_correct | The local recursion selects the value at the preceding hidden right root. |
| Lemma 17 | [Fingerprint](lean/Fingerprint.lean), CW.bad_card, bad_scaled and repair_good, [Compressed](lean/Compressed.lean), Compressed.perfect | Polynomial collision bound, deterministic fallback and recovery of every generated common word |
| Lemma 18 | [Hybrid](lean/Hybrid.lean), [Security](lean/Security.lean), CoinsProof.joint_bound and security | Two central tests, four per link, resampling, and an additional loss of 2^(1−κ) after repair |
| Operation counts | [EdgeWork](lean/EdgeWork.lean), run_setup, serialized, serialized_full, run_fullEndpoint, dealer_calls, local_calls and full_calls, [RootWork](lean/RootWork.lean), raw_calls, repair_pairs, weights_eval and full_sweep | Counts for specified direct implementations, including equality to the mathematical evaluations |

## Section 6 · Comparisons, ranges, sparse functions and bins

The prefix reduction is due to Boyle, Gilboa and Ishai (2015), Lemma 1. Corollary 19 keeps the individual prefix widths, uses a fixed schedule including zero payloads and treats a closed right endpoint without an overflowing increment.

| File | Checked facts | Premises and scope |
|---|---|---|
| [PrefixFSS](lean/PrefixFSS.lean) | prefix_sum, dcf_correct, interval_correct, mpf_correct and bins_correct | High bits are integer quotients by powers of two. At each width the low bit of the high prefix controls the payload. For every input, tape and finite party type, point reconstruction implies vector reconstruction over $\mathbb F_2^\ell$. Bins require strictly ordered cuts and shares that sum to the last value. |
| [FSSWork](lean/FSSWork.lean) | dcf_work, interval_work, mpf_work and bins_work | A list of point requests drives generation and local evaluation. The counts are $n, 2n+1, t, tn$. For a fixed-width injective key encoding and $S=\sum_{i=1}^n L(i)$ the lengths are $S, 2S+L(n), tL(n), tS+\ell$. The last term includes the separate constant. In-memory keys stay typed. |
| [FSSLength](lean/FSSLength.lean) | triangle, pack_length, geometric, cap, edge_bound, available and root_bound | For $n\le rk$ the sum of the answer widths is at most $2Ck(2^r-1)$. The polynomial domain cap gives $nC\kappa$. The theorem available uses EdgeResult.full to choose verified bit instances at all widths. The vector multiplier is an arithmetic parameter. root_bound uses Budget.vector_budget. |
| [FSSHybrid](lean/FSSHybrid.lean) | embed_range, cut, hybrid, coupling, repaired, hybrid_uniform and repaired_uniform | A product of finite independent tapes is measured by rational acceptance probabilities. At a cut the reduction simulates the prefix in the second world and the suffix in the first. The assumed bounds are for these single-component tests. The repaired theorem adds the two sums of bad-event probabilities to the hybrid bound on raw views. |

The code separates functional correctness, encoding length and the probability experiment. The paper supplies the maps from the concrete protocols to these interfaces, the PRG bounds for the vector extensions and the uniform-marginal argument for the bin constant. The generic hybrid proof does not require an efficient sampler for repaired packets. The interpretation of efficient tests uses the paper's algorithm for raw fingerprints.

## Finite cost models

* [PIRWork](lean/PIRWork.lean) counts the padded cover search, parity table and subset butterflies. It tabulates one vector per query, verifies membership and counts the $2^q\le (2^n)^C$ rows and $m2^q$ public cache entries. The same tabulation has $2^n$ rows on full addresses. Per-row arithmetic and the implementation of conditional expectation are outside these index counts.
* The adaptive programs of [EdgeWork](lean/EdgeWork.lean) record $2m(m-1)(q+1)$ long calls for generation and $2(m-1)(2^{q+1}-1)$ for full traversal by one party. [PIRWork.run_spec and batch_calls](lean/PIRWork.lean) implement each long call with exactly $1+\lceil B/(\kappa+2)\rceil$ base calls, reusing the expanded block. They prove equality of the interpreted result as well as the call count.
* [RootCost](lean/RootCost.lean) counts generator calls and Horner multiply-adds for an exhaustive scan, with duplicate records retained. Let $S=2^s$, $Q=2^t$ and $P=2(n+d\kappa)$ in Section 5. The dealer counts are $((S+1)P,(2SQ+1)T)$ and the decoder counts are $(SP,ST)$. The first party then uses $n$ more calls. Each later party uses at most $2^\kappa n+d2^{2\kappa}\kappa$ more calls. The results scan_matches, vector_build and vector_extra cover correct recovery, the reduced support and long-leaf overhead. These are schedules of selected operations, with no claim about all machine instructions.
* [FSSWork](lean/FSSWork.lean) counts point operations independently of the point implementation. [FoldCost](lean/FoldCost.lean) handles the supplementary schedule below.

## Appendix A · Information-theoretic PIR by direct folding

The main family's logarithmic upload and the supplementary protocol's quasi-polylogarithmic total communication are different guarantees. The main theorem does not depend on the supplementary modules.

* [PIRPrivacy](lean/PIRPrivacy.lean) proves full_threshold_privacy and full_threshold_counts for any fixed valid sequence of mask updates, followed by the degree recurrences. In this file Party m has m+1 servers. The query_size and communication_quasipolylog lemmas assume a TableSchedule and numerical bounds on the schedule and support sizes.
* [PIRRow](lean/PIRRow.lean) proves fold_from_words assuming a finite-field encoding and projection, a polynomial translation identity and degree bounds. This covers the local equality even when the packed field element is zero.
* PIRPrivacy.dictionary_correct takes the input representation, local separation identities and support bound as hypotheses. It uses a dictionary of ordered coordinate lists, which gives a coarser communication bound than the canonical support tuples in the text.
* [FoldCost](lean/FoldCost.lean) constructs the ordered pair and mask schedule. Theorems upload_exact, upload_bound, three_widths, answer_length, slots_length and communication count the actual query bits and the smaller tuple dictionary in equation (23). Theorem slots_correct requires an input representation, valid projected identities and a canonical prefix of small supports for every compiled term.
* The external row-polynomial theorem, the derivation of the global expression with its degree and schedule invariants, and linearity in the database are justified mathematically in the appendix or its references. The Lean components do not constitute an unconditional end-to-end proof for this variant.

## Interpreting the reductions

For Algorithm 1, [EdgeFinal](lean/EdgeFinal.lean) and [EdgePaper](lean/EdgePaper.lean) provide an intermediate bound of 8(m−1)(q+1)δ via two real messages. [EdgeDirect](lean/EdgeDirect.lean) switches the single exposed endpoint to a uniform key, which gives 4(m−1)(q+1)δ. [EdgeResult](lean/EdgeResult.lean) uses this sharper result on actual packets. The direct proof's tests are exactly the ones in EdgeDirect.Bounds. Replacing the long generator by two-child expansion multiplies the loss by 1+⌈B/(κ+2)⌉.

For Algorithm 2, [RootPaper](lean/RootPaper.lean) defines the adversary on lists of transmitted packets, including their order. Its wire_advantage uses CoinsProof.Bounds from [Security](lean/Security.lean). The reduction sees one endpoint at a time and can pass the adversary an unrepaired fingerprint of the common word. The proof bounds the change caused by repair. There is no inverse-fingerprint computation inside the PRG test.

The [main audit](lean/Audit.lean), [extended audit](lean/AuditExtended.lean) and the seven additional modules above request dependencies using Lean's print-axioms command. The clean replay compiled 71 modules with warnings treated as errors and checked 349 dependency reports. The observed foundations are propext, Classical.choice and Quot.sound. The count is the number of printed reports, not a count of all lemmas in the project.

## Definition review

The review below follows the definitions behind the theorem names. It is a manual comparison with the manuscript. The separate [replay](reports/lean.txt) checks derivations in those definitions.

### Address, answer and tape types

* [LiftPIR.Scheme](lean/Lift.lean) requires additive database responses, reconstruction for every target, database and tape, and a single permutation coupling all visible queries for each missing party. The server receives its role, database and one query. An address is not an argument to its response.
* [Available and Short](lean/LiftBounds.lean) require nonempty finite tape and answer index types, the actual answer cardinality and an actual scheme. The address and query types are functions into the two-element field. The retained roles give $d+2$ servers. The constant precedes the universal quantifier over the address length.
* [Paper.short_two and Paper.short](lean/Short.lean) construct witnesses using cover_width and Cells.BF.witness. Neither has a design oracle as a premise. The proof of coverage bounds the count of bad pairs by $2^s\binom{n}{g}$. Its integer estimate $\binom{n}{g}\le(8K)^g$ yields $D_0=K(\lceil\log_2 K\rceil+7)$. For $k=4$ the parameters are $K=192$ and $D_0=2880$. Paper.short_at supplies the arbitrary-length PIR statement.

### What the parties and the adversary receive

* [EdgeResult.full](lean/EdgeResult.lean) fixes the PIR witness and codings before quantifying over the generator, secrets, coins and distinguishers. [EdgeRetrieve.gen, eval and game](lean/EdgeRetrieve.lean) use real packets. The local evaluator gets a role, a bit list and the public input. The test sees all roles except the missing one jointly. The theorem covers every finite adversary tape type, including a singleton. Probability statements use nonempty tapes. The combined theorem is for $2^n$ addresses. Padding other domains is explained in the manuscript.
* [EdgeDirect.TreeBounds](lean/EdgeDirect.lean) bounds individual generator gaps at the boundary of the coalition. [VectorSecurity.gap](lean/VectorSecurity.lean) compares a random seed expansion with a uniform block. The factor four is obtained in EdgeDirect.security. It is not postulated as DPF security. The [stretch reduction](lean/EdgeStretch.lean) separately accounts for the number of base calls.
* [RootPaper.packets and wire_advantage](lean/RootPaper.lean) select exactly the visible packets in order. They require a missing role in range, a nonempty list of challenges, positive seed length and the stated field size. Every seed tape is counted with multiplicity and the initial field draw is summed over. [Verified.exists_scheme](lean/Final.lean) supplies a field of the required size. [Compressed.run](lean/Compressed.lean) uses the received seed and the common fingerprint. The decoder does not get the original secret or generation tape.
* [CoinsProof.Bounds](lean/Security.lean) compares explicit functions of a single PRG output with their uniform-block counterparts. The reduction uses the unrepaired evaluation point. The paid repair error is $2^{1-\kappa}$. No assumption bounds the DPF attacker's success directly. The proofs do not assert that any specific generator is secure.

### Costs, extensions and trust boundary

* [EdgeWork](lean/EdgeWork.lean) represents an oracle call by the indexed constructor ask. The run lemmas compare the generated program with the mathematical evaluator. The original count is $2(m-1)2^q(q+1)$. The full-tree program proves $2(m-1)(2^{q+1}-1)$ and equality after parsing. Caching public response vectors is a paper observation.
* [Budget.key_exact](lean/Budget.lean) gives $2n+(4m-1)\kappa+2\lceil\log_2(T+1)\rceil+2$. Budget.vector_budget proves the arithmetic bound after adding the vector correction length. The vector protocol's security proof is in Section 5.4. The executable small cases are tested separately.
* [The declaration audit](tools/audit_all.py) iterates over the compiled module data and traverses dependencies of all 2,993 safe declarations, including 1,617 theorem declarations. The 2,490 unsafe compiler entries are outside the kernel's safe proof language. They include generated specializations of standard operations. Every safe root is checked transitively. No custom axiom or sorryAx occurred. The only observed axioms were propext, Classical.choice and Quot.sound. The source scan in [verify.py](tools/verify.py) also rejects explicit unsafe code, placeholders and native_decide in the project modules.
* This checks the project against the installed Lean kernel and mathlib. The interpretive review cannot exclude every possible modeling error. Appendix A has the hypotheses listed above. Machine runtime, executable sampling, computational hardness and the Python interpreter remain outside the proof.

## What the code does and does not certify

The proofs are finite. They include the parameter quantifiers and reductions used for the stated numerical conclusions. The ordinary complexity-theoretic interpretation still uses mathematical arguments about uniform algorithms, efficient encodings and arithmetic, implementation of conditional expectation, algorithmic cost, polynomial-time tests and negligible functions. The theorem on strict inequalities uses synchronous integer relaxation. The Python code uses in-place relaxation. No executable refinement proof connects Lean to Python. Some Lean definitions use classical choice. No concrete PRG is certified.

## Experimental programs

| Program | Purpose |
|---|---|
| [check_cells.py](experiments/check_cells.py) | Compare strict-constraint feasibility and upper subset inversion with direct enumeration, including non-generic ties |
| [check_owner_pir.py](experiments/check_owner_pir.py) | Independent small assignment, shift and coefficient checks, including an expanded label format |
| [check_vector_dpf.py](experiments/check_vector_dpf.py) | Compact queries, all three visible query-pair distributions and an unpadded edge compiler |
| [check_wire.py](experiments/check_wire.py) | Padded 888-byte party packets, ordinary expansion with stretching, exact bit decoding and one-bit replies |
| [check_tree_hybrid.py](experiments/check_tree_hybrid.py) | Bijections and finite rational hybrid identities |
| [check_nested_seeds.py](experiments/check_nested_seeds.py) | Root recursion, finite-field operations and forced collisions |
| [check_dpf_end_to_end.py](experiments/check_dpf_end_to_end.py) | Exhaustive tiny root tapes, repaired words and retrieval checks |
| [check_pir_row_fold.py](experiments/check_pir_row_fold.py) | Direct folding example, finite row identities and a separate three-server query privacy enumeration |
| [check_extensions.py](experiments/check_extensions.py) | Path and full-tree equality, call counts, repaired vector fingerprints, and nested vector recovery for two through four parties |
| [check_prefix_fss.py](experiments/check_prefix_fss.py) | Three-party reference tables for all 13,640 comparisons and 194,060 closed intervals with address widths one through five and payload widths one and three |

[The shared tree code](experiments/dpf_triangle.py) supplies primitives used by other programs. The ten tests are counted separately from this helper. The executable examples use scaled parameters, including deliberately forced collisions. They check exact identities and message lengths. They cannot demonstrate asymptotic or computational security.
