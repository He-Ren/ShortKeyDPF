# Proof and experiment index

Numbering follows [the manuscript](paper/shortkeys.pdf). In the formalization, d counts parties after the first two, n counts address bits, κ counts seed bits, q counts query bits, B counts answer bits, and k is a positive integer controlling the exponent. An occurrence of d local to a combinatorial bound may instead denote a maximum group size. The manuscript calls that maximum D₀.

## Main statements

| Paper | File and declaration | Checked content |
|---|---|---|
| Definition 1 | [Lift](lean/Lift.lean), LiftPIR.Scheme | Queries from one tape, binary linear answer maps, reconstruction on every tape and a permutation for every missing party |
| Theorem 2 | [Short](lean/Short.lean), Paper.short and Paper.short_at | For each d and k a constant is fixed before the database size. The proof supplies its own designs, including the Bellman–Ford witness. |
| Theorem 2, converse | [LiftDomain](lean/LiftDomain.lean), LiftPIR.Available.lower and AvailableAt.lower | The table of all possible replies is injective, including for an arbitrary number of database bits. |
| Definition 3, Theorem 4 | [EdgeResult](lean/EdgeResult.lean), EdgeResult.full, Verified and Guarantees | Encoded DPF, one-call dealer, exact reconstruction and length, the polynomial-cap length inequality and joint privacy for every fixed missing role |
| Theorem 5 | [Final](lean/Final.lean), Verified.exists_scheme and exact_scheme, [Budget](lean/Budget.lean), Budget.key_bound, [RootPaper](lean/RootPaper.lean), RootPaper.wire_advantage | Finite field existence, actual keys, packed common word, reconstruction, length and security with repair |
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
| Lemma 12 | [LiftCover](lean/LiftCover.lean), LiftPIR.cover_exists, [LiftBinomial](lean/LiftBinomial.lean), answer_budget, [LiftFamily](lean/LiftFamily.lean), design_family | Counting proof over sampled tables and an integer binomial bound, with a separate small-address case |
| Lemma 13 | [Lift](lean/Lift.lean), LiftPIR.Scheme.splitServer and privacy_test, [LiftBounds](lean/LiftBounds.lean), exponent_step | Both missing-party cases, virtual columns and the parameter recurrence |
| Lemma 14 | [VectorTree](lean/VectorTree.lean), VectorTree.correct, [VectorSecurity](lean/VectorSecurity.lean), VectorSecurity.single_key, scale and reduction_range | Exact one-sided signed gap, averaging over q+1 test positions and range of the resulting test |
| Corollary 15 | [EdgeStretch](lean/EdgeStretch.lean), EdgeStretch.exact_gap and privacy | Truncated output from R+1 ordinary expansions and the multiplied finite security loss |
| Lemma 16 | [Nested](lean/Nested.lean), NestedDPF.correct and [Tree](lean/Tree.lean), NestedDPF.Tree.nested_correct | The local recursion selects the value at the preceding hidden right root. |
| Lemma 17 | [Fingerprint](lean/Fingerprint.lean), CW.bad_card, bad_scaled and repair_good, [Compressed](lean/Compressed.lean), Compressed.perfect | Polynomial collision bound, deterministic fallback and recovery of every generated common word |
| Lemma 18 | [Hybrid](lean/Hybrid.lean), [Security](lean/Security.lean), CoinsProof.joint_bound and security | Two central tests, four per link, resampling, and an additional loss of 2^(1−κ) after repair |
| Operation counts | [EdgeWork](lean/EdgeWork.lean), run_setup, serialized, dealer_calls and local_calls, [RootWork](lean/RootWork.lean), raw_calls, repair_pairs, weights_eval and full_sweep | Counts for specified direct implementations, including equality to the mathematical evaluations |

## Appendix A · Information-theoretic PIR by direct folding

The main family's logarithmic upload and the supplementary protocol's quasi-polylogarithmic total communication are different guarantees. The main theorem does not depend on these two extra modules.

* [PIRPrivacy](lean/PIRPrivacy.lean) proves full_threshold_privacy and full_threshold_counts for any fixed valid sequence of mask updates, followed by the degree recurrences. In this file Party m has m+1 servers. The query_size and communication_quasipolylog lemmas assume a TableSchedule and numerical bounds on the schedule and support sizes.
* [PIRRow](lean/PIRRow.lean) proves fold_from_words assuming a finite-field encoding and projection, a polynomial translation identity and degree bounds. This covers the local equality even when the packed field element is zero.
* PIRPrivacy.dictionary_correct takes the input representation, local separation identities and support bound as hypotheses. It uses a dictionary of ordered coordinate lists, which gives a coarser communication bound than the canonical support tuples in the text.
* The external row-polynomial theorem, the derivation of the global expression with its degree and schedule invariants, linearity in the database and the exact three-server label count are justified mathematically in the appendix or its references. The Lean components do not constitute an unconditional end-to-end proof for this variant.

## Interpreting the reductions

For Algorithm 1, [EdgeFinal](lean/EdgeFinal.lean) and [EdgePaper](lean/EdgePaper.lean) provide an intermediate bound of 8(m−1)(q+1)δ via two real messages. [EdgeDirect](lean/EdgeDirect.lean) switches the single exposed endpoint to a uniform key, which gives 4(m−1)(q+1)δ. [EdgeResult](lean/EdgeResult.lean) uses this sharper result on actual packets. The direct proof's tests are exactly the ones in EdgeDirect.Bounds. Replacing the long generator by two-child expansion multiplies the loss by 1+⌈B/(κ+2)⌉.

For Algorithm 2, [RootPaper](lean/RootPaper.lean) defines the adversary on lists of transmitted packets, including their order. Its wire_advantage uses CoinsProof.Bounds from [Security](lean/Security.lean). The reduction sees one endpoint at a time and can pass the adversary an unrepaired fingerprint of the common word. The proof bounds the change caused by repair. There is no inverse-fingerprint computation inside the PRG test.

The two [audit](lean/Audit.lean) [modules](lean/AuditExtended.lean) request dependencies of the named results using Lean's print-axioms command. The clean replay compiled 64 modules with warnings treated as errors and checked 277 dependency reports. The observed foundations are propext, Classical.choice and Quot.sound. The count is the number of printed reports, not a count of all lemmas in the project.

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

[The shared tree code](experiments/dpf_triangle.py) supplies primitives used by other programs. The eight tests are counted separately from this helper. The executable examples use scaled parameters, including deliberately forced collisions. They check exact identities and message lengths. They cannot demonstrate asymptotic or computational security.
