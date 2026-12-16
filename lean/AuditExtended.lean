import EdgeStretch
import EdgeWork
import RootWork
import RootPaper

/-! Audit the finite statements that underlie the manuscript. -/

#print axioms Cells.sample
#print axioms Cells.hist_ext
#print axioms Cells.feasible
#print axioms Cells.witness
#print axioms Cells.direct_eq
#print axioms Cells.direct_system
#print axioms Cells.direct_shift
#print axioms Cells.direct_pir
#print axioms Cells.BF.correct
#print axioms Cells.BF.weight_eq
#print axioms Cells.BF.witness

#print axioms ShiftPIR.offsets
#print axioms ShiftPIR.majority_delta
#print axioms ShiftPIR.residual_degree
#print axioms ShiftPIR.shift_identity
#print axioms ShiftPIR.collect_shift
#print axioms ShiftPIR.witness_pir
#print axioms ShiftPIR.pir_private
#print axioms ShiftPIR.query_bits
#print axioms ShiftPIR.answer_bits
#print axioms ShiftPIR.Sparse.unknowns
#print axioms ShiftPIR.Sparse.projection_rows

#print axioms LiftPIR.cover_exists
#print axioms LiftPIR.answer_budget
#print axioms LiftPIR.Scheme.missing_new
#print axioms LiftPIR.Scheme.privacy_test
#print axioms LiftPIR.Scheme.answer_correct
#print axioms LiftPIR.exponent_step
#print axioms LiftPIR.arbitrarily_many
#print axioms LiftPIR.Available.lower
#print axioms LiftPIR.AvailableAt.lower

#print axioms Paper.designs
#print axioms Paper.short
#print axioms Paper.short_at
#print axioms Paper.edge
#print axioms Paper.edge_poly

#print axioms VectorTree.correct
#print axioms VectorTree.wire

#print axioms VectorSecurity.telescope
#print axioms VectorSecurity.scale
#print axioms VectorSecurity.reduction_range
#print axioms VectorSecurity.single_key_bound

#print axioms Edge.split_total
#print axioms Edge.reconstruct
#print axioms Edge.boundary_card
#print axioms Edge.split_translate
#print axioms Edge.ideal
#print axioms Edge.security

#print axioms EdgeWire.parse_send
#print axioms EdgeWire.view_observe

#print axioms EdgeDirect.range
#print axioms EdgeDirect.security

#print axioms EdgeResult.full
#print axioms EdgeResult.privacy
#print axioms EdgeResult.pir_privacy

#print axioms EdgeRetrieve.dpf
#print axioms EdgeRetrieve.pir
#print axioms EdgeRetrieve.key_length
#print axioms EdgeRetrieve.communication

#print axioms RootPaper.wire_roles
#print axioms RootPaper.decode_wire
#print axioms RootPaper.pir_correct_wire
#print axioms RootPaper.sample_size
#print axioms RootPaper.samples_runs
#print axioms RootPaper.count_identical
#print axioms RootPaper.wire_advantage
#print axioms RootPaper.pir_advantage

#print axioms EdgeStretch.enough
#print axioms EdgeStretch.least
#print axioms EdgeStretch.exact_gap
#print axioms EdgeStretch.reduce_range
#print axioms EdgeStretch.test_range
#print axioms EdgeStretch.privacy

#print axioms EdgeWork.run_setup
#print axioms EdgeWork.serialized
#print axioms EdgeWork.dealer_count
#print axioms EdgeWork.local_count
#print axioms EdgeWork.local_bound
#print axioms EdgeWork.dealer_calls
#print axioms EdgeWork.local_calls

#print axioms RootWork.raw_calls
#print axioms RootWork.input_slots
#print axioms RootWork.repair_pairs
#print axioms RootWork.rejected_eq
#print axioms RootWork.repair_eq
#print axioms RootWork.weight_rows
#print axioms RootWork.row_terms
#print axioms RootWork.weight_cells
#print axioms RootWork.full_sweep
#print axioms RootWork.weights_eval
