import NR53.OperationAudit
import NR53.ReadReserve

/-! Independent checks on the evaluation cost of auxiliary scalar
expressions and of a change in the initial per-cell read charge. -/

#print axioms NR53.Chip.realized
#print axioms NR53.Chip.metered_entry
#print axioms NR53.Paced.gross
#print axioms NR53.Flow.reserve_change
