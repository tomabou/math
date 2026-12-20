import LDMI
import Lean.Util.CollectAxioms

/-! 独立した検査用。主定理の証明はこのファイルに依存しない。 -/
#check LDMI.weighted_ldmi
#print LDMI.commonControl
#print axioms LDMI.weighted_ldmi
#print axioms LDMI.Code.total
#print axioms LDMI.Code.run_eq
#print axioms LDMI.solver
#print axioms LDMI.compute_spec
#print axioms LDMI.program

open Lean
set_option maxHeartbeats 2000000 in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let names ← collectAxioms ``LDMI.weighted_ldmi
  for a in names do
    unless allowed.contains a do
      throwError "許可リスト外の公理 {a}"
  logInfo "主定理が依存する公理はすべて標準の許可リスト内です。"
