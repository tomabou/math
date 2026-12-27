import WLMI.ThreadBits.PreparedSource

/-!
# Direct references to nonlinear instructions and their main builders

This source index includes references in proofs. It makes no inference
about reachability during execution or the sizes of the operands.
-/
open Lean
private def watched : List Name := [
  ``WLMI.Weave.Ready.mul, ``WLMI.Weave.Ready.inv, ``WLMI.Setup.Prim.mul,
  ``WLMI.Model.Atom.kmul, ``WLMI.Model.Atom.kinv, ``WLMI.Model.Atom.nmul, ``WLMI.Model.Atom.rtimes, ``WLMI.Model.Atom.rinv,
  ``WLMI.Model.Build.kmul, ``WLMI.Model.Build.kdiv, ``WLMI.Model.Build.rt, ``WLMI.Model.Build.rd,
  ``WLMI.Design.Power.mulC,
  ``WLMI.Design.Op.mul, ``WLMI.Design.Op.times, ``WLMI.Design.Op.recip, ``WLMI.Design.Op.kmul, ``WLMI.Design.Op.kinv,
  ``WLMI.Design.NatG.mul,
  ``WLMI.Design.RlG.mul, ``WLMI.Design.Small.inv,
  ``WLMI.Design.KG.mul, ``WLMI.Design.KG.inv,
  ``WLMI.Design.Auditor.NatG.mul,
  ``WLMI.Design.Auditor.KG.mul,
  ``WLMI.Twin.Instruction.kmul, ``WLMI.Twin.Instruction.kinv, ``WLMI.Twin.Instruction.nmul, ``WLMI.Twin.Instruction.rtimes, ``WLMI.Twin.Instruction.rinv]

set_option maxHeartbeats 24000000 in
run_cmd do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := [``WLMI.Setup.prepared_sourced]
  while let x :: xs := todo do
    todo := xs
    if seen.contains x then continue
    seen := seen.insert x
    let c ← getConstInfo x
    let refs := c.getUsedConstantsAsSet
    let sig := watched.filter fun y => refs.contains y
    if !sig.isEmpty then
      let some idx := env.getModuleIdxFor? x | continue
      let mod := env.header.modules[idx.toNat]!.module
      let pos := (← findDeclarationRanges? x).map (·.range.pos.line)
      let labels := String.intercalate "," (sig.map Name.toString)
      logInfo m!"SITE {mod}|{pos.getD 0}|{x}|{labels}"
    for y in refs do
      let some i := env.getModuleIdxFor? y | continue
      let m := env.header.modules[i.toNat]!.module
      if (`WLMI).isPrefixOf m then todo := y :: todo
  logInfo m!"Scanned {seen.toList.length} declarations."
