import Rank2.Compiled
import Lean.Compiler.IR.EmitUtil

/-!
Supplemental compiler diagnostic, independent of the theorem proofs.
Collect definition names mentioned by the compiled bodies (including
partial applications). This checks specific forbidden dependencies.
It does not assign costs or analyse arbitrary higher-order calls.
-/

open Lean in
set_option maxHeartbeats 0 in
run_meta do
  let roots := [`Rank2.Device.Image.program, `Rank2.Complete.Program.run, `Rank2.Resize.dense]
  let forbidden := [`Classical, `sorryAx, `unsafeCast, `Lean.ofReduceBool, `Lean.ofReduceNat,
    `Fintype.equivFin, `Nat.pair, `Rank2.Code.run, `Rank2.Synth, `Rank2.Online.Guard.spec]
  let env ← getEnv
  let mut visit := roots
  let mut seen : NameSet := {}
  let mut externs : NameSet := {}
  let mut missing : NameSet := {}
  let mut fixed : NameSet := {}
  while let name :: more := visit do
    visit := more
    if seen.contains name then continue
    seen := seen.insert name
    if forbidden.any (fun x => x.isPrefixOf name) then
      throwError "Unexpected runtime reference {name}"
    let some d := IR.findEnvDecl env name | do
      missing := missing.insert name
      continue
    if let .extern .. := d then externs := externs.insert name
    let refs := IR.collectUsedDecls env [d]
    if refs.any (fun x =>
        (`Rank2.UniformMM.squareConfig).isPrefixOf x || (`Rank2.UniformMM.thinConfig).isPrefixOf x) then
      fixed := fixed.insert name
    visit := refs.toList ++ visit
  logInfo m!"IR roots {roots}"
  logInfo m!"Visited {seen.toArray.size} names"
  logInfo m!"External declarations {externs.toArray}"
  logInfo m!"References to the absolute square and thin configurations {fixed.toArray}"
  logInfo m!"Unresolved names {missing.toArray}"
  unless missing.isEmpty do
    throwError "Unresolved compiler references"

