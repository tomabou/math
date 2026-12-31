import NR53.Main
import Lean.Util.FoldConsts

/-!
Follow references in the compiled terms of the main theorem and its dependencies.
Only declarations in the three bundled libraries are traversed. This is a diagnostic
consumer, outside the import graph of the theorem. NR53_PATHS=1 also prints one
shortest chain as predecessor pointers, for the offline index.
The integer table check concerns the identities of the direct references.
The two prose columns are explanatory notes, not formal statements.
-/
open Lean

namespace ProofTrace

def root := `NR53.weighted_linear_matroid_parity

def bundled (m : Name) : Bool :=
  [`NR53, `UMP, `OAI].any (·.isPrefixOf m)

def refs (c : ConstantInfo) : NameSet := Id.run do
  let mut used := c.getUsedConstantsAsSet
  if let .recInfo r := c then
    for rule in r.rules do
      used := used.insert rule.ctor
      for k in rule.rhs.getUsedConstants do used := used.insert k
  return used

def checkpoints := #[
  `NR53.weighted_parity_execution, `NR53.weighted_parity_layout,
  `NR53.Flow.Returns, `NR53.Flow.run, `NR53.Code.metered, `NR53.Flow.Audited,
  `NR53.Flow.audit_run, `NR53.Paired.data_matrix, `NR53.Paired.input_correct, `NR53.Free,
  `NR53.Paired.charged_arrange, `NR53.Flow.materialize_run,
  `NR53.square_product, `NR53.thin_product, `NR53.Elim.paid_eliminate,
  `NR53.Refine.paid, `NR53.Refine.bounded, `NR53.Postorder.Split.Pages.Compressed.paid_end,
  `NR53.SparseKeys.paid_step, `NR53.paid_truncated,
  `NR53.Wedge.Spin.Deferred.Ledger.Archived.restore,
  `NR53.Wedge.Spin.Deferred.Ledger.Masks.RestoreRun.paid,
  `NR53.Branched.Rescan.Outer.MiddleRun.Quiet.solved,
  `NR53.Branched.Rescan.Outer.fee_bound, `NR53.Phase.bound_count,
  `NR53.Flow.publication_within, `NR53.Paired.within_insert]

-- These primitives and their fixed-cost wrappers are checked by name.
def arithmetic := #[
  `NR53.Code.times, `NR53.Code.quot, `NR53.Code.rem, `NR53.Code.scale,
  `NR53.Code.half, `NR53.Code.clip, `NR53.Code.halveLoop,
  `NR53.Fixed.times, `NR53.Fixed.quot, `NR53.Fixed.rem, `NR53.Fixed.scale,
  `NR53.Fixed.half, `NR53.Fixed.clip]

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let paths := (← IO.getEnv "NR53_PATHS") == some "1"
  let mut mods : Std.HashMap Name Name := {}
  for m in env.header.moduleNames, md in env.header.moduleData do
    if m == `NR53.RefCode || m == `NR53.Worked then
      throwError "unexpected import of {m}"
    unless bundled m do continue
    for c in md.constants do
      if let some i := env.getModuleIdxFor? c.name then
        if env.header.moduleNames[i.toNat]! == m then mods := mods.insert c.name m
  unless mods.contains root do throwError "missing root theorem"
  let mut queue := #[root]
  let mut seen : Std.HashMap Name (Name × Nat) := {}
  seen := seen.insert root (root, 0)
  let mut edges : Std.HashSet String := {}
  for i in [:mods.size] do
    if i ≥ queue.size then break
    let n := queue[i]!
    let some c := env.checked.get.find? n | throwError "missing {n}"
    let (_,depth) := seen[n]!
    for k in (refs c).toArray.qsort Name.lt do
      if arithmetic.contains k then
        edges := edges.insert s!"{k}\t{n}\t{mods[n]!}"
      if seen.contains k || !mods.contains k then continue
      seen := seen.insert k (n,depth+1)
      queue := queue.push k
  IO.println s!"Root {root}"
  IO.println "NR53.RefCode and NR53.Worked absent from the imports"
  for lib in #[`NR53,`UMP,`OAI] do
    let total := queue.foldl (fun i k => if lib.isPrefixOf mods[k]! then i+1 else i) 0
    IO.println s!"{lib} reachable declarations {total}"
  for n in checkpoints do
    let some (_,d) := seen[n]? | throwError "not reached: {n}"
    IO.println s!"distance {d} | {n}"
  let table ← IO.FS.readFile "docs/IntegerUses.tsv"
  let total := edges.size
  for row in ((table.trimAscii.toString.splitOn "\n").drop 1) do
    let [op, decl, modName, category, notes] := row.trimAscii.toString.splitOn "\t"
      | throwError "malformed integer reference row: {row}"
    let entry := s!"{op}\t{decl}\t{modName}"
    unless edges.contains entry && !category.isEmpty && !notes.isEmpty do
      throwError "invalid or duplicated integer reference: {entry}"
    edges := edges.erase entry
  unless edges.isEmpty do throwError "unlisted integer references: {edges.toList.take 5}"
  IO.println s!"Integer references matched {total}"
  if paths then
    for n in queue do
      let (p,d) := seen[n]!
      IO.println s!"PATH\t{d}\t{n}\t{p}\t{mods[n]!}"

end ProofTrace
