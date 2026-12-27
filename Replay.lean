import Lean.Replay
import Lean.Util.CollectAxioms

/-!
# カーネルによる再検証

GeneralMatching の宣言と、実際に import された二部マッチング側の宣言を
基礎ライブラリだけを読み込んだ環境に投入する。プロジェクトに属する新しい
公理および許可した三公理以外への依存を検出した場合は失敗する。
-/

open Lean

private def subject (m : Name) : Bool :=
  [`GeneralMatching, `WeightedMatching, `Near, `BinaryNear, `BitBound].any (·.isPrefixOf m)

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let full ← importModules #[{module := `GeneralMatching}] {}
  let mut imports : Array Import := #[]
  let mut modules := 0
  let mut localModules := 0
  for m in full.header.moduleNames, data in full.header.moduleData do
    if !subject m then continue
    modules := modules+1
    if (`GeneralMatching).isPrefixOf m then localModules := localModules+1
    for i in data.imports do
      if !subject i.module && !imports.any (·.module == i.module) then
        imports := imports.push {module := i.module}
  let mut checked ← importModules imports {}
  if checked.header.moduleNames.any subject || (checked.toKernelEnv.find? `GM.main).isSome then
    throw <| IO.userError "Base environment already contains a target module."
  let mut names : Array Name := #[]
  let mut done := 0
  for m in full.header.moduleNames, data in full.header.moduleData do
    if !subject m then continue
    let mut constants : Std.HashMap Name ConstantInfo := {}
    for c in data.constants do
      -- Lean が再帰関数のコンパイル用に生成する _unsafe_rec 等はカーネルの対象外。
      if c.isUnsafe || c.isPartial then continue
      if c matches .axiomInfo .. then
        throw <| IO.userError s!"Unexpected axiom {c.name} in {m}"
      if let some prev := checked.toKernelEnv.find? c.name then
        -- 別ファイルで同じ等式補題が自動生成されることがある。
        unless (c matches .thmInfo ..) && (prev matches .thmInfo ..) && c.type == prev.type &&
            c.levelParams == prev.levelParams do
          throw <| IO.userError s!"Conflicting declaration: {c.name}"
        continue
      constants := constants.insert c.name c
      names := names.push c.name
    -- 同じ局所名が別ファイルでも使えるよう、カーネルの環境を次のモジュールに渡す。
    checked ← Environment.replay constants (Environment.ofKernelEnv checked.toKernelEnv)
    for n in constants.keys do
      unless (checked.toKernelEnv.find? n).isSome do throw <| IO.userError s!"Missing declaration: {n}"
    done := done + 1
    if done % 100 == 0 then
      IO.println s!"{done} / {modules} modules replayed"
      (← IO.getStdout).flush
  IO.println s!"Replayed {names.size} declarations from {localModules} local and {modules-localModules} imported matching modules."
  unless (checked.toKernelEnv.find? `GM.main).isSome do throw <| IO.userError "Main theorem not replayed."
  let (_, s) := ((names.forM CollectAxioms.collect).run checked).run {}
  for a in s.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throw <| IO.userError s!"Unexpected axiom: {a}"
  IO.println s!"Kernel replay passed, including GM.main. Axioms: {s.axioms}"
