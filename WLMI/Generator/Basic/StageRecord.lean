import WLMI.Generator.Basic.StageCommand

/-! # Erased fields of typed algorithm interfaces -/
namespace WLMI.Setup.Derive
open Lean Meta Elab Command Model

def ands (cs : Array Expr) :=
  cs.foldr (fun p q => mkApp2 (mkConst ``And) p q) (mkConst ``True)

def andWitness (hs : Array Expr) : MetaM Expr := do
  let mut q := mkConst ``True.intro
  for h in hs.reverse do
    q := mkApp4 (mkConst ``And.intro) (← inferType h) (← inferType q) h q
  return q

def recordFor (n : Name) (skip : List Name := []) (brief : Bool := false) : MetaM Unit := do
  let env ← getEnv
  let c := getStructureCtor env n
  let fields := getStructureFields env n
  withZone fun ρ => bind ρ {} c.type [] c.numParams fun ρ as => do
    let tx := constApp n as.actual
    let rel := recordOf n
    withLocalDeclD `x (← ρ.localType tx) fun x => do
      let xi := mkApp x ρ.idx
      let bs := #[ρ.zone] ++ as.params ++ #[x]
      let mut cs := #[]
      let mut ns := #[]
      for f in fields, i in [0:fields.size] do
        if skip.contains f then continue
        let pr ← mkProjFn c [] as.actual i xi
        if let some t ← claim? ρ pr then
          cs := cs.push t
          ns := ns.push (i,false)
          if brief && (← inferType pr).isConstOf ``Nat then
            cs := cs.push (← ρ.fact ``Short pr)
            ns := ns.push (i,true)
      let body := ands cs
      addDecl (.defnDecl {
        name := rel,levelParams := [],type := ← mkForallFVars bs (mkSort 0),
        value := ← mkLambdaFVars bs body, hints := .abbrev,safety := .safe})
      let t := as.actual.foldl (fun t a => t.bindingBody!.instantiate1 a) c.type
      bind ρ as t [] fields.size fun σ zs => do
        let hs ← ns.mapM fun (i,s) => do
          let v := zs.actual[c.numParams+i]!
          let some h := (if s then σ.brief? v else σ.known? v) | throwError "no proof for {v}"
          return h
        let y := constApp c.name zs.actual
        zs.finish σ c.name (← claim σ y) (← andWitness hs)
      withLocalDeclD (need c.numParams) (constApp rel bs) fun h => do
        let mut t := body
        let mut w := h
        for (i,s) in ns do
          let b := t.appFn!.appArg!
          let d := t.appArg!
          let pf := mkApp3 (mkConst ``And.left) b d w
          let f := n ++ fields[i]!
          ((as.push x xi).fact h).finish ρ (if s then f ++ `bounded else f) b pf
          w := mkApp3 (mkConst ``And.right) b d w
          t := d

elab "stage_record " n:ident : command => do
  let name ← resolveGlobalConstNoOverload n
  liftTermElabM do recordFor name

elab "stage_brief " n:ident : command => do
  let name ← resolveGlobalConstNoOverload n
  liftTermElabM do recordFor name [] true

elab "stage_fields " n:ident " except " "[" fs:ident,* "]" : command => do
  let name ← resolveGlobalConstNoOverload n
  liftTermElabM do recordFor name (fs.getElems.toList.map (·.getId))

end WLMI.Setup.Derive
