import WLMI.Uniformity.Mirror

/-! # Lifting program interfaces with internal data types -/
namespace WLMI.Twin.Derive
open Lean Meta Elab Command Model

def definitionFor (n : Name) (type value : Expr) : MetaM Unit := do
  addDecl (.defnDecl {name := n,levelParams := [],type,value,hints := .abbrev,safety := .safe})

/-- Package the relations for abstract carrier types and the witnesses
for all operations. Specifications impose no pairing hypothesis. -/
def recordFor (name : Name) (others : List Name := []) : MetaM Unit := do
  let env ← getEnv
  let c := getStructureCtor env name
  let fields := getStructureFields env name
  let _ ← forallBoundedTelescope c.type (some c.numParams) fun args tail => do
    zip (others:=others) {} args fun ρ zs => do
      let tx := constApp name args
      let ty := ρ.swap tx
      withLocalDecl (`left) .default tx fun x => withLocalDecl (`parallel_left) .default ty fun y => do
        let binders := zs ++ #[x,y]
        let rel := relName name
        let mt := constApp rel binders
        let _ ← forallTelescope tail fun data _ =>
          zip (allArgs:=true) ρ data fun σ vs => do
            let mut replace := #[]
            let mut byExpr := #[]
            let mut proofs := #[]
            let mut indices := #[]
            for v in data, i in [0:data.size] do
              let pr ← mkProjFn c [] args i x
              replace := replace.push v
              byExpr := byExpr.push pr
              let w := σ.swap v
              if w != v then
                replace := replace.push w
                byExpr := byExpr.push (← mkProjFn c [] (args.map ρ.swap) i y)
              if let some p := σ.hyp? v then
                proofs := proofs.push p
                indices := indices.push i
            let mut claim := mkConst ``True
            let mut pr := mkConst ``True.intro
            for p in proofs.reverse do
              let body ← mkLambdaFVars #[p] claim
              let t ← inferType p
              let u ← getLevel t
              claim := mkApp2 (mkConst ``Exists [u]) t body
              pr := mkApp4 (mkConst ``Exists.intro [u]) t body p pr
            let result := claim.replaceFVars replace byExpr
            definitionFor rel (← mkForallFVars binders (mkSort 0)) (← mkLambdaFVars binders result)
            let ctor := constApp c.name (args ++ data)
            let ctorType := mkApp2 (constApp rel zs) ctor (σ.swap ctor)
            let decls := zs ++ vs
            addDecl (.thmDecl {
              name:= proofName c.name,levelParams := [],
              type := ← mkForallFVars decls ctorType, value := ← mkLambdaFVars decls pr})
            withLocalDeclD `evidence_left mt fun h => do
              let mut goal := result
              let mut prev := h
              for i in indices do
                let a := goal.getAppArgs
                let u := goal.getAppFn.constLevels!
                let field := mkApp3 (mkConst ``Exists.choose u) a[0]! a[1]! prev
                let pf := proofName (name ++ fields[i]!)
                let bs := binders.push h
                let t ← mkForallFVars bs a[0]!
                let v ← mkLambdaFVars bs field
                if ← isProp a[0]! then
                  addDecl (.thmDecl {name:=pf,levelParams:=[],type:=t,value:=v})
                else
                  definitionFor pf t v
                prev := mkApp3 (mkConst ``Exists.choose_spec u) a[0]! a[1]! prev
                goal := a[1]!.beta #[field]
              return mkConst ``True
        return mkConst ``True
  pure ()

elab "mirror_record " n:ident : command => do
  let name ← resolveGlobalConstNoOverload n
  liftTermElabM do recordFor name

elab "mirror_indexed " n:ident " [" args:ident,* "]" : command => do
  let name ← resolveGlobalConstNoOverload n
  liftTermElabM do recordFor name (args.getElems.toList.map (·.getId))

end WLMI.Twin.Derive
