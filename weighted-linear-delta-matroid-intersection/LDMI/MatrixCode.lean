import LDMI.Memory

/-! Dense algebra programs. A pivot, a shear or the addition of two
rows and columns each tabulates every cell from scalar reads. -/
namespace LDMI.Compile
open Prog
variable {K W V : Type} [Field K] [DecidableEq K] [Field W] [LinearOrder W]
  {m : Scale K W} [DecidableEq V] (v : Range m V)

def pivot2 : Prog m 2 1400 (fun x : Mat V K × V × V => pivot x.1 x.2.1 x.2.2) := by
  let Γ := Mat V K × V × V
  let e := arg m ((Γ × V) × V)
  let A := e.fst.fst.fst
  let b := e.fst.fst.snd.fst
  let r := e.fst.fst.snd.snd
  let i := e.fst.snd
  let j := e.snd
  let zero := Prog.zero m ((Γ × V) × V)
  let one := Prog.one m ((Γ × V) × V)
  let ri := (A.cell v i r).add ((i.eqI v r).ite one zero)
  let bi := (A.cell v i b).add ((i.eqI v b).ite one zero)
  let rj := (A.cell v j r).add ((j.eqI v r).ite one zero)
  let bj := (A.cell v j b).add ((j.eqI v b).ite one zero)
  let diff := (ri.mul bj).sub (bi.mul rj)
  let body := (A.cell v i j).add (diff.mul (A.cell v b r).inv)
  exact ((body.tab v).tab v).fit _ _

def shearAll : Prog m 2 800
    (fun x : Mat V K × V × (V → K) => shear x.1 x.2.1 x.2.2) := by
  let e := arg m (((Mat V K × V × (V → K)) × V) × V)
  let A := e.fst.fst.fst
  let y := e.fst.fst.snd.fst
  let c := e.fst.fst.snd.snd
  let i := e.fst.snd
  let j := e.snd
  let body := ((A.cell v i j).add ((c.get v i).mul (A.cell v y j))).add
    ((c.get v j).mul (A.cell v i y))
  exact ((body.tab v).tab v).fit _ _

def border2 : Prog m 2 1800
    (fun x : Mat V K × V × V × (V → K) × (V → K) × K =>
      border x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  let Γ := Mat V K × V × V × (V → K) × (V → K) × K
  let e := arg m ((Γ × V) × V)
  let A := e.fst.fst.fst
  let y := e.fst.fst.snd
  let b := y.fst
  let t := y.snd.fst
  let l := y.snd.snd.fst
  let r := y.snd.snd.snd.fst
  let c := y.snd.snd.snd.snd
  let i := e.fst.snd
  let j := e.snd
  let old := (j.eqI v b).ite (l.get v i).neg ((j.eqI v t).ite (r.get v i).neg (A.cell v i j))
  let rows := (i.eqI v b).ite ((j.eqI v t).ite c (l.get v j))
    ((i.eqI v t).ite ((j.eqI v b).ite c.neg (r.get v j)) old)
  let body := (i.eqI v j).ite (Prog.zero m _) rows
  exact ((body.tab v).tab v).fit _ _

def graft : Prog m 2 1800 (fun x : State V K W × V × V => x.1.graft x.2.1 x.2.2) := by
  let Γ := State V K W × V × V
  let e := arg m (Γ × V)
  let b := e.fst.snd.fst
  let x := e.fst.snd.snd
  let A := e.fst.fst.matrix
  let test := e.snd.mem v (e.fst.fst.dual.inside.get v b)
  let c := (test.ite ((A.cell v x e.snd).neg.div (A.cell v x b)) (Prog.zero m _)).tab v
  let r := arg m Γ
  let newA := (r.fst.matrix.pair (r.snd.fst.pair c)).seq (shearAll v)
  exact (mkState r.fst.F r.fst.S r.fst.dual newA).fit _ _

end LDMI.Compile
