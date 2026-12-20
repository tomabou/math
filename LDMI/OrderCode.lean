import LDMI.MenuCode

/-! The order of the new exits is stored one bit per ordered pair.
No order on arrays is used as an instruction. -/
namespace LDMI.Compile
open Prog
variable {K W V : Type} [Field K] [DecidableEq K] [Field W] [LinearOrder W]
  {m : Scale K W} [DecidableEq V] (v : Range m V)

def append : Prog m 2 550
    (fun x : Finset V × Mat V Bool × Mat V Bool => appendOrder x.1 x.2.1 x.2.2) := by
  let e := arg m (((Finset V × Mat V Bool × Mat V Bool) × V) × V)
  let i := e.fst.snd
  let j := e.snd
  let a := e.fst.fst
  let left := i.mem v a.fst
  let right := j.mem v a.fst
  let old := right.ite (a.snd.fst.cell v i j) (lit m _ true)
  let new := right.ite (lit m _ false) (a.snd.snd.cell v i j)
  exact (((left.ite old new).tab v).tab v).fit _ _

def phaseOf : Prog m 0 650 (fun x : Wood V × V => x.1.phaseOf x.2) := by
  let z := arg m (Wood V × V)
  let i := z.snd
  let k := z.fst.own.get v i
  let x := z.fst.ent.get v k
  let p := (z.fst.pair (k.pair (i.pair x))).seq (inputLt v)
  let zero := izero m (Wood V × V)
  exact ((i.eqI v x).ite zero.inc (p.cond zero zero.inc.inc)).fit _ _

def inOrder : Prog m 2 6200
    (fun x : Wood V × V => x.1.inletOrder x.2) := by
  let Γ := Wood V × V
  let z := arg m ((Γ × V) × V)
  let t := z.fst.fst.fst
  let a := z.fst.fst.snd
  let i := z.fst.snd
  let j := z.snd
  let ki := t.own.get v i
  let kj := t.own.get v j
  let pi := t.par.get v ki
  let pj := t.par.get v kj
  let rankI := (t.pair i).seq (phaseOf v)
  let rankJ := (t.pair j).seq (phaseOf v)
  let zero := izero m ((Γ × V) × V)
  let armI := (ki.eqI v a).ite zero zero.inc
  let armJ := (kj.eqI v a).ite zero zero.inc
  let fallback := (t.pair (ki.pair (i.pair j))).seq (inputLt v)
  let samePhase := (armI.eqN armJ).ite fallback (armI.ltN armJ).flag
  let sameParent := (rankI.eqN rankJ).ite samePhase (rankI.ltN rankJ).flag
  let bit := (pi.eqI v pj).ite sameParent (t.order.cell v pj pi)
  exact ((bit.tab v).tab v).fit _ _

def extended : Prog m 2 7000
    (fun x : Wood V × V => x.1.extended x.2) := by
  let t := (arg m (Wood V × V)).fst
  exact ((t.active.pair (t.order.pair (inOrder v))).seq (append v)).fit _ _

def attach : Prog m 2 3500
    (fun x : Extension V × Wood V × Dual V W => x.1.apply x.2.1 x.2.2) := by
  let Γ := Extension V × Wood V × Dual V W
  let z := arg m Γ
  let e := z.fst
  let t := z.snd.fst
  let b := e.bud
  let lost := e.lost
  let guide := t.guide.update v b e.menu
  let seen := (t.seen.diff v lost).insert v b
  let rest := t.rev.diff v lost
  let rev := e.backward.cond (rest.insert v b) rest
  let par := t.par.update v b e.parent
  let ent := t.ent.update v b e.entry
  let i := last m Γ V
  let bag := (z.snd.snd.inside.get v b).insert v b
  let owner := ((i.mem v (bag.up V)).ite (b.up V) ((t.own.up V).get v i)).tab v
  let row := e.backward.cond (b.single v) e.menu.keys
  let active := t.active.union v row
  let p := mkWood guide t.roots seen rev par ent owner active e.newLt
  refine (p.fit _ _).congr fun x => ?_
  simp only [Extension.apply,Extension.output]
  split <;> rfl

def sprout : Prog m 2 1900
    (fun x : Wood V × Frame V × V × V × V =>
      x.1.sprout x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  let Γ := Wood V × Frame V × V × V × V
  let z := arg m Γ
  let t := z.fst
  let b := z.snd.snd.fst
  let rest := z.snd.snd.snd
  let q := (z.snd.fst.pair (b.pair rest.snd)).seq (seed v)
  let lt := (t.active.pair (t.order.pair (falseTable v Γ))).seq (append v)
  exact (mkExtension (Prog.empty v Γ) b (lit m _ false) rest.fst b q lt).fit _ _

def awake : Prog m 2 1300
    (fun x : Wood V × V × V × V × Bool =>
      x.1.awake x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  let Γ := Wood V × V × V × V × Bool
  let z := arg m Γ
  let t := z.fst
  let b := z.snd.fst
  let g := z.snd.snd.snd.fst
  let rev := z.snd.snd.snd.snd
  let q := t.guide.get v b
  let after := rev.cond (falseTable v Γ) q.menuLt
  let lt := (t.active.pair (t.order.pair after)).seq (append v)
  exact (mkExtension (Prog.empty v Γ) b rev z.snd.snd.fst g q lt).fit _ _

end LDMI.Compile
