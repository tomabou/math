import LDMI.ArmCode
import LDMI.OrderCode

/-! Compiling the simultaneous path table. The inverse owner array,
both sets of old rows and the full opposite arm are shared outside
the exit loop. Each new cell needs only a constant number of reads. -/
open Finset
namespace LDMI.Compile
open Prog
variable {K W V : Type} [Field K] [DecidableEq K] [Field W] [LinearOrder W]
  {m : Scale K W} [DecidableEq V] (v : Range m V) [Fintype V]

abbrev Paths (V : Type) := V → Finset V
abbrev Pieces (V : Type) := (V → V) × (V → V) × Paths V × Paths V
abbrev SpanArgs (V : Type) := Pieces V × Finset V × V × V × Finset V

def collectRow (x : SpanArgs V) : Finset V :=
  univ.filter fun i =>
    let j := x.1.2.1 (x.1.1 i)
    (j ∈ x.2.1 ∧ ((j ≠ x.2.2.1 ∧ i ∈ x.1.2.2.1 j) ∨
      (j ≠ x.2.2.2.1 ∧ i ∈ x.1.2.2.2 j))) ∨ i ∈ x.2.2.2.2

def spanRow : Prog m 1 1250 (fun x : SpanArgs V => collectRow x) := by
  let e := arg m (SpanArgs V × V)
  let parts := e.fst.fst
  let a := e.fst.snd
  let i := e.snd
  let j := parts.snd.fst.get v (parts.fst.get v i)
  let l := (j.eqI v a.snd.fst).neg.and (i.mem v (parts.snd.snd.fst.get v j))
  let r := (j.eqI v a.snd.snd.fst).neg.and (i.mem v (parts.snd.snd.snd.get v j))
  let bit := ((j.mem v a.fst).and (l.or r)).or (i.mem v a.snd.snd.snd)
  exact (bit.collect v).fit _ _

abbrev LaneArgs (V : Type) := Wood V × Frame V × V × V × V × V × V
abbrev Scratch (V : Type) := Finset V × Finset V × Pieces V

def stages (x : LaneArgs V) : Scratch V :=
  let t := x.1
  let u := x.2.2.2.1
  let y := x.2.2.2.2.1
  let h := x.2.2.2.2.2.1
  let Q := t.branch y u
  (Q,t.run (t.branch u y) h u,t.own,t.atNode v.sweep Q,fun i => t.base (t.own i),t.last)

def prepRows : Prog m 2 13000 (fun x : LaneArgs V => stages v x) := by
  let z := arg m (LaneArgs V)
  let t := z.fst
  let u := z.snd.snd.snd.fst
  let y := z.snd.snd.snd.snd.fst
  let h := z.snd.snd.snd.snd.snd.fst
  let Q := (t.pair (y.pair u)).seq (branch v)
  let P := (t.pair (u.pair y)).seq (branch v)
  let L := (t.pair (P.pair (h.pair u))).seq (runArm v)
  let a := (t.pair Q).seq (atNodes v)
  let q := t.own.pair (a.pair ((t.seq (bases v)).pair (t.seq (lasts v))))
  exact (Q.pair (L.pair q)).fit _ _

def oneRow (x : LaneArgs V) (s : Scratch V) (i : V) : Finset V :=
  let t := x.1
  let tip := x.2.1.mate x.2.2.1
  let y := x.2.2.2.2.1
  let h := x.2.2.2.2.2.1
  let k := x.2.2.2.2.2.2
  let q := s.2.2
  let j := q.2.1 (t.own i)
  if i ∈ t.active then
    insert tip (q.2.2.1 k ∪ collectRow (q,t.upto s.1 j,k,j,q.2.2.2 i))
  else
    t.takeIn (t.own i) i ∪ ({tip} ∪ q.2.2.1 h ∪
      (s.2.1 ∪ collectRow (q,t.fromAt s.1 j,j,y,q.2.2.2 y)))

def rowProgram : Prog m 1 9400
    (fun x : (LaneArgs V × Scratch V) × V => oneRow x.1.1 x.1.2 x.2) := by
  let Γ := (LaneArgs V × Scratch V) × V
  let e := arg m Γ
  let x := e.fst.fst
  let i := e.snd
  let t := x.fst
  let tip := x.snd.fst.mate.get v x.snd.snd.fst
  let y := x.snd.snd.snd.snd.fst
  let h := x.snd.snd.snd.snd.snd.fst
  let k := x.snd.snd.snd.snd.snd.snd
  let s := e.fst.snd
  let q := s.snd.snd
  let owner := t.own.get v i
  let j := q.snd.fst.get v owner
  let base := q.snd.snd.fst
  let final := q.snd.snd.snd
  let b := last m Γ V
  let lt := t.order.up V
  let front := (lt.cell v (j.up V) b).test.neg.filter v s.fst
  let back := (lt.cell v b (j.up V)).test.neg.filter v s.fst
  let L := (q.pair (front.pair (k.pair (j.pair (final.get v i))))).seq (spanRow v)
  let R := (q.pair (back.pair (j.pair (y.pair (final.get v y))))).seq (spanRow v)
  let left := ((base.get v k).union v L).insert v tip
  let start := (t.pair (owner.pair i)).seq (takeIn v)
  let stem := (tip.single v).union v (base.get v h)
  let right := start.union v (stem.union v (s.snd.fst.union v R))
  exact ((i.mem v t.active).ite left right).fit _ _

def laneRows : Prog m 2 23000
    (fun x : LaneArgs V => x.1.laneRows v.sweep x.2.1 x.2.2.1 x.2.2.2.1
      x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2) :=
  ((prepRows v).put ((rowProgram v).tab v)).fit _ _

def table : Prog m 2 68000
    (fun x : LaneArgs V => x.1.table v.sweep x.2.1 x.2.2.1 x.2.2.2.1
      x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2) := by
  let x := arg m (LaneArgs V)
  let t := x.fst
  let a := x.snd.snd.snd
  let u := a.fst
  let y := a.snd.fst
  let h := a.snd.snd.fst
  let k := a.snd.snd.snd
  let owner := t.own.get v h
  let J := (t.pair (y.pair u)).seq (arcBranch v)
  let flip := t.pair (x.snd.fst.pair (x.snd.snd.fst.pair (y.pair (u.pair (k.pair h)))))
  let pre := (t.own.pair (J.pair ((laneRows v).pair (flip.seq (laneRows v)))))
  let e := arg m (((V → V) × Finset V × Paths V × Paths V) × V)
  let rows := e.fst.snd.snd
  let test := (e.fst.fst.get v e.snd).mem v e.fst.snd.fst
  let row := test.ite (rows.fst.get v e.snd) (rows.snd.get v e.snd)
  let masks := pre.seq (row.tab v)
  let allBlocks := (t.pair (u.pair y)).seq (both v)
  let keys := (t.pair (allBlocks.pair owner)).seq (newKeys v)
  let order := (t.pair owner).seq (extended v)
  exact (mkMenu keys order masks).fit _ _

end LDMI.Compile
