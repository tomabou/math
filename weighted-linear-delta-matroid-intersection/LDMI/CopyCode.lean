import LDMI.RepairCode

/-! Temporary copies and the matching update. The old-to-new index
maps are tabulated before they are used as address arrays. -/
namespace LDMI.Compile
open Prog
variable {K W V : Type} [Field K] [DecidableEq K] [Field W] [LinearOrder W]
  {m : Scale K W} [DecidableEq V] (v : Range m V)

def wide : Prog m 2 1000
    (fun x : Frame V × (V → V) × Finset V × Finset V => x.1.wide x.2.1 x.2.2.1 x.2.2.2) := by
  let z := arg m (Frame V × (V → V) × Finset V × Finset V)
  let J := (z.fst.pair z.snd.snd.snd).seq (auxiliary v)
  exact (z.snd.snd.fst.union v (J.image v v z.snd.fst)).fit _ _

def source : Prog m 2 1200
    (fun x : Frame V × (V → V) => x.1.source x.2) := by
  let Γ := Frame V × (V → V)
  let f := (arg m Γ).fst
  let slots := (f.pair (f.bank.pair f.req)).seq (live v)
  let e := arg m ((Γ × Finset V) × V)
  let i := e.snd
  let body := (i.mem v e.fst.snd).ite i (e.fst.fst.snd.get v i)
  exact (slots.put (body.tab v)).fit _ _

def turn : Prog m 2 900
    (fun x : Frame V × (V → V) × Finset V => x.1.turn x.2.1 x.2.2) := by
  let Γ := Frame V × (V → V) × Finset V
  let z := arg m Γ
  let slots := (z.fst.pair z.snd.snd).seq (auxiliary v)
  let e := arg m ((Γ × Finset V) × V)
  let i := e.snd
  let ci := e.fst.fst.snd.fst.get v i
  let H := e.fst.snd
  let body := ((i.mem v H).or (ci.mem v H)).ite ci i
  exact (slots.put (body.tab v)).fit _ _

def transposePair : Prog m 1 900
    (fun x : (V → V) × V × V => transposed (link x.2.1 x.2.2 id) x.1) := by
  let Γ := (V → V) × V × V
  let e := arg m (Γ × V)
  let i := e.snd
  let x := e.fst.snd.fst
  let y := e.fst.snd.snd
  let si := (i.eqI v x).ite y ((i.eqI v y).ite x i)
  let j := e.fst.fst.get v si
  let sj := (j.eqI v x).ite y ((j.eqI v y).ite x j)
  exact (sj.tab v).fit _ _

def joinMaps : Prog m 1 230
    (fun x : Finset V × (V → V) × (V → V) => LDMI.join x.1 x.2.1 x.2.2) := by
  let e := arg m ((Finset V × (V → V) × (V → V)) × V)
  let i := e.snd
  let h := i.mem v e.fst.fst
  exact ((h.ite (e.fst.snd.fst.get v i) (e.fst.snd.snd.get v i)).tab v).fit _ _

def redirect : Prog m 1 3050
    (fun x : Finset V × Finset V × (V → V) × V × V × V =>
      LDMI.redirect x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  let z := arg m (Finset V × Finset V × (V → V) × V × V × V)
  let g := z.snd.snd.fst
  let x := z.snd.snd.snd.fst
  let b := z.snd.snd.snd.snd.fst
  let t := z.snd.snd.snd.snd.snd
  let H := (z.fst.inter v z.snd.fst).insert v t
  let left := (g.pair ((g.get v x).pair t)).seq (transposePair v)
  let right := (g.pair (x.pair b)).seq (transposePair v)
  exact ((H.pair (left.pair right)).seq (joinMaps v)).fit _ _

def ports : Prog m 1 290 (fun x : Finset V × (V → V) => LDMI.ports x.1 x.2) := by
  let Γ := Finset V × (V → V)
  let e := arg m (Γ × V)
  let i := e.snd
  let j := e.fst.snd.get v i
  let flag := (j.eqI v i).or (j.mem v e.fst.fst).neg
  exact (flag.filter v (arg m Γ).fst).fit _ _

def cleave : Prog m 2 2600
    (fun x : Mat V K × Finset V × V × V × V × V =>
      LDMI.cleave x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  let Γ := Mat V K × Finset V × V × V × V × V
  let z := arg m Γ
  let e := arg m (Γ × V)
  let i := e.snd
  let x := e.fst.snd.snd.fst
  let y := e.fst.snd.snd.snd.fst
  let A := e.fst.fst
  let p := i.mem v e.fst.snd.fst
  let l := (p.ite (Prog.zero m _) (A.cell v x i)).tab v
  let r := (p.ite (A.cell v y i) (Prog.zero m _)).tab v
  let pair := z.snd.snd.snd.snd
  let a := z.fst.pair (pair.fst.pair (pair.snd.pair (l.pair (r.pair (Prog.zero m _)))))
  exact (a.seq (border2 v)).fit _ _

variable [Fintype V]

def wing : Prog m 2 1600
    (fun x : Dual V W × Frame V × (V → V) × V => x.1.wing x.2.1 x.2.2.1 x.2.2.2) := by
  let Γ := Dual V W × Frame V × (V → V) × V
  let z := arg m Γ
  let src := (z.snd.fst.pair z.snd.snd.fst).seq (source v)
  let e := arg m ((Γ × (V → V)) × V)
  let x := e.fst.fst
  let H := x.fst.inside.get v x.snd.snd.snd
  let row := (e.fst.snd.get v e.snd).mem v H
  exact (src.put (row.collect v)).fit _ _

end LDMI.Compile
