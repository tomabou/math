import LDMI.SiteCode

/-! The complete distance matrix is built in cubic time at the start
of a search. For insertion we materialise the vector of offsets once,
before tabulating the two new rows and columns in quadratic time. -/
namespace LDMI.Compile
open Prog
variable {K W V : Type} [Field K] [DecidableEq K] [Field W] [LinearOrder W]
  {m : Scale K W} [DecidableEq V] (v : Range m V) [Fintype V]

def distance : Prog m 1 850
    (fun x : Dual V W × V × V => x.1.distance x.2.1 x.2.2) := by
  let Γ := Dual V W × V × V
  let e := arg m (Γ × V)
  let H := e.fst.fst.inside.get v e.snd
  let key := (e.fst.snd.fst.mem v H).iff (e.fst.snd.snd.mem v H)
  let t := key.ite (nil m _) (e.fst.fst.q.get v e.snd)
  exact (t.sumOn v (arg m Γ).fst.cuts).fit _ _

def distances : Prog m 3 960 (fun d : Dual V W => d.distance) := by
  let e := arg m ((Dual V W × V) × V)
  let cell := (e.fst.fst.pair (e.fst.snd.pair e.snd)).seq (distance v)
  exact ((cell.tab v).tab v).fit _ _

def offset : Prog m 1 800
    (fun x : Dual V W × Finset V × V => x.1.offset x.2.1 x.2.2) := by
  let Γ := Dual V W × Finset V × V
  let e := arg m (Γ × V)
  let H := e.fst.fst.inside.get v e.snd
  let key := (e.fst.snd.snd.mem v H).iff (e.snd.mem v e.fst.snd.fst)
  let t := key.ite (nil m _) (e.fst.fst.q.get v e.snd)
  exact (t.sumOn v (arg m Γ).fst.cuts).fit _ _

def extendCache : Prog m 2 2100
    (fun x : Mat V W × Dual V W × Finset V × V × V =>
      growCache x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  let Γ := Mat V W × Dual V W × Finset V × V × V
  let z := arg m (Γ × V)
  let a := ((z.fst.snd.fst.pair (z.fst.snd.snd.fst.pair z.snd)).seq (offset v)).tab v
  let e := arg m (((Γ × (V → W)) × V) × V)
  let i := e.fst.snd
  let j := e.snd
  let w := e.fst.fst.snd
  let p := e.fst.fst.fst.snd.snd.snd
  let ni := (i.eqI v p.fst).or (i.eqI v p.snd)
  let nj := (j.eqI v p.fst).or (j.eqI v p.snd)
  let old := e.fst.fst.fst.fst.cell v i j
  let body := ni.ite (nj.ite (nil m _) (w.get v j)) (nj.ite (w.get v i) old)
  exact (a.put ((body.tab v).tab v)).fit _ _

def enclose : Prog m 2 5000
    (fun x : Dual V W × Frame V × Finset V × Finset V × V × V =>
      x.1.enclose x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  let Γ := Dual V W × Frame V × Finset V × Finset V × V × V
  let z := arg m Γ
  let e := arg m (Γ × V)
  let d := e.fst.fst
  let t := e.fst.snd
  let P := t.snd.fst
  let U := t.snd.snd.fst
  let b := t.snd.snd.snd.fst
  let x := t.snd.snd.snd.snd
  let tip := t.fst.mate.get v b
  let old := d.inside.get v e.snd
  let upd := (e.snd.mem v P).ite ((old.insert v tip).insert v b) old
  let isB := e.snd.eqI v b
  let rows := (isB.ite (U.insert v tip) upd).tab v
  let q := (isB.ite (nil m _) (d.q.get v e.snd)).tab v
  let price := ((d.pair (P.pair x)).seq (offset v)).minus (d.price.get v x)
  let weights := (isB.ite price ((e.snd.eqI v tip).ite price.opp (d.price.get v e.snd))).tab v
  let cuts := z.fst.cuts.insert v z.snd.snd.snd.snd.fst
  exact (mkDual cuts rows q weights).fit _ _

def wrap : Prog m 2 11000
    (fun x : State V K W × Frame V × Finset V × Finset V × V × V × V =>
      x.1.wrap x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2) := by
  let Γ := State V K W × Frame V × Finset V × Finset V × V × V × V
  let e := arg m Γ
  let r := e.fst
  let f := e.snd.fst
  let P := e.snd.snd.fst
  let U := e.snd.snd.snd.fst
  let rest := e.snd.snd.snd.snd
  let b := rest.fst
  let x := rest.snd.fst
  let g := rest.snd.snd
  let t := f.mate.get v b
  let i := last m Γ V
  let isU := i.mem v (U.up V)
  let A := r.matrix
  let left := (isU.ite ((A.up V).cell v (x.up V) i) (Prog.zero m _)).tab v
  let right := (isU.ite (Prog.zero m _) ((A.up V).cell v (g.up V) i)).tab v
  let ext := (A.pair (b.pair (t.pair (left.pair (right.pair (A.cell v x g)))))).seq (border2 v)
  let B := (ext.pair (b.pair t)).seq (pivot2 v)
  let d := (r.dual.pair (f.pair (P.pair (U.pair (b.pair x))))).seq (enclose v)
  exact (mkState r.F r.S d B).fit _ _

end LDMI.Compile
