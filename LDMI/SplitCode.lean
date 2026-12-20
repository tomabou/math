import LDMI.CopyCode

/-! Subdivisions carried out in descending inclusion order. A split
finds its unique boundary vertex by a scan of the open-vertex mask.
All operations are also defined on arbitrary data. -/
namespace LDMI.Compile
open Prog
variable {K W V : Type} [Field K] [DecidableEq K] [Field W] [LinearOrder W]
  {m : Scale K W} [DecidableEq V] (v : Range m V) [Fintype V]

abbrev CutArgs (V K W : Type) :=
  Wide V K W × Dual V W × Frame V × (V → V) × Finset V × Finset V × V

def crossing : Prog m 2 4500
    (fun x : CutArgs V K W => x.1.crossing v.sweep x.2.1 x.2.2.1 x.2.2.2.1
      x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2) := by
  let Γ := CutArgs V K W
  let z := arg m Γ
  let d := z.snd.fst
  let f := z.snd.snd.fst
  let c := z.snd.snd.snd.fst
  let rest := z.snd.snd.snd.snd
  let b := rest.snd.snd
  let P := (f.pair (c.pair (rest.fst.pair rest.snd.fst))).seq (wide v)
  let H := (d.pair (f.pair (c.pair b))).seq (wing v)
  let L := ((P.inter v H).pair z.fst.partner).seq (ports v)
  let e := arg m ((Γ × Finset V) × V)
  let find := (e.snd.mem v e.fst.snd).select v (b.up (Finset V))
  exact (L.put find).fit _ _

def divide : Prog m 2 19000 (fun x : CutArgs V K W × V =>
    x.1.1.divide x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2.1
      x.1.2.2.2.2.2.2 x.2) := by
  let Γ := CutArgs V K W × V
  let z := arg m Γ
  let u := z.fst.fst
  let d := z.fst.snd.fst
  let f := z.fst.snd.snd.fst
  let c := z.fst.snd.snd.snd.fst
  let rest := z.fst.snd.snd.snd.snd
  let b := rest.snd.snd
  let x := z.snd
  let y := u.partner.get v x
  let tip := f.mate.get v b
  let B := c.get v b
  let T := c.get v tip
  let P := (f.pair (c.pair (rest.fst.pair rest.snd.fst))).seq (wide v)
  let H := (d.pair (f.pair (c.pair b))).seq (wing v)
  let A := (u.wideA.pair (H.pair (x.pair (y.pair (B.pair T))))).seq (cleave v)
  let newM := (P.pair (H.pair (u.partner.pair (x.pair (B.pair T))))).seq (redirect v)
  let src := (f.pair c).seq (source v)
  let E := V → V
  let a := Prog.last m Γ E
  let X := a.get v (x.up E)
  let Y := a.get v (y.up E)
  let db := ((d.up E).pair (X.pair (b.up E))).seq (distance v)
  let dt := ((d.up E).pair (Y.pair (tip.up E))).seq (distance v)
  let left := ((u.widePrice.get v x).up E).minus db
  let right := ((u.widePrice.get v y).up E).minus dt
  let i := Prog.last m (Γ × E) V
  let old := ((u.widePrice.up E).up V).get v i
  let q := (i.eqI v ((B.up E).up V)).ite (left.up V)
    ((i.eqI v ((T.up E).up V)).ite (right.up V) old)
  let newA := src.put (q.tab v)
  exact (mkWide A newA newM).fit _ _

abbrev Division (V K W : Type) :=
  State V K W × V × Frame V × Finset V × (V → V) × (V → ℕ) × (V → V)

def partStep : Prog m 2 27000
    (fun x : Division V K W × Wide V K W × ℕ =>
      x.1.1.subdivide v.sweep x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2.1
        x.1.2.2.2.2.2.1 x.2.2 x.2.1) := by
  let Γ := Division V K W × Wide V K W × ℕ
  let z := arg m Γ
  let d := z.fst.fst.dual
  let base := z.fst.snd.fst
  let f := z.fst.snd.snd.fst
  let P := z.fst.snd.snd.snd.fst
  let c := z.fst.snd.snd.snd.snd.fst
  let l := z.fst.snd.snd.snd.snd.snd.fst
  let u := z.snd.fst
  let n := z.snd.snd
  let b := (l.pair (base.pair n)).seq (getLabel v)
  let J := ((d.pair (l.pair n.inc)).seq (tail v)).inter v P
  let test := b.mem v ((d.seq (positive v)).inter v P)
  let args := u.pair (d.pair (f.pair (c.pair (P.pair (J.pair b)))))
  let split := args.seq (((arg m (CutArgs V K W)).pair (crossing v)).seq (divide v))
  exact (test.ite split u).fit _ _

def subdivisions : Prog m 3 28000
    (fun x : Division V K W => x.1.subdivisions v.sweep x.2.1 x.2.2.1 x.2.2.2.1
      x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2) := by
  let z := arg m (Division V K W)
  let first := mkWide z.fst.matrix z.fst.dual.price z.snd.snd.snd.snd.snd.snd
  exact (first.down (partStep v) (Fintype.card V) v.card v.wide).fit _ _

end LDMI.Compile
