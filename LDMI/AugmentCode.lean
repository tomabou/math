import LDMI.SplitCode
import LDMI.PPTCode

/-! The complete augmentation, excluding internal regeneration.
The principal pivot is a counted series of dense two-point pivots.
Relabelling rows and columns uses the precomputed permutation. -/
open Finset
open scoped symmDiff
namespace LDMI.Compile
open Prog
variable {K W V : Type} [Field K] [DecidableEq K] [Field W] [LinearOrder W]
  {m : Scale K W} [DecidableEq V] (v : Range m V)

def reorder : Prog m 2 230
    (fun x : Mat V K × (V → V) => fun i j => x.1 (x.2 i) (x.2 j)) := by
  let e := arg m (((Mat V K × (V → V)) × V) × V)
  let t := e.fst.fst.snd
  let body := e.fst.fst.fst.cell v (t.get v e.fst.snd) (t.get v e.snd)
  exact ((body.tab v).tab v).fit _ _

def changeAt : Prog m 1 360
    (fun x : Finset V × (V → W) × (V → V) => fun i => change x.1 x.2.1 (x.2.2 i)) := by
  let e := arg m ((Finset V × (V → W) × (V → V)) × V)
  let i := e.fst.snd.snd.get v e.snd
  let a := e.fst.snd.fst.get v i
  exact (((i.mem v e.fst.fst).ite a.opp a).tab v).fit _ _

abbrev ShiftInput (V K W : Type) :=
  State V K W × Frame V × (V → V) × Finset V × Wide V K W × Mat V K

def shift : Prog m 2 8600
    (fun x : ShiftInput V K W =>
      x.1.shift x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  let z := arg m (ShiftInput V K W)
  let r := z.fst
  let f := z.snd.fst
  let c := z.snd.snd.fst
  let P := z.snd.snd.snd.fst
  let a := z.snd.snd.snd.snd.fst.widePrice
  let B := z.snd.snd.snd.snd.snd
  let pos := r.dual.seq (positive v)
  let J := pos.inter v P
  let t := (f.pair (c.pair J)).seq (turn v)
  let wideP := (f.pair (c.pair (P.pair J))).seq (wide v)
  let F := r.F.symm v (P.inter v f.real)
  let S := r.S.diff v P
  let old := (r.dual.pair (f.pair pos)).seq (trim v)
  let anew := (wideP.pair (a.pair t)).seq (changeAt v)
  let d := mkDual pos old.inside r.dual.q anew
  let matrix := (B.pair t).seq (reorder v)
  exact (mkState F S d matrix).fit _ _

variable [Fintype V]

def postprocess : Prog m 3 26000
    (fun x : Division V K W × Wide V K W =>
      let r := x.1.1
      let base := x.1.2.1
      let f := x.1.2.2.1
      let P := x.1.2.2.2.1
      let c := x.1.2.2.2.2.1
      let l := x.1.2.2.2.2.2.1
      let B := v.sweep.ppt base x.2.A (f.wide c P (r.d.pos ∩ P))
      (r.shift f c P x.2 B).repair v.sweep base f l) := by
  let z := arg m (Division V K W × Wide V K W)
  let r := z.fst.fst
  let base := z.fst.snd.fst
  let f := z.fst.snd.snd.fst
  let P := z.fst.snd.snd.snd.fst
  let c := z.fst.snd.snd.snd.snd.fst
  let l := z.fst.snd.snd.snd.snd.snd.fst
  let u := z.snd
  let J := (r.dual.seq (positive v)).inter v P
  let wideP := (f.pair (c.pair (P.pair J))).seq (wide v)
  let B := (base.pair (u.wideA.pair wideP)).seq (ppt v)
  let R := (r.pair (f.pair (c.pair (P.pair (u.pair B))))).seq (shift v)
  exact ((base.pair (f.pair (l.pair R))).seq (repair v)).fit _ _

abbrev AugArgs (V K W : Type) := V × Frame V × (V → V) × State V K W × Finset V

def augment : Prog m 3 70000
    (fun x : AugArgs V K W =>
      x.2.2.2.1.augment v.sweep x.1 x.2.1 x.2.2.1 x.2.2.2.2) := by
  let Γ := AugArgs V K W
  let z := arg m Γ
  let P := z.snd.snd.snd.snd
  let R := (z.snd.fst.pair (P.pair z.snd.snd.snd.fst)).seq (prune v)
  let e := arg m (Γ × State V K W)
  let r := e.snd
  let base := e.fst.fst
  let f := e.fst.snd.fst
  let mask := e.fst.snd.snd.snd.snd
  let c := e.fst.snd.snd.fst
  let g := (base.pair (r.matrix.pair mask)).seq (partner v)
  let l := r.dual.seq (order v)
  let prepareSplit := R.put (r.pair (base.pair (f.pair (mask.pair (c.pair (l.pair g))))))
  let finish := (subdivisions v).put (postprocess v)
  exact (prepareSplit.seq finish).fit _ _

end LDMI.Compile
