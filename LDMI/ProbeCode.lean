import LDMI.ChooseCode

/-! Constant-cost eligibility tests, then two-dimensional selection.
The region mask is built before the table of prospective growth edges. -/
namespace LDMI.Compile
open Prog
variable {K W V : Type} [Field K] [DecidableEq K] [Field W] [LinearOrder W]
  {m : Scale K W} [DecidableEq V] (v : Range m V)

def visited : Test m 0 800
    (fun x : Wood V × Dual V W × V => x.1.visited x.2.1 x.2.2) := by
  let e := arg m (Wood V × Dual V W × V)
  let t := e.fst
  let i := e.snd.snd
  let k := t.own.get v i
  let seen := k.mem v t.seen
  let node := (k.mem v t.roots).or seen
  let self := i.eqI v k
  let inside := i.mem v (e.snd.fst.inside.get v k)
  let test := node.and (seen.choose (self.or inside) self)
  refine (test.fit _ _).congr fun x => ?_
  simp only [Wood.visited,Wood.mem_nodes,Wood.area,Dual.bag]
  split <;> simp

def tight : Prog m 0 650
    (fun x : State V K W × Mat V W × V × V => tightAt x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let e := arg m (State V K W × Mat V W × V × V)
  let r := e.fst
  let i := e.snd.snd.fst
  let j := e.snd.snd.snd
  let edge := (r.matrix.cell v i j).isZero.neg
  let a := r.dual.price
  let price := (a.get v i).plus (a.get v j)
  exact (edge.and (price.eqW (e.snd.fst.cell v i j))).flag.fit _ _

def freeSlot : Prog m 1 300
    (fun x : V × Frame V × Dual V W => v.sweep.fresh x.1 x.2.1 x.2.2) := by
  let Γ := V × Frame V × Dual V W
  let e := arg m (Γ × V)
  let test := (e.snd.mem v e.fst.snd.fst.bank).and (e.snd.mem v e.fst.snd.snd.cuts).neg
  exact (test.select v (arg m Γ).fst).fit _ _

def locate : Prog m 2 1400
    (fun x : State V K W × Site V × V => v.sweep.locate x.1 x.2.1 x.2.2) := by
  let Γ := State V K W × Site V × V
  let z := arg m Γ
  let J := (z.snd.fst.pair z.fst).seq (top v)
  let e := arg m ((Γ × Finset V) × V)
  let y := e.fst.fst.snd.snd
  let inside := (y.eqI v e.snd).or (y.mem v (e.fst.fst.fst.dual.inside.get v e.snd))
  let g := inside.congr (t := fun x => x.1.1.2.2 ∈ x.1.1.1.d.bag x.2)
    (fun _ => by simp only [Dual.mem_bag])
  let found := ((e.snd.mem v e.fst.snd).and g).select v (z.up (Finset V)).snd.snd
  exact (J.put found).fit _ _

variable [Fintype V]

def inlet : Prog m 2 2000
    (fun x : State V K W × Mat V W × Wood V × V × V =>
      v.sweep.inlet x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  let Γ := State V K W × Mat V W × Wood V × V × V
  let z := arg m Γ
  let b := z.snd.snd.snd.fst
  let u := z.snd.snd.fst.guide.get v b
  let e := arg m (Γ × V)
  let t := (e.fst.fst.pair (e.fst.snd.fst.pair (e.fst.snd.snd.snd.snd.pair e.snd))).seq (tight v)
  let mask := t.test.filter v u.keys
  exact ((mask.pair (u.menuLt.pair b)).seq (earliest v)).fit _ _

def contact : Prog m 2 4500
    (fun x : V × Scene V K W => v.sweep.contact x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let Γ := V × Scene V K W
  let e := arg m ((Γ × V) × V)
  let i := e.fst.snd
  let j := e.snd
  let s := e.fst.fst.snd
  let t := s.snd.snd
  let edge := (s.fst.pair (s.snd.fst.pair (i.pair j))).seq (tight v)
  let diff := ((t.own.get v i).eqI v (t.own.get v j)).neg
  let test := (i.mem v t.active).and ((j.mem v t.active).and (diff.and edge.test))
  let p := (test.flag.tab v).tab v
  let z := arg m Γ
  let lt := z.snd.snd.snd.order
  exact ((z.fst.pair (p.pair (lt.pair lt))).seq (hitPair v)).fit _ _

abbrev GrowTest (V K W : Type) := V × Frame V × Site V × Scene V K W

def growth : Prog m 2 7500
    (fun x : GrowTest V K W => v.sweep.growth x.1 x.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.1 x.2.2.2.2.2) := by
  let Γ := GrowTest V K W
  let z := arg m Γ
  let H := (z.snd.snd.fst.pair (z.snd.snd.snd.fst.pair z.snd.fst)).seq (room v)
  let e := arg m (((Γ × Finset V) × V) × V)
  let i := e.fst.snd
  let j := e.snd
  let s := e.fst.fst.fst.snd.snd.snd
  let t := s.snd.snd
  let idle := ((t.pair (s.fst.dual.pair j)).observe (visited v)).neg
  let edge := (s.fst.pair (s.snd.fst.pair (i.pair j))).seq (tight v)
  let test := (i.mem v t.active).and ((j.mem v e.fst.fst.snd).and (idle.and edge.test))
  let p := H.put ((test.flag.tab v).tab v)
  let lt := z.snd.snd.snd.snd.snd.order
  exact ((z.fst.pair (p.pair (lt.pair (fixedOrder v Γ)))).seq (hitPair v)).fit _ _

end LDMI.Compile
