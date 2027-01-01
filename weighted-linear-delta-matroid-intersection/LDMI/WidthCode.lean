import LDMI.ProbeCode

/-! Minimum step length. A missing candidate is an option tag.
Recomputing a slack from its cuts costs one scan, and this is
only done at the end of a search. -/
namespace LDMI.Compile
open Prog
variable {K W V : Type} [Field K] [DecidableEq K] [Field W] [LinearOrder W]
  {m : Scale K W} [DecidableEq V] (v : Range m V)

def lower (m : Scale K W) : Prog m 0 180
    (fun x : Option W × Option W => lowerOpt x.1 x.2) := by
  let Γ := Option W × Option W
  let z := arg m Γ
  let y := arg m (Γ × W)
  let e := arg m ((Γ × W) × W)
  let cmp := (e.fst.snd.leW e.snd).ite e.fst.fst.fst e.fst.fst.snd
  let p := z.fst.splitOpt z.snd (y.fst.snd.splitOpt y.fst.fst cmp)
  refine (p.fit _ _).congr (fun x => ?_)
  rcases x with ⟨_|x,_|y⟩ <;> rfl

def minimum : Prog m 1 300 (fun x : V → Option W => v.sweep.minimum x) := by
  let Γ := V → Option W
  let e := arg m (Γ × Option W × V)
  let step := (e.snd.fst.pair (e.fst.get v e.snd.snd)).seq (lower m)
  exact ((no m Γ W).scan step v (SpaceOf.weight m).opt).fit _ _

def parentWidth : Prog m 0 90 (fun x : Site V × Dual V W => parentLimit x.1 x.2) := by
  let Γ := Site V × Dual V W
  let e := arg m (Γ × V)
  let u := (e.fst.snd.q.get v e.snd).yes
  exact ((arg m Γ).fst.splitSite (no m Γ W) u).fit _ _

variable [Fintype V]

abbrev Measures (V K W : Type) := State V K W × Wood V × Finset V

def options (x : Measures V K W) (i j : V) :=
  let t := x.2.1
  let r := x.1
  lowerOpt
    (if i ∈ t.active ∧ j ∈ x.2.2 ∧ ¬t.visited r.d j ∧ r.A i j ≠ 0 then
      some (r.d.slack i j) else none)
    (if i ∈ t.active ∧ j ∈ t.active ∧ t.own i ≠ t.own j ∧ r.A i j ≠ 0 then
      some (r.d.slack i j / 2) else none)

def optionTable : Prog m 3 6000 (fun x : Measures V K W => options x) := by
  let Γ := Measures V K W
  let e := arg m ((Γ × V) × V)
  let i := e.fst.snd
  let j := e.snd
  let r := e.fst.fst.fst
  let d := r.dual
  let t := e.fst.fst.snd.fst
  let dist := (d.pair (i.pair j)).seq (distance v)
  let cost := ((d.price.get v i).plus (d.price.get v j)).minus dist
  let idle := ((t.pair (d.pair j)).observe (visited v)).neg
  let edge := (r.matrix.cell v i j).isZero.neg
  let x := i.mem v t.active
  let different := ((t.own.get v i).eqI v (t.own.get v j)).neg
  let one := x.and ((j.mem v e.fst.fst.snd.snd).and (idle.and edge))
  let two := x.and ((j.mem v t.active).and (different.and edge))
  let na := no m ((Γ × V) × V) W
  let p := (one.ite cost.yes na).pair (two.ite cost.half.yes na)
  exact (((p.seq (lower m)).tab v).tab v).fit _ _

def rowWidths : Prog m 2 1300
    (fun x : Measures V K W × Mat V (Option W) => fun i =>
      lowerOpt (if i ∈ x.1.2.1.rev then some (x.1.1.d.q i) else none) (v.sweep.minimum (x.2 i))) := by
  let e := arg m ((Measures V K W × Mat V (Option W)) × V)
  let i := e.snd
  let x := e.fst.fst
  let rev := (i.mem v x.snd.fst.rev).ite (x.fst.dual.q.get v i).yes (no m _ W)
  let best := (e.fst.snd.get v i).seq (minimum v)
  exact (((rev.pair best).seq (lower m)).tab v).fit _ _

def width : Prog m 3 11000
    (fun x : Frame V × Site V × State V K W × Wood V =>
      v.sweep.width x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let z := arg m (Frame V × Site V × State V K W × Wood V)
  let s := z.snd.fst
  let r := z.snd.snd.fst
  let t := z.snd.snd.snd
  let H := (s.pair (r.pair z.fst)).seq (room v)
  let measures := r.pair (t.pair H)
  let rows := measures.seq ((optionTable v).put (rowWidths v))
  let parent := (s.pair r.dual).seq (parentWidth v)
  exact ((parent.pair (rows.seq (minimum v))).seq (lower m)).fit _ _

def move : Prog m 1 2300
    (fun x : State V K W × Site V × Wood V × W =>
      x.1.move x.2.1 x.2.2.1 x.2.2.2) := by
  let Γ := State V K W × Site V × Wood V × W
  let r := (arg m Γ).fst
  let e := arg m (Γ × V)
  let t := e.fst.snd.snd.fst
  let d := e.fst.fst.dual
  let δ := e.fst.snd.snd.snd
  let i := e.snd
  let zero := nil m (Γ × V)
  let sign := (i.mem v t.seen).ite ((i.mem v t.rev).ite δ.opp δ) zero
  let da := sign.minus ((i.mem v t.roots).ite δ zero)
  let dq := sign.minus ((e.fst.snd.fst.isInner v i).ite δ zero)
  let price := ((d.price.get v i).plus da).tab v
  let q := ((d.q.get v i).plus dq).tab v
  exact (mkState r.F r.S (mkDual r.dual.cuts r.dual.inside q price) r.matrix).fit _ _

end LDMI.Compile
