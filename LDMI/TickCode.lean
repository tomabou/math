import LDMI.LaneCode

/-! A whole growing iteration. Both the candidate table and the
selected structural modification have quadratic work and workspace. -/
namespace LDMI.Compile
open Prog
variable {K W V : Type} [Field K] [DecidableEq K] [Field W] [LinearOrder W]
  {m : Scale K W} [DecidableEq V] (v : Range m V) [Fintype V]

abbrev EdgeArgs (V K W : Type) := GrowTest V K W × V × V

def collide : Prog m 2 220000
    (fun x : EdgeArgs V K W => v.sweep.collide x.1.1 x.1.2.1 x.1.2.2.1
      x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2 x.2.1 x.2.2) := by
  let Γ := EdgeArgs V K W
  let e := arg m Γ
  let base := e.fst.fst
  let f := e.fst.snd.fst
  let z := e.fst.snd.snd.fst
  let s := e.fst.snd.snd.snd
  let r := s.fst
  let t := s.snd.snd
  let u := e.snd.fst
  let y := e.snd.snd
  let h := (t.pair (u.pair y)).seq (leader v)
  let k := (t.pair (y.pair u)).seq (leader v)
  let a := t.own.get v h
  let b := (base.pair (f.pair r.dual)).seq (freeSlot v)
  let J := (t.pair (u.pair y)).seq (both v)
  let targets := u.pair (y.pair (h.pair k))
  let q := (t.pair (f.pair (b.pair targets))).seq (table v)
  let U := (r.dual.pair J).seq (group v)
  let P := (z.pair r).seq (sky v)
  let root := t.par.get v a
  let g := t.ent.get v a
  let R := (r.pair (f.pair (P.pair (U.pair (b.pair (root.pair g)))))).seq (wrap v)
  let ext := mkExtension J b (lit m Γ false) root b q ((t.pair a).seq (extended v))
  let ρ := (s.snd.fst.pair (r.dual.pair (P.pair (b.pair (f.mate.get v b))))).seq (extendCache v)
  let A := State V K W
  let r' := Prog.last m Γ A
  let T := ((ext.up A).pair ((t.up A).pair r'.dual)).seq (attach v)
  let left := (R.put (r'.pair ((ρ.up A).pair T))).left (Option (Finset V))
  let right := ((t.pair targets).seq (bridge v)).yes.right (Scene V K W)
  exact ((a.mem v t.seen).ite left right).fit _ _

def grow : Prog m 2 65000
    (fun x : EdgeArgs V K W => v.sweep.grow x.1.1 x.1.2.1 x.1.2.2.1
      x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2 x.2.1 x.2.2) := by
  let Γ := EdgeArgs V K W
  let e := arg m Γ
  let base := e.fst.fst
  let f := e.fst.snd.fst
  let z := e.fst.snd.snd.fst
  let s := e.fst.snd.snd.snd
  let r := s.fst
  let t := s.snd.snd
  let ρ := s.snd.fst
  let x := e.snd.fst
  let y := e.snd.snd
  let test := y.mem v ((z.pair (r.pair f)).seq (bare v))
  let b := (base.pair (f.pair r.dual)).seq (freeSlot v)
  let P := (z.pair r).seq (sky v)
  let U := ((f.mate.get v y).single v).insert v y
  let R := (r.pair (f.pair (P.pair (U.pair (b.pair (x.pair y)))))).seq (wrap v)
  let cache := (ρ.pair (r.dual.pair (P.pair (b.pair (f.mate.get v b))))).seq (extendCache v)
  let ext := (t.pair (f.pair (b.pair (x.pair y)))).seq (sprout v)
  let A := State V K W
  let r' := Prog.last m Γ A
  let T := ((ext.up A).pair ((t.up A).pair r'.dual)).seq (attach v)
  let fresh := R.put (r'.pair ((cache.up A).pair T))
  let old := (r.pair (z.pair y)).seq (locate v)
  let forward := (r.pair (ρ.pair (x.pair old))).seq (tight v)
  let matrix := (r.pair (old.pair x)).seq (graft v)
  let step := t.pair (old.pair (x.pair (old.pair (lit m Γ false))))
  let args := t.pair r.dual
  let front := matrix.pair (ρ.pair (((step.seq (awake v)).pair args).seq (attach v)))
  let entry := (r.pair (ρ.pair (t.pair (old.pair x)))).seq (inlet v)
  let step' := t.pair (old.pair (x.pair (entry.pair (lit m Γ true))))
  let back := r.pair (ρ.pair (((step'.seq (awake v)).pair args).seq (attach v)))
  exact (test.ite fresh (forward.cond front back)).fit _ _

def tick : Prog m 2 300000
    (fun x : GrowTest V K W => v.sweep.tick x.1 x.2.1 x.2.2.1
      x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  let Γ := GrowTest V K W
  let e := arg m Γ
  let c := (e.fst.pair e.snd.snd.snd).seq (contact v)
  let halt := (no m Γ (Finset V)).right (Scene V K W)
  let next := (growth v).splitOpt halt ((grow v).left (Option (Finset V)))
  refine ((c.splitOpt next (collide v)).fit _ _).congr fun x => ?_
  unfold Sweep.tick
  cases v.sweep.contact x.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 with
  | some p => rfl
  | none => cases v.sweep.growth x.1 x.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.1 x.2.2.2.2.2 <;> rfl

end LDMI.Compile
