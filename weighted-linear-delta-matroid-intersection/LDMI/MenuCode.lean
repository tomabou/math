import LDMI.ProbeCode

/-! Side tables. Projecting a key, an order bit or a mask does not
reconstruct an entire singleton menu. We give the projected programs
and prove that they implement the corresponding field access. -/
open Finset
namespace LDMI.Compile
open Prog
variable {K W V : Type} [Field K] [DecidableEq K] [Field W] [LinearOrder W]
  {m : Scale K W} [DecidableEq V] (v : Range m V)

def falseTable (Γ : Type) : Prog m 2 15 (fun _ : Γ => fun _ _ : V => false) :=
  ((lit m ((Γ × V) × V) false).tab v).tab v

def points (Γ : Type) : Prog m 3 170 (fun _ : Γ => @Menu.point V) := by
  let z := last m Γ V
  let path := ((z.up V).single v).tab v
  exact ((mkMenu (z.single v) (falseTable v _) path).tab v).fit _ _

def seed : Prog m 2 850 (fun x : Frame V × V × V => Menu.seed x.1 x.2.1 x.2.2) := by
  let Γ := Frame V × V × V
  let e := arg m Γ
  let g := e.snd.snd
  let y := e.fst.mate.get v g
  let t := e.fst.mate.get v e.snd.fst
  let path := ((((y.single v).insert v g).insert v t).up V).tab v
  exact (mkMenu (y.single v) (falseTable v Γ) path).fit _ _

def inletKeys : Prog m 1 220 (fun x : Wood V × V => x.1.inlet x.2) := by
  let e := arg m (Wood V × V)
  let atK := (e.fst.guide.get v e.snd).keys
  let row := (e.snd.mem v e.fst.rev).ite atK (e.snd.single v)
  refine (row.fit _ _).congr fun x => ?_
  simp only [Wood.inlet,Wood.input]
  split <;> rfl

def outletKeys : Prog m 1 300 (fun x : Wood V × V => x.1.bucket x.2) := by
  let e := arg m (Wood V × V)
  let h := (e.snd.mem v e.fst.seen).and (e.snd.mem v e.fst.rev).neg
  let atK := (e.fst.guide.get v e.snd).keys
  let row := h.ite atK (e.snd.single v)
  refine (row.fit _ _).congr fun x => ?_
  simp only [Wood.bucket,Wood.output,Wood.mem_fwd]
  split <;> rfl

def newKeys : Prog m 2 1800
    (fun x : Wood V × Finset V × V => x.1.newKeys x.2.1 x.2.2) := by
  let Γ := Wood V × Finset V × V
  let e := arg m Γ
  let label := (e.fst.up V).pair (last m Γ V)
  let l := e.snd.fst.biUnion v v ((label.seq (outletKeys v)).tab v)
  let r := e.snd.fst.biUnion v v ((label.seq (inletKeys v)).tab v)
  exact ((l.union v r).erase v (e.fst.ent.get v e.snd.snd)).fit _ _

def takeIn : Prog m 1 300
    (fun x : Wood V × V × V => x.1.takeIn x.2.1 x.2.2) := by
  let e := arg m (Wood V × V × V)
  let k := e.snd.fst
  let p := (e.fst.guide.get v k).path.get v e.snd.snd
  let row := (k.mem v e.fst.rev).ite p (k.single v)
  refine (row.fit _ _).congr fun x => ?_
  simp only [Wood.takeIn,Wood.input]
  split <;> rfl

def lastMask : Prog m 1 500 (fun x : Wood V × V => x.1.last x.2) := by
  let e := arg m (Wood V × V)
  let k := e.fst.own.get v e.snd
  let h := (k.mem v e.fst.seen).and (k.mem v e.fst.rev).neg
  let p := (e.fst.guide.get v k).path.get v e.snd
  let row := h.ite p (k.single v)
  refine (row.fit _ _).congr fun x => ?_
  simp only [Wood.last,Wood.takeOut,Wood.output,Wood.mem_fwd]
  split <;> rfl

def bases : Prog m 2 500 (fun t : Wood V => fun i => t.base (t.own i)) := by
  let e := arg m (Wood V × V)
  let k := e.fst.own.get v e.snd
  let atK := e.fst.pair (k.pair (e.fst.ent.get v k))
  exact ((atK.seq (takeIn v)).tab v).fit _ _

def lasts : Prog m 2 510 (fun t : Wood V => t.last) := ((lastMask v).tab v).fit _ _

def inputLt : Prog m 0 260
    (fun x : Wood V × V × V × V => (x.1.input x.2.1).lt x.2.2.1 x.2.2.2) := by
  let e := arg m (Wood V × V × V × V)
  let k := e.snd.fst
  let p := (e.fst.guide.get v k).menuLt.cell v e.snd.snd.fst e.snd.snd.snd
  refine ((k.mem v e.fst.rev).ite p (lit m _ false) |>.fit _ _).congr fun x => ?_
  simp only [Wood.input]
  split <;> rfl

end LDMI.Compile
