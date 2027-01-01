import LDMI.MenuCode

/-! Iterative parent paths. Each step inserts one index in a mask
and advances one pointer. Whole arms are assembled once from arrays
of the inlet and outlet masks. -/
open Finset
namespace LDMI.Compile
open Prog
variable {K W V : Type} [Field K] [DecidableEq K] [Field W] [LinearOrder W]
  {m : Scale K W} [DecidableEq V] (v : Range m V)

theorem trace_loop (t : Wood V) (x : V) (S : Finset V) (n : ℕ) :
    (descend (fun _ (y : V × Finset V) => (t.climb y.1,insert y.1 y.2)) n (x,S)).2 =
      S ∪ t.trace n x := by
  induction n generalizing x S with
  | zero => simp [descend,Wood.trace]
  | succ n ih =>
    rw [descend,ih,Wood.trace_succ]
    grind

def atNodes : Prog m 2 400
    (fun x : Wood V × Finset V => x.1.atNode v.sweep x.2) := by
  let Γ := Wood V × Finset V
  let z := arg m ((Γ × V) × V)
  let p := (z.snd.mem v z.fst.fst.snd).and
    ((z.fst.fst.fst.own.get v z.snd).eqI v z.fst.snd)
  exact ((p.select v (last m Γ V)).tab v).fit _ _

def runArm : Prog m 2 3300
    (fun x : Wood V × Finset V × V × V => x.1.run x.2.1 x.2.2.1 x.2.2.2) := by
  let z := arg m (Wood V × Finset V × V × V)
  let t := z.fst
  let P := z.snd.fst
  let h := z.snd.snd.fst
  let x := z.snd.snd.snd
  let l := (P.erase v h).biUnion v v (t.seq (bases v))
  let r := (P.erase v x).biUnion v v (t.seq (lasts v))
  exact ((l.union v r).union v ((t.pair x).seq (lastMask v))).fit _ _

variable [Fintype V]

def orbit : Prog m 2 850 (fun x : Wood V × V => x.1.orbit x.2) := by
  let Γ := Wood V × V
  let e := arg m (Γ × (V × Finset V) × ℕ)
  let t := e.fst.fst
  let y := e.snd.fst
  let x := y.fst
  let k := t.own.get v x
  let next := (k.mem v t.seen).ite (t.par.get v k) x
  let step := next.pair (y.snd.insert v x)
  let init := (arg m Γ).snd.pair (Prog.empty v Γ)
  let a := init.down step (Fintype.card V) v.card ((SpaceOf.idx v).pair (.mask v))
  refine (a.snd.fit _ _).congr fun z => ?_
  exact (trace_loop z.1 z.2 ∅ _).trans (empty_union _)

def branch : Prog m 2 2000 (fun x : Wood V × V × V => x.1.branch x.2.1 x.2.2) := by
  let z := arg m (Wood V × V × V)
  let l := (z.fst.pair z.snd.fst).seq (orbit v)
  let r := (z.fst.pair z.snd.snd).seq (orbit v)
  exact (l.diff v r).fit _ _

def arcBranch : Prog m 2 2350
    (fun x : Wood V × V × V => x.1.arc (x.1.branch x.2.1 x.2.2)) := by
  let z := arg m (Wood V × V × V)
  exact ((branch v).image v v z.fst.own).fit _ _

def both : Prog m 2 5000
    (fun x : Wood V × V × V => x.1.both x.2.1 x.2.2) := by
  let z := arg m (Wood V × V × V)
  let flip := z.fst.pair (z.snd.snd.pair z.snd.fst)
  exact ((arcBranch v).union v (flip.seq (arcBranch v))).fit _ _

def leader : Prog m 2 2700
    (fun x : Wood V × V × V => v.sweep.leader x.1 x.2.1 x.2.2) := by
  let z := arg m (Wood V × V × V)
  exact (((branch v).pair (z.fst.order.pair z.snd.fst)).seq (earliest v)).fit _ _

def bridge : Prog m 2 12000
    (fun x : Wood V × V × V × V × V => x.1.bridge x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  let z := arg m (Wood V × V × V × V × V)
  let t := z.fst
  let u := z.snd.fst
  let y := z.snd.snd.fst
  let P := (t.pair (u.pair y)).seq (branch v)
  let Q := (t.pair (y.pair u)).seq (branch v)
  let L := (t.pair (P.pair (z.snd.snd.snd.fst.pair u))).seq (runArm v)
  let R := (t.pair (Q.pair (z.snd.snd.snd.snd.pair y))).seq (runArm v)
  exact (L.union v R).fit _ _

end LDMI.Compile
