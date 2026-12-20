import LDMI.MetricCode
import LDMI.ChooseCode

/-! Pruning, ordering by cardinality with a fixed tie break, and
two matrix repair passes. Each pass carries one state. -/
open Finset
namespace LDMI.Compile
open Prog
variable {K W V : Type} [Field K] [DecidableEq K] [Field W] [LinearOrder W]
  {m : Scale K W} [DecidableEq V] (v : Range m V)

def prune : Prog m 3 4300
    (fun x : Frame V × Finset V × State V K W => x.2.2.prune v.sweep x.1 x.2.1) := by
  let Γ := Frame V × Finset V × State V K W
  let e := arg m (Γ × State V K W × V)
  let b := e.snd.snd
  let r := e.snd.fst
  let flag := (b.mem v r.dual.cuts).and
    ((b.mem v e.fst.snd.fst).neg.and ((r.dual.q.get v b).eqW (nil m _)))
  let new := (r.pair (e.fst.fst.pair b)).seq (expand v)
  exact ((arg m Γ).snd.snd.scan (flag.ite new r) v v.state).fit _ _

def positive : Prog m 1 120 (fun d : Dual V W => d.pos) := by
  let e := arg m (Dual V W × V)
  let q := (nil m _).ltW (e.fst.q.get v e.snd)
  exact (q.filter v (arg m (Dual V W)).cuts).fit _ _

def getLabel : Prog m 1 220
    (fun x : (V → ℕ) × V × ℕ => v.sweep.get x.1 x.2.1 x.2.2) := by
  let Γ := (V → ℕ) × V × ℕ
  let e := arg m (Γ × V)
  let test := (e.fst.fst.get v e.snd).eqN e.fst.snd.snd
  exact (test.select v (arg m Γ).snd.fst).fit _ _

def tail : Prog m 1 500
    (fun x : Dual V W × (V → ℕ) × ℕ => x.1.tail x.2.1 x.2.2) := by
  let Γ := Dual V W × (V → ℕ) × ℕ
  let e := arg m (Γ × V)
  let test := e.fst.snd.snd.leN (e.fst.snd.fst.get v e.snd)
  let z := arg m Γ
  let pos := z.fst.seq (positive v)
  let labels := test.filter v z.fst.cuts
  let mask := pos.inter v labels
  refine (mask.fit _ 500).congr (fun x => ?_)
  ext l
  simp [Dual.tail,Dual.pos]
  tauto

variable [Fintype V]

def order : Prog m 2 1550 (fun d : Dual V W => d.order v.sweep) := by
  let Γ := Dual V W
  let z := arg m (Γ × V)
  let sizes := ((z.fst.inside.get v z.snd).card v).tab v
  let inputs := sizes.pair (fixedOrder v Γ)
  let e := arg m ((((V → ℕ) × Mat V Bool) × V) × V)
  let i := e.fst.snd
  let l := e.snd
  let s := e.fst.fst.fst
  let si := s.get v i
  let sl := s.get v l
  let prior := (sl.ltN si).or ((sl.eqN si).and (e.fst.fst.snd.cell v l i).test)
  let row := (prior.collect v).card v
  refine ((inputs.seq (row.tab v)).fit _ _).congr (fun x => ?_)
  funext y
  simp only [Dual.order,Sweep.number,Sweep.before,Sweep.lt,decide_eq_true_eq]

def clearRow : Prog m 2 1700
    (fun x : State V K W × V × V × Finset V => x.1.clearRow x.2.1 x.2.2.1 x.2.2.2) := by
  let Γ := State V K W × V × V × Finset V
  let z := arg m Γ
  let e := arg m (Γ × V)
  let A := e.fst.fst.matrix
  let w := e.fst.snd.fst
  let y := e.fst.snd.snd.fst
  let coeff := (A.cell v w e.snd).neg.div (A.cell v w y)
  let c := ((e.snd.mem v e.fst.snd.snd.snd).ite coeff (Prog.zero m _)).tab v
  let r := z.fst
  let B := (r.matrix.pair (z.snd.snd.fst.pair c)).seq (shearAll v)
  exact (mkState r.F r.S r.dual B).fit _ _

abbrev Repair (V K W : Type) := V × Frame V × (V → ℕ) × State V K W
abbrev PassArgs (V K W : Type) := Repair V K W × State V K W × ℕ

def outStep : Prog m 2 4600 (fun x : PassArgs V K W =>
    LDMI.outStep v.sweep x.1.1 x.1.2.1 x.1.2.2.1 x.2.2 x.2.1) := by
  let z := arg m (PassArgs V K W)
  let e := z.fst
  let b := (e.snd.snd.fst.pair (e.fst.pair z.snd.snd)).seq (getLabel v)
  let t := e.snd.fst.mate.get v b
  let r := z.snd.fst
  let H := r.dual.inside.get v b
  let T := ((Prog.full v _).diff v H).erase v b
  let new := (r.pair (t.pair (b.pair T))).seq (clearRow v)
  exact ((b.mem v r.dual.cuts).ite new r).fit _ _

def inStep : Prog m 2 4600 (fun x : PassArgs V K W =>
    LDMI.inStep v.sweep x.1.1 x.1.2.1 x.1.2.2.1 x.2.2 x.2.1) := by
  let z := arg m (PassArgs V K W)
  let e := z.fst
  let b := (e.snd.snd.fst.pair (e.fst.pair z.snd.snd)).seq (getLabel v)
  let t := e.snd.fst.mate.get v b
  let r := z.snd.fst
  let T := (r.dual.inside.get v b).erase v t
  let new := (r.pair (b.pair (t.pair T))).seq (clearRow v)
  exact ((b.mem v r.dual.cuts).ite new r).fit _ _

def repair : Prog m 3 10000 (fun x : Repair V K W =>
    x.2.2.2.repair v.sweep x.1 x.2.1 x.2.2.1) := by
  let r := (arg m (Repair V K W)).snd.snd.snd
  let first := r.forward (outStep v) (Fintype.card V) v.card v.state
  exact (first.down (inStep v) (Fintype.card V) v.card v.state).fit _ _

end LDMI.Compile
