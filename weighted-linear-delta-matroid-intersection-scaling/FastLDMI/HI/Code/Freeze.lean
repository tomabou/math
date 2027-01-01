import FastLDMI.HI.Code.Search

/-! # Computing the ledger totals and pruning zero cuts

The base price uses the parent of a head and the actual round. For
each vertex this implementation sums one integer contribution per
record. The final cut list is filtered in a separate linear pass.
-/
set_option maxHeartbeats 1000000
namespace FastLDMI.HI.Code
open LDMI Finset Sum Ledger
variable {T I R : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] (z : Schedule T I R)
    (K : Type) [Field K] [DecidableEq K]

local notation "W" => V T I R
local notation "N" => size T I R
local notation "S" => Session T I R K
local notation "E" => Finset W × ℕ

def isHead : Cell z K (fun p : Board T I R K × W => p.2 ∈ p.1.heads) 350 := by
  let b := Cell.left z K (Board T I R K) W
  let x := Cell.right z K (Board T I R K) W
  let test := (known z K).and (b.assigned x).not
  exact (test.cap (m := 350) (of_decide_eq_true rfl)).cast (fun _ => by simp [Board.heads])

def basePrice : Cell z K (fun p : S × W => p.1.board.base p.1.round p.2) 600 := by
  let s := Cell.left z K S W
  let b := s.use .board
  let x := Cell.right z K S W
  let d := (s.use .round).use .cast
  let head := (b.pair x).seq (isHead z K)
  let high := (((b.level x).use .double).use .cast).binary d .subInt
  let low := d.binary (((b.level (b.parent x)).use .double).use .cast) .subInt
  let one := (Cell.op (A := S × W) (z := z) (K := K) .oneNat).use .cast
  let result := (b.assigned x).branch high (head.branch low one)
  apply (result.cap (m := 600) (of_decide_eq_true rfl)).cast
  intro p; simp [Board.base]

def ledgerCuts : Plan z K (fun s : S => cuts s.log) (fun s => 100*(1+s.log.length)) := by
  let s := Cell.input z K S
  let i := Cell.right z K S (LogItem W)
  let entry := (i.use .zone).pair (i.use .weight)
  apply ((s.use .log).plan.map entry).cap
  intro x
  simp only [id_eq,Atom.ticks]; omega

def positiveCuts : Plan z K (fun s : S => prune (cuts s.log))
    (fun s => 200*(1+s.log.length)) := by
  let e := Cell.right z K S (E)
  let zero := Cell.op (A := S × (E)) (z := z) (K := K) .zNat
  let paid := zero.binary e.snd .smaller
  apply ((ledgerCuts z K).filter paid).cap
  intro x
  simp only [cuts,List.length_map,Atom.ticks]; omega

def contributions : Plan z K (fun p : S × W => charge (cuts p.1.log) p.2)
    (fun p => 200*(1+p.1.log.length)) := by
  let x := (Cell.left z K (S × W) (E)).snd
  let e := Cell.right z K (S × W) (E)
  let zero := (Cell.op (A := (S × W) × (E)) (z := z) (K := K) .zNat).use .cast
  let read := (e.fst.hasV x).branch (e.snd.use .cast) zero
  apply (((ledgerCuts z K).first W).map read).sum.cap
  intro x
  simp only [cuts,List.length_map,Atom.ticks]; omega

def freeze : Plan z K (fun s : S => s.freeze)
    (fun s => 2000*N*(1+s.log.length)) := by
  let s := Cell.input z K S
  let b := s.use .board
  let p := (basePrice z K).plan.binary (contributions z K) .addInt
  let prices := Plan.vector .vertex p
  let records := (positiveCuts z K).pair prices
  let args := (b.use .table).plan.pair ((b.use .used).plan.pair records)
  apply (args.use .makeFrozen).cap
  intro x
  have len : z.axis.indices.length = Fintype.card W := z.axis.length_eq
  simp only [Atom.ticks,Lane.axis,visit_const,len,size]
  ring_nf
  omega

end FastLDMI.HI.Code
