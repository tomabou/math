import NR53.TieLabMeterAgreement

/-! A numerical boundary carries the marks, the current tree, the basis and the physical surface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}

abbrev Board (F : Type) := (Mem Bool × Rounds.Tail) × State F
abbrev Shown (F : Type) := (Mem Bool × Rounds.Tail) × Renew.Feed.Thin F
abbrev Header := ℕ × ℕ × ℕ × ℕ
abbrev Input (F : Type) := Header × Shown F

def display (b : Board F) : Shown F := (b.1,Renew.Feed.thin b.2)
def header (x : Launch.Task F) (u : ℕ) : Header := (x.1.rows,x.1.pairs,x.2.1,u)
def input (x : Launch.Task F) (u : ℕ) (b : Board F) : Input F := (header x u,display b)
def cfg (x : Launch.Task F) (u : ℕ) (b : Board F) : Settings :=
  ((x.1.rows,x.1.pairs),(u,u^8),b.1.1,fun _ => true)
def tree (x : Launch.Task F) (b : Board F) : TreeData := (x.2.1,b.1.2)
def view (x : Launch.Task F) (b : Board F) : Snapshot x.1.rows x.1.pairs x.2.1 :=
  ⟨chosen x.1.pairs b.2.1.1,chosen x.1.rows b.2.1.2,chosen x.1.pairs b.1.1,
    readTree x.1.rows (tree x b),Forest.count (tree x b)+1⟩
def special (x : Launch.Task F) (b : Board F) :=
  Forest.separate (Forest.request x.1.rows x.1.pairs (fun _ => 0) (tree x b) b.2.1.2)

/-! Representation invariant at all folded boundaries including inter-band returns. -/
section
variable {b d : Board F}

structure Good (x : Launch.Task F) (c : Fin x.1.pairs → ℤ) (u N : ℕ) (b : Board F) : Prop where
  ready : Snapshot.Ready x.1.matrix c (view x b)
  full : Branched.Full x.1.matrix (markedCost c (view x b).marks) (view x b).dual
    (view x b).chosen (view x b).live b.2.1 b.2.2.1 b.2.2.2
  ordered : anchored b.2.2.1.1
  sums : Rounds.Summed b.2.2.1.1
  room : Rescan.Room (cfg x u b) b.2 N
  light : Rescan.Light b.2 N
  depth : Renew.Feed.DepthFit b.2 N
  labels : Restart.Oriented (view x b).chosen b.2.2.1.2.2 b.2.2.1.2.1

theorem Good.current (g : Good x c u N b) (a : (view x b).live.card ≤ u^8) :
    Current (cfg x u b) x.1.matrix (markedCost c (view x b).marks) (view x b).dual b.2 := by
  have h := g.room.row
  exact ⟨g.ready.valid,g.full,g.ordered,g.sums,by omega,a⟩

structure Scope (x : Launch.Task F) (c : Fin x.1.pairs → ℤ) (u N : ℕ) : Prop where
  starts : Launch.Starts x c
  space : 14*x.1.rows+5 ≤ u^12
  size : x.2.1 + 1 ≤ 2*x.1.rows
  total : u^12 ≤ N
  count : 100*(x.1.rows+x.1.pairs+1) ≤ N
  reserve : 28*x.1.rows+5 ≤ u^12

/-! The middle interval stops at the first low-count boundary or before a special instruction. -/
structure Middle (x : Launch.Task F) (c : Fin x.1.pairs → ℤ) (u N : ℕ) (b : Board F) : Prop
    extends Good x c u N b where
  scope : Scope x c u N
  lower : u^5 ≤ (view x b).live.card
  upper : (view x b).live.card ≤ u^8
  regular : special x b = false

structure Result (x : Launch.Task F) (c : Fin x.1.pairs → ℤ) (u N M : ℕ) (δ P R : ℝ)
    (b d : Board F) (C : ℝ) : Prop where
  good : Good x c u N d
  out : (view x d).live.card < u^5 ∨ special x d = true
  shorter : (view x d).todo < (view x b).todo
  paid : ∃ q, Period.Stock.Meter.Tally x.1.matrix c δ u M P R (view x b) (view x d) q 1 C

theorem Scope.positive (g : Scope x c u N) : 0 < u := by
  have := g.space
  by_contra! h
  simp [Nat.eq_zero_of_le_zero h] at this

theorem Middle.data (g : Middle x c u N b) :
    Current (cfg x u b) x.1.matrix (markedCost c (view x b).marks) (view x b).dual b.2 :=
  g.toGood.current g.upper

end

end NR53.Branched.Rescan.Outer
