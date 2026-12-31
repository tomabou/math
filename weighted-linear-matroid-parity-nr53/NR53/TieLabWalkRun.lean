import NR53.TieLabSaveTick
import NR53.TieLabSaveTotal

/-! Bundle the numerical and physical invariants at a checkpoint. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
open Ordinary Recovery.Extract Renew
open Phys.Uncut
variable {B : Board F} {d : Reader F}
open Period.Stock
variable {r n m t h j l : ℕ} {b f : NR53.Counts}

section

structure Node (x : Launch.Task F) (c : Fin x.1.pairs → ℤ) (u N : ℕ) where
  B : Board F
  scope : Scope x c u N
  good : Good x c u N B
  origin : Opened x c (view x B)
  size : 165 ≤ N

variable (v : Node x c u N)

def Node.awake := decide (0 < (view x v.B).live.card)

def Node.trip (l : v.awake = true) : Trip F := by
  have g : 0 < (view x v.B).live.card := of_decide_eq_true l
  apply Trip.mk x c u N v.B v.scope v.good g v.size
  all_goals
    intro Y a f
    exact (v.origin.bound f).1

def Node.read := transmit x u v.B

end

/-! A complete positive iteration or an explicitly paid idle test. -/
section
variable (v : Node x c u N) (e : Guard.Kit F δ) (z : Solver F δ)

theorem Node.receipt (h : v.awake = true) :
    ∃ b, Receipt e z x c u N v.B ((v.trip h).tick e z) b ((v.trip h).lump e z) :=
  (v.trip h).receipt e z v.origin

def Node.walk (h : v.awake = true) : Node x c u N :=
  ⟨(v.trip h).tick e z,v.scope,(v.trip h).good_tick e z,by
    obtain ⟨_,k⟩ := v.receipt e z h
    exact v.origin.follow k.path,v.size⟩

def Node.next :=
  if h : v.awake = true then v.walk e z h else v

def Node.toll :=
  if h : v.awake = true then (v.trip h).lump e z else (x.1.rows:ℝ)+1

theorem Node.idle (h : v.awake ≠ true) : v.next e z = v :=
  dite_eq_right h

theorem Node.zero (h : v.awake ≠ true) : (view x v.B).live = ∅ :=
  card_eq_zero.mp (Nat.eq_zero_of_not_pos fun p =>
    h (decide_eq_true p))

/-! The bounded trace retains its stopping point. -/
def Node.run : ℕ → Node x c u N
  | 0 => v
  | n+1 => (Node.run n).next e z

def Node.endAt (n : ℕ) := (v.run e z n).B

def Node.paid (n : ℕ) := ∑ i ∈ range n, (v.run e z i).toll e z

def Node.elapsed (n : ℕ) := ∑ i ∈ range n, if (v.run e z i).awake then 1 else 0

theorem Node.stopped (n : ℕ) : (v.run e z n).awake ≠ true ∨ v.elapsed e z n = n := by
  induction n with
  | zero => right;simp [Node.elapsed]
  | succ n ih =>
    by_cases h : (v.run e z n).awake = true
    · right
      have l := ih.resolve_left (not_not.mpr h)
      simp only [Node.elapsed,sum_range_succ,h,ite_true]
      exact congrArg (·+1) l
    left
    rwa [Node.run,Node.idle _ e z h]

/-! A trace certificate includes idle tests after the live set empties. -/
structure Track (e : Guard.Kit F δ) (z : Solver F δ) (v : Node x c u N)
    (n : ℕ) (b : NR53.Counts) : Prop where
  path : Prefix x.1.matrix c (view x v.B) (view x (v.endAt e z n)) b
  elapsed : v.elapsed e z n + available x u (v.endAt e z n) ≤
    timeRoom b + available x u v.B
  payment : v.paid e z n + held e z x u N (v.endAt e z n) ≤
    held e z x u N v.B + charge e z x.1.rows u N b + n*((x.1.rows:ℝ)+1)

theorem start_record : Track e z v 0 NR53.Counts.zero := by
  have p : v.endAt e z 0 = v.B := rfl
  constructor
  · rw [p]
    exact Prefix.start v.good.ready.valid
  · simp [p,Node.elapsed,timeRoom,NR53.Counts.zero]
  simp only [p,Node.paid,range_zero,sum_empty,zero_add,Nat.cast_zero,zero_mul,add_zero]
  exact le_add_of_nonneg_right (charge_pos e z)

/-! Active and idle steps preserve the same balance and time invariant. -/
theorem Node.step :
    ∃ b, Prefix x.1.matrix c (view x v.B) (view x (v.next e z).B) b ∧
    (if v.awake then 1 else 0) + available x u (v.next e z).B ≤
      timeRoom b + available x u v.B ∧
    v.toll e z + held e z x u N (v.next e z).B ≤
      held e z x u N v.B + charge e z x.1.rows u N b + ((x.1.rows:ℝ)+1) := by
  by_cases h : v.awake = true
  · obtain ⟨b,q⟩ := v.receipt e z h
    rw [Node.next,dite_eq_left h,Node.toll,dite_eq_left h,ite_eq_left h]
    exact ⟨b,q.path,q.progress,q.paid.trans (le_add_of_nonneg_right (by positivity))⟩
  rw [v.idle e z h,Node.toll,dite_eq_right h,ite_eq_right h,zero_add]
  refine ⟨_,Prefix.start v.good.ready.valid,Nat.le_add_left _ _,?_⟩
  rw [add_comm]
  exact add_le_add (le_add_of_nonneg_right (charge_pos e z)) le_rfl

end

end NR53.Branched.Rescan.Outer
