import NR53.Package
import NR53.Transition
import NR53.Ready

/-! The certificate passed between digits has a normalized tree,
including a bound on its physical storage. The incoming and outgoing
basis and marks are arrays indexed by the unextended problem. -/
set_option autoImplicit false
namespace NR53
open Finset Phase
variable {F : Type} [Field F] [DecidableEq F] {r p : ℕ}

omit [DecidableEq F] in
theorem compact_plain {A : Mat F r p} {w : Fin p → ℤ} {J : Selection p}
    (a : Stamp (h := 0) A w J A (emptyPrice r)) :
    Compact (h := 0) A w J A (emptyPrice r) := by
  have n : Neat (r := r) (h := 0) (p := p) A :=
    ⟨⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,fun i => Fin.elim0 i⟩
  refine ⟨⟨a.basis,a.extension,n,a.weak,a.attained,fun i => Fin.elim0 i,?_⟩,
    fun i => Fin.elim0 i,?_⟩
  · intro x _ y _
    simp [emptyPrice,Prices.edge]
  · ext x i
    change Fin (r+0+0) at i
    induction i using Fin.addCases with
    | left i => simp [Prices.face,Neat.required,Fin.addCases]
    | right i => exact Fin.elim0 i

namespace Phase

def currentCost (x : Input F) (a : Carry F) := markedCost x.weight (x.decode a.2.1)
def Recorded (x : Input F) (a : Carry F) : Prop :=
  Compact x.matrix (currentCost x a) (x.decode a.1) (physical x a) (prices x a) ∧
    (prices x a).live.card = a.2.2.2.1

theorem recorded_seed (i : Active F) : Recorded (frame i 0) (seed (frame i 0)) := by
  let x := frame i 0
  have h := seed_ok i
  have z : prices x (seed x) = emptyPrice x.rows := plain_price _
  constructor
  · unfold Invariant at h
    change Stamp x.matrix (currentCost x (seed x)) (x.decode (seed x).1)
      (physical x (seed x)) (prices x (seed x)) at h
    change Compact x.matrix (currentCost x (seed x)) (x.decode (seed x).1)
      (physical x (seed x)) (prices x (seed x))
    rw [z] at h ⊢
    exact compact_plain (r := x.rows) (p := x.pairs) h
  · exact card_eq_zero.mpr (eq_empty_of_forall_notMem (fun i => Fin.elim0 i))

structure Trial (F : Type) [Field F] [DecidableEq F] where
  j : Pass F
  a : Carry F
  valid : Invariant (before j) a
  recorded : Recorded (before j) a

namespace Trial
variable (t : Trial F)
def source := t.j.1
def x := after t.j
def input := (t.x,t.a)
def v := t.a.2.2.2.1+1
def m := t.x.rows+extra t.a+extra t.a

theorem rows : t.x.rows = height t.source.val + height t.source.val := rfl
theorem pairs : t.x.pairs = t.source.val.pairs+t.source.val.pairs+height t.source.val := rfl
theorem pos : 0 < t.x.rows := by rw [rows]; have := height_pos t.source; omega

theorem initial_count : (prices t.x t.a).live.card+1 = t.v :=
  congrArg (· + 1) t.recorded.2

theorem initial_size : t.m ≤ 6*t.x.rows ∧ t.v ≤ 2*t.m := by
  refine ⟨Stamp.rows t.valid,?_⟩
  rw [← initial_count]
  exact t.recorded.1.height t.pos

theorem start :
    Snapshot.Prepared (physical t.x t.a) (charges t.j t.a) (initial t.j t.a t.v) :=
  ⟨initial_valid t.valid _,t.recorded.1.coherent,t.recorded.1.nest,t.initial_count.le⟩

end Trial
end Phase
end NR53
