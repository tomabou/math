import FastLDMI.Execution.Subcall.Index

/-! # A service receipt is justified by a unique time-free execution per listing -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Subcalls
open Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

namespace Book
variable [Field K] [DecidableEq K] {p : Bank m i K}
  {op : Task A B} {x : A} {y : B} {t : ℕ}
  (b : Book p)

/-- For each admitted task the actual argument determines the output
and instruction list in any fixed table entry. The interval is not
supplied to the instruction interpreter. -/
theorem translate (ok : CallTree.Service p op) (h : op x y t) :
    ∃ s : Translation op, b.Listed s ∧
      (∃! q : B × Tape, s.code.run x q.1 q.2) ∧
      ∀ v l, s.code.run x v l → v = y ∧ elapsed l = t := by
  obtain ⟨s,k⟩ := b.get ok
  obtain ⟨l,r,e⟩ := (s.correct _ _ _).mp h
  refine ⟨s,k,⟨(y,l),r,?_⟩,?_⟩
  · rintro ⟨w,z⟩ a
    obtain ⟨u,v⟩ := s.code.unique a r
    exact Prod.ext u v
  · intro w z a
    obtain ⟨u,v⟩ := s.code.unique a r
    exact ⟨u,(congrArg elapsed v).trans e.symm⟩

open CallTree

def Receipt (j : Job) (l : Tape) : Prop :=
  ∃ s : Translation j.op, b.Listed s ∧ s.code.run j.arg j.effect.result l

theorem receipt (j : Job) (ok : Service p j.op) : ∃ l, b.Receipt j l := by
  obtain ⟨s,k⟩ := b.get ok
  obtain ⟨l,r,_⟩ := (s.correct _ _ _).mp j.effect.run
  exact ⟨l,s,k,r⟩

theorem Receipt.time {b : Book p} {j : Job} {l : Tape} (a : b.Receipt j l) :
    elapsed l = j.ticks := by
  obtain ⟨s,_,r⟩ := a
  obtain ⟨k,u,h⟩ := (s.correct _ _ _).mp j.effect.run
  exact (congrArg elapsed (s.code.unique r u).2).trans h.symm

theorem Receipt.entry {b : Book p} {j : Job} {l : Tape} (a : b.Receipt j l) :
    ∃ s : Translation j.op, b.Listed s ∧
      ∀ v k, s.code.run j.arg v k ↔ v = j.effect.result ∧ k = l := by
  obtain ⟨s,h,e⟩ := a
  exact ⟨s,h,fun _ _ => ⟨fun u => s.code.unique u e,by rintro ⟨rfl,rfl⟩;exact e⟩⟩

end Book

end
end FastLDMI.Subcalls
