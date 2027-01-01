import FastLDMI.Blocking.Pipe.Tier.LiteDevice

/-! Geometry and physical scan charges common to all seven instructions of a segment. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {q : Room d} {s : Domain I} {D P Q R J : Type}
    {p : Driver I P Q R} {st : R} {g : P → R} {r : R} {ep : Pulse I Q}

structure Layout {X : Type} [LinearOrder X] (I : Type) [LinearOrder I] [Fintype I]
    {d : Arms.Dag.Order X} (q : Room d) where
  area : Domain I
  valid : area.Valid
  levels : area.levels = q.interval
  width : area.width+1 ≤ q.term

theorem Room.upper (q : Room d) : q.interval+1 ≤ q.term :=
  (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)).trans q.short

theorem Room.one (q : Room d) : 1 ≤ q.term :=
  le_trans (Nat.succ_le_succ (Nat.zero_le _)) q.upper

namespace Layout
variable (b : Layout I q)

theorem dimensions : b.area.levels+1 ≤ q.term := b.levels ▸ q.upper
include b in
theorem padded (o : Arms.Dag.Order I) : o.axis.len+1 ≤ q.interval*q.term := by
  have t := b.valid.enough
  have e := Nat.mul_le_mul_right b.area.levels b.width
  rw [Axis.length_eq,mul_comm q.interval,←b.levels]
  rw [Nat.add_mul,one_mul] at e
  have : 0 < b.area.levels := b.levels.symm ▸ q.positive
  omega

theorem blend (o : Arms.Dag.Order I) : Row.fullCost o b.area ≤ 150*(q.interval*q.term) := by
  have t := b.padded o
  have e := Nat.mul_le_mul_left q.interval b.width
  rw [Row.fullCost,b.levels,mul_assoc 50];omega
end Layout

structure Stage (w : Zone I X K) (q : Room w.plan.slot) extends Layout I q where
  level : ℕ
  bound : level < q.interval
  tile : w.H = area.tile level
  suffix : w.live = area.remaining (level+1)
  flag : w.flag = true

namespace Stage
variable {q : Room w.plan.slot} (b : Stage w q)

include b in
theorem small : w.H.card+1 ≤ q.term := by
  rw [b.tile]
  exact (Nat.add_le_add_right (b.area.small b.level) _).trans b.width

theorem depth : b.level+1 ≤ q.term := (show b.level+1 ≤ q.interval from b.bound).trans (Nat.le_succ _ |>.trans q.upper)
end Stage

/-- A move transfers handles. Field reads, branch tests, and allocation
of a fixed-arity record are charged separately. -/
def localOps (reads tests writes : ℕ) :=
  fields reads + tests*test1 + formNode writes + produce 1

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

