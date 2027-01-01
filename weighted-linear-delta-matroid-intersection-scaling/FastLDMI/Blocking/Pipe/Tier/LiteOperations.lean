import FastLDMI.Blocking.Pipe.Tier.LiteReserve

/-! Prepaid single-tick name operations. Ages are counter fields incremented by one write. Reading a key and testing publication use only the directory handles. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

namespace Directory
variable {w : Room d} {r : Directory X}

def after (w : Room d) (v : Result (Directory X)) : Result (Directory X) :=
  let t := renew w v.value
  ⟨t.value,callWith 3+v.cost+store1+arith1+callWith 2+t.cost+produce 1⟩

def introduce (w : Room d) (r : Directory X) (a : X) (z : Bool) :=
  after w (r.admit a z)

def combine (w : Room d) (r : Directory X) (a b : X) :=
  after w (r.merge a b)

structure Changes (w : Room d) (r : Directory X) (v : Result (Directory X))
    (σ : X → X) (Z : Finset X) : Prop where
  funded : Funded w v.value
  value : v.value.key = σ
  marks : v.value.listed = Z
  cost : v.cost + reserve w v.value ≤ 512*w.term + reserve w r

theorem Funded.afterCost (h : Funded w r) {v : Result (Directory X)}
    (e : v.value.age = r.age+1) (b : v.cost ≤ 200*w.term) :
    (after w v).cost + reserve w (after w v).value ≤ 512*w.term + reserve w r := by
  have y := renew_cost w v.value
  have t := h.cap.2.2
  have k : reserve w v.value = reserve w r + 200*w.term := by
    rw [reserve,reserve,e,mul_add,mul_one]
  rw [k] at y
  simp only [after]
  scalar_charges

variable [Fintype X]

theorem Funded.introduce (h : Funded w r) (a : X) (z : Bool) :
    Changes w r (introduce w r a z) (Function.update r.key a a)
      (if z then insert a r.listed else r.listed) := by
  obtain ⟨j,e,l⟩ := renew_ok w (h.toSound.admit a z)
  have t := h.cap.2.2
  exact ⟨j,e.trans (key_admit ..),l,h.afterCost (age_admit r a z)
    ((admit_cost r a z).trans (by omega))⟩

theorem Funded.combine (h : Funded w r) (a b : X) :
    Changes w r (combine w r a b) (fuse r.key a b) r.listed := by
  obtain ⟨j,e,l⟩ := renew_ok w (h.toSound.merge a b)
  exact ⟨j,e.trans (h.toSound.key_merge ..),l,h.afterCost (age_merge r a b)
    ((merge_cost ..).trans (Nat.mul_le_mul_left _ h.cap.1))⟩

end Directory

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

