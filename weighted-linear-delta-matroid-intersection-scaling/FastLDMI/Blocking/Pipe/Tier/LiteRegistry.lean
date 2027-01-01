import FastLDMI.Blocking.Pipe.Tier.LiteStages
import FastLDMI.Blocking.Pipe.Tier.LiteSelect

/-! Mutable table handle. Each charged change accounts for the shift in its banked credit. The handle is passed forward linearly. -/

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

variable [Fintype X]

structure Registry {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} (q : Room d) where
  table : Directory X
  good : table.Funded q

namespace Registry
variable {q : Room d} {u : Registry q}

def create (q : Room d) (z : X → X) (F : Finset X) : Result (Registry q) :=
  ⟨⟨(Directory.start d z F).value,Directory.fresh ..⟩,
    (Directory.start d z F).cost⟩

def key (u : Registry q) := u.table.key
def posted (u : Registry q) := u.table.listed
def proxy (u : Registry q) (a : X) := u.table.query a
def credit (u : Registry q) := Directory.reserve q u.table

def budget (u : Registry q) (v : Result (Directory X)) (p : v.value.Funded q) :
    Result (Registry q) :=
  ⟨⟨v.value,p⟩,v.cost+Directory.reserve q v.value-u.credit⟩

def insertOne (u : Registry q) (a : X) (flag : Bool) :=
  u.budget (Directory.introduce q u.table a flag) (u.good.introduce a flag).funded

def combine (u : Registry q) (a b : X) :=
  u.budget (Directory.combine q u.table a b) (u.good.combine a b).funded

theorem consumed (u : Registry q) (v : Result (Directory X)) (p : v.value.Funded q) :
    v.cost + (u.budget v p).value.credit ≤ (u.budget v p).cost + u.credit :=
  by simp only [budget,credit];omega

theorem create_ok (q : Room d) (z : X → X) (F : Finset X) :
    (create q z F).value.key = z ∧ (create q z F).value.posted = F ∧
      (create q z F).value.credit = 0 ∧ (create q z F).cost ≤ 200*(d.axis.len+1) := by
  refine ⟨?_,rfl,?_,(Directory.start_cost ..).trans (Nat.mul_le_mul_right _ (by decide))⟩
  · ext a; simp [create,key,Directory.start,Directory.key]
  rw [credit,Directory.reserve]
  exact Nat.mul_zero _

theorem proxy_ok (u : Registry q) (b : Memo X I K) (h : u.key = b.key) (a : X) :
    (u.proxy a).value = find d u.posted b a :=
  u.good.toSound.proxy _ _ h a

theorem proxy_cost (u : Registry q) (a : X) : (u.proxy a).cost ≤ 160*q.term :=
  u.good.queryCost a

theorem insert_ok (u : Registry q) (a : X) (flag : Bool) :
    (u.insertOne a flag).value.key = Function.update u.key a a ∧
    (u.insertOne a flag).value.posted = (if flag then insert a u.posted else u.posted) ∧
    (u.insertOne a flag).cost ≤ 512*q.term := by
  have h := u.good.introduce a flag
  exact ⟨h.value,h.marks,Nat.sub_le_iff_le_add.mpr h.cost⟩

theorem combine_ok (u : Registry q) (a b : X) :
    (u.combine a b).value.key = fuse u.key a b ∧
    (u.combine a b).value.posted = u.posted ∧
    (u.combine a b).cost ≤ 512*q.term := by
  have h := u.good.combine a b
  exact ⟨h.value,h.marks,Nat.sub_le_iff_le_add.mpr h.cost⟩

end Registry

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

