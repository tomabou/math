import FastLDMI.Blocking.Pipe.Tier.CircuitMain

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
set_option synthInstance.maxSize 1800


variable {I X K Y G : Type} {m n r : ℕ}
    {a b : Bool} {s t fuel : List (Stroke I X K)} {rs rt : List (Ack I K)}
    {x : Y} {y : G} {qs : List (Turn I X K)}


/-- A successful parse returns a tree, one flag, and pointers to the two
unread tails. A bound on recursive depth is supplied by a second pointer
into the original token list. It only moves to its successor. -/
abbrev Parse (I X K Y : Type) :=
  Result (Option (Y × Bool × List (Stroke I X K) × List (Ack I K)))

namespace Parser

def bad : Parse I X K Y := ⟨none,formNode 0 + produce 1⟩

def give (x : Y) (b : Bool) (s : List (Stroke I X K)) (r : List (Ack I K)) :
    Parse I X K Y :=
  ⟨some (x,b,s,r),formNode 7 + formNode 4 + produce 1⟩

def request (u : Parse I X K Y)
    (f : Y → Bool → List (Stroke I X K) → List (Ack I K) → Parse I X K G) : Parse I X K G :=
  let v := match u.value with
    | none => bad
    | some (x,a,s,r) => f x a s r
  ⟨v.value,callWith 3 + u.cost + readNode 4 + test1 + callWith 4 + v.cost + produce 1⟩

/-- Test the depth pointer, consume one or two tokens, and inspect
the nested tags. The leaf case additionally consumes one reply. -/
def enter (u : Parse I X K Y) : Parse I X K Y :=
  ⟨u.value,readNode 2 + 2*tokenRead 3 + 2*readNode 4 + lowerRead + u.cost + produce 1⟩

structure Takes (u : Parse I X K Y) (x : Y) (a : Bool)
    (s : List (Stroke I X K)) (rs : List (Ack I K)) (n : ℕ) : Prop where
  eq : u.value = some (x,a,s,rs)
  cost : u.cost ≤ n

variable {u : Parse I X K Y} {f : Y → Bool → List (Stroke I X K) → List (Ack I K) → Parse I X K G}

theorem Takes.weaken (h : Takes u x a s rs n) (k : n ≤ m) : Takes u x a s rs m :=
  ⟨h.eq,h.cost.trans k⟩

theorem by_give : Takes (give x a s rs) x a s rs 64 :=
  ⟨rfl,by simp only [give];scalar_charges⟩

theorem Takes.enter (h : Takes u x a s rs n) :
    Takes (Parser.enter u) x a s rs (n+128) :=
  ⟨h.eq,by have e := h.cost;simp only [Parser.enter];scalar_charges⟩

theorem Takes.request (h : Takes u x a s rs n) (j : Takes (f x a s rs) y b t rt m) :
    Takes (Parser.request u f) y b t rt (n + 64 + m) := by
  simp only [Parser.request,h.eq]
  refine ⟨j.eq,?_⟩
  have e := h.cost
  have k := j.cost
  scalar_charges

end Parser


end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
