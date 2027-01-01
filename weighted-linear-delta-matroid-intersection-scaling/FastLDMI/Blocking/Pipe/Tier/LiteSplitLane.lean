import FastLDMI.Blocking.Pipe.Tier.LiteMini

/-! Lane updates after the pivot probe. Both cost declarations charge the stock lookup before a matrix handle is read. -/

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

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {q : Room d} {s : Domain I} {D P Q R J : Type}
    {p : Driver I P Q R} {st : R} {g : P → R} {r : R} {ep : Pulse I Q}

variable {sl : Lane I K} {ρ : (I → K) → I → K} {b₀ : Mini I K}

namespace Mini

def first (H : Finset I) (A : I → I → K) (p : I → I) (b : Mini I K) (k : I)
    (z : I → K) : Result (Mini I K) :=
  let g := Tag.group H p k
  let v := if A b.j k = 0 then
      if b.j ≤ p k then Mini.mk g.value (A (p k)) b.right b.j
      else Mini.mk b.right (A b.j) g.value (p k)
    else Mini.mk (Tag.vacant I) z g.value (p k)
  ⟨v,callWith 3+g.cost+localOps 14 5 4+2*directRow⟩

theorem first_ok (g : Scheme T H φ A) (m : k ∈ H) (ρ : (I → K) → I → K)
    (B : I → I → K) (a : ∀ i, ρ (B i) = B i)
    (e : B sl.j k ≠ 0 → x = ρ (later (B sl.j) sl.screen k)) :
    (first H B (view H φ) (store H ρ sl) k x).value =
      store H ρ (Lane.first T φ B sl k) := by
  simp only [first,store,Lane.first,Lane.pair,Tag.group_ok g m,visible m]
  split
  · split <;> simp [a]
  next p => simp [Tag.empty_ok,e p]

theorem first_cost (H : Finset I) (B : I → I → K) (p : I → I)
    (b : Mini I K) (k : I) (x : I → K) :
    (first H B p b k x).cost ≤ 100*(H.card+1) := by
  have := Tag.group_cost H p k
  simp only [first,localOps,directRow];scalar_charges

def second (A : I → I → K) (b : Mini I K) (k : I) (u : Tag I) : Result (Mini I K) :=
  let v := if A b.j k = 0 then Mini.mk b.left b.x u (u.low.getD k)
    else Mini.mk b.right (A b.j) u (u.low.getD k)
  ⟨v,localOps 10 4 4+2*directRow⟩

theorem second_ok (H : Finset I) (ρ : (I → K) → I → K)
    (B : I → I → K) (a : ∀ i, ρ (B i) = B i)
    (l : Lane I K) (k : I) (U : Finset I) :
    (second B (store H ρ l) k (Tag.project H U)).value =
      store H ρ (Lane.second B l k U) := by
  simp only [second,store,Lane.second,Tag.pin_ok]
  split <;> simp [a]

theorem second_cost (A : I → I → K) (b : Mini I K) (k : I) (u : Tag I) :
    (second A b k u).cost ≤ 48 := by simp only [second,localOps,directRow];decide

end Mini

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

