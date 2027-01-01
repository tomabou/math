import FastLDMI.Blocking.Pipe.Tier.LiteBoot

/-! Streamed column delivery. The response function is consulted only at addresses listed in the current request. -/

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

open Flow
variable {rq : Room w.plan.slot} {limit W depth L₀ W₀ : ℕ}
    {σ : ℕ → X} {z : Layout I q} {μ : List X} {hs : List (Finset I)}
    {bill : Spool.Bill I} {xs : List P} {ys : List Q} {win : Bool}
    {ln : Memo.Link X I K} {cap : ℕ} {bids : List (Bid D I K)}

namespace Station
variable {g₀ : Pilot w rq hs} {u₀ : TrackList w rq L hs}
   {lower : Assembly I (Mail X I K)}

abbrev Inbox (I K : Type) := I → Option (Row I K)

def holds (a : Layout I q) (A : I → I → K) (m : Inbox I K) (F : Finset I) :=
  ∀ i ∈ F, m i = some (Row.ofRow a.area (A i))

def file (a : Layout I q) (o : Arms.Dag.Order I) (read : I → I → K) :
    List I → Inbox I K → Result (Inbox I K)
  | [],m => ⟨m,test1+produce 1⟩
  | i::is,m =>
    let p := Row.pack o a.area (read i)
    let x := Function.update m i (some p.value)
    let t := file a o read is x
    ⟨t.value,readNode 2+fetch1+callWith 3+p.cost+store1+formNode 1+callWith 5+t.cost+produce 1⟩

theorem file_only (a : Layout I q) (o : Arms.Dag.Order I)
    (is : List I) (m : Inbox I K) (r : ∀ i ∈ is, B i = A i) :
    file a o B is m = file a o A is m := by
  induction is generalizing m with
  | nil => rfl
  | cons i is ih =>
    simp only [file,r _ (List.mem_cons_self ..),ih _ (fun j k => r j (List.mem_cons_of_mem _ k))]

theorem file_holds (a : Layout I q) (o : Arms.Dag.Order I)
    (is : List I) (m : Inbox I K) (h : holds a A m U) :
    holds a A (file a o A is m).value (U ∪ is.toFinset) := by
  induction is generalizing m U with
  | nil => simpa [file] using h
  | cons i is ih =>
    simp only [file,List.toFinset_cons,union_insert,←insert_union,Row.pack_eq a.valid]
    apply ih
    intro j k
    rcases mem_insert.mp k with rfl|k
    · simp
    by_cases y : j = i
    · subst j; simp
    rw [Function.update_of_ne y]
    exact h _ k

def oneFile (q : Room d) := 240*(q.interval*q.term)

theorem file_time (a : Layout I q) (o : Arms.Dag.Order I)
    (A : I → I → K) (is : List I) (m : Inbox I K) :
    (file a o A is m).cost ≤ 5 + is.length*oneFile q := by
  induction is generalizing m with
  | nil => simp only [file,List.length_nil,zero_mul];scalar_charges
  | cons i is ih =>
    have p := a.pack_time o (A i)
    have e := Nat.mul_pos q.positive q.one
    have t := ih (Function.update m i (some (Row.pack o a.area (A i)).value))
    rw [List.length_cons,add_mul,one_mul]
    simp only [file,oneFile] at t ⊢
    scalar_charges

end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

