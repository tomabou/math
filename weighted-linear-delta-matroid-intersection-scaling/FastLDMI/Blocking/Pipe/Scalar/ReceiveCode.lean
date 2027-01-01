import FastLDMI.Blocking.Pipe.Scalar.ConsumeCode

/-! The same checked token is used for the branching and skipping cases. All other cursor tags return to the polling entry without consuming input. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}

variable (w : Zone I X K)

local notation "Ta" => ActiveTape X I K
local notation "Cu" => Cursor I X K
local notation "Tb" => TaskB I X K
local notation "Fa" => Face I X K
local notation "Pt" => Packet I X K
local notation "Ln" => Lane I K
local notation "Mt" => Mail X I K
local notation "Cl" => X → Option I
local notation "Pl" => List (Option I)

abbrev Branch (I X K : Type) := TaskB I X K × ActiveTape X I K × I
abbrev Flat (I X K : Type) := TaskB I X K × ActiveTape X I K × X × X
abbrev Walk (I X K : Type) :=
  TaskB I X K × ActiveTape X I K × Bool × X × Option X × (I → K) × Hook I X K
abbrev Pop (I X K : Type) :=
  TaskB I X K × ActiveTape X I K × Bool × X × Hook I X K
abbrev Confirm (I X K : Type) := TaskB I X K × ActiveTape X I K × Finset I
abbrev ReturnB (I X K : Type) :=
  (I → I) × ActiveTape X I K × TrailB I X K × Finset I

def takeInput (T : Finset I) (z : Shipment I X K) : Cu → Cu
  | .idle φ s => ingest φ s z.1
  | .read q s => dig q s (certify T q.φ z)
  | .swallow q s n v => eat q s n v (certify T q.φ z)
  | v => v

theorem takeInput_eq {p : Cu} {z : Shipment I X K}
    {g : Chit I X K → Cu}
    {mode : Bool} (e : followB mode A S L c p = .need g) :
    takeInput (L \ S) z p = g (screened (L \ S) p z) := by
  cases p with
  | idle | read | swallow => rw [followB] at e;cases e;rfl
  | walk => rw [followB] at e;unfold descent at e;dsimp only at e;split at e <;> contradiction
  | _ => rw [followB] at e;contradiction

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1300000 in
def takeInputCode : Program w 5200 (fun q : Cu × Shipment I X K =>
    takeInput w.T q.2 q.1) := by
  let D := Cu × Shipment I X K
  let p := Program.arg w D
  let deflt := fun U => p.first.fst U
  let i := Program.right w D (Idle I X K)
  let a := (i.pair (p.last.first.fst (Idle I X K))).seq (ingestCode w)
  let s := Program.right w D (Start I X K)
  let t := ((s.first.on .task_φ).pair (p.last.fst (Start I X K))).seq (certifyCode w)
  let b := (s.pair t).seq (digCode w)
  let v := Program.right w D (Eat I X K)
  let u := ((v.first.on .task_φ).pair (p.last.fst (Eat I X K))).seq (certifyCode w)
  let h := (v.pair u).seq (eatCode w)
  let last := h.matchPair ((deflt (Confirm I X K)).matchPair (deflt (ReturnB I X K)))
  let mid := (deflt (Flat I X K)).matchPair ((deflt (Walk I X K)).matchPair
    ((deflt (Pop I X K)).matchPair last))
  let top := b.matchPair ((deflt (Branch I X K)).matchPair ((deflt (Start I X K)).matchPair mid))
  let code := a.matchPair ((deflt (Start I X K)).matchPair top)
  refine (Program.cap ((p.pair (p.first.view .cur)).seq code) (by decide)).asFunction ?_
  rintro ⟨s,z⟩;cases s <;> rfl

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
