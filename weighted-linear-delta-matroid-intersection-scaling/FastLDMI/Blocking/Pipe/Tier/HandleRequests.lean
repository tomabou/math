import FastLDMI.Blocking.Pipe.Tier.HandleBatch

/-! A translated parse result carries exactly the translated unread suffixes. A failed parse retains the same duration. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
set_option synthInstance.maxSize 1800

variable {I X K U D : Type} [LinearOrder I] [LinearOrder X]
    {d : Arms.Dag.Order X} {q : Room d} {L H T : Finset I}
    {i j : I} {a b c : X} {n m : ℕ}
    {R S Y Z : Type} {x : I → U} {A : I → I → U}

namespace Translation

variable {f : Translation I U K} {s : Table q I U}

variable {fuel a₀ : List (Stroke I X U)} {rs : List (Ack I U)}

def batchData (f : Translation I U K) (g : R → S)
    (z : R × Bool × List (Stroke I X U) × List (Ack I U)) :=
  (g z.1,z.2.1,z.2.2.1.map f.stroke,z.2.2.2.map f.ack)

def observed (f : Translation I U K) (g : R → S) (u : Parse I X U R) : Parse I X K S :=
  ⟨u.value.map (f.batchData g),u.cost⟩

def Reads (f : Translation I U K) (g : R → S) (u : Parse I X U R) (v : Parse I X K S) :=
  v = f.observed g u

variable {α : R → S} {β : Y → Z} {r : Parse I X U R} {t : Parse I X K S}

theorem Reads.enter (h : f.Reads α r t) : f.Reads α (Parser.enter r) (Parser.enter t) := by
  unfold Reads at *
  rw [h]
  rfl

theorem Reads.request {g : R → Bool → List (Stroke I X U) → List (Ack I U) → Parse I X U Y}
    {j : S → Bool → List (Stroke I X K) → List (Ack I K) → Parse I X K Z}
    (h : f.Reads α r t)
    (v : ∀ x b s rs, f.Reads β (g x b s rs) (j (α x) b (s.map f.stroke) (rs.map f.ack))) :
    f.Reads β (Parser.request r g) (Parser.request t j) := by
  unfold Reads at *
  rw [h]
  dsimp only [Parser.request,observed]
  cases r.value with
  | none => rfl
  | some p =>
    rcases p with ⟨x,b,s,rs⟩
    simp only [Option.map_some,batchData,v,observed]

theorem won (f : Translation I U K) (r : Ack I U) : (f.ack r).won = r.won := by
  cases r <;> rfl


end Translation

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire

