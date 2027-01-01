import FastLDMI.Blocking.Pipe.Tier.HandleEntries

/-! Packet ingestion, borrowed handles and slot allocation. -/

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

variable [Fintype X] {ord : I → X} {ij : ℕ × ℕ}
   {u : Ack I U} {v : Option (LayoutPlan I U)} {w : Option (X × (I → U))}
   {p : Packet I X U} {k : ForkData I X U}

theorem admitted (f : Translation I U K) (a : X) (x : I → U) (s : Table q I U) :
    f.Checks id (Wire.admit a x s) (Wire.admit a (f.row x) (f.table s)) := by
  by_cases h : a ∈ s.used
  · have k : a ∈ (f.table s).used := h
    simp only [Wire.admit,if_pos h,if_pos k]
    rfl
  have k : a ∉ (f.table s).used := h
  simp only [Wire.admit,if_neg h,if_neg k]
  exact (f.inserted a x s).dispatch

theorem received (f : Translation I U K) (p : Packet I X U) (s : Table q I U) :
    f.Checks id (receive p s) (receive (f.packet p) (f.table s)) := by
  unfold receive
  exact (f.admitted p.a p.x s).chain fun _ s => f.admitted p.b p.y s

theorem freshened (f : Translation I U K) (w : Option (X × (I → U))) (s : Table q I U) :
    f.Checks id (fresh w s) (fresh (w.map f.loan) (f.table s)) := by
  cases w with
  | none => rfl
  | some p => exact (f.inserted p.1 p.2 s).dispatch

theorem borrowed (f : Translation I U K) (k : ForkData I X U) (s : Table q I U) :
    f.Checks id (load k s) (load (f.fork k) (f.table s)) := by
  simp only [load,fork]
  cases k.loan with
  | none => rfl
  | some p => exact (f.inserted p.1 k.value s).dispatch


end Translation

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire

