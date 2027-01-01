import FastLDMI.Pulse.Core
import FastLDMI.Execution.Steps.Events

/-! A segment is an existing paid call or one scalar event. -/

namespace FastLDMI.Audit.CellOrigin

noncomputable section
variable {A : Type}

namespace Isolated

inductive Piece where
  | single (e : Steps.Event)
  | call {B : Type} (p : Pulse B)

def Piece.ticks : Piece → ℕ
  | .single _ => 1
  | .call p => p.time

structure Trace (B : Type) where
  val : B
  items : List Piece

def Trace.time (r : Trace A) := (r.items.map Piece.ticks).sum

instance : Bind Trace where
  bind p f :=
    let q := f p.val
    ⟨q.val,p.items ++ [.single .jump] ++ q.items⟩

def paid (p : Pulse A) : Trace A := ⟨p.val,[.call p]⟩
def scalar (p : Steps.Evaluation A) : Trace A := ⟨p.value,p.events.map .single⟩

theorem next_val {B : Type} (p : Trace A) (f : A → Trace B) :
    (p >>= f).val = (f p.val).val := rfl

theorem next_time {B : Type} (p : Trace A) (f : A → Trace B) :
    (p >>= f).time = p.time+1+(f p.val).time := by
  change ((p.items ++ [Piece.single .jump] ++ (f p.val).items).map Piece.ticks).sum = _
  simp [Trace.time,Piece.ticks,Nat.add_assoc]

theorem paid_val (p : Pulse A) : (paid p).val = p.val := rfl
theorem paid_time (p : Pulse A) : (paid p).time = p.time := by
  simp [Trace.time,paid,Piece.ticks]

theorem scalar_val (p : Steps.Evaluation A) : (scalar p).val = p.value := rfl
theorem scalar_time (p : Steps.Evaluation A) : (scalar p).time = p.events.length := by
  change ((p.events.map Piece.single).map Piece.ticks).sum = p.events.length
  induction p.events with
  | nil => rfl
  | cons x l ih => rw [List.map_cons,List.map_cons,List.sum_cons,ih,List.length_cons,add_comm];rfl


def Fits (q : Trace A) (p : Pulse A) : Prop := q.val = p.val ∧ q.time ≤ p.time

theorem lifted (p : Pulse A) : Fits (paid p) p := ⟨rfl,(paid_time _).le⟩

theorem Fits.seq {B : Type} {q : Trace A} {p : Pulse A} (h : Fits q p)
    {f : A → Trace B} {g : A → Pulse B} (h' : ∀ a, Fits (f a) (g a)) :
    Fits (q >>= f) (p >>= g) := by
  simp only [Fits,next_val,next_time,Pulse.bind_val,Pulse.bind_time,h.1]
  exact ⟨(h' _).1,Nat.add_le_add (Nat.add_le_add_right h.2 _) (h' _).2⟩


end Isolated
end
end FastLDMI.Audit.CellOrigin
