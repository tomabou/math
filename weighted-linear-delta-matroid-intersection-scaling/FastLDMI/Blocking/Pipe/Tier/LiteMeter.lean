import FastLDMI.Blocking.Pipe.Tier.LiteCacheStart

/-! A linear trace on the actual directory handle. Reset and relabel costs are taken directly from the physical directory operations. Ordinary work between calls is included in both tallies. -/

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
variable {rq : Room w.plan.slot} {σ : X → X} {l : Packet I X K} {sl : Lane I K}
    {f₀ : Face I X K} {ctx : TrailB I X K} {h₀ : Hook I X K}
    {M M₁ : ActiveTape X I K} {s₀ : TaskB I X K} {src dst : Cursor I X K}
    {p₀ : Physical I X K} {msg : Mail X I K} {tk : Chit I X K}
    {cell : Shipment I X K} {cold : X → Option I} {ps : List (Option I)}
    {μ : List X} {j₀ : Pulse I (Mail X I K)}










variable {l₀ : Locker q I K} {l₁ : Locker rq I K}
    {slot : Station rq I K} {tag₀ : Option X} {sk : Bool} {loan : Option (X × X)}
    {b₀ : Stage w rq} {t₀ : Duty I X K} {gear : Gear I X K}
variable {G C E C₁ E₁ : Finset I} {κ κ₁ : Option I}
    {st₁ : Station rq I K} {p₁ : Physical I X K}
    {u₁ : Locker rq I K} {m₀ : Station.Inbox I K}
namespace Credit

inductive Meter (q : Room d) : Registry q → Registry q → ℕ → ℕ → Prop where
  | ordinary (u : Registry q) (n : ℕ) : Meter q u u n n
  | fuse (u : Registry q) (a b : X) : Meter q u (u.combine a b).value
      (u.combine a b).cost (Directory.combine q u.table a b).cost
  | reset (u : Registry q) (a : X) (flag : Bool) : Meter q u (u.insertOne a flag).value
      (u.insertOne a flag).cost (Directory.introduce q u.table a flag).cost
  | next {x y z : Registry q} {n m t u : ℕ} :
      Meter q x y n t → Meter q y z m u → Meter q x z (n+m) (t+u)

variable {x₀ y₀ z₀ : Registry q}

theorem Meter.total (h : Meter q x₀ y₀ n m) :
    m + y₀.credit ≤ n + x₀.credit := by
  induction h with
  | ordinary => exact le_rfl
  | fuse u => exact u.consumed _ _
  | reset u => exact u.consumed _ _
  | next _ _ ih jh => omega

def Linear (u v : Registry q) (n : ℕ) := ∃ t, Meter q u v n t

theorem Linear.noop (u : Registry q) (n : ℕ) : Linear u u n := ⟨_,.ordinary ..⟩

theorem Linear.fuse (u : Registry q) (a b : X) :
    Linear u (u.combine a b).value (u.combine a b).cost := ⟨_,.fuse ..⟩

theorem Linear.reset (u : Registry q) (a : X) (flag : Bool) :
    Linear u (u.insertOne a flag).value (u.insertOne a flag).cost := ⟨_,.reset ..⟩

theorem Linear.chain (a : Linear x₀ y₀ n) (b : Linear y₀ z₀ m) :
    Linear x₀ z₀ (n+m) := by
  obtain ⟨_,a⟩ := a
  obtain ⟨_,b⟩ := b
  exact ⟨_,.next a b⟩

theorem Linear.add (a : Linear x₀ y₀ n) (h : n ≤ m) : Linear x₀ y₀ m := by
  have r := a.chain (Linear.noop y₀ (m-n))
  rwa [Nat.add_sub_of_le h] at r

theorem Linear.covers (a : Linear x₀ y₀ n) : Covers x₀.credit y₀.credit n := by
  obtain ⟨_,a⟩ := a
  exact (Nat.le_add_left ..).trans a.total

theorem Linear.billed (a : Linear x₀ y₀ n) :
    ∃ t, Meter q x₀ y₀ n t ∧ t ≤ settled x₀.credit y₀.credit n := by
  obtain ⟨_,a⟩ := a
  exact ⟨_,a,paid a.total⟩


end Credit

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

