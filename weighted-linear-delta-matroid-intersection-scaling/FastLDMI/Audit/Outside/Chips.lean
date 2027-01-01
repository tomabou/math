import FastLDMI.Audit.Outside.Chain
import FastLDMI.Blocking.Pipe.Tier.LiteWheels
import FastLDMI.Blocking.Pipe.Tier.LiteShortMark

/-!
# Live replay emits at most one note at every poll and take

In particular we check the resident (cached) desk, not just the logical
mail implementation. This property places no validity assumptions on a
state or on the supply of messages.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.Once
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I K D P Q : Type} [LinearOrder I] [Field K]
    {α : Cable I P} {β : Cable I Q} {u : Chip I K α β}
    {M : Station.Inbox I K}


theorem adapt_short {R Z : Type} {L W : ℕ} {p : Driver I P Q R}
    (c : Flow.Controller L W p) (read : Station.Inbox I K → α.Wire → P)
    (send : Q → β.Wire) (k : Recorder I P Q Z) :
    Short (adapt (α:=α) (β:=β) c read send k) := by
  intro m s
  constructor
  · simp only [adapt]
    split
    · exact Nat.zero_le _
    · exact Option.length_toList_le ..
  intro x
  exact Option.length_toList_le ..

theorem feeder_short (a b : Cable I P) (f : a.Wire → Option I) (t : a.Wire → b.Wire) :
    Short (K:=K) (feeder a b f t) := by
  intro m s
  constructor
  · change Option a.Wire at s
    cases s <;> exact Nat.zero_le _
  intro x
  exact Nat.zero_le _

open Station
variable {X : Type} [LinearOrder X] [Fintype X] [Fintype I] [DecidableEq K]
    {w : Zone I X K} {q : Room w.plan.slot}

theorem resident_short (b : Stage w q) (A : I → I → K)
    (m : Inbox I K) (v : Locker q I K) (cold : X → Option I)
    (ps : List (Option I)) (g : Gear I X K) {r : Result (Parcel q I K)}
    (h : residentRender b A m v cold ps g = some r) : r.value.record.length ≤ 1 := by
  cases g <;> simp only [residentRender] at h <;> cases h
  · simp only [Parcel.choose]
    split_ifs <;> exact le_rfl
  · simp only [Parcel.branch]
    split
    · exact le_rfl
    simp only [Parcel.sideFork]
    split <;> exact le_rfl
  · simp only [residentLow]
    split
    · exact le_rfl
    simp only [Parcel.low]
    split <;> exact le_rfl
  · simp only [residentFlat]
    split <;> exact le_rfl
  · simp only [Parcel.walk]
    split <;> exact le_rfl
  · rename_i _ _ _ a
    cases a <;> exact Nat.zero_le _
  · exact Nat.zero_le _
  rename_i _ a _
  cases a <;> exact Nat.zero_le _

theorem desk_short (b : Stage w q) (A : I → I → K) :
    Short (deskChip b A) := by
  intro m s
  change Station q I K at s
  constructor
  · change (residentOut b A m s).value.2.length ≤ 1
    rw [residentOut]
    split
    · exact Nat.zero_le _
    next h => exact resident_short (readAt (granted b s.stock) 0) A m s.locker s.cold s.pending s.gear h
  intro x
  exact deposit_one s.locker _ _ _ _ _

theorem stage_short (b : Stage w q) (A : I → I → K)
    {v : Rig I K D (arrival w.matrix X)} (h : Brief v) :
    Brief (stageWires b A v) := by
  refine ⟨?_,?_,?_,?_,desk_short b A,?_,?_,h⟩
  · exact adapt_short (K:=K) _ _ _ _
  · exact fun _ _ => ⟨Nat.zero_le _,fun _ => Nat.zero_le _⟩
  · exact feeder_short (K:=K) _ _ _ _
  · exact feeder_short (K:=K) _ _ _ _
  · exact feeder_short (K:=K) _ _ _ _
  intro m s
  change Option (Envelope X I K) at s
  cases s <;> exact ⟨Nat.zero_le _,fun _ => Nat.zero_le _⟩

theorem track_short (A : I → I → K) (D : Type) {L : Finset I} {hs : List (Finset I)}
    (v : TrackList w q L hs) : Brief (trackWires w A D v) := by
  induction v with
  | last => exact ⟨adapt_short (K:=K) _ _ _ _,trivial⟩
  | next b _ ih => exact stage_short b A ih

theorem wheels_short (A : I → I → K) (D : Type) {hs : List (Finset I)}
    (g : Pilot w q hs) : Brief (wheels A g D) :=
  ⟨adapt_short (K:=K) _ _ _ _,adapt_short (K:=K) _ _ _ _,track_short A D g.body⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.Once
