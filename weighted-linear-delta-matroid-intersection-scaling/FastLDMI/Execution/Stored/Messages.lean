import FastLDMI.Execution.Stored.Cargo

/-! # Finite representations of the three request and answer records -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Saved
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Global.Slate Global.Finder Global.Spoke CellAudit
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 370000
set_option linter.unusedSectionVars false

variable {A B C X Y K V W T I : Type} {m i n x y N u : ℕ}
variable [DecidableEq V] [DecidableEq W] [Field K] {σ : Slate.Solver K}
open Global.Cache Roster
variable [DecidableEq T] [DecidableEq I]
local notation "Ix" => Axes T I
local notation "Ax" => Cache.Aux T I n

abbrev PayloadData (T I K : Type) (n : ℕ) :=
  Tier.Panel.Memory T I K × (Square T I K × Mat (Axes T I) K) × StoredCache T I K n
abbrev RequestData (T I K : Type) (n : ℕ) :=
  Arbor.Store (Axes T I) K × StoredCache T I K n × Finset T × ℕ × ℕ
abbrev SeenData (T I K : Type) (n : ℕ) :=
  Arbor.Store (Axes T I) K × Square T I K ×
    ((Axes T I) → Recipe (Axes T I) (Cache.Aux T I n) K) × Finset T × ℕ × ℕ

def denotePacket (σ : Slate.Solver K) (v : PayloadData T I K n) : Packet T I K :=
  (v.1,v.2.1,place σ v.2.2)

def denoteRequest (σ : Slate.Solver K) (v : RequestData T I K n) : Rig.Request T I K :=
  (v.1,place σ v.2.1,v.2.2)

def denoteSeen (σ : Slate.Solver K) (v : SeenData T I K n) : Rig.Exposed T I K :=
  (v.1,v.2.1,plot σ v.2.2.1,v.2.2.2)

theorem packet_view {x : Packet T I K} (h : Resident σ n x.2.2) :
    ∃ v : PayloadData T I K n, denotePacket σ v = x := by
  obtain ⟨c,e⟩ := h
  exact ⟨(x.1,x.2.1,c),congrArg (fun r => (x.1,x.2.1,r)) e⟩

theorem request_view {x : Rig.Request T I K} (h : Resident σ n x.2.1) :
    ∃ v : RequestData T I K n, denoteRequest σ v = x := by
  obtain ⟨c,e⟩ := h
  exact ⟨(x.1,c,x.2.2),congrArg (fun r => (x.1,r,x.2.2)) e⟩

theorem seen_view {x : Rig.Exposed T I K} (h : Supplied σ Ax x.2.2.1) :
    ∃ v : SeenData T I K n, denoteSeen σ v = x := by
  obtain ⟨c,e⟩ := (supplied_iff _ _ _).mp h
  exact ⟨(x.1,x.2.1,c,x.2.2.2),congrArg (fun r => (x.1,x.2.1,r,x.2.2.2)) e⟩

end
end FastLDMI.Saved
