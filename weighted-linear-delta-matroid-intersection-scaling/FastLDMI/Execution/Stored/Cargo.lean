import FastLDMI.Execution.Stored.Represent
import FastLDMI.Execution.Stored.Height

/-! # Denotation of a private cache with no callback arguments -/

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

abbrev StoredCache (T I K : Type) (n : ℕ) :=
  Option (Contents (Axes T I) (Cache.Aux T I n) K)

def place (σ : Slate.Solver K) : StoredCache T I K n → Cargo T I K
  | none => none
  | some d => Cache.stored (n:=n) (d.value σ)

def Resident (σ : Slate.Solver K) (n : ℕ) (z : Cargo T I K) :=
  ∃ d : StoredCache T I K n, place σ d = z

theorem empty (σ : Slate.Solver K) (n : ℕ) :
    Resident σ n (none : Cargo T I K) := ⟨none,rfl⟩

theorem recorded (σ : Slate.Solver K) (x : Dock T I K n) (s : CellAudit.Stored σ x)
    (g : ∃ k, ClosedAt k x) : Resident σ n (Cache.stored x) := by
  obtain ⟨c,h⟩ := (representable_iff σ x).mpr ⟨s,g⟩
  exact ⟨some c,congrArg (Cache.stored (n:=n)) h⟩

theorem resident_iff (σ : Slate.Solver K) (G : Cargo T I K) (n : ℕ) :
    Resident σ n G ↔ G = none ∨ ∃ w : Dock T I K n,
      G = Cache.stored w ∧ CellAudit.Stored σ w ∧ ∃ k, ClosedAt k w := by
  constructor
  · rintro ⟨d,rfl⟩
    cases d with
    | none => exact .inl rfl
    | some c => exact .inr ⟨_,rfl,c.sound σ,c.width,c.closed σ⟩
  · rintro (rfl | ⟨x,rfl,s,h⟩)
    · exact empty _ _
    exact recorded σ x s h

end
end FastLDMI.Saved
