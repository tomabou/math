import FastLDMI.Execution.Stored.Cargo

/-! # Cache data at a prescribed number of columns -/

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

/-- All cache arrays are stored on exactly L columns. -/
def ResidentAt (σ : Slate.Solver K) (n L : ℕ) (G : Cargo T I K) :=
  G = none ∨ ∃ d : Contents (Axes T I) (Cache.Aux T I n) K,
    d.width = L ∧ G = Cache.stored (n:=n) (d.value σ)

variable {G : Cargo T I K} {L : ℕ}

theorem ResidentAt.finite (s : ResidentAt σ n L G) : Resident σ n G := by
  rcases s with e | ⟨d,_,e⟩
  · exact ⟨none,e.symm⟩
  exact ⟨some d,e.symm⟩

theorem ResidentAt.sound (s : ResidentAt σ n L G) :
    G = none ∨ ∃ w : Dock T I K n, G = Cache.stored w ∧
      CellAudit.Stored σ w ∧ ClosedAt L w := by
  rcases s with e | ⟨d,t,e⟩
  · exact Or.inl e
  exact Or.inr ⟨_,e,d.sound σ,t ▸ d.closed σ⟩

theorem stored_injective {x y : Dock T I K n}
    (h : Cache.stored x = Cache.stored y) : x = y := by
  exact eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2

variable [DecidableEq K] {r : Rig T I K n}

theorem ResidentAt.kept (s : ResidentAt r.solver n L G) : Kept r G := by
  rcases s.sound with e | ⟨w,h,k,_⟩
  · exact Or.inl e
  exact Or.inr ⟨w,h,k⟩

end
end FastLDMI.Saved
