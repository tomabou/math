import FastLDMI.Execution.Stored.Input

/-! # Data-only boundary arguments for grid, pivot, search, update and pricing -/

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
local notation "Rows" => Tips m i
local notation "Cols" => Fin i
local notation "Pos" => Axes (Tips m i) (Fin i)
local notation "SlotsT" => Cache.Aux (Tips m i) (Fin i) n
local notation "MemT" => Archive m i K
variable {P : Cargo (Tips m i) (Fin i) K → Prop} {Q : Cache.Rig.Exposed (Tips m i) (Fin i) K → Prop}

inductive Line (m i : ℕ) (K : Type) (n : ℕ) : Type 1 where
  | unit (x : Boundary.UnitOp)
  | mount (a : Matrix (Axes (Tips m i) (Fin i)) (Axes (Tips m i) (Fin i)) K ×
      (Axes (Tips m i) (Fin i) → ℤ))
  | grid (s : Entry.Seed m i K) (j : Tips m i)
  | pivot (a : Mat (Axes (Tips m i) (Fin i)) K) (s : Finset (Axes (Tips m i) (Fin i)))
  | update (l : Finset (Tips m i)) (u : Arbor.Store (Axes (Tips m i) (Fin i)) K)
      (c : StoredCache (Tips m i) (Fin i) K n)
  | probe (l : Finset (Tips m i)) (u : Arbor.Store (Axes (Tips m i) (Fin i)) K)
  | search (k : Boundary.Choice) (l : Finset (Tips m i)) (b : Tips m i → ℤ)
      (w : Fin i → ℤ) (f : Tier.Install.Snapshot (Tips m i) (Fin i) K)
  | price (a : Fin i → ℤ) (x y : Archive m i K)

def Line.lower (σ : Slate.Solver K) : Line m i K n → Boundary.Line m i K
  | .unit x => .unit x
  | .mount a => .method (.mount a)
  | .grid s j => .method (.grid s j)
  | .pivot a s => .method (.pivot a s)
  | .update l u c => .method (.update l u (place σ c))
  | .probe l u => .method (.probe l u)
  | .search k l b w f => .method (.search k l b w f)
  | .price a x y => .method (.price a x y)

def SafeLine (P : Cargo Rows Cols K → Prop) : Boundary.Line m i K → Prop
  | .method (.update _ _ c) => P c
  | _ => True

theorem line_view {x : Boundary.Line m i K} (h : SafeLine (Resident σ n) x) :
    ∃ d : Line m i K n, d.lower σ = x := by
  cases x with
  | unit z => exact ⟨.unit z,rfl⟩
  | method g =>
    cases g with
    | mount a => exact ⟨.mount a,rfl⟩
    | grid s j => exact ⟨.grid s j,rfl⟩
    | pivot a s => exact ⟨.pivot a s,rfl⟩
    | update l u c =>
      obtain ⟨a,e⟩ := show Resident σ n c from h
      exact ⟨.update l u a,congrArg (fun v => Boundary.Line.method (.update l u v)) e⟩
    | probe l u => exact ⟨.probe l u,rfl⟩
    | search k l b w f => exact ⟨.search k l b w f,rfl⟩
    | price a x y => exact ⟨.price a x y,rfl⟩

end
end FastLDMI.Saved
