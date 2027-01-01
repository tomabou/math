import FastLDMI.Execution.Stored.Recipe

/-! # Exact characterization of cached and exposed tables by finite descriptions -/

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

theorem recipe_of_origin {t : Slate.Item V W K} (h : Born σ t) :
    ∃ e : Recipe V W K, e.item σ = t := by
  induction h with
  | leaf a q i => exact ⟨.leaf a q i,rfl⟩
  | node a b p D u h ih =>
    choose e k using ih
    refine ⟨.node a b p D e,?_⟩
    rw [← show (fun i => (e i).item σ) = u from funext k]
    rfl

theorem origin_iff (σ : Slate.Solver K) (t : Slate.Item V W K) :
    Born σ t ↔ ∃ e : Recipe V W K, e.item σ = t := by
  refine ⟨recipe_of_origin,?_⟩
  rintro ⟨e,rfl⟩
  exact e.origin σ

def plot (σ : Slate.Solver K) (e : V → Recipe V W K) (j : V) := ((e j).item σ).cell

theorem supplied_iff (σ : Slate.Solver K) (W : Type) [DecidableEq W]
    (x : V → Spoke.Cell V K) :
    Supplied σ W x ↔ ∃ e : V → Recipe V W K, plot σ e = x := by
  constructor
  · rintro ⟨u,k,h⟩
    choose e eq using fun i => recipe_of_origin (k i)
    refine ⟨e,?_⟩
    rw [h]
    funext i
    exact congrArg Slate.Item.cell (eq i)
  rintro ⟨e,rfl⟩
  exact ⟨fun i => (e i).item σ,fun i => (e i).origin σ,rfl⟩

end
end FastLDMI.Saved
