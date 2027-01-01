import FastLDMI.Execution.Locals.Traversal

/-! # All table addresses and all membership bits are forced by the scan -/

open LDMI
namespace FastLDMI.Locals
open CallTree Global Tier Tier.Panel Numeric Numeric.Entry Boundary
noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3600
set_option maxHeartbeats 320000

variable {Γ Δ E A B C K : Type} {m i : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
local notation "Mem" => Archive m i K
local notation "Pg" => Raw.Page m i K
local notation "TreeStore" => Arbor.Store V K
local notation "Snap" => Install.Snapshot T I K
local notation "SceneT" => Scene T I K W
variable {p : Bank m i K}

variable [DecidableEq B] {r : B → A → Tape m i K → Prop} {f : B → Script p A}

theorem written_table (e : ∀ j a t, r j a t ↔ a = (f j).value ∧ t = (f j).tape)
    (d : Axis B) (a : B → A) (l : Tape m i K) :
    Written d r (fun j => some (a j)) l ↔
      a = (Script.table d f).value ∧ l = (Script.table d f).tape := by
  rw [written_iff e,fill_exact]
  dsimp only
  rw [Prod.mk.injEq]
  refine and_congr ?_ eq_comm
  exact ⟨fun h => funext fun j => (Option.some.inj (congrFun h j)).symm,
    by rintro rfl; rfl⟩

def bitsOf (s : Finset B) (j : B) : Option Bool := some (decide (j ∈ s))

theorem bitsOf_inj : Function.Injective (bitsOf (B := B)) := by
  intro s t h
  ext j
  have g := Option.some.inj (congrFun h j)
  exact (decide_eq_true_iff.symm.trans (by rw [g]; exact decide_eq_true_iff))

theorem written_mask {g : B → Script p Bool} {u : B → Bool → Tape m i K → Prop}
    (e : ∀ j a t, u j a t ↔ a = (g j).value ∧ t = (g j).tape)
    (d : Axis B) (a : Finset B) (l : Tape m i K) :
    Written d u (bitsOf a) l ↔
      a = (Script.mask d g).value ∧ l = (Script.mask d g).tape := by
  rw [written_iff e,mask_exact]
  dsimp only
  rw [Prod.mk.injEq]
  exact and_congr (bitsOf_inj.eq_iff.trans eq_comm) eq_comm

end
end FastLDMI.Locals
