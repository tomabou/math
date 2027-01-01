import FastLDMI.Execution.Locals.Write

/-! # A finite derivation for each scan, coupled to its actual writes -/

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

section Rows
variable [DecidableEq B]

inductive Traverse (r : B → A → Tape m i K → Prop) :
    List B → (B → Option A) → (B → Option A) → Tape m i K → Prop
  | stop (old) : Traverse r [] old old [.unit .test]
  | row {j js old a t out u} : r j a t →
      Traverse r js (Function.update old j (some a)) out u →
      Traverse r (j::js) old out
        ([.unit .test,.unit .index] ++ t ++ [.unit .write,.unit .advance] ++ u)

variable {r : B → A → Tape m i K → Prop} {f : B → Script p A}

theorem traversal (e : ∀ j a t, r j a t ↔ a = (f j).value ∧ t = (f j).tape)
    (l : List B) (old out : B → Option A) (u : Tape m i K) :
    Traverse r l old out u ↔ visit f l old = (out,u) := by
  constructor
  · intro h
    induction h with
    | stop => rfl
    | row h _ ih =>
      obtain ⟨rfl,rfl⟩ := (e _ _ _).mp h
      rw [visit,ih]
  · intro h
    have run : ∀ xs w, Traverse r xs w (visit f xs w).1 (visit f xs w).2 := by
      intro xs w
      induction xs generalizing w with
      | nil => exact .stop _
      | cons j js ih =>
        rw [visit]
        exact .row ((e j _ _).mpr ⟨rfl,rfl⟩) (ih _)
    have d := run l old
    rw [h] at d
    exact d

def Written (d : Axis B) (r : B → A → Tape m i K → Prop)
    (out : B → Option A) (t : Tape m i K) : Prop :=
  ∃ u, Traverse r d.indices (fun _ => none) out u ∧
    t = [.unit .setup,.unit .load,.unit .index] ++ u

theorem written_iff (e : ∀ j a t, r j a t ↔ a = (f j).value ∧ t = (f j).tape)
    (d : Axis B) (out : B → Option A) (t : Tape m i K) :
    Written d r out t ↔ fill d f (fun _ => none) = (out,t) := by
  simp only [Written,traversal e,fill]
  generalize visit f d.indices (fun _ => none) = z
  obtain ⟨v,w⟩ := z
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨_,⟨h,rfl⟩,rfl⟩
    exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨_,⟨h,rfl⟩,rfl⟩

end Rows

end
end FastLDMI.Locals
