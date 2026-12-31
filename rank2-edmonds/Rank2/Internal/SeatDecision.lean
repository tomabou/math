import Rank2.Internal.SeatPotential
import Rank2.History.Start
import Rank2.Large.Flow

/-!
# Executing the history renewal decision

Visit counts are compared using integer addition and two inequalities.
If a visit does not promote the cell, compute both exact forest
potentials and compare the difference with the ticket. The resulting
label determines both the history transition and the actual cache write.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.History.Meter
open Internal Forest
open scoped Classical
variable {m p b k i w : ℕ} {I : Type} {K : Type} [Field K] [DecidableEq K]
  {g : Gauge K} {W : Wire} {x : W K}

variable {a : Shelf m k} {t : Handle m} {Y : Archive k} {S : Area m}

inductive Action
  | promote
  | replace
  | retain

def selected (a : Shelf m k) (t : Handle m) (Y : Archive k) : Action :=
  if a.due t.key then .promote else
  if ticket k ≤ a.drop t Y then .replace else .retain

def target (a : Shelf m k) (t : Handle m) : Action → Option ℕ
  | .promote => some t.key
  | .replace => some (a.home t)
  | .retain => none

def refresh (a : Shelf m k) (t : Handle m) (c : Cell m k) : Action → Shelf m k
  | .promote => a.save t.key c
  | .replace => (a.tick t.key).save (a.home t) c
  | .retain => a.tick t.key

def updated (a : Shelf m k) (t : Handle m) (s : Layout m (slots k)) (U : Area m)
    (Y : Archive k) (f : Action) : Shelf m k :=
  let a' := refresh a t ⟨s,Y⟩ f
  a'.extend (a'.home t) U

theorem target_eq : target a t (selected a t Y) = a.whereTo t Y := by
  rw [selected,Shelf.whereTo]
  split
  · rfl
  split <;> rfl

theorem updated_eq :
    updated a t (a.proposed t S) (Shelf.piece t S) Y (selected a t Y) = a.post t S Y := by
  rw [selected,Shelf.post,Shelf.renew]
  split
  · rfl
  split <;> rfl

def due (a : Shelf m k) (t : Handle m) : Code W Flag :=
  let r := Code.plus (.number (a.item t.key).visits) (.number 1)
  Frag.both (.le r (.number k)) (.le (.number k) r)

theorem due_ok (g : Gauge K) (x : W K) (a : Shelf m k) (t : Handle m) :
    Tests g (due a t) x (a.due t.key) 12 0 := by
  have hr := (Cost.number g x (a.item t.key).visits).plus (Cost.number g x 1)
  have hk := Cost.number g x k
  exact ((hr.le hk).both (hk.le hr)).iff le_antisymm_iff.symm

def enough (a : Shelf m k) (t : Handle m) (Y : Archive k) : Code W Flag :=
  .le (.number (ticket k)) (.minus (potential (a.old t).mem) (potential Y))

theorem enough_ok (g : Gauge K) (x : W K) (a : Shelf m k) (t : Handle m) (Y : Archive k) :
    Tests g (enough a t Y) x (ticket k ≤ a.drop t Y) (2*bill (slots k)+3) 0 := by
  have hd := (potential_ok g x (a.old t).mem).minus (potential_ok g x Y)
  exact ((Cost.number g x (ticket k)).le hd).weaken (by omega) le_rfl

open Large Large.Flow

def renew (a : Shelf m k) (t : Handle m) (Y : Archive k) : Large.Flow W W Action :=
  Large.Flow.test (due a t) (ret .promote)
    (Large.Flow.test (enough a t Y) (ret .replace) (ret .retain))

def cost (k : ℕ) := 2*bill (slots k)+17

theorem renew_ok (g : Gauge K) (x : W K) (a : Shelf m k) (t : Handle m) (Y : Archive k) :
    Holds (renew a t Y) (height g) x x (selected a t Y) (cost k) 0 := by
  have ht := due_ok g x a t
  have hg := enough_ok g x a t Y
  rw [selected]
  by_cases hu : a.due t.key
  · rw [ite_eq_left hu]
    exact (test_yes (ht.flag true (by simp [hu])).run (ret_spec ..)).weaken
      (by unfold cost;omega) le_rfl
  rw [ite_eq_right hu]
  have hf := (ht.flag false (by simp [hu])).run
  by_cases hc : ticket k ≤ a.drop t Y
  · rw [ite_eq_left hc]
    exact (test_no hf (test_yes (hg.flag true (by simp [hc])).run (ret_spec ..))).weaken
      (by unfold cost;omega) le_rfl
  rw [ite_eq_right hc]
  exact (test_no hf (test_no (hg.flag false (by simp [hc])).run (ret_spec ..))).weaken
    (by unfold cost;omega) le_rfl

end Rank2.Local.History.Meter
