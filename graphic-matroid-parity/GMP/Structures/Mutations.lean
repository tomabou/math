import GMP.Structures.Auto
import Mathlib.Data.Multiset.MapFold

/-!
# Synchronized updates of a collection

An elementary message toggles one record. A patch removes at most two
and inserts at most one. The same operator can be used on storage
implementations with different invariants, through a simulation relation.
The patch deletes before reusing a slot.
-/

namespace GMP.Structures.Mutations

open GMP.Cost

abbrev Command (A : Type) := Bool × A
abbrev Maybe (A : Type) := Bool × A
abbrev Patch (A : Type) := Maybe A × Maybe A × Maybe A
abbrev Handler (A S : Type) := S × Command A → Run S

variable {A S F : Type}

def Toggle (cmd : Command A) (x y : Multiset A) : Prop :=
  if cmd.1 then y = cmd.2 ::ₘ x else x = cmd.2 ::ₘ y

def contents (slot : Maybe A) : Multiset A := if slot.1 then {slot.2} else 0

def Effect (p : Patch A) (x y : Multiset A) : Prop :=
  ∃ z, x = contents p.1 + (contents p.2.1 + z) ∧ y = contents p.2.2 + z

def opt (u : Handler A S) (add : Bool) (x : S × Maybe A) : Run S :=
  branch (ret x.2.1) (fun _ => u (x.1,add,x.2.2)) (fun _ => ret x.1)

def applyPatch (u : Handler A S) (x : S × Patch A) : Run S :=
  Cost.bind (frame (opt u false) (x.2.2,x.1,x.2.1)) fun y =>
  Cost.bind (frame (opt u false) (y.1.2,y.2,y.1.1)) fun z =>
  opt u true (z.2,z.1)

section
variable [Field F] [DecidableEq F] {u : Handler A S}

theorem opt_checked (a : Scalar F A) (h : Checked F u) (b : Bool) :
    Checked F (opt u b) := by certify_cost

theorem patch_checked (a : Scalar F A) (h : Checked F u) :
    Checked F (applyPatch u) := by
  certify_cost [opt_checked a h true,opt_checked a h false]

end

structure Supports (u : Handler A S) (L : Multiset A → Prop)
    (R : S → Multiset A → Prop) (budget : ℕ) : Prop where
  smaller : ∀ {x y}, y ≤ x → L x → L y
  change : ∀ {s x y c}, R s x → L x → L y → Toggle c x y →
    R (u (s,c)).1 y ∧ (u (s,c)).2 ≤ budget

namespace Supports

variable {u : Handler A S} {L : Multiset A → Prop} {R : S → Multiset A → Prop}
  {budget : ℕ} (h : Supports u L R budget) {s : S} {x y : Multiset A}

include h

theorem minus {v : Maybe A} (r : R s x) (l : L x) (e : x = contents v + y) :
    R (opt u false (s,v)).1 y ∧ (opt u false (s,v)).2 ≤ budget+1 := by
  obtain ⟨b,a⟩ := v
  cases b
  · simp [contents] at e
    subst y
    exact ⟨r, Nat.le_add_left _ _⟩
  · have k : L y := h.smaller (e ▸ Multiset.le_add_left _ _) l
    have j := h.change (c := (false,a)) r l k (by simpa [Toggle,contents] using e)
    exact ⟨j.1,by simpa [opt,branch,ret] using Nat.add_le_add_right j.2 1⟩

theorem plus {v : Maybe A} (r : R s x) (l : L y) (e : y = contents v + x) :
    R (opt u true (s,v)).1 y ∧ (opt u true (s,v)).2 ≤ budget+1 := by
  obtain ⟨b,a⟩ := v
  cases b
  · simp [contents] at e
    subst y
    exact ⟨r, Nat.le_add_left _ _⟩
  · have k : L x := h.smaller (e ▸ Multiset.le_add_left _ _) l
    have j := h.change (c := (true,a)) r k l (by simpa [Toggle,contents] using e)
    exact ⟨j.1,by simpa [opt,branch,ret] using Nat.add_le_add_right j.2 1⟩

theorem patch {p : Patch A} (r : R s x) (l : L x) (k : L y) (e : Effect p x y) :
    R (applyPatch u (s,p)).1 y ∧ (applyPatch u (s,p)).2 ≤ 3*budget+5 := by
  obtain ⟨z,rfl,rfl⟩ := e
  have a := h.minus (v := p.1) (y := contents p.2.1 + z) r l rfl
  have b := h.minus (v := p.2.1) (y := z) a.1 (h.smaller (Multiset.le_add_left _ _) l) rfl
  have c := h.plus (v := p.2.2) b.1 k rfl
  refine ⟨c.1,?_⟩
  simp only [applyPatch,Cost.bind,frame]
  omega

end Supports
end GMP.Structures.Mutations
