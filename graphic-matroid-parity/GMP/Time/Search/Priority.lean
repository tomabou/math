import Mathlib.Data.Prod.Lex

/-!
# Day, turn and ordered contacts

A position is a level and a permanent insertion slot. A contact takes
place on the sum of the two levels. On that day the higher position's
key is compared first. The key of the lower position breaks ties.
-/

namespace GMP.Search

abbrev Position := ℕ ×ₗ ℕ

namespace Position

def atSlot (p i : ℕ) : Position := toLex (p, i)
def level (x : Position) : ℕ := (ofLex x).1
def slot (x : Position) : ℕ := (ofLex x).2

@[simp] theorem level_slot (p i : ℕ) : level (atSlot p i) = p := rfl
@[simp] theorem slot_slot (p i : ℕ) : slot (atSlot p i) = i := rfl

theorem le_iff {x y : Position} :
    x ≤ y ↔ level x < level y ∨ level x = level y ∧ slot x ≤ slot y :=
  Prod.Lex.le_iff

theorem lt_iff {x y : Position} :
    x < y ↔ level x < level y ∨ level x = level y ∧ slot x < slot y :=
  Prod.Lex.lt_iff

theorem level_mono : Monotone level := Prod.Lex.monotone_fst_ofLex

end Position

open Position

abbrev Turn := ℕ ×ₗ Position
abbrev Priority := Turn ×ₗ Position

def turn (x y : Position) : Turn := toLex (level x + level y, x)
def oriented (x y : Position) : Priority := toLex (turn x y, y)
def priority (x y : Position) : Priority := oriented (max x y) (min x y)

theorem priority_comm (x y : Position) : priority x y = priority y x := by
  rw [priority, priority, max_comm, min_comm]

theorem priority_of_le {x y : Position} (hy : y ≤ x) :
    priority x y = oriented x y := by
  rw [priority, max_eq_left hy, min_eq_right hy]

theorem turn_strictMono_left (y : Position) : StrictMono fun x => turn x y := by
  intro x z h
  refine Prod.Lex.toLex_lt_toLex'.mpr ⟨Nat.add_le_add_right (level_mono h.le) _, ?_⟩
  exact fun _ => h

theorem turn_mono_right (x : Position) : Monotone (turn x) := by
  intro y z h
  refine Prod.Lex.toLex_le_toLex'.mpr ⟨Nat.add_le_add_left (level_mono h) _, ?_⟩
  exact fun _ => le_rfl

theorem oriented_strictMono_left (y : Position) : StrictMono fun x => oriented x y := by
  intro x z h
  exact Prod.Lex.toLex_lt_toLex.mpr (.inl (turn_strictMono_left _ h))

theorem oriented_strictMono_right (x : Position) : StrictMono (oriented x) := by
  intro y z h
  exact Prod.Lex.toLex_lt_toLex'.mpr ⟨turn_mono_right _ h.le, fun _ => h⟩

/-- Decreasing one endpoint always precedes the current test. This
includes a change of which side plays the high role. -/
theorem priority_strictMono_left (y : Position) : StrictMono fun x => priority x y := by
  intro x z h
  change priority x y < priority z y
  rcases le_total y x with h₁ | h₁
  · rw [priority_of_le h₁, priority_of_le (h₁.trans h.le)]
    exact oriented_strictMono_left _ h
  rw [priority_comm x, priority_of_le h₁]
  rcases le_total z y with h₂ | h₂
  · rw [priority_comm z, priority_of_le h₂]
    exact oriented_strictMono_right _ h
  rw [priority_of_le h₂]
  rcases h₁.eq_or_lt with rfl | h₃
  · exact oriented_strictMono_left _ h
  exact (oriented_strictMono_right _ h₃).trans_le
    ((oriented_strictMono_left _).monotone h₂)

theorem priority_strictMono_right (x : Position) : StrictMono (priority x) := by
  intro y z h
  rw [priority_comm x y, priority_comm x z]
  exact priority_strictMono_left _ h

/-- The physical contact graph need only be correct across blocks.
Old internal contacts can remain in this relation. -/
structure Contacts (B : Type*) where
  edge : Position → Position → Prop
  block : Position → B

namespace Contacts

variable {B : Type*} {G : Contacts B} {x y : Position}

/-- Earlier physical contacts are now internal. -/
structure First (G : Contacts B) (x y : Position) : Prop where
  edge : G.edge x y
  separate : G.block x ≠ G.block y
  earlier : ∀ ⦃a b⦄, G.edge a b → priority a b < priority x y → G.block a = G.block b

/-- On every biclique through a first contact, one endpoint must be
minimal. No bipartite or level assumption is needed for this step. -/
theorem First.biclique (h : G.First x y) {X Y : Position → Prop}
    (hx : X x) (hy : Y y) (full : ∀ {a b}, X a → Y b → G.edge a b) :
    (∀ a, X a → x ≤ a) ∨ (∀ b, Y b → y ≤ b) := by
  by_cases left : ∀ a, X a → x ≤ a
  · exact .inl left
  right
  push Not at left
  obtain ⟨a,ha,hax⟩ := left
  intro b hb
  refine le_of_not_gt ?_
  intro hby
  have exb := h.earlier (full hx hb) (priority_strictMono_right _ hby)
  have eay := h.earlier (full ha hy) (priority_strictMono_left _ hax)
  have eab := h.earlier (full ha hb)
    ((priority_strictMono_left _ hax).trans (priority_strictMono_right _ hby))
  exact h.separate (exb.trans (eab.symm.trans eay))

end Contacts
end GMP.Search
