import FastLDMI.HI.Install

/-!
# Stable rank passes

A rank is the position of an index in a total order. A stable pass
uses one bounded integer key, leaving ties in their previous order.
Five or fewer such passes suffice for the initial order and for every
update. The position formula here specifies a pass extensionally.
-/
namespace FastLDMI.HI
open Finset

variable {U : Type} [Fintype U]
variable {r k : U → ℕ} {i j : U}

/-- Stable tie-breaking by the previous rank. -/
def precedes (r k : U → ℕ) (i j : U) :=
  k i < k j ∨ (k i = k j ∧ r i < r j)

instance (r k : U → ℕ) (i j : U) : Decidable (precedes r k i j) := by
  unfold precedes
  infer_instance

def pass (r k : U → ℕ) (i : U) :=
  (univ.filter (fun j => precedes r k j i)).card

namespace pass

theorem bounded (r k : U → ℕ) (i : U) : pass r k i < Fintype.card U := by
  rw [← card_univ]
  apply card_lt_card
  refine ⟨subset_univ _,?_⟩
  intro bad
  have := (mem_filter.mp (bad (mem_univ i))).2
  simp [precedes] at this

theorem strict (lt : precedes r k i j) : pass r k i < pass r k j := by
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨m,e⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨m,by unfold precedes at *; omega⟩
  intro bad
  have := (mem_filter.mp (bad (mem_filter.mpr ⟨mem_univ i,lt⟩))).2
  simp [precedes] at this

theorem le_iff : pass r k i ≤ pass r k j ↔
    k i < k j ∨ (k i = k j ∧ r i ≤ r j) := by
  constructor
  · intro le
    have no := mt strict (not_lt.mpr le)
    unfold precedes at no
    omega
  intro h
  apply card_le_card
  intro z hz
  obtain ⟨m,e⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨m,by unfold precedes at *; omega⟩

theorem lt_iff : pass r k i < pass r k j ↔
    k i < k j ∨ (k i = k j ∧ r i < r j) := by
  rw [← not_le,le_iff]
  omega

theorem inj (e : Function.Injective r) (k : U → ℕ) : Function.Injective (pass r k) := by
  intro i j eq
  have a := le_iff.mp eq.le
  have b := le_iff.mp eq.ge
  exact e (by omega)

theorem by_key (r : U → ℕ) (lt : k i < k j) : pass r k i < pass r k j :=
  lt_iff.mpr (.inl lt)

theorem stable (eq : k i = k j) : pass r k i ≤ pass r k j ↔ r i ≤ r j := by
  simp [le_iff,eq]

theorem stable_lt (eq : k i = k j) : pass r k i < pass r k j ↔ r i < r j := by
  simp [lt_iff,eq]

end pass

variable [DecidableEq U]
/-- X are the new high labels, Y is empty or a new tip, c is the old
parent of that tip and first is the tie-breaking retired entrance. -/
def tieKey (Y : Finset U) (first i : U) : ℕ :=
  if i ∈ Y then 2 else if i = first then 0 else 1

def rowKey (r : U → ℕ) (p : U → U) (X Y : Finset U) (c i : U) : ℕ :=
  if i ∈ X then Fintype.card U - r (p i) else r (if i ∈ Y then c else i)

def freshKey (X : Finset U) (i : U) : ℕ := if i ∈ X then 1 else 0

def bandKey (d : ℕ) (assigned : Finset U) (level : U → ℕ) (i : U) : ℕ :=
  if i ∈ assigned then level i else d+1

def place (r level : U → ℕ) (d : ℕ) (assigned X Y : Finset U)
    (c first : U) (p : U → U) : U → ℕ :=
  pass (pass (pass (pass r (tieKey Y first)) (rowKey r p X Y c)) (freshKey X))
    (bandKey d assigned level)

theorem place_inj {level : U → ℕ} {d : ℕ} {A X Y : Finset U} {c f : U} {p : U → U}
    (h : Function.Injective r) : Function.Injective (place r level d A X Y c f p) :=
  pass.inj (pass.inj (pass.inj (pass.inj h _) _) _) _

theorem place_bound (r level : U → ℕ) (d : ℕ) (A X Y : Finset U)
    (c f : U) (p : U → U) (i : U) : place r level d A X Y c f p i < Fintype.card U :=
  pass.bounded .. 

end FastLDMI.HI
