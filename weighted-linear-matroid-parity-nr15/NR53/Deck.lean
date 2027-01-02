import NR53.PoolPull
import NR53.ConcatCost
import NR53.ScanIds

/-! A common directory for both sides. Positions, grades and owner labels are scalar records. First enumerate selected slots, then re-expand each variable to every candidate of its original grade. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Substitute
variable {F : Type} [Field F]

section

abbrev Card := (Bool × Bool × Bool) × ℕ × ℤ × Bool × ℕ
abbrev Deck := ℕ × Mem Card
namespace Deck
variable (x : Deck) (b : Bool)

def used (i : ℕ) := (x.2 i).1.1
def row (i : ℕ) := (x.2 i).1.2.1
def flex (i : ℕ) := (x.2 i).1.2.2
def owner (i : ℕ) := (x.2 i).2.1
def grade (i : ℕ) := (x.2 i).2.2.1
def bypass (i : ℕ) := (x.2 i).2.2.2.1
def num (i : ℕ) := (x.2 i).2.2.2.2

def take (i : ℕ) := x.used i && decide (x.row i = b)
def heads := enumerate (x.take b) x.1
def n := (x.heads b).1
def atSlot (j : ℕ) := (x.heads b).2 j

def fits (i k : ℕ) := x.flex i && x.flex k && decide (x.row i = x.row k) &&
    decide (x.owner i = x.owner k) && decide (x.grade i = x.grade k)

def group (j : ℕ) := enumerate (x.fits (x.atSlot b j)) x.1
def groups := tab (0,fun _ => 0) (x.n b) (x.group b)
def len (j : ℕ) := (x.groups b j).1
def records := Concat.cat (0,0) (x.len b)
  (fun j i => (j,(x.groups b j).2 i)) (x.n b)
def tail := (x.records b).1
def t := x.n b + x.tail b
def slot (k : ℕ) :=
  if k < x.n b then k else ((x.records b).2 (k-x.n b)).1
def pos (k : ℕ) :=
  if k < x.n b then x.atSlot b k else ((x.records b).2 (k-x.n b)).2
def active (j : ℕ) := x.flex (x.atSlot b j)
def free (j : ℕ) := x.bypass (x.atSlot b j)
def first (k : ℕ) :=
  if k < x.n b then !(x.active b k)
  else decide (x.pos b k = x.atSlot b (x.slot b k))

def pool (F : Type) [Field F] : Pool F :=
  let n := x.n b
  let t := x.t b
  ((n,t),tab 0 t (x.slot b),tab 0 t (x.pos b),tab false n (x.active b),
    tab false n (x.free b),tab 0 t (fun k => if x.first b k then 1 else 0))

variable {x b} {i k j : ℕ}

theorem taken (h : j < x.n b) :
    x.atSlot b j < x.1 ∧ x.used (x.atSlot b j) = true ∧ x.row (x.atSlot b j) = b := by
  simpa [take,atSlot,heads] using (enumerate_spec (x.take b) x.1).valid j h

theorem located (h : i < x.1) (a : x.used i = true) (c : x.row i = b) :
    ∃! j : Fin (x.n b), x.atSlot b j.val = i := by
  have r := enumerate_spec (x.take b) x.1
  obtain ⟨j,t,e⟩ := r.all i h (by simp [take,a,c])
  exact ⟨⟨j,t⟩,e,fun k f => Fin.ext (r.inject _ k.isLt _ t (f.trans e.symm))⟩

theorem group_ok (h : j < x.n b) :
    Lists (x.fits (x.atSlot b j)) x.1 (x.groups b j) := by
  rw [groups,tab_in _ _ h]
  exact enumerate_spec _ _

theorem serial : x.tail b = Concat.width (x.len b) (x.n b) := Concat.number _ _ _ _

theorem fits_iff : x.fits i k = true ↔ x.flex i = true ∧ x.flex k = true ∧
    x.row i = x.row k ∧ x.owner i = x.owner k ∧ x.grade i = x.grade k := by
  simp [fits,and_assoc]

end Deck

end

/-! The selected array, with its original labels, determines both sides and a unique position in the selected set. -/
namespace Deck
variable {x : Deck} {b : Bool} {i k j u : ℕ}
variable {K : Type} {f : K → ℕ}

structure Names (x : Deck) (f : K → ℕ) : Prop where
  inj : Function.Injective f
  bound : ∀ v, f v < x.1
  used : ∀ v, x.used (f v) = true
  cover : ∀ i < x.1, x.used i = true → ∃ v, f v = i

namespace Names
variable (g : Names x f)

def key (b : Bool) (j : Fin (x.n b)) :=
  (g.cover _ (taken j.isLt).1 (taken j.isLt).2.1).choose

theorem label (j : Fin (x.n b)) : f (g.key b j) = x.atSlot b j.val :=
  (g.cover _ (taken j.isLt).1 (taken j.isLt).2.1).choose_spec

theorem side (j : Fin (x.n b)) : x.row (f (g.key b j)) = b := by
  rw [g.label]; exact (taken j.isLt).2.2

theorem injective (b : Bool) : Function.Injective (g.key b) := by
  intro i j e
  have r : x.atSlot b i.val = x.atSlot b j.val := by rw [← g.label,← g.label,e]
  exact Fin.ext ((enumerate_spec (x.take b) x.1).inject _ i.isLt _ j.isLt r)

theorem contains_key {v : K} (h : x.row (f v) = b) : ∃ j, g.key b j = v := by
  obtain ⟨j,p,_⟩ := located (g.bound v) (g.used v) h
  exact ⟨j,g.inj ((g.label j).trans p)⟩

def combined (r : x.n false = x.n true) : Fin (x.n true) ⊕ Fin (x.n true) ≃ K :=
  let w := finCongr r.symm
  Equiv.ofBijective (Sum.elim (g.key true) (g.key false ∘ w)) (by
    constructor
    · rintro (a|a) (c|c) e
      · exact congrArg Sum.inl (g.injective _ e)
      · change g.key true a = g.key false (w c) at e
        have t := g.side a
        rw [e,g.side] at t
        contradiction
      · change g.key false (w a) = g.key true c at e
        have t := g.side c
        rw [← e,g.side] at t
        contradiction
      · exact congrArg Sum.inr (w.injective (g.injective _ e))
    · intro v
      cases t : x.row (f v) with
      | false =>
        obtain ⟨j,y⟩ := g.contains_key t
        exact ⟨.inr (w.symm j),by simp [y]⟩
      | true =>
        obtain ⟨j,y⟩ := g.contains_key t
        exact ⟨.inl j,y⟩)

theorem left (r : x.n false = x.n true) (i : Fin (x.n true)) :
    f (g.combined r (.inl i)) = x.atSlot true i.val := g.label i

theorem right (r : x.n false = x.n true) (i : Fin (x.n true)) :
    f (g.combined r (.inr i)) = x.atSlot false i.val := g.label (finCongr r.symm i)
end Names

end Deck

end NR53.Recovery
