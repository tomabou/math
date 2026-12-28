import GMP.Near.Prefix.Install

/-!
# Shared child records

Separate parent lists may address the same bin. A reference is
a scalar bin index, so changing a cursor in a shared bin does not
require writing to any of the reference lists.
-/

namespace GMP.Near.Prefix

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode

abbrev Links := Array ℕ

variable {E : Type}

def indirect (b : Backend E) (v : (Links × E) × ℕ) : Run ((Links × E) × Pair) :=
  Cost.bind (Cost.read v.1.1 v.2 0) fun i =>
  let z := b.get (v.1.2,i)
  (((v.1.1,z.1.1),z.1.2),z.2)

theorem checkedIndirect (b : Backend E) : Checked Bit (indirect b) := by
  have pre : Move Bit (fun v : ((Links × E) × ℕ) × ℕ => (v.1.1.1,v.1.1.2,v.2)) :=
    .comp (.split .fst .arg) .assoc
  exact .bind (.read .index (.fst (.fst .arg)) (.snd .arg) (.lit .index 0))
    (.output (.input pre (.frame b.checkedGet)) .unassoc)

def Backend.indirect (b : Backend E) : Backend (Links × E) where
  get := Prefix.indirect b
  same v := b.same (v.1.2,v.2)
  checkedSame := .input (.pair (.snd (.fst .arg)) (.snd .arg)) b.checkedSame
  checkedGet := checkedIndirect b

def World.indirect (W : World E) (r : Links) : World (Links × E) where
  count := r.size
  member j := W.member (load r j)
  color := W.color
  valid s := s.1 = r ∧ W.valid s.2
  bank s := W.bank s.2

def Points (W : World E) (r : Links) := ∀ i, i < r.size → load r i < W.count

variable {W U : World E} {b : Backend E} {r : Links} {C i : ℕ}

theorem Points.known (h : Points W r) (k : (W.indirect r).Known i) : W.Known i := by
  obtain ⟨j,lt,m⟩ := k
  exact ⟨_,h j lt,m⟩

theorem Points.later (p : Points W r) (h : Advances W U) : Points U r :=
  fun j lt => (p j lt).trans_le h.count

theorem Advances.indirect (h : Advances W U) (p : Points W r) :
    Advances (W.indirect r) (U.indirect r) :=
  ⟨le_rfl,fun j lt => h.deletion _ (p j lt),h.merge⟩

theorem Laws.indirect (h : Laws b W C) (p : Points W r) :
    Laws b.indirect (W.indirect r) (C+2) := by
  constructor
  · intro e ok i j hi hj
    exact h.same _ ok.2 i j (p.known hi) (p.known hj)
  intro e ok j lt
  obtain ⟨a,s⟩ := e
  change a = r ∧ W.valid s at ok
  obtain ⟨rfl,ok⟩ := ok
  obtain ⟨good,desc,cost⟩ := h.get s ok _ (p j lt)
  simp only [Backend.indirect,Prefix.indirect,World.indirect,Cost.bind,Cost.read]
  exact ⟨⟨trivial,good⟩,desc,by unfold load at cost; omega⟩

end GMP.Near.Prefix
