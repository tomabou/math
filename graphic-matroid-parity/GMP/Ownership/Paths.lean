import GMP.Ownership.Layout

/-!
# The two wiring disciplines

Borrowed names may occur more than once while evaluating a projection.
A persistent result must use a transfer, or have a readable format.
-/

namespace GMP.Execution.Ownership

open Bundle Layout ScalarTrace

variable {F X Y W Z : Type}

def borrow {X Y : Type} : ReadView F X Y → Bundle → Bundle
  | .arg, u => u
  | .lit d _, _ => clear d
  | .fst v, u => (borrow v u).left
  | .snd v, u => (borrow v u).right
  | .pair v w, u => .pair (borrow v u) (borrow w u)
  | .comp v w, u => borrow w (borrow v u)

inductive ViewAt {F : Type} :
    {X Y : Type} → ReadView F X Y → Layout F X → Layout F Y → Prop
  | arg {X : Type} {a : Layout F X} : ViewAt .arg a a
  | lit {X Y : Type} {a : Layout F X} {d : Format F false Y} {y : Y} :
      ViewAt (.lit d y) a (plain d)
  | fst {X Y Z : Type} {a : Layout F X} {b : Layout F Y} {c : Layout F Z}
      {p : ReadView F X (Y × Z)} :
      ViewAt p a (.pair b c) → ViewAt (.fst p) a b
  | snd {X Y Z : Type} {a : Layout F X} {b : Layout F Y} {c : Layout F Z}
      {p : ReadView F X (Y × Z)} :
      ViewAt p a (.pair b c) → ViewAt (.snd p) a c
  | pair {X Y Z : Type} {a : Layout F X} {b : Layout F Y} {c : Layout F Z}
      {p : ReadView F X Y} {q : ReadView F X Z} :
      ViewAt p a b → ViewAt q a c → ViewAt (.pair p q) a (.pair b c)
  | comp {X Y Z : Type} {a : Layout F X} {b : Layout F Y} {c : Layout F Z}
      {p : ReadView F X Y} {q : ReadView F Y Z} :
      ViewAt p a b → ViewAt q b c → ViewAt (.comp p q) a c

theorem ViewAt.fits {v : ReadView F X Y} {a : Layout F X} {b : Layout F Y}
    (q : ViewAt v a b) {x : X} {s : Bundle} (h : a.Fits x s) :
    b.Fits (v.run x) (borrow v s) := by
  induction q generalizing s with
  | arg => exact h
  | lit => exact plain_clear _ _
  | fst _ p => exact (p h).left
  | snd _ p => exact (p h).right
  | pair _ _ p q => exact (p h).pair (q h)
  | comp _ _ p q => exact q (p h)

theorem ViewAt.no_owner {v : ReadView F X Y} {a : Layout F X} {d : Format F false Y}
    (q : ViewAt v a (plain d)) {x : X} {s : Bundle} (h : a.Fits x s) :
    Blank (borrow v s) :=
  (plain_iff d _ _).mp (q.fits h)

inductive Moves {F : Type} :
    {X Y : Type} → Transfer F X Y → Layout F X → Layout F Y → Prop
  | arg {X : Type} {a : Layout F X} : Moves .arg a a
  | save {X Y : Type} {a : Layout F X} {d : Format F false Y} {p : ReadView F X Y} :
      ViewAt p a (plain d) → Moves (.save d p) a (.pair a (plain d))
  | take {X Y : Type} {a : Layout F X} {d : Format F false Y} {p : ReadView F X Y} :
      ViewAt p a (plain d) → Moves (.take d p) a (plain d)
  | fst {X Y : Type} {a : Layout F X} {b : Layout F Y} : Moves .fst (.pair a b) a
  | snd {X Y : Type} {a : Layout F X} {b : Layout F Y} : Moves .snd (.pair a b) b
  | swap {X Y : Type} {a : Layout F X} {b : Layout F Y} : Moves .swap (.pair a b) (.pair b a)
  | assoc {X Y Z : Type} {a : Layout F X} {b : Layout F Y} {c : Layout F Z} :
      Moves .assoc (.pair (.pair a b) c) (.pair a (.pair b c))
  | unassoc {X Y Z : Type} {a : Layout F X} {b : Layout F Y} {c : Layout F Z} :
      Moves .unassoc (.pair a (.pair b c)) (.pair (.pair a b) c)
  | split {X Y Z W : Type} {a : Layout F X} {b : Layout F Y} {c : Layout F Z} {d : Layout F W}
      {p : Transfer F X Y} {q : Transfer F Z W} :
      Moves p a b → Moves q c d → Moves (.split p q) (.pair a c) (.pair b d)
  | comp {X Y Z : Type} {a : Layout F X} {b : Layout F Y} {c : Layout F Z}
      {p : Transfer F X Y} {q : Transfer F Y Z} :
      Moves p a b → Moves q b c → Moves (.comp p q) a c

theorem Moves.fits {v : Transfer F X Y} {a : Layout F X} {b : Layout F Y}
    (q : Moves v a b) {x : X} {s : Bundle} (h : a.Fits x s) :
    b.Fits (v.run x) (route v s) := by
  induction q generalizing s with
  | arg => exact h
  | save => exact h.pair (plain_clear _ _)
  | take => exact plain_clear _ _
  | fst => exact h.left
  | snd => exact h.right
  | swap => exact h.right.pair h.left
  | assoc => exact h.left.left.pair (h.left.right.pair h.right)
  | unassoc => exact (h.left.pair h.right.left).pair h.right.right
  | split _ _ p q => exact (p h.left).pair (q h.right)
  | comp _ _ p q => exact q (p h)

end GMP.Execution.Ownership
