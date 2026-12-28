import GMP.Panels.Sheet

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

namespace Scene

variable {h} (P : h.Scene) {e f : h.Badge}

open Commit

namespace Day

variable {P} {bits : Array Bool} {Z : Positions (Row n m)} (Y : P.Day Z)
include Y

abbrev Cell (k : ℕ) := (Fin 2 × Fin k) ⊕ Unit

def stepOf : Cell k → Residue.Half k
  | inl (c,i) => (c,i.castSucc)
  | inr _ => (1,Fin.last k)

def pick (Z : Positions (Row n m)) (i : Cell k) :=
  rowOf Z (stepOf i).1 ((stepOf i).2.val+1)

noncomputable def item (c : Fin 2) (i : Fin (k+1)) : h.Draft :=
  (h.unpack_draft (r := rowOf Z c (i.val+1))
    (by rw [(Y.row c (i := i.val+1) i.isLt).2]; omega)).choose

theorem read (c : Fin 2) (i : Fin (k+1)) :
    h.unpack (rowOf Z c (i.val+1)) = some (.inr (Y.item c i)) :=
  (h.unpack_draft (r := rowOf Z c (i.val+1))
    (by rw [(Y.row c (i := i.val+1) i.isLt).2]; omega)).choose_spec

noncomputable def source (c : Fin 2) : ↥h.roots :=
  (h.unpack_origin (P.issued _ (Y.row c (i := 0) (Nat.zero_le _)).1)
    (Y.row c (i := 0) (Nat.zero_le _)).2).choose

theorem source_read (c : Fin 2) : h.unpack (rowOf Z c 0) = some (.inl (Y.source c)) :=
  (h.unpack_origin (P.issued _ (Y.row c (i := 0) (Nat.zero_le _)).1)
    (Y.row c (i := 0) (Nat.zero_le _)).2).choose_spec

noncomputable def sheet : h.Sheet (Cell k) (Fin 2) where
  slot i := Y.item (stepOf i).1 (stepOf i).2
  origin := Y.source

theorem pick_read (i : Cell k) :
    h.unpack (pick Z i) = some (.inr (Y.sheet.slot i)) :=
  Y.read _ _

theorem pick_live (i : Cell k) : P.on (pick Z i) :=
  (Y.row _ (stepOf i).2.isLt).1

theorem source_live (c : Fin 2) : P.on (rowOf Z c 0) :=
  (Y.row c (Nat.zero_le _)).1

theorem pick_level (i : Cell k) : h.rank (pick Z i) = (stepOf i).2.val+1 :=
  (Y.row _ (stepOf i).2.isLt).2

end Day
end Scene

end GMP.Panels.FrozenChart

