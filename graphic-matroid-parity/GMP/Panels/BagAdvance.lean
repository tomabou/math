import GMP.Panels.BagScene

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

namespace Bag

variable {h} (B : h.Bag)

variable {ε : Bool} {Z : Commit.Positions (Row n m)} (Y : (B.view ε).Day Z)

noncomputable def next : h.Bag := B.insertDay Y.relabel.1

theorem next_table : (B.next Y).table = Residue.after B.table (h.played Z) :=
  (B.table_next Y.relabel.1).trans Y.relabel.2

theorem next_live (new : (B.next Y).sense ε r) : B.sense ε r :=
  B.survives Y.relabel.1 (B.authorized_day Y) new

theorem next_source (c : Fin 2) : ¬(B.next Y).sense ε (rowOf Z c 0) := by
  intro live
  have free := ((B.next Y).at_root (Y.source_read c)).mp live
  exact (mem_sdiff.mp free).2 (B.origin_spent Y.relabel.1 c)

theorem excluded (on : (B.next Y).sense ε r) : r ≠ (Z 0).1 ∧ r ≠ (Z 0).2 :=
  ⟨fun e => B.next_source Y 0 (by subst r; exact on),fun e => B.next_source Y 1 (by subst r; exact on)⟩

noncomputable def advance : Board.Advance Y.track.path ((B.next Y).view ε).physical :=
  Y.advance _ (fun _ => B.next_live Y) (fun _ live _ => B.excluded Y live) (B.next_table Y)

theorem roots (r : Row n m) (lo : ((B.view ε).virtual.level r) = 0) :
    ((B.next Y).view ε).physical.source (h.token r) = true ↔
      (B.view ε).physical.source (h.token r) = true ∧ (B.advance Y).survives (h.token r) := by
  change ((B.next Y).view ε).source r = true ↔
    (B.view ε).source r = true ∧ (B.next Y).sense ε r
  rw [Scene.source_iff,Scene.source_iff]
  exact ⟨fun e => ⟨⟨B.next_live Y e.1,lo⟩,e.1⟩,fun e => ⟨e.2,lo⟩⟩

theorem survival (r : Row n m) :
    (B.advance Y).survives (h.token r) ↔ ((B.next Y).view ε).initial.keep r = true :=
  (((B.next Y).view ε).keeps r).symm

end Bag
end GMP.Panels.FrozenChart
