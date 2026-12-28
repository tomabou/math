import GMP.Panels.Schedule.FiledCount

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

attribute [local irreducible] charts pack

namespace Bag

variable {h} (B : h.Bag)

variable {ε : Bool} {Z : Commit.Positions (Row n m)} (Y : (B.view ε).Day Z)

open Scene.Day

open Commit

variable {L : Ledger} {bits : Array Bool}


theorem last_key (i : Cell k) (g : (Y.sheet.slot i).group = .inl J)
    (last : (Y.sheet.slot i).step = (B.next Y).count (.inl J))
    (used : 0 < (B.next Y).count (.inl J)) :
    (Y.sheet.slot i).key = some ((B.next Y).anchor J used) := by
  have strict := B.slot_lower Y.relabel.1 i
  rw [g,last] at strict
  obtain ⟨j,hj,key,tj⟩ := B.new_head Y.relabel.1 strict
  have same : i = j := Y.relabel.1.occupied (g.trans hj.symm) (last.trans tj.symm)
  exact same.symm ▸ key

theorem filed_name (paired : Corridor.Paired (k+1) Z) (v : B.LedgerOK ε L)
    (bits : Array Bool) (J : h.Peak) (used : 0 < (B.next Y).count (.inl J)) :
    (terminal (B.filed Y bits L) (h.topID J)).2.1 = 2*num ((B.next Y).anchor J used) := by
  have g := v.clear (bits := bits) (xs := sequenceOf Z (k+1))
  have count := B.filed_count Y paired v bits J
  rcases g.origin (ε,k+1) (h.topID J) with ⟨eq,name⟩|⟨r,mem,hit,eq,name⟩
  · have stable : (B.next Y).count (.inl J) = B.count (.inl J) :=
      count.symm.trans (eq.symm.trans (v.count J))
    have head := B.head_same Y.relabel.1 stable (B.head (used.trans_eq stable))
    have id := (B.next Y).head_unique head ((B.next Y).head used)
    exact name.symm.trans ((v.name _ _).trans (congrArg (fun x => 2*num x) id))
  obtain ⟨i,read,own,atStep⟩ := Y.issued_at paired mem hit
  have key := B.last_key Y i own (atStep.symm.trans (eq.trans count)) used
  exact name.symm.trans (h.terminal_name read own key)

end Bag

end GMP.Panels.FrozenChart

