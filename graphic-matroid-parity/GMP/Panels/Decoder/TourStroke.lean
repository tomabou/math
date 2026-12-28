import GMP.Panels.Decoder.TourRank

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open UMP.HI Finset
open scoped Classical

variable {n m p k i : ℕ} {G : GMP.Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {t : State (Node n m) Bit} {a : Frozen.Archive}
    {h : FrozenChart G s t k a} {x y : Node n m}
    {Q R : UMP.Selection m} {X : Array ℕ} {Y : Array Bit}
    {L : Trail.Library} {rows : Array Tree.Row} {points : Tour.Points}
    {rot rank : ℕ → ℕ}

namespace Schedule

variable (E : Schedule p R)


open GMP.Tour GMP.Refresh

noncomputable def tree (s : UMP.Selection m) (j : Fin (2*p)) :=
  decide ((E.edge j).1 ∈ s)

variable (showing : Realizes G (onTree s h.roots) rot rank)

theorem tree_eq (j : Fin (2*p)) :
    E.tree s j = chosen s h.roots (E.node n j) := rfl

theorem onTree_eq (j : Fin (2*p)) :
    onTree s h.roots (Tree.slot (E.edge j)) = E.tree s j := by
  rw [← input_at (n:=n),onTree_at]
  rfl

include showing in
theorem no_cross (i j : Fin (2*p)) (on : E.tree s i = true) (also : E.tree s j = true) :
    ¬(E.lo n rank i < E.lo n rank j ∧ E.lo n rank j < E.hi n rank i ∧
      E.hi n rank i < E.hi n rank j) := by
  have L := (E.onTree_eq (h:=h) i).trans on
  have R := (E.onTree_eq (h:=h) j).trans also
  have no := showing.tree.wiring.no_alternation showing.rotation showing.ordered
    (E.arc_bound n i false) (E.arc_bound n j false)
  simp only [ends,partner_active L,partner_active R,Bool.not_false] at no
  exact no

noncomputable def stroke : Stroke (2*p) where
  tree := E.tree s
  lo := E.lo n rank
  hi := E.hi n rank
  proper := E.proper showing
  opens := fun _ _ eq => of_not_not fun ne => (E.disjoint showing ne).1 eq
  closes := fun _ _ eq => of_not_not fun ne => (E.disjoint showing ne).2.1 eq
  apart := fun i j => by
    by_cases same : i=j
    · subst j; exact (E.proper showing i).ne
    exact (E.disjoint showing same).2.2
  nested := E.no_cross showing

include showing in
theorem fit (e : Event (2*p)) :
    (E.stroke showing).rank e < 2^Time.width (Tree.capacity n m) := by
  have a : E.key n rank e.1 false < room n m := showing.ordered.bound (E.arc_bound n _ _)
  have b : E.key n rank e.1 true < room n m := showing.ordered.bound (E.arc_bound n _ _)
  have lt : (E.stroke showing).rank e < room n m := by
    change (if e.2 then E.hi n rank e.1 else E.lo n rank e.1) < _
    unfold lo hi
    split <;> omega
  have bound : room n m ≤ 2*Tree.capacity n m := by unfold room Tree.capacity; omega
  exact lt.trans_le (bound.trans (Nat.le_pow_clog (by decide) _))

end Schedule

end GMP.Panels.Decoder

