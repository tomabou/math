import GMP.Panels.Decoder.Answer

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

open GMP.Cost GMP.Structures.Generation


def slotAt (q : Array ℕ × ℕ) : Run ℕ :=
  Cost.bind (Cost.div q.2 2) fun j =>
  Cost.bind (Cost.mod q.2 2) fun b =>
  Cost.bind (Cost.read q.1 j 0) fun x =>
  Cost.bind (Cost.mul 2 x) fun d => Cost.add d b

def rawAt (q : Array ℕ × ℕ) : Run ℕ :=
  Cost.bind (slotAt q) fun e => Cost.add e 1

theorem slotAt_expr : Expr Bit slotAt := by certify_cost
theorem rawAt_expr : Expr Bit rawAt := by certify_cost [slotAt_expr]

namespace Schedule

variable {E : Schedule p R} (sel : Encodes X (Fin.val ∘ E.id))

include sel

theorem slot (d : Fin (2*p)) : slotAt (X,d.val) = (Tree.slot (E.edge d),9) := by
  obtain ⟨e,h⟩ := (number_bijective (p:=p)).2 d
  subst d
  simp only [slotAt,Cost.bind,Cost.div,Cost.mod,Cost.read,Cost.mul,Cost.add,number,
    address_div,address_mod,sel.2 e.1,Option.getD_some,Function.comp_apply]
  rw [show ((⟨address e,address_lt e⟩ : Fin (2*p))) = number e from rfl]
  simp [Tree.slot,edge]

theorem raw (n : ℕ) (d : Fin (2*p)) : rawAt (X,d.val) = (num (E.node n d),11) := by
  rw [rawAt,slot sel]
  rfl

end Schedule

end GMP.Panels.Decoder

