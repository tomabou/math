import GMP.Panels.Delta.Recorded

namespace GMP.Panels.Delta

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.FrozenChart GMP.Panels.Commit Finset
open scoped Classical symmDiff

variable {n m k i j c : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B C A : h.Bag} {ε : Bool} {J : h.Peak}
  {Z : Positions (Row n m)} {L U : Ledger} {r w : Row n m} {p : h.Loose}
  {g : h.Group} {xs : List (Row n m)} {u : Fin m}

attribute [local irreducible] charts pack


abbrev Labels := Array ℕ

theorem push_checked : Checked Bit (Cost.appendCell (Y := ℕ)) :=
  .appendCell (.scalar .index)

def give (z : ℕ × Labels × Labels) : Run (Labels × Labels) :=
  Cost.bind (Cost.read z.2.1 z.1 0) fun r =>
    frame Cost.appendCell (z.2.1,z.2.2,r)

def join (z : Labels × Labels) : Run Labels :=
  Cost.bind (Cost.size z.1) fun n =>
  let q := bounded give (n,z)
  (q.1.2,q.2)

theorem give_checked : Checked Bit give := by
  certify_cost [Checked.frame (W := Labels) push_checked]

theorem join_checked : Checked Bit join := by
  have body := Checked.output (bounded_checked give_checked) Move.snd
  unfold join
  exact Checked.bind (.size (.fst .arg)) (.input Move.swap body)

theorem join_spec (x y : Labels) :
    (join (y,x)).1 = x ++ y ∧ (join (y,x)).2 ≤ 3+8*y.size := by
  let P := fun i (v : Labels × Labels) => v = (y,x ++ y.extract 0 i)
  have init : P 0 (y,x) := by simp [P]
  have step (i) (hi : i < y.size) v (ok : P i v) :
      P (i+1) (give (i,v)).1 ∧ (give (i,v)).2 ≤ 6 := by
    rw [show v = _ from ok]
    simp only [P,give,Cost.bind,Cost.read,Array.getElem?_eq_getElem hi,Option.getD_some,
      frame,Cost.appendCell,
      Array.extract_succ_right (Nat.succ_pos _) hi,Array.push_eq_append,Array.append_assoc]
    trivial
  obtain ⟨e,cost⟩ := Reduction.ArrayCode.loop_bound (body := fun i v => give (i,v)) P init step
  simp only [join,Cost.bind,Cost.size,bounded]
  unfold P at e
  rw [e]
  exact ⟨by simp,by omega⟩

end GMP.Panels.Delta
