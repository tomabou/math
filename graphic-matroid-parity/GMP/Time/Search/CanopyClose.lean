import GMP.Time.Search.CanopyZero

/-!
# Closing a live region before installing its five children
-/

namespace GMP.Search.Canopy

open GMP.Cost GMP.Queries.Digit

def withBase (x : Row) (k : ℕ) : Row := (x.1,x.2.1,x.2.2.1,k)

namespace Tree

def close (p : Tree) (i : ℕ) : Tree :=
  ⟨p.count,fun j => if i = j then withBase (p.data i) p.count else p.data j⟩

theorem close_count (p : Tree) (i : ℕ) : (p.close i).count = p.count := rfl

theorem close_self (p : Tree) (i : ℕ) :
    (p.close i).data i = withBase (p.data i) p.count := ite_eq_left rfl

theorem close_other (p : Tree) {i j : ℕ} (h : i ≠ j) :
    (p.close i).data j = p.data j := ite_eq_right h

theorem close_parent (p : Tree) (i j : ℕ) : (p.close i).parent j = p.parent j := by
  by_cases e : i = j
  · subst j
    rw [parent,close_self]
    rfl
  rw [parent,close_other _ e]
  rfl

theorem close_up (p : Tree) (i j h : ℕ) :
    (p.close i).up j h = p.up j h := by
  induction h with
  | zero => rfl
  | succ h a => rw [up,close_parent,a,up]

end Tree

def close (z : Store × ℕ) : Run Store :=
  Cost.bind (Cost.size z.1.1) fun n =>
  Cost.bind (row z) fun x =>
  Cost.bind (Cost.edit (z.1.2,z.1.1) z.2 (x.1,x.2.1,x.2.2.1,n)) fun v =>
  ret (v.2,v.1)

theorem close_checked : Checked Bit close := by certify_cost [row_expr]

theorem Records.close {p : Tree} {h i : ℕ} {s : Store} (g : Records p h s) (u : i < p.count) :
    ∃ v, Canopy.close (s,i) = (v,6) ∧ Records (p.close i) h v := by
  let a := s.1.setIfInBounds i (withBase (p.data i) p.count)
  refine ⟨(a,s.2),?_,?_,?_,?_,⟨g.powers.height,g.powers.size,?_⟩⟩
  · simp only [Canopy.close,Cost.bind,Cost.size,g.size,g.row u,Cost.edit,Cost.write,ret]
    rfl
  · intro j q
    rw [Tree.close_parent]
    exact g.closed _ q
  · exact (Array.size_setIfInBounds ..).trans g.size
  · intro j q
    simp only [a,Array.getElem?_setIfInBounds,g.size,ite_eq_left u]
    by_cases e : i = j
    · subst j
      rw [ite_eq_left rfl,Tree.close_self]
    rw [ite_eq_right e,Tree.close_other _ e]
    exact g.data _ q
  intro j q t d
  rw [Tree.path,Tree.close_up]
  exact g.powers.read _ q _ d

end GMP.Search.Canopy

