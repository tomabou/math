import GMP.Time.Search.CanopyFill

/-!
# Correctness and cost of each row extension
-/

namespace GMP.Search.Canopy

open GMP.Cost GMP.Queries.Digit

variable {p : Tree} {h n : ℕ} {r : Row} {b : Book} {s : Store}

theorem Books.loop (g : Books p h b) (w : p.Closed) (a : r.2.1.2 < p.count) (u : n ≤ h) :
    ∃ c, Cost.loop n (fun i s => advance (i,s)) (b,r.2.1.2) =
      ((c,(p.push r).path p.count n),1+13*n) ∧ Filled p h n r c := by
  induction n with
  | zero =>
    refine ⟨b,?_,⟨g.height,g.size,g.read,by simp⟩⟩
    rw [Tree.path_zero,Tree.parent,Tree.added]
    rfl
  | succ n ih =>
    obtain ⟨c,q,v⟩ := ih (by omega)
    have x := advance_eq (v.jump w a u)
    refine ⟨_,?_,v.next⟩
    rw [Cost.loop_succ]
    simp only [q,x,Nat.mul_succ]
    congr 1

theorem Books.grow (g : Books p h b) (w : p.Closed) (a : r.2.1.2 < p.count) :
    ∃ c, Canopy.grow (b,r.2.1.2) = (c,2+13*h) ∧ Books (p.push r) h c := by
  obtain ⟨c,q,v⟩ := g.loop w a le_rfl
  refine ⟨c,?_,v.done w⟩
  simp only [Canopy.grow,Cost.bind,g.height,q,ret]
  congr 1
  omega

theorem Records.push (g : Records p h s) (a : r.2.1.2 < p.count) :
    ∃ y, Canopy.push (s,r) = (y,8+13*h) ∧ Records (p.push r) h y := by
  obtain ⟨c,q,v⟩ := g.powers.grow g.closed a
  refine ⟨(s.1.push r,c),?_,p.push_closed g.closed a,?_,?_,v⟩
  · simp only [Canopy.push,Cost.bind,Cost.frame,q,Cost.appendCell,ret]
    congr 1
    omega
  · exact (Array.size_push ..).trans (congrArg (·+1) g.size)
  intro i hi
  change i < p.count+1 at hi
  simp only [Array.getElem?_push,g.size]
  by_cases e : i = p.count
  · simp [e,Tree.added]
  have d : i < p.count := by omega
  rw [ite_eq_right e,Tree.keep d]
  exact g.data _ d

end GMP.Search.Canopy

