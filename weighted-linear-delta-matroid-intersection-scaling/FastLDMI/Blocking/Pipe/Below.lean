import FastLDMI.Blocking.Pipe.Peel

/-! An extra pivot at the last contacting row leaves every
earlier predecessor relation unchanged. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}
variable {T H R E V M N : Finset I} {f g p r c d : I → K}

variable {Z : I → I → K}

theorem erase_dot (h : x i = 0) : erase {i} w ⬝ᵥ x = w ⬝ᵥ x := by
  apply sum_congr rfl
  intro j _
  by_cases m : j=i
  · rw [m,h,mul_zero,mul_zero]
  simp [erase,m]

theorem Tip.restrict (t : Tip S L x y i) (o : Tri A)
    (b : Best A S L P (A i) y)
    (d : Dual A S (insert i P) x y D) (e : Dual A S P (A i) y Z)
    (r : j < i) : erase {i} (D j) = Z j := by
  have a := t.height o b.1 b.2.1
  apply b.2.1.unique
  · intro l n
    rw [e.off _ _ n]
    by_cases m : l = i
    · simp [erase,m,r.ne]
    rw [erase,if_neg (mt mem_singleton.mp m),d.off _ _ (by simp [m,n])]
  · intro l n
    rw [erase_dot (o l i (a _ (mem_sdiff.mp n).1).le),
      d.via _ _ (sdiff_subset_sdiff (subset_insert ..) Subset.rfl n),e.via _ _ n]
  · rw [erase_dot (o i i le_rfl),
      d.via _ _ (mem_sdiff.mpr ⟨mem_insert_self _ _,(mem_sdiff.mp t.inL).2⟩),
      e.left,if_neg r.ne]
  rw [erase_dot t.quiet,d.right,e.right]

theorem Tip.descend (t : Tip S L x y i) (o : Tri A)
    (b : Best A S L P (A i) y)
    (d : Dual A S (insert i P) x y D) (e : Dual A S P (A i) y Z)
    (l : Live A D S L (insert i P) j) (r : j < i) :
    Live A Z S L P j := by
  induction l with
  | source m v u => exact .source m v (fun n => u (mem_insert_of_mem n))
  | @step j k n m s a u ih =>
    have v := (n.forward (t.pick o b) d o u).trans r
    apply Live.step (ih v) m s (fun q => a (mem_insert_of_mem q))
    rwa [←t.restrict o b d e v,erase_dot (o k i r.le)]

theorem Prize.pick (t : Tip S L x y i) (o : Tri A)
    (a : Prize A S L (A i) y P R) (e : Arms.Dag.Top R i) :
    Prize A S L x y (insert i P) (insert i R) := by
  have b := a.best
  obtain ⟨Z,g⟩ := b.2.1.dual o
  refine ⟨t.pick o b,?_⟩
  intro D d j m l
  rcases mem_insert.mp m with rfl|v
  · exact l.unused (mem_insert_self _ _)
  exact a.dead _ g _ v (t.descend o b d g l (e j v))

end
end FastLDMI.Blocking.Route.Pipe
