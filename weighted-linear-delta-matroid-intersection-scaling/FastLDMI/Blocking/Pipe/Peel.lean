import FastLDMI.Blocking.Pipe.Mix
import FastLDMI.Arms.Dag.Last

/-! Choosing the last contacting row gives the preferred branch
regardless of which two terminal sources are eventually used. -/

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


structure Tip (S L : Finset I) (x y : I → K) (i : I) : Prop where
  inL : i ∈ L \ S
  last : Last L (offer x) (offer y) i
  active : x i ≠ 0
  quiet : y i = 0

omit [Fintype I] in
theorem Tip.lower (t : Tip S L x y i) (v : j ∈ L) (r : y j ≠ 0) : j < i :=
  lt_of_le_of_ne (t.last.2.2 _ v (.inr r)) (fun q => r (q.symm ▸ t.quiet))

theorem Tip.height (t : Tip S L x y i) (o : Tri A) (m : P ⊆ L)
    (b : Works A S P (A i) y) : Arms.Dag.Top P i := by
  obtain ⟨ρ,k⟩ := b.choice
  exact Two.height (o.tagged S ρ) m k (fun j v e => e.elim
    (fun q => lt_of_not_ge (fun r => q (o i j r))) (t.lower v))

theorem Tip.add (t : Tip S L x y i) (o : Tri A) (k : Arms.Dag.Top P i) :
    Works A S (insert i P) x y ↔ Works A S P (A i) y := by
  have p (ρ : I → K) : Selected A S (insert i P) x y ρ ↔ Selected A S P (A i) y ρ := by
    unfold Selected
    rw [peel_first (o.tagged S ρ) k (x:=offer x) (y:=offer y) t.active t.quiet]
    rw [show tagged S A ρ i = offer (A i) from if_neg (mem_sdiff.mp t.inL).2]
  rw [works_iff o,works_iff o]
  exact exists_congr p

theorem Tip.pick (t : Tip S L x y i) (o : Tri A) (b : Best A S L P (A i) y) :
    Best A S L (insert i P) x y := by
  have u := t.height o b.1 b.2.1
  refine ⟨insert_subset (mem_sdiff.mp t.inL).1 b.1,(t.add o u).mpr b.2.1,?_⟩
  intro Q m k
  by_cases f : Q.Nonempty
  · obtain ⟨j,W,rfl,v⟩ := nonempty_last f
    obtain ⟨ρ,z⟩ := k.choice
    have r := t.last.2.2 _ (m (mem_insert_self _ _))
      ((peel (o.tagged S ρ) v).mp z).1
    rcases r.eq_or_lt with rfl|r
    · exact (b.2.2 _ ((subset_insert _ _).trans m) ((t.add o v).mp k)).add u.out
    apply Beats.latest
    intro l p
    rcases mem_insert.mp p with rfl|g
    · exact r
    exact (v _ g).trans r
  rw [not_nonempty_iff_eq_empty.mp f]
  exact Beats.sub (empty_subset _)

end
end FastLDMI.Blocking.Route.Pipe
