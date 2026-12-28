import GMP.Tour.Pivot
import GMP.Tour.Access

/-!
# The exchanged matrix and its scalar access costs

The inverse is a mathematical witness for nonsingularity. It is not
passed to the movement or access program. Both programs operate on
the original integer names and the retained tour history.
-/

namespace GMP.Tour.History

open Module Matrix GMP.Graphic

variable {n m Q bits t : ℕ} {G : Instance (Fin n) (Fin m)}
    {A B I J : Type} [Fintype A] [Fintype I] [Fintype J]
    [DecidableEq A] [DecidableEq I] [DecidableEq J]
    {old fresh : ℕ → Bool} {a : A → ℕ} {b : B → ℕ} {i : I → ℕ} {j : J → ℕ}
    {D : Basis (A ⊕ I) Bit (Greedy.Vector n)} {L : Mat A B} {M : Mat A J}
    {N : Mat I B} {F : Mat I J} {X : Mat J I}
    {ids : Array ℕ} {d : Data} {rot : ℕ → ℕ} {r : Times}

theorem Snapshot.exchange (h : Snapshot G Q bits t rot old r d)
    (base : Dictionary G old (Sum.elim a i) D) (display : Displays G D b j L M N F)
    (names : Names n m fresh (Sum.elim a j))
    (fx : F * X = 1) (xf : X * F = 1) (bound : ∀ k, b k < 2*m+n)
    (ed : Edits (2*m+n) old fresh ids) (few : 2*ids.size+1 ≤ Q)
    (fit : (t+1)*Q ≤ 2^bits) :
    let z := History.append d ids
    (∃ r', Snapshot G Q bits (t+1) rot fresh r' z.1 ∧ ∀ s ≤ t, r' s = r s) ∧
    z.2 + credit bits Q (t+1) bits ≤ appendCost bits Q ids.size + credit bits Q t bits ∧
    ∀ x y, let read := access z.1 (Sum.elim a j x+1) (Sum.elim b i y+1)
           read.1 = pivot L M N X x y ∧ read.2 ≤ accessCost bits := by
  obtain ⟨_,new⟩ := base.exchange display names fx xf
  obtain ⟨⟨r',now,oldTimes⟩,cost⟩ := h.append_spec new.spanning ed few fit
  refine ⟨⟨r',now,oldTimes⟩,cost,?_⟩
  intro x y
  have ok : Sum.elim b i y < 2*m+n := by
    rcases y with k|k
    · exact bound k
    exact base.bound (.inr k)
  have atPosition := now.access_spec x y (names.bound x) ok
  rwa [base.pivot_table display names fx xf bound now.now] at atPosition

end GMP.Tour.History
