import GMP.Queries.Pool.Stream
import GMP.Structures.Credit

/-!
# Pairing a handler with an active prefix

The pool and the secondary structure process the very same messages.
Only the secondary structure carries a reserve.
-/

namespace GMP.Queries.Pool

open GMP.Cost GMP.Structures GMP.Structures.Mutations Keys.Index

variable {A B S : Type} {M c : ℕ} {v : Data A}
  {p : Handler (Row A) S} {L : Multiset (Row A) → Prop}
  {R : Account (Row A) S}

def Buffered (M : ℕ) (R : Account (Row A) S) : Account (Row A) (Data A × S) :=
  fun s x k => Valid M s.1 x ∧ R s.2 x k

def both (p : Handler (Row A) S) : Handler (Row A) (Data A × S) :=
  fun z =>
  Cost.bind (frame change ((z.1.2,z.2),z.1.1,z.2)) fun q =>
  frame p (q.2,q.1)

theorem both_checked (u : Scalar Keys.Bit A) (h : Checked Keys.Bit p) :
    Checked Keys.Bit (both p) := by certify_cost [change_checked u]

theorem both_spec (k : ∀ {x}, L x → Legal M x) (h : Funded p L R c) :
    Funded (both p) L (Buffered M R) (c+22) := by
  refine ⟨h.smaller,?_⟩
  rintro ⟨v,w⟩ x y cmd z ⟨a,b⟩ l e t
  obtain ⟨valid,tc⟩ := (change_spec M).change a (k l) (k e) t
  obtain ⟨j,other,tm⟩ := h.change b l e t
  refine ⟨j,⟨valid,other⟩,?_⟩
  simp only [both,Cost.bind,frame]
  dsimp only at tc tm
  omega

theorem empty (M : ℕ) : Legal M (0 : Multiset (Row A)) := ⟨by simp,by simp⟩

theorem Valid.absent {s : Multiset (Row A)} (a : Valid M v s) (b : A) {i : ℕ}
    (h : i < M) (e : i ∉ s.map Prod.fst) : (Pool.fetch b (v,i)).1.1 = false := by
  apply Bool.eq_false_iff.mpr
  intro f
  have m := (a.fetch h b (x := (Pool.fetch b (v,i)).1.2)).mp (Prod.ext f rfl)
  exact e (Multiset.mem_map.mpr ⟨_,m,rfl⟩)

end GMP.Queries.Pool
