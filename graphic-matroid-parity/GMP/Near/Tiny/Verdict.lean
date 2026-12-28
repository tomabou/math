import GMP.Near.Tiny.Effects

/-!
# Interface of one table access
-/

namespace GMP.Near.Tiny

def change (d : Shape) (q : Packet) (i : ℕ) : Edit :=
  ((d,q),i+1,color d q.1 i)

structure Candidate (d : Shape) (q : Packet) (r : Reply) (i : ℕ) : Prop where
  index : r.1 = i+1
  bounded : i < d.1
  eligible : accepts (d,q,i) = true
  stale : Rewritten false (change d q i) r.2.1
  merge : Rewritten true (change d q i) r.2.2.1
  exclusion : r.2.2.2 = nextColor (excluded q) (color d q.1 i)
  small : r.2.2.2 < radix d

def Verdict (d : Shape) (q : Packet) (r : Reply) :=
  (r.1 = 0 ∧ ∀ i < d.1, accepts (d,q,i) ≠ true) ∨ ∃ i, Candidate d q r i

theorem finish_spec {d : Shape} {q : Packet} (fit : Fits d q) {a : Hit}
    (pick : Found (d,q) d.1 a) : Verdict d q (finish ((d,q),a)) := by
  rcases pick with no|⟨i,hi,rfl,yes⟩
  · exact Or.inl no
  have c : excluded q < radix d := fit.exclusion
  have y : color d q.1 i < radix d := component_lt _ _ _ _
  exact Or.inr ⟨i,rfl,hi,yes,rewrite_spec false c y,rewrite_spec true c y,rfl,next_lt c y⟩

theorem Built.correct {d : Shape} {q : Packet} {t : Table}
    (h : Built d t) (fit : Fits d q) : Verdict d q (fetch (t,q)) := by
  rw [h.access fit]
  exact finish_spec fit (find_spec (d,q))

end GMP.Near.Tiny
