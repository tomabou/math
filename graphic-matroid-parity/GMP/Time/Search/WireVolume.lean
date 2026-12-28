import GMP.Time.Search.WirePoles

/-!
# Accounting for every generated arc slot, including padding
-/

namespace GMP.Search.Wire.Print

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing
variable {E T : Type} {n b c : ℕ} {R : Relation}

namespace Sheet

variable {e : E} {s : Sheet E T}

theorem volume_le (s : Sheet E T) (b n c : ℕ) : s.volume b n ≤ s.budget b n c := by
  unfold budget
  exact le_add_left (Nat.le_mul_of_pos_right _ (by omega))

theorem Correct.paid (q : s.Correct e b n c R) (x : Batch) :
    ∃ y d, s.write (((e,b),n),x) = ((e,y),d) ∧ Added x y R ∧
      d + y.size ≤ x.size + 2*s.budget b n c := by
  obtain ⟨y,d,r,h,t⟩ := q.write x
  refine ⟨y,d,r,h,?_⟩
  obtain ⟨v,j,l,g,_⟩ := s.press.loop_eq (e,b) x _ _ le_rfl q.time
  have z : y = v := by
    simp only [Sheet.write,Cost.bind,Press.sweep,← show s.volume b n = (s.ix.bound (b,n)).1 from rfl,
      l,ret,Prod.mk.injEq,true_and] at r
    exact r.1.symm
  have len := congrArg List.length g
  simp only [List.length_append,Press.lists,List.length_map,List.length_range,
    Array.length_toList] at len
  rw [z,len]
  have := s.volume_le b n c
  omega

end Sheet

end GMP.Search.Wire.Print

