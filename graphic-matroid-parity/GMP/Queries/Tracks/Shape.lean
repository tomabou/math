import GMP.Queries.Tracks.Update

/-!
# Admissible rows at old dates

For the short regime, one channel contains only tree pairs, only
vertex ends, or only consecutive ranks. The side of the rectangle
determines the first two alternatives. A changed pairing can be
admitted to the same families using the same criterion.
-/

namespace GMP.Queries.Tracks

open GMP.Cost GMP.Structures GMP.Tour GMP.Tour.History
open Anchor (Tuple tokens Within Item)
open Keys (Bit)
open Ranks (Port)
open GMP.Panels.Dispatch (Request)
open Levels

variable {n m Q bits d b h L t i j x : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : ℕ → Bool} {rot : ℕ → ℕ} {D : Data} {a : Times} {R E V : Type}
open Channels
open Ranks (RowAt ColAt CutAt)
variable {c : ℕ} {P : Item Badge → Prop} {r : GMP.Panels.Dispatch.Request} {u : Badge} {y : E}

def endAt (v : Pairs) (b : Bool) : Chord := if b then v.2 else v.1

theorem end_tag (i : ℕ) (b : Bool) :
    (endAt (tag i) b).1 ≤ (endAt (tag i) b).2 ∧
    (endAt (tag i) b).2 ≤ (endAt (tag i) b).1+1 := by
  cases b <;> simp [endAt,tag]

theorem end_order (v : Pairs) (b : Bool) :
    (endAt (order v) b).1 ≤ (endAt (order v) b).2 := by
  cases b
  · exact ordered_le _
  · exact ordered_le _

theorem Legal.at_end {v : Pairs} {e : Bool} (h : Legal n m s e v) (b : Bool) :
    (endAt v b).1 < room n m ∧ OneEnd n s e (endAt v b) := by
  have q : ∀ x ∈ [v.1.1,v.1.2,v.2.1,v.2.2], x < room n m := h.1
  cases b
  · exact ⟨q _ List.mem_cons_self,h.2.1⟩
  · exact ⟨q _ (by exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),h.2.2⟩

theorem Legal.no_cross {A : ℕ → ℕ} {v w : Pairs} {e : Bool}
    (real : Realizes G s rot A)
    (p : Legal n m s e v) (q : Legal n m s e w) (b : Bool) :
    ¬ Crossing (endAt (order (applyRanks (rank (room n m) A) 2 v)) b)
      (endAt (order (applyRanks (rank (room n m) A) 2 w)) b) := by
  have eq (z : Pairs) (a : Legal n m s e z) :
      endAt (order (applyRanks (rank (room n m) A) 2 z)) b =
      ordered (A (endAt z b).1,A (endAt z b).2) := by
    have bound : ∀ x ∈ [z.1.1,z.1.2,z.2.1,z.2.2], x < room n m := a.1
    simp only [List.forall_mem_cons,List.not_mem_nil,
      false_implies,and_true,implies_true] at bound
    cases b
    · change ordered (rank (room n m) A z.1.1,rank (room n m) A z.1.2) = ordered (A z.1.1,A z.1.2)
      rw [rank,rank,ite_eq_left bound.1,ite_eq_left bound.2.1]
    · change ordered (rank (room n m) A z.2.1,rank (room n m) A z.2.2) = ordered (A z.2.1,A z.2.2)
      rw [rank,rank,ite_eq_left bound.2.2.1,ite_eq_left bound.2.2.2]
  rw [eq _ p,eq _ q]
  exact end_pair real (p.at_end b).1 (q.at_end b).1 (p.at_end b).2 (q.at_end b).2

theorem cords_le (L : ℕ) (A : ℕ → ℕ) (v : Item Badge) (b : Bool) :
    (endAt (coordinates L A v) b).1 ≤ (endAt (coordinates L A v) b).2 := by
  unfold coordinates
  split
  · exact (end_tag _ b).1
  · exact end_order _ b

theorem cords_nested {A : ℕ → ℕ} {v w : Badge} {e : Bool}
    (real : Realizes G s rot A) (p : Legal n m s e v.2.2) (q : Legal n m s e w.2.2)
    (c : ℕ) (b : Bool) :
    ¬ Crossing (endAt (coordinates (room n m) A (c,v)) b)
      (endAt (coordinates (room n m) A (c,w)) b) := by
  simp only [coordinates]
  split
  · have := (end_tag v.2.1 b).2
    unfold Crossing
    omega
  · exact Legal.no_cross real p q b

end GMP.Queries.Tracks
