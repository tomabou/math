import FastLDMI.HI.Space
import FastLDMI.HI.Rigid

/-!
# Completing a successful support by reserved pairs

An older tip never touches either end of a newer pair. A selected
support is closed when no missing tip sees it. The last missing pair
can be added as a forced leaf, preserving both rigidity and closure.
-/
namespace FastLDMI.HI
open LDMI Finset

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R] [Field K]

structure Reserve (B : Mat (V T I R) K) (a : Finset R) (time : R → ℕ) : Prop where
  ordered : Set.InjOn time a
  contact : ∀ j ∈ a, Edge B (tip j) (bud j)
  later : ∀ i ∈ a, ∀ j ∈ a, time i < time j →
    B (tip i) (bud j) = 0 ∧ B (tip i) (tip j) = 0

def Closed (B : Mat (V T I R) K) (a : Finset R) (P : Finset (V T I R)) :=
  ∀ j ∈ a, tip j ∉ P → ∀ i ∈ P, B (tip j) i = 0

variable {B : Mat (V T I R) K} {a b : Finset R} {time : R → ℕ}
    {P Q : Finset (V T I R)} {t : Finset T} {s : Finset I}

theorem Closed.union (p : Closed B a P) (q : Closed B a Q) : Closed B a (P ∪ Q) := by
  intro j hj nj i hi
  exact (mem_union.mp hi).elim (p j hj (by grind) i) (q j hj (by grind) i)

theorem Reserve.add (r : Reserve B a time) {j : R} (mem : j ∈ a)
    (last : ∀ i ∈ a \ b, time i ≤ time j)
    (p : Closed B a (slots t s b)) : Closed B a (slots t s (insert j b)) := by
  rw [slots_insert]
  intro i hi ni x hx
  have ne : i ≠ j := by grind
  have prev : tip i ∉ slots t s b := by grind
  have old : i ∉ b := mt mem_tip.mpr prev
  have lt := lt_of_le_of_ne (last _ (mem_sdiff.mpr ⟨hi,old⟩))
    (fun eq => ne (r.ordered hi mem eq))
  obtain ⟨c,d⟩ := r.later _ hi _ mem lt
  rcases mem_insert.mp hx with rfl|hx
  · exact c
  rcases mem_insert.mp hx with rfl|hx
  · exact d
  · exact p i hi prev _ hx

theorem Reserve.complete {b : Finset R} (r : Reserve B a time) (alt : Alt B) (sub : b ⊆ a)
    (c : Closed B a (slots t s b)) (u : Unique B (slots t s b)) :
    Unique B (slots t s a) := by
  by_cases h : (a \ b).Nonempty
  · obtain ⟨j,m,last⟩ := exists_max_image (a \ b) time h
    obtain ⟨mem,nb⟩ := mem_sdiff.mp m
    have next : Unique B (slots t s (insert j b)) := by
      rw [slots_insert,insert_comm]
      exact u.leaf alt (r.contact _ mem) (by simpa) (by simpa) (c j mem (by simpa))
    exact r.complete alt (insert_subset mem sub) (r.add mem last c) next
  · have eq : a = b := Subset.antisymm (by grind) sub
    rwa [eq]
termination_by (a \ b).card
decreasing_by
  apply card_lt_card
  constructor
  · intro i hi
    simp only [mem_sdiff,mem_insert] at *
    grind
  · intro bad
    have := bad m
    simp at this

variable [Fintype T] [Fintype I] [Fintype R] {M : Mat (Axes T I) K}

theorem Same.project (m : Same M B a) (r : Reserve B a time) (sub : b ⊆ a)
    (c : Closed B a (slots t s b)) (u : Unique B (slots t s b)) :
    Reg M (axes t s) :=
  (m.reg t s).mp ((r.complete m.alt sub c u).regular m.alt)

end FastLDMI.HI
