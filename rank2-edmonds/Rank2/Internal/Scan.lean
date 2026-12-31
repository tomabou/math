import Rank2.Internal.Val

/-! One-pass searches on a fixed index set. Dynamic computations of
test predicates and answer values pay their own measured costs. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Frag
open Code Run

variable {I K : Type} {A B : Wire} [Field K] [DecidableEq K]
    {p : I → Code A Flag} {q : I → Code A B} {r : Code A B}
    {x : A K} {h : K → ℕ} {w w' b : ℕ} {l : List I}

def seekList (p : I → Code A Flag) (q : I → Code A B) (r : Code A B) : List I → Code A B
  | [] => r
  | i::l => .cond (p i) (q i) (seekList p q r l)

def seek [Fintype I] [Online.Numbered I] (p : I → Code A Flag) (q : I → Code A B) (r : Code A B) : Code A B :=
  seekList p q r (Merge.Formula.indices I)

theorem seekList_found (p : I → Code A Flag) (q : I → Code A B) (r : Code A B)
    (x : A K) (l : List I) :
    (∃ i ∈ l, val (p i) x = true ∧ val (seekList p q r l) x = val (q i) x) ∨
    ((∀ i ∈ l, val (p i) x ≠ true) ∧ val (seekList p q r l) x = val r x) := by
  induction l with
  | nil => exact Or.inr ⟨by simp,rfl⟩
  | cons i l ih =>
    rw [seekList,val_cond]
    by_cases he : val (p i) x = true
    · exact Or.inl ⟨_,List.mem_cons_self,he,ite_eq_left he⟩
    · rw [ite_eq_right he]
      rcases ih with ⟨j,hj,hp,hq⟩ | ⟨hp,hr⟩
      · exact Or.inl ⟨_,List.mem_cons_of_mem _ hj,hp,hq⟩
      · exact Or.inr ⟨by simpa using And.intro he hp,hr⟩

theorem seek_hits [Fintype I] [Online.Numbered I] (hs : ∃ i, val (p i) x = true)
    (q : I → Code A B) (r : Code A B) :
    ∃ i, val (p i) x = true ∧ val (seek p q r) x = val (q i) x := by
  rcases seekList_found p q r x (Merge.Formula.indices I) with ⟨i,_,hi⟩ | ⟨hn,_⟩
  · exact ⟨i,hi⟩
  · obtain ⟨i,hi⟩ := hs
    exact (hn i (by simp) hi).elim

theorem seekList_cost
    (hp : ∀ i, Meets ((p i).run h x) (val (p i) x) w b)
    (hq : ∀ i, val (p i) x = true → Meets ((q i).run h x) (val (q i) x) w' b)
    (hr : Meets (r.run h x) (val r x) w' b) (l : List I) :
    Meets ((seekList p q r l).run h x) (val (seekList p q r l) x) (l.length*(w+1)+w') b := by
  induction l with
  | nil => simpa [seekList] using hr
  | cons i l ih =>
    rw [seekList,val_cond,List.length_cons,Nat.succ_mul]
    have he : Meets ((if val (p i) x then q i else seekList p q r l).run h x)
        (if val (p i) x then val (q i) x else val (seekList p q r l) x) (l.length*(w+1)+w') b := by
      by_cases hi : val (p i) x = true
      · rw [ite_eq_left hi,ite_eq_left hi]
        exact (hq i hi).weaken (Nat.le_add_left ..) le_rfl
      · rw [ite_eq_right hi,ite_eq_right hi]; exact ih
    exact (cond_meets (hp i) he).weaken (by omega) (max_le le_rfl le_rfl)

theorem seek_cost [Fintype I] [Online.Numbered I]
    (hp : ∀ i, Meets ((p i).run h x) (val (p i) x) w b)
    (hq : ∀ i, val (p i) x = true → Meets ((q i).run h x) (val (q i) x) w' b)
    (hr : Meets (r.run h x) (val r x) w' b) :
    Meets ((seek p q r).run h x) (val (seek p q r) x) (Fintype.card I*(w+1)+w') b := by
  simpa only [seek,Online.size_indices] using
    seekList_cost hp hq hr (Merge.Formula.indices I)

end Rank2.Internal.Frag
