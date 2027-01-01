import FastLDMI.DTree.Trial

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Why the number of processed children is small

All blocks of heavy arms are compared using the same minimum number
of selected pairs. This gives a global minimum. Thus no particular
replacement order is needed. Expand the final signals in the original
basis, retaining one successful coordinate at a time. Every child
with a pure empty response remains inactive during this expansion.
-/

variable {v : Signals g K} {j : I} {b : Heads g} {d : Finset I}

def Sparse (a : Heads g) (v : Signals g K) (d : Finset I) :=
  ∀ j ∉ d, ∀ i, v j i ≠ 0 → i = a j

def Best (a b : Heads g) (E : Matrix T T K) (F : Matrix T V K) (B : Matrix V V K) :=
  IsUnit (table a (atoms K b) E F B).det ∧
    ∀ c : Heads g, IsUnit (table a (atoms K c) E F B).det →
      (active a b).card ≤ (active a c).card

theorem one_coordinate (t : Alt E) (q : Alt B) (u : IsUnit (table a v E F B).det)
    (j : I) :
    ∃ i : Part g j, v j i ≠ 0 ∧
      IsUnit (table a (Function.update v j (Star.unitVec K i)) E F B).det := by
  have y := test_hit t q u j
  obtain ⟨i,h⟩ : ∃ i : Part g j, test a v E F B j i * v j i ≠ 0 := by
    by_contra! z
    exact y (sum_eq_zero fun i _ => z i)
  refine ⟨i,right_ne_zero_of_mul h,?_⟩
  apply (update_iff (j:=j) (v:=v) _ t q u).mpr
  · rw [Function.update_self,Star.dot_unit]
    exact left_ne_zero_of_mul h
  intro k n; rw [Function.update_of_ne n]

theorem coordinate_form (t : Alt E) (q : Alt B) (u : IsUnit (table a v E F B).det) :
    ∃ c : Heads g, IsUnit (table a (atoms K c) E F B).det ∧
      ∀ j, v j (c j) ≠ 0 := by
  suffices ∀ d : Finset I, ∃ w : Signals g K, IsUnit (table a w E F B).det ∧
      (∀ j ∈ d, ∃ i, v j i ≠ 0 ∧ w j = Star.unitVec K i) ∧ ∀ j ∉ d, w j = v j by
    obtain ⟨w,m,k,_⟩ := this univ
    choose c p using (fun i => k i (mem_univ i))
    have e : w = atoms K c := funext fun i => (p i).2
    exact ⟨_,e ▸ m,fun i => (p i).1⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨v,u,by simp,fun _ _ => rfl⟩
  | @insert i s n ih =>
    obtain ⟨w,m,k,l⟩ := ih
    obtain ⟨x,r,p⟩ := one_coordinate t q m i
    refine ⟨_,p,?_,?_⟩
    · intro j h
      by_cases y : j = i
      · subst j; exact ⟨x,by rw [← l i n]; exact r,Function.update_self ..⟩
      rw [Function.update_of_ne y]
      exact k j ((mem_insert.mp h).resolve_left y)
    intro j h
    have b := not_or.mp (mt mem_insert.mpr h)
    rw [Function.update_of_ne b.1,l j b.2]

theorem Best.charge (w : Best a b E F B) (t : Alt E) (q : Alt B)
    (u : IsUnit (table a v E F B).det) (s : Sparse a v d) :
    (active a b).card ≤ d.card := by
  obtain ⟨c,j,k⟩ := coordinate_form t q u
  apply (w.2 _ j).trans
  apply card_le_card
  intro i hi
  by_contra n
  exact (mem_active.mp hi) (s i n _ (k i))

theorem Best.process (w : Best a b E F B) (t : Alt E) (q : Alt B)
    (u : IsUnit (table a v E F B).det) (s : Sparse a v d) (marked : Finset I) :
    (active a b ∪ marked).card ≤ d.card + marked.card :=
  (card_union_le ..).trans (Nat.add_le_add (w.charge t q u s) le_rfl)

end
end FastLDMI.DTree
