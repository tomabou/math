import Rank2.Large.Order
import Rank2.Large.PutMask

/-! Binary operations on two address sets. The instruction sequence
clears and fills two bitmaps, probes them at each address, and records
each selected label once. A difference count avoids making a list. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.PutMask
open Finset Run Code Flow
variable {I K : Type} [Fintype I] [Online.Address I] [DecidableEq I] [Field K] [DecidableEq K]
  {W : Wire} {A B : Finset I}

abbrev Maps (I : Type) := Both (Map I) (Map I)

def setup (A B : Finset I) : Code W (Maps I) := .pair (buildSet A) (buildSet B)

theorem setup_ok (A B : Finset I) (h : K → ℕ) (x : W K) :
    Meets ((setup A B).run h x) (bits A,bits B) (Fintype.card I*12) 0 :=
  (pair_meets (buildSet_ok A h x) (buildSet_ok B h x)).weaken (by omega) le_rfl

def both (i : I) : Code (Maps I) Flag := Tests.both (.atIdx .fst i) (.atIdx .snd i)
def omitted (i : I) : Code (Maps I) Flag :=
  Tests.both (.atIdx .fst i) (Tests.neg (.atIdx .snd i))
def either (i : I) : Code (Maps I) Flag :=
  Tests.neg (Tests.both (Tests.neg (.atIdx .fst i)) (Tests.neg (.atIdx .snd i)))

omit [Online.Address I] in
theorem first_ok (h : K → ℕ) (i : I) :
    Tests (.atIdx .fst i : Code (Maps I) _) h (bits A,bits B) (i ∈ A) 2 0 :=
  read_ok ⟨rfl,le_rfl,le_rfl⟩ i

omit [Online.Address I] in
theorem second_ok (h : K → ℕ) (i : I) :
    Tests (.atIdx .snd i : Code (Maps I) _) h (bits A,bits B) (i ∈ B) 2 0 :=
  read_ok ⟨rfl,le_rfl,le_rfl⟩ i

omit [Online.Address I] in
theorem both_ok (A B : Finset I) (h : K → ℕ) (i : I) :
    Tests (both i) h (bits A,bits B) (i ∈ A ∩ B) 6 0 :=
  ((first_ok h i).and (second_ok h i)).iff mem_inter.symm

omit [Online.Address I] in
theorem omitted_ok (A B : Finset I) (h : K → ℕ) (i : I) :
    Tests (omitted i) h (bits A,bits B) (i ∈ A \ B) 8 0 :=
  ((first_ok h i).and (second_ok h i).not).iff mem_sdiff.symm

omit [Online.Address I] in
theorem either_ok (A B : Finset I) (h : K → ℕ) (i : I) :
    Tests (either i) h (bits A,bits B) (i ∈ A ∪ B) 12 0 :=
  (((first_ok h i).not.and (second_ok h i).not).not).iff (by simp [mem_union];tauto)

def intersect (A B : Finset I) : Flow W W (Finset I) :=
  ((collectAll both).map List.toFinset).runOn (setup A B)

def difference (A B : Finset I) : Flow W W (List I) :=
  (collectAll omitted).runOn (setup A B)

def union (A B : Finset I) : Flow W W (Finset I) :=
  ((collectAll either).map List.toFinset).runOn (setup A B)

def differenceSize (A B : Finset I) : Code W Index :=
  .seq (setup A B) (countAll omitted)

theorem intersect_ok (A B : Finset I) (h : K → ℕ) (x : W K) :
    Holds (intersect A B) h x x (A ∩ B) (Fintype.card I*20) 0 := by
  have hm := ((collectAll_spec (both_ok A B h)).map List.toFinset).runOn (setup_ok A B h x)
  rw [orderedPart_finset] at hm
  exact hm.weaken (by omega) le_rfl

theorem difference_ok (A B : Finset I) (h : K → ℕ) (x : W K) :
    Holds (difference A B) h x x (orderedPart (A \ B)) (Fintype.card I*22) 0 :=
  ((collectAll_spec (omitted_ok A B h)).runOn (setup_ok A B h x)).weaken (by omega) le_rfl

theorem union_ok (A B : Finset I) (h : K → ℕ) (x : W K) :
    Holds (union A B) h x x (A ∪ B) (Fintype.card I*26) 0 := by
  have hm := ((collectAll_spec (either_ok A B h)).map List.toFinset).runOn (setup_ok A B h x)
  rw [orderedPart_finset] at hm
  exact hm.weaken (by omega) le_rfl

theorem differenceSize_ok (A B : Finset I) (h : K → ℕ) (x : W K) :
    Meets ((differenceSize A B).run h x) (A \ B).card (Fintype.card I*23+1) 0 := by
  have hm := Code.seq_meets (setup_ok A B h x) (countAll_meets (omitted_ok A B h))
  have he : univ.filter (fun i => i ∈ A \ B) = A \ B := by ext; simp
  rw [he] at hm
  exact hm.weaken (by omega) le_rfl

end Rank2.Large.PutMask
