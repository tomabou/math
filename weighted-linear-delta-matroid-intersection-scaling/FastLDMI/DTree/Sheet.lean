import FastLDMI.DTree.Embed

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # The finite table for online replacements

Old and new slots are disjoint, even when the realized vector equals
the provisional one. A separate axis supplies a raw alternative. Its
type is arbitrary so that a large child may omit all its alternatives.
-/

abbrev Slots (T I R : Type) := Axes T I ⊕ (I ⊕ R)

namespace Slots

variable {R : Type} [DecidableEq R] [Fintype R]
    {d w : Finset I} {j : I} {i : Axes T I} {x : Slots T I R}

def old (T R : Type) (j : I) : Slots T I R := inl (arm T j)
def fresh (T R : Type) (j : I) : Slots T I R := inr (inl j)
def raw (T I : Type) (r : R) : Slots T I R := inr (inr r)

def index (R : Type) (w : Finset I) : Axes T I → Slots T I R
  | inr (inr j) => if j ∈ w then fresh T R j else old T R j
  | x => inl x

def mask (T R : Type) [Fintype T] [DecidableEq T] [DecidableEq R]
    (d w : Finset I) : Finset (Slots T I R) :=
  (window T d).image (index R w)

omit [Fintype I] [Fintype T] [Fintype R] [DecidableEq R] [DecidableEq T] in
theorem injective (R : Type) (w : Finset I) : Function.Injective (index (T:=T) R w) := by
  rintro (i|(i|i)) (j|(j|j)) e <;>
    simp only [index,old,fresh,arm] at e <;>
    (try split_ifs at e) <;> simp_all

omit [Fintype I] [Fintype R] in
@[simp] theorem mem (T R : Type) [Fintype T] [DecidableEq T] [DecidableEq R]
    (w d : Finset I) (i : Axes T I) :
    index R w i ∈ mask T R d w ↔ i ∈ window T d :=
  by rw [mask,mem_image]; simp [ (injective R w).eq_iff ]

omit [Fintype I] [Fintype R] in
@[simp] theorem old_mem : old T R j ∈ mask T R d w ↔ j ∈ d ∧ j ∉ w := by
  rw [mask,mem_image]
  constructor
  · rintro ⟨i,h,t⟩
    rcases i with i|(i|i)
    · cases t
    · cases t
    change (if i ∈ w then fresh T R i else old T R i) = _ at t
    split at t
    · cases t
    simp [old,arm] at t
    subst i
    exact ⟨(arm_mem d j).mp h,by assumption⟩
  rintro ⟨a,b⟩
  exact ⟨arm T j,(arm_mem d j).mpr a,if_neg b⟩

omit [Fintype I] [Fintype R] in
@[simp] theorem fresh_mem : fresh T R j ∈ mask T R d w ↔ j ∈ d ∧ j ∈ w := by
  rw [mask,mem_image]
  constructor
  · rintro ⟨i,h,t⟩
    rcases i with i|(i|i)
    · cases t
    · cases t
    change (if i ∈ w then fresh T R i else old T R i) = _ at t
    split at t
    · simp [fresh] at t; subst i
      exact ⟨(arm_mem d j).mp h,by assumption⟩
    cases t
  rintro ⟨a,b⟩
  exact ⟨arm T j,(arm_mem d j).mpr a,if_pos b⟩

omit [Fintype I] [Fintype R] in
@[simp] theorem raw_out (T : Type) [Fintype T] [DecidableEq T]
    (d w : Finset I) (r : R) : raw T I r ∉ mask T R d w := by
  rw [mask,mem_image]
  rintro ⟨x,_,u⟩
  rcases x with x|(x|x) <;> simp [raw,index,fresh,old] at u
  split at u <;> cases u

omit [Fintype I] [Fintype R] in
theorem switch (T R : Type) [Fintype T] [DecidableEq T] [DecidableEq R]
    (k : j ∈ d) (n : j ∉ w) :
    mask T R d w ∆ {old T R j,fresh T R j} = mask T R d (insert j w) := by
  ext x
  rcases x with x|(x|x)
  · rcases x with x|(x|x)
    · have p (w : Finset I) : inl (inl x) ∈ mask T R d w := by
        exact mem_image_of_mem (index R w) (show inl x ∈ window T d by simp [window])
      simp [mem_symmDiff,p,old,fresh,arm]
    · have p (w : Finset I) : inl (inr (inl x)) ∈ mask T R d w ↔ x ∈ d :=
        (mem T R w d (hub T x)).trans (hub_mem d x)
      simp [mem_symmDiff,p,old,fresh,arm]
    change old T R x ∈ mask T R d w ∆ _ ↔ old T R x ∈ _
    have a : old T R x = old T R j ↔ x = j := by simp [old,arm]
    have b : old T R x ≠ fresh T R j := nofun
    simp only [mem_symmDiff,mem_insert,mem_singleton,old_mem,a]
    grind
  · change fresh T R x ∈ mask T R d w ∆ _ ↔ fresh T R x ∈ _
    have a : fresh T R x = fresh T R j ↔ x = j := by simp [fresh]
    have b : fresh T R x ≠ old T R j := nofun
    simp only [mem_symmDiff,mem_insert,mem_singleton,fresh_mem,a]
    grind
  change raw T I x ∈ mask T R d w ∆ _ ↔ raw T I x ∈ _
  have a : raw T I x ≠ old T R j := nofun
  have b : raw T I x ≠ fresh T R j := nofun
  simp [mem_symmDiff,a,b]

end Slots

end
end FastLDMI.DTree
