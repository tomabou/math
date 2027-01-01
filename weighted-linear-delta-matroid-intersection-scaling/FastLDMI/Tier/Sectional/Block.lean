import FastLDMI.Tier.Trial.Scope

/-!
# Principal blocks on a fixed coordinate universe

A square matrix preserving a partition into two pieces can be studied
on either piece with the other one replaced by an identity map.
All the operations below are semantic and appear only in proofs.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Sectional
open Polar Arbor
noncomputable section
variable {I J L K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq L] [Field K]
  {C P : I → Prop} {D : J → Prop} {E : L → Prop}
  {A : Matrix I J K} {B : Matrix J L K} {X Y : Matrix I I K}
  {i j : I}

def Split (C : I → Prop) (D : J → Prop) (A : Matrix I J K) : Prop :=
  ∀ ⦃i j⦄, A i j ≠ 0 → (C i ↔ D j)

def also (C : I → Prop) : I → Prop := fun i => ¬C i

def part (C : I → Prop) (X : Matrix I I K) : Matrix I I K := by
  classical
  exact Matrix.of fun i j => if C i ∧ C j then X i j else (1 : Matrix I I K) i j

def vector (C : I → Prop) (x : I → K) : I → K := by
  classical
  exact fun i => if C i then x i else 0

section
omit [DecidableEq I] [DecidableEq J] [DecidableEq L]

theorem Split.other (h : Split C D A) : Split (also C) (also D) A :=
  fun _ _ u => not_congr (h u)

theorem Split.symm (h : Split C D A) : Split D C Aᵀ :=
  fun _ _ u => (h u).symm

theorem Split.left (h : Split C D A) {i : I} {j : J}
    (v : C i) (w : ¬ D j) : A i j = 0 := by
  by_contra b
  exact w ((h b).mp v)

theorem Split.right (h : Split C D A) {i : I} {j : J}
    (v : ¬ C i) (w : D j) : A i j = 0 := by
  by_contra b
  exact v ((h b).mpr w)

theorem Split.mul [Fintype J] (h : Split C D A) (g : Split D E B) :
    Split C E (A * B) := by
  intro i j nz
  obtain ⟨k,_,v⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp v
  exact (h a).trans (g b)

theorem vector_here (t : C i) (x : I → K) : vector C x i = x i := by
  classical
  exact if_pos t

theorem vector_away (t : ¬ C i) (x : I → K) : vector C x i = 0 := by
  classical
  exact if_neg t

theorem Split.mv [Fintype J] (h : Split C D A) (x : J → K) :
    A *ᵥ vector D x = vector C (A *ᵥ x) := by
  ext i
  by_cases t : C i
  · rw [vector_here t]
    refine sum_congr rfl fun j _ => ?_
    dsimp only
    by_cases g : D j
    · rw [vector_here g]
    rw [h.left t g,zero_mul,zero_mul]
  rw [vector_away t]
  refine sum_eq_zero fun j _ => ?_
  dsimp only
  by_cases g : D j
  · rw [h.right t g,zero_mul]
  rw [vector_away g,mul_zero]

end

theorem part_here (u : C i) (v : C j) (X : Matrix I I K) : part C X i j = X i j := by
  classical
  exact if_pos ⟨u,v⟩

theorem part_out (u : ¬C i) (X : Matrix I I K) (j : I) :
    part C X i j = (1 : Matrix I I K) i j := by
  classical
  exact if_neg fun t => u t.1

theorem part_off (u : ¬C j) (X : Matrix I I K) (i : I) :
    part C X i j = (1 : Matrix I I K) i j := by
  classical
  exact if_neg fun t => u t.2

theorem one_split (C : I → Prop) : Split C C (1 : Matrix I I K) := by
  intro i j n
  by_cases h : i = j
  · rw [h]
  exact (n (by simp [one_apply,h])).elim

theorem part_split (C : I → Prop) (X : Matrix I I K) : Split C C (part C X) := by
  intro i j n
  by_cases t : C i
  · by_cases u : C j
    · exact iff_of_true t u
    rw [part_off u] at n
    exact one_split C n
  rw [part_out t] at n
  exact one_split C n

theorem part_left (w : Split C C X) (u : C i) (j : I) : part C X i j = X i j := by
  by_cases v : C j
  · exact part_here u v _
  exact ((part_split C X).left u v).trans (w.left u v).symm

theorem part_right (w : Split C C X) (u : C j) (i : I) : part C X i j = X i j := by
  by_cases v : C i
  · exact part_here v u _
  exact ((part_split C X).right v u).trans (w.right v u).symm

@[simp] theorem part_one (C : I → Prop) : part C (1 : Matrix I I K) = 1 := by
  classical
  ext; simp [part]

theorem part_eq (a : Trial.EqualOn C X Y) : part C X = part C Y := by
  classical
  ext i j
  by_cases t : C i ∧ C j
  · rw [part_here t.1 t.2,part_here t.1 t.2,a i j t.1 t.2]
  simp [part,t]

theorem part_mul [Fintype I] (a : Split C C X) (b : Split C C Y) :
    part C (X*Y) = part C X * part C Y := by
  ext i j
  by_cases t : C i
  · rw [part_left (a.mul b) t]
    refine sum_congr rfl fun k _ => ?_
    dsimp only
    rw [part_left a t]
    by_cases u : C k
    · rw [part_left b u]
    rw [a.left t u,zero_mul,zero_mul]
  rw [part_out t]
  change _ = ∑ k, part C X i k * part C Y k j
  simp [part_out t X,one_apply,part_out t Y]

end
end FastLDMI.Tier.Sectional
