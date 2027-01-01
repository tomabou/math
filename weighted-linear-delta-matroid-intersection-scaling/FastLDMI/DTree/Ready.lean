import FastLDMI.DTree.Online

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # The pending updates never overwrite future slots -/

open Arms.Dag Arms.Finish MM
namespace Online
open Slots
variable {R : Type} [Fintype R] [DecidableEq R] {d w : Finset I} {j : I}
    {b s m n : ℕ} {g₀ : Kernels} {ε S T' C D : ℝ} {l : List I}
    {c : Slots.Chart g T K R}

variable {p : Layout g T R} {x y : State g T K R}


def left (T R : Type) [Fintype T] [Fintype R] [DecidableEq T] [DecidableEq R]
    (w : Finset I) : Finset (Slots T I R) := by
  classical
  exact univ.filter fun i => ∀ j ∈ w, i ≠ old T R j ∧ i ≠ fresh T R j

theorem left_mem {i : Slots T I R} :
    i ∈ left T R w ↔ ∀ j ∈ w, i ≠ old T R j ∧ i ≠ fresh T R j := by
  classical
  simp [left]

theorem old_left (T R : Type) [Fintype T] [Fintype R] [DecidableEq T] [DecidableEq R]
    (n : j ∉ w) : old T R j ∈ left T R w := by
  rw [left_mem]
  intro k m
  have x : j ≠ k := fun e => n (e.symm ▸ m)
  simp [old,Slots.fresh,arm,x]

theorem fresh_left (T R : Type) [Fintype T] [Fintype R] [DecidableEq T] [DecidableEq R]
    (n : j ∉ w) : fresh T R j ∈ left T R w := by
  rw [left_mem]
  intro k m
  have x : j ≠ k := fun e => n (e.symm ▸ m)
  simp [old,Slots.fresh,x]

theorem raw_left (T : Type) [Fintype T] [DecidableEq T] (w : Finset I) (i : R) :
    raw T I i ∈ left T R w := by
  rw [left_mem]
  simp [old,Slots.fresh,raw]

theorem left_insert (T R : Type) [Fintype T] [Fintype R] [DecidableEq T] [DecidableEq R]
    (w : Finset I) (j : I) :
    left T R (insert j w) = ((left T R w).erase (old T R j)).erase (fresh T R j) := by
  ext i
  simp only [left_mem,mem_erase,forall_mem_insert]
  tauto

omit [Fintype V] [DecidableEq V] [Fintype I] [Field K] in
theorem signals_set (x : Replies g K) (j : I) (u : Answer (Part g j) K) :
    signals (Function.update x j u) = Function.update (signals x) j u.ray := by
  funext k
  by_cases n : k = j
  · subst k; simp [signals]
  simp [signals,n]

structure Stage (a : Heads g) (E : Matrix T T K) (F : Matrix T V K)
    (B : Matrix V V K) (b : ℕ) (d w : Finset I) (c : Slots.Chart g T K R)
    (x : State g T K R) : Prop where
  active : Slots.Valid a E F B d w c (signals x.replies) x.table.current
  ready : Arms.Finish.Ready x.table (left T R w) b

end Online

end
end FastLDMI.DTree
