import FastLDMI.DTree.Rapid.Tax
import FastLDMI.DTree.Slice

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Arms.Dag MM Online Slots
namespace Rapid
variable {R : Type} [Fintype R] [DecidableEq R]
    {p : Online.Layout g T R} {d w : Finset I} {j : I} {l l₁ l₂ : List I}
    {g₀ : Kernels} {ε S T' C D U : ℝ} {m n k : ℕ}
    {c : Slots.Chart g T K R} {r r₁ r₂ : Replies g K}
    {post : Post g K} {fee : Fee g K} {ask : Children g K}
    {Z Z₁ Z₂ : LDMI.Mat (Slots T I R) K}

variable [DecidableEq K] {W : Window (Slots T I R) K} {s : Finset (Slots T I R)}

/-! # Splitting a task list by a pass over consecutive pairs -/

def countPairs : List I → Result ℕ
  | [] => ⟨0,steps [.read,.jump,.read,.write]⟩
  | [_] => ⟨0,steps [.read,.jump,.read,.jump,.read,.write]⟩
  | _::_::l =>
    let v := countPairs l
    ⟨v.value+1,v.cost+steps [.read,.jump,.read,.jump,.read,.read,.jump,.read,.add,.write]⟩

omit [Fintype I] [DecidableEq I] in
theorem countPairs_ok (l : List I) : (countPairs l).value = l.length/2 ∧
    (countPairs l).cost ≤ 6+10*l.length := by
  induction l using countPairs.induct with
  | case1 | case2 => simp [countPairs,steps]
  | case3 _ _ l ih =>
    rw [countPairs]
    simp only [List.length_cons,steps,List.length_nil,ih.1]
    omega

structure Halves (l : List I) where
  fst : List I
  snd : List I
  eq : l = fst++snd
  first : fst.length = l.length/2

def bisect (l : List I) : Result (Halves l) :=
  let b := countPairs l
  let x := Match.cutAt b.value l
  ⟨⟨x.value.1,x.value.2,by
      rw [show x.value = _ from (Match.cutAt_ok b.value l).1]
      exact (List.take_append_drop ..).symm,
    by
      rw [show x.value = _ from (Match.cutAt_ok b.value l).1]
      simp only [b,(countPairs_ok l).1,List.length_take]
      exact min_eq_left (by omega)⟩,
    b.cost+x.cost+steps [.read,.read,.jump,.read,.read,.read,.jump,.read,.write,.write]⟩

omit [Fintype I] [DecidableEq I] in
theorem bisect_cost (l : List I) :
    (bisect l).cost ≤ 6+10*l.length + (6+14*(l.length/2)) + 10 := by
  have t := (Match.cutAt_ok (countPairs l).value l).2
  rw [← (countPairs_ok l).1]
  exact Nat.add_le_add_right (Nat.add_le_add (countPairs_ok l).2 t) 10

omit [Fintype I] [DecidableEq I] in
theorem Halves.progress (u : Halves l) (e : 2 ≤ l.length) :
    0 < u.fst.length ∧ u.fst.length ≤ u.snd.length ∧ u.snd.length ≤ u.fst.length+1 ∧
    u.snd.length < l.length := by
  have w := congrArg List.length u.eq
  rw [List.length_append] at w
  have h := u.first
  omega

omit [Fintype I] [DecidableEq V] [Fintype T] [Fintype R] in
theorem Halves.left (y : Halves l) (p : Online.Layout g T R) : sites p y.fst ⊆ sites p l := by
  have e := congrArg (sites p) y.eq
  rw [e,sites_append]
  exact subset_union_left

omit [Fintype I] [DecidableEq V] [Fintype T] [Fintype R] in
theorem Halves.right (y : Halves l) (p : Online.Layout g T R) : sites p y.snd ⊆ sites p l := by
  have e := congrArg (sites p) y.eq
  rw [e,sites_append]
  exact subset_union_right

end Rapid

end
end FastLDMI.DTree
