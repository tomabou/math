import FastLDMI.DTree.Rapid.Sites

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

/-! # Scatter writes for the two masks of a batch -/

def scatter {U : Type} (f : U → V) (x : V → Bool) : List U → Result (V → Bool)
  | [] => ⟨x,steps [.read,.jump,.read,.write]⟩
  | i::l =>
    let y := scatter f x l
    ⟨Function.update y.value (f i) true,y.cost+steps [
      .read,.jump,.read,.read,.read,.read,.read,.jump,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.write,.write]⟩

omit [Fintype V] in
theorem scatter_ok {U : Type} (f : U → V) (x : V → Bool) (l : List U) :
    (∀ i, (scatter f x l).value i = true ↔ (∃ j ∈ l, f j = i) ∨ x i = true) ∧
    (scatter f x l).cost = 4+19*l.length := by
  induction l with
  | nil => simp [scatter,steps]
  | cons j l ih =>
    rw [scatter]
    refine ⟨?_,?_⟩
    · intro i
      by_cases e : i = f j
      · subst i; simp
      simp [e,Ne.symm e,ih.1]
    change (scatter f x l).cost+19 = _
    rw [ih.2,List.length_cons]; omega

def markAt (p : Online.Layout g T R) (all : Bool) (j : I) (x : Slots T I R → Bool) :
    Result (Slots T I R → Bool) :=
  let y := Function.update (Function.update x (old T R j) true) (fresh T R j) true
  let a := if all then scatter (coordinates T I (p.lookup j)) y (p.rows j).list
    else ⟨y,steps [.read]⟩
  ⟨a.value,a.cost+steps [
    .read,.read,.read,.read,.read,.write,.read,.read,.read,.read,.read,.write,
    .read,.jump,.read,.read,.read,.read,.read,.read,.read,.read,.jump,.write]⟩

def group (p : Online.Layout g T R) (all : Bool) (j : I) : Finset (Slots T I R) :=
  if all then zone p j else twins T R j

omit [Fintype I] [DecidableEq V] [Fintype T] [Fintype R] in
theorem markAt_ok (p : Online.Layout g T R) (all : Bool) (j : I)
    (x : Slots T I R → Bool) :
    (∀ i, (markAt p all j x).value i = true ↔ i ∈ group p all j ∨ x i = true) ∧
    (markAt p all j x).cost ≤ 20*load g j := by
  let y := Function.update (Function.update x (old T R j) true) (fresh T R j) true
  have eq (i) : y i = true ↔ i ∈ twins T R j ∨ x i = true := by
    by_cases e : i = old T R j
    · subst i; simp [y,twins,old,Slots.fresh]
    by_cases h : i = fresh T R j <;> simp [h,e,y,twins]
  cases all with
  | false => exact ⟨eq,show 25 ≤ _ by unfold load; omega⟩
  | true =>
    let f := coordinates T I (p.lookup j)
    obtain ⟨a,b⟩ := scatter_ok f y (p.rows j).list
    refine ⟨?_,?_⟩
    · intro i
      change (scatter f y _).value i = true ↔ _
      rw [a,eq]
      simp only [group,if_true,zone,mem_union,mem_image,mem_univ,true_and,
        Index.contains,f]
      tauto
    change (scatter f y _).cost+24 ≤ _
    rw [b,show (p.rows j).list.length = _ from (p.rows j).length]
    unfold load; omega

end Rapid

end
end FastLDMI.DTree
