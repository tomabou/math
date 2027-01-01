import FastLDMI.DTree.Index

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Writing a heterogeneous array

Every address is written once. The backing value is only a default,
and is never queried by the loop. In particular constructing the
array requires no precomputation on the default.
-/

open Arms.Dag MM
namespace Index
variable {A : I → Type} {l : List I}

def typedLoop (init : ∀ i, A i) (p : ∀ i, Result (A i)) : List I → Result (∀ i, A i)
  | [] => ⟨init,steps [.read,.jump,.read,.write]⟩
  | j::l =>
    let u := p j
    let v := typedLoop init p l
    ⟨Function.update v.value j u.value,u.cost+v.cost+steps
      [.read,.jump,.read,.read,.read,.jump,.read,.read,.jump,.read,.read,.read,.write]⟩

omit [Fintype I] in
theorem typedLoop_ok (init : ∀ i, A i) (p : ∀ i, Result (A i)) (l : List I) :
    (∀ j ∈ l, (typedLoop init p l).value j = (p j).value) ∧
    (typedLoop init p l).cost = 4+13*l.length+(l.map fun j => (p j).cost).sum := by
  induction l with
  | nil => simp [typedLoop,steps]
  | cons i l h =>
    simp only [typedLoop,steps,List.length_nil,List.length_cons,h.2,List.map_cons,List.sum_cons]
    refine ⟨?_,by omega⟩
    intro j m
    by_cases e : j = i
    · subst j; rw [Function.update_self]
    rw [Function.update_of_ne e]
    exact h.1 j ((List.mem_cons.mp m).resolve_left e)

def typed (w : Index I) (init : ∀ i, A i) (p : ∀ i, Result (A i)) :=
  let u := typedLoop init p w.list
  (⟨u.value,u.cost+steps [.read,.read,.read,.jump,.write]⟩ : Result (∀ i, A i))

theorem typed_ok (w : Index I) (init : ∀ i, A i) (p : ∀ i, Result (A i))
    (q : ∀ i, A i) (v : ∀ i, (p i).value = q i) :
    (typed w init p).value = q ∧
    (typed w init p).cost = 9+13*w.len+∑ i, (p i).cost := by
  obtain ⟨h,t⟩ := typedLoop_ok init p w.list
  refine ⟨funext fun j => (h j (w.contains j)).trans (v j),?_⟩
  have r := list_sum (fun i => (p i).cost) w.nodup
  rw [w.complete] at r
  simp only [typed,len,t,r,steps,List.length_nil,List.length_cons]
  omega

end Index

end
end FastLDMI.DTree
