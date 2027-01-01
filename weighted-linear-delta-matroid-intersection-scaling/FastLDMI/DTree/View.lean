import FastLDMI.DTree.Race

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Materializing the small matrix for a search

The full matrix of duplicated ports need not be materialized. Its
scalar accessor is executed on each selected pair of coordinates.
-/

open Arms.Dag MM Blocking.Emit
namespace Match
variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    {p : Finset T} {q : Finset V} {t : Finset T} {s : Finset V}
    {α : P → T} {β : Q → V} {A : LDMI.Mat (Axes T V) K}

variable {m n : ℕ}


abbrev Access (T V K : Type) := Axes T V → Axes T V → Result K

structure Serves (f : Access T V K) (A : LDMI.Mat (Axes T V) K) : Prop where
  entry : ∀ i j, (f i j).value = A i j
  time : ∀ i j, (f i j).cost ≤ 100

variable {f : Access T V K}

def smallTable (u : Index P) (v : Index Q) (α : P → T) (β : Q → V) (f : Access T V K) :=
  let w := v.add v
  let r := u.add w.value
  let x := r.value.table fun i j =>
    let t := f (tag α β i) (tag α β j)
    ⟨t.value,t.cost+steps [.read,.jump,.read,.jump,.read,.read,.read,.write,.write,
      .read,.jump,.read,.jump,.read,.read,.read,.write,.write,.read,.read,.jump,.write]⟩
  (⟨x.value,w.cost+r.cost+x.cost+steps [.read,.read,.jump,.read,.read,.jump,.read,.read,
    .jump,.write]⟩ : Result (LDMI.Mat (Axes P Q) K))

private theorem cutting {a b c u v : ℕ}
    (p : a ≤ 19+19*v+11*v)
    (q : b ≤ 19+19*u+11*(v+v))
    (r : c ≤ (20+122)*(u+(v+v)+1)^2) :
    a+b+c+10 ≤ 800*(u+v+1)^2 := by
  nlinarith [Nat.zero_le (u*v)]

omit [Fintype T] [Fintype V] [DecidableEq T] [DecidableEq V] in
theorem smallTable_ok (u : Index P) (v : Index Q) (α : P → T) (β : Q → V)
    (e : Serves f A) :
    (smallTable u v α β f).value = restricted A α β ∧
      (smallTable u v α β f).cost ≤ 800*(u.len+v.len+1)^2 := by
  let w := v.add v
  let r := u.add w.value
  let t := fun i j =>
    let x := f (tag α β i) (tag α β j)
    (⟨x.value,x.cost+22⟩ : Result K)
  have c : ∀ i j, (t i j).cost ≤ 122 := fun i j =>
    Nat.add_le_add_right (e.time _ _) _
  obtain ⟨g,h⟩ := r.value.table_spec t (restricted A α β)
    (fun _ _ => e.entry _ _) c
  have a : w.cost ≤ _ := v.add_cost v
  have b : r.cost ≤ _ := u.add_cost w.value
  rw [Index.length w.value,Fintype.card_sum,← v.length] at b
  rw [Index.length r.value,Fintype.card_sum,Fintype.card_sum,← v.length,← u.length] at h
  change (r.value.table t).value = _ ∧ w.cost+r.cost+(r.value.table t).cost+10 ≤ _
  exact ⟨g,cutting a b h⟩

end Match

end
end FastLDMI.DTree
