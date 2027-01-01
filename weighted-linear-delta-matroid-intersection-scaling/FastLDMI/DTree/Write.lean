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

/-! # Instantiating a new slot using scalar operations

A slot is written once before the next two-coordinate pivot. The
base uses one sweep of dense writes. Every older correction has its
two individual values for this slot computed by separate dot products.
-/

open Arms.Finish Arms.Dag Blocking MM
namespace Batch

variable {A Z : Mat V K} {r₀ : I → V} {u : I → K} {p : Pack V K} {b : ℕ}
  {s : Finset V}


def scalar (d : Index I) (r : I → V) (u : I → K) (x : V → K) : Result K :=
  d.total fun j => ⟨u j * x (r j),steps [.read,.read,.read,.read,.read,.read,.mul,.write]⟩

omit [Fintype V] [DecidableEq V] in
theorem scalar_spec (d : Index I) (r : I → V) (u : I → K) (x : V → K) :
    (scalar d r u x).value = u ⬝ᵥ (x ∘ r) ∧
    (scalar d r u x).cost ≤ 7+19*d.len :=
  Index.total_spec (n:=8) d _ (fun _ => le_rfl)

def putCol (d : Index I) (i : V) (r : I → V) (u : I → K) (x : V → K) : Result (V → K) :=
  let v := scalar d r u x
  ⟨Function.update x i v.value,v.cost+steps [.read,.read,.read,.read,.jump,.read,.read,.write]⟩

omit [Fintype V] in
theorem putCol_spec (d : Index I) (i : V) (r : I → V) (u : I → K) (x : V → K) :
    (putCol d i r u x).value = mixedCol i r u x ∧
    (putCol d i r u x).cost ≤ 15+19*d.len := by
  obtain ⟨v,t⟩ := scalar_spec d r u x
  simp only [putCol,v,mixedCol,steps,List.length_cons,List.length_nil]
  exact ⟨trivial,by omega⟩

def enter (d : Index I) (i : V) (r : I → V) (u : I → K) (x : Patch V K) :
    Result (Patch V K) :=
  let v := putCol d i r u x.first
  let w := putCol d i r u x.second
  ⟨⟨v.value,w.value,x.scale⟩,v.cost+w.cost+steps
    [.read,.read,.read,.read,.read,.jump,.read,.read,.read,.read,.read,.jump,.read,
      .read,.read,.write,.write,.write]⟩

omit [Fintype V] in
theorem enter_spec (d : Index I) (i : V) (r : I → V) (u : I → K) (x : Patch V K) :
    (enter d i r u x).value = scalePatch i r u x ∧
    (enter d i r u x).cost ≤ 48+38*d.len := by
  obtain ⟨v,t⟩ := putCol_spec d i r u x.first
  obtain ⟨w,k⟩ := putCol_spec d i r u x.second
  simp only [enter,v,w,scalePatch,steps,List.length_cons,List.length_nil]
  exact ⟨trivial,by omega⟩

def scatter (d : Index I) (i : V) (r : I → V) (u : I → K) :
    List (Patch V K) → Result (List (Patch V K))
  | [] => ⟨[],steps [.read,.jump,.write]⟩
  | x::l =>
    let v := enter d i r u x
    let w := scatter d i r u l
    ⟨v.value::w.value,v.cost+w.cost+steps
      [.read,.jump,.read,.read,.read,.read,.read,.jump,.read,.read,.read,.read,.read,
        .jump,.read,.read,.write,.write]⟩

omit [Fintype V] in
theorem scatter_spec (d : Index I) (i : V) (r : I → V) (u : I → K) (l : List (Patch V K)) :
    (scatter d i r u l).value = l.map (scalePatch i r u) ∧
    (scatter d i r u l).cost ≤ 3+(66+38*d.len)*l.length := by
  induction l with
  | nil => exact ⟨rfl,by simp [scatter,steps]⟩
  | cons x l h =>
    obtain ⟨v,t⟩ := enter_spec d i r u x
    simp only [scatter,v,h.1,List.map_cons,steps,List.length_cons,List.length_nil]
    exact ⟨trivial,by rw [mul_add,mul_one];omega⟩

end Batch

end
end FastLDMI.DTree
