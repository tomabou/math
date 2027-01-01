import FastLDMI.DTree.Write

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # The explicit row and column sweep for extension -/

open Arms.Finish Arms.Dag Blocking MM
namespace Batch

variable {A Z : Mat V K} {r₀ : I → V} {u : I → K} {p : Pack V K} {b : ℕ}
  {s : Finset V}


def line (w : Index V) (i : V) (x : V → K) : Result (V → K) :=
  w.fill 0 fun j => ⟨if j = i then 0 else -x j,
    steps [.read,.read,.jump,.read,.read,.read,.add,.write]⟩

def change (w : Index V) (i : V) (x : V → K) (A : LDMI.Mat V K) : Result (LDMI.Mat V K) :=
  w.fill (fun _ => 0) fun j => ⟨Function.update (A j) i (x j),
    steps [.read,.read,.read,.read,.read,.write]⟩

def dense (w : Index V) (d : Index I) (i : V) (r : I → V) (u : I → K)
    (A : LDMI.Mat V K) : Result (LDMI.Mat V K) :=
  let x := w.fill 0 (fun j =>
    let y := scalar d r u (A j)
    ⟨y.value,y.cost + steps [.read,.read,.read,.read,.read,.jump,.write]⟩)
  let z := change w i x.value A
  let l := line w i x.value
  ⟨Function.update z.value i l.value,x.cost+z.cost+l.cost+steps
    [.read,.read,.jump,.read,.read,.read,.read,.jump,.read,.read,.read,.jump,
      .read,.read,.read,.write]⟩

theorem dense_spec (a : Alt A) (w : Index V) (d : Index I) (i : V)
    (r : I → V) (u : I → K) :
    (dense w d i r u A).value = mixed i r u A ∧
    (dense w d i r u A).cost ≤ 40+(49+19*d.len)*w.len := by
  let x := fun j => u ⬝ᵥ (A j ∘ r)
  have p := Index.fill_spec (n:=14+19*d.len) w 0 (fun j =>
    let y := scalar d r u (A j)
    ⟨y.value,y.cost + steps [.read,.read,.read,.read,.read,.jump,.write]⟩) x
    (fun j => (scalar_spec d r u _).1) (fun j => by
      have := (scalar_spec d r u (A j)).2
      simp only [steps,List.length_cons,List.length_nil]; omega)
  have l : (line w i x).value = (fun j => if j = i then 0 else -x j) ∧
      (line w i x).cost ≤ 8+15*w.len :=
    Index.fill_spec (n:=8) w 0 _ _ (fun _ => rfl) (fun _ => le_rfl)
  have z : (change w i x A).value = (fun j => Function.update (A j) i (x j)) ∧
      (change w i x A).cost ≤ 8+13*w.len :=
    Index.fill_spec (n:=6) w _ _ _ (fun _ => rfl) (fun _ => le_rfl)
  unfold dense
  dsimp only
  rw [p.1,z.1,l.1]
  constructor
  · funext j k
    by_cases v : j = i
    · subst j
      rw [Function.update_self]
      by_cases t : k = i
      · subst k; rw [if_pos rfl,(mixed_alt a _ _ _).diag]
      rw [if_neg t,(mixed_alt a _ _ _).skew,mixed_cross a _ _ _ t]
      rfl
    rw [Function.update_of_ne v]
    by_cases t : k = i
    · subst k
      rw [Function.update_self,mixed_cross a _ _ _ v]
      rfl
    rw [Function.update_of_ne t,mixed_out _ _ _ _ t v]
  have b := p.2
  have c := z.2
  have e := l.2
  simp only [steps,List.length_cons,List.length_nil] at b ⊢
  nlinarith

def populate (w : Index V) (d : Index I) (i : V) (r : I → V) (u : I → K)
    (p : Pack V K) : Result (Pack V K) :=
  let v := dense w d i r u p.base
  let t := scatter d i r u p.patches
  ⟨⟨v.value,p.mask,t.value,p.count⟩,v.cost+t.cost+steps
    [.read,.read,.read,.read,.read,.read,.read,.jump,.read,.read,.read,.read,
      .read,.read,.jump,.read,.read,.read,.read,.write,.write,.write,.write]⟩

theorem populate_spec (a : Alt p.base) (w : Index V) (d : Index I) (i : V)
    (r : I → V) (u : I → K) :
    (populate w d i r u p).value = scaled i r u p ∧
    (populate w d i r u p).cost ≤ 80*(1+w.len+p.patches.length)*(1+d.len) := by
  obtain ⟨v,t⟩ := dense_spec a w d i r u
  obtain ⟨q,h⟩ := scatter_spec d i r u p.patches
  simp only [populate,v,q,scaled,steps,List.length_cons,List.length_nil]
  exact ⟨trivial,by nlinarith⟩

end Batch

end
end FastLDMI.DTree
