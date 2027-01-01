import FastLDMI.Tier.Maximum.Switch

/-! # All terminal rows and all alternatives in the root schedule -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Maximum
open Polar Polar.Bundle Arbor DTree DTree.Root DTree.Online MM Arms.Dag
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {E : Matrix T T K} {F : Matrix T V K} {B : Matrix V V K}

variable {n N d M γ k m ℓ H₀ W : ℕ} {u : DTree.Registry g}
    {ε S T' C D R : ℝ} {g₀ : Kernels}



def configure (j : Index T) (u : DTree.Registry g) (v : Index V) :
    Result (Index (Axes T I) × DTree.Online.Layout g T V) :=
  let x := u.labels.add u.labels
  let e := j.add x.value
  let y := u.labels.add v
  let z := e.value.add y.value
  ⟨(e.value,⟨z.value,u.rows,fun _ a => a.val⟩),x.cost+e.cost+y.cost+z.cost+steps
    [.read,.read,.jump,.read,.read,.read,.read,.jump,.read,.read,.read,.read,.jump,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.jump,.read,.write,.write,
      .write,.write,.write,.write]⟩

theorem labels_le (u : DTree.Registry g) : Fintype.card I ≤ Fintype.card V :=
  Fintype.card_le_of_surjective g fun i => ⟨(u.head i).val,(u.head i).property⟩

theorem slots_le (j : Index T) (u : DTree.Registry g) (v : Index V)
    (n : Fintype.card T ≤ Fintype.card V) :
    (configure j u v).value.2.slots.len ≤ 6*(Fintype.card V+1) := by
  have := labels_le u
  rw [Index.length]
  simp only [Slots,Axes,Fintype.card_sum]
  omega

theorem configure_cost (j : Index T) (u : DTree.Registry g) (v : Index V)
    (n : Fintype.card T ≤ Fintype.card V) :
    (configure j u v).cost ≤ 300*(Fintype.card V+1) := by
  have t := labels_le u
  have a := u.labels.add_cost u.labels
  have b := j.add_cost (u.labels.add u.labels).value
  have c := u.labels.add_cost v
  have d := (j.add (u.labels.add u.labels).value).value.add_cost (u.labels.add v).value
  simp only [Index.length,Axes,Fintype.card_sum] at a b c d
  simp only [configure,steps,List.length_cons,List.length_nil]
  omega

theorem layout_ok (j : Index T) (u : DTree.Registry g) (v : Index V)
    (i : I) (x : Part g i) :
    (configure j u v).value.2.lookup i x = x.val := rfl

end
end FastLDMI.Tier.Maximum
