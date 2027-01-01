import FastLDMI.Tier.Maximum.Execute

/-! # Paid extraction of the two blocks -/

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


def frame (v : Index V) (a : Index T) (x : T → V) (B : Matrix V V K) :
    Result (Matrix T T K × Matrix T V K) :=
  let e := a.table (fun i j => ⟨(-(B.submatrix x x)) i j,cellFee⟩)
  let r := a.fill (fun _ => (0:K)) fun i =>
    let f := v.fill 0 (fun j => ⟨(-(B.submatrix x id)) i j,cellFee⟩)
    ⟨f.value,f.cost+steps [.read,.read,.read,.read,.read,.jump,.write]⟩
  ⟨(Matrix.of e.value,Matrix.of r.value),e.cost+r.cost+steps [
    .write,.write,.write,.write,.write,.read,.read,.read,.read,.jump,
    .read,.read,.read,.read,.jump,.read,.read,.write,.write,.write]⟩

theorem frame_ok (v : Index V) (a : Index T) (x : T → V) (B : Matrix V V K)
    (n : Fintype.card T ≤ Fintype.card V) :
    (frame v a x B).value = ((-(B.submatrix x x)),(-(B.submatrix x id))) ∧ (frame v a x B).cost ≤ 120*(Fintype.card V+1)^2 := by
  obtain ⟨u,y⟩ := a.table_spec (fun i j => ⟨(-(B.submatrix x x)) i j,cellFee⟩) ((-(B.submatrix x x)))
    (fun _ _ => rfl) (k:=30) (fun _ _ => le_rfl)
  have z (i : T) := v.fill_spec 0 (fun j => ⟨(-(B.submatrix x id)) i j,cellFee⟩)
    ((-(B.submatrix x id)) i) (fun _ => rfl) (n:=30) (fun _ => le_rfl)
  obtain ⟨p,t⟩ := a.fill_spec (fun _ => (0:K)) (fun i =>
    let f := v.fill 0 (fun j => ⟨(-(B.submatrix x id)) i j,cellFee⟩)
    ⟨f.value,f.cost+steps [.read,.read,.read,.read,.read,.jump,.write]⟩) ((-(B.submatrix x id)))
    (fun i => (z i).1) (fun i => Nat.add_le_add_right (z i).2 7)
  dsimp only [frame]
  rw [u,p]
  rw [a.length,v.length] at t
  rw [a.length] at y
  refine ⟨rfl,(Nat.add_le_add_right (Nat.add_le_add y t) 20).trans ?_⟩
  nlinarith only [n,Nat.mul_le_mul n n,Nat.mul_le_mul_left (Fintype.card V) n,
    Nat.zero_le (Fintype.card V),Nat.zero_le (Fintype.card V^2)]

end
end FastLDMI.Tier.Maximum
