import FastLDMI.Tier.Maximum.Cardinal

/-! # Choosing a largest terminal set in exposed coordinates -/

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



open Traverse Service Stream Scaling

variable {A : LDMI.Mat (Axes T I) K} {c : Tier.Record I} {U t : Finset T}
    {p : T → ℤ} {w : I → ℤ} {P : Tier.Book (Axes T I) K}
    {u₀ : Store (Axes T I) K} {Y : Bin (Axes T I) K} {L : Polar.Change (Axes T I) K}
    {σ : Axes T I ≃ Fin m} {J : Stream.Jobs (Axes T I) K k}
    {policy : Policy} {z : Route.Locus policy J}
    {q : DTree.Processor K} {exec : Inquiry (Axes T I) K}
    {φ : Axes T I → ℕ} {reg : DTree.Registry (name u₀.m)}
    {sel : Finset (Axes T I)}

set_option synthInstance.maxSize 1000

open Blocking

def extract (a : Axis T) (r : Axis (Axes T I)) (u₀ : Store (Axes T I) K) :=
  let v := Index.ofAxis r
  let x := v.add v
  let y := (Index.ofAxis a).add x.value
  let z := y.value.table (DTree.Root.access u₀)
  (⟨z.value,x.cost+y.cost+z.cost+steps [.read,.read,.read,.read,.jump,.read,.read,.read,
    .read,.jump,.read,.read,.read,.read,.read,.read,.jump,.write]⟩ :
      Result (LDMI.Mat (Axes T (Axes T I)) K))

theorem extract_ok (a : Axis T) (r : Axis (Axes T I))
    (s : Seat A c U p w P u₀.toBed L) (n : Service.Size r.len N M d) :
    (extract a r u₀).value = s.layout.table ∧
      (extract a r u₀).cost ≤ 300*N^2 := by
  let v := Index.ofAxis r
  let x := v.add v
  let y := (Index.ofAxis a).add x.value
  have h := (DTree.Root.served s).1
  obtain ⟨q,k⟩ := y.value.table_spec (DTree.Root.access u₀) s.layout.table h.1 h.2
  have i := v.add_cost v
  have j := (Index.ofAxis a).add_cost x.value
  rw [r.length_eq] at n
  have l := n.large
  have b := width n
  rw [Index.length] at k
  rw [Fixed.width] at b
  simp only [Index.length,Fintype.card_sum,Axes] at i j b k l
  dsimp only [extract]
  refine ⟨q,(Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add i j) k) 18).trans ?_⟩
  have a₁ : 0 < N := by omega
  have a₂ := Nat.le_self_pow (show 2 ≠ 0 by decide) N
  have z := Nat.pow_le_pow_left
    (show Fintype.card T + (Fintype.card T + (Fintype.card I + Fintype.card I) +
      (Fintype.card T + (Fintype.card I + Fintype.card I)))+1 ≤ N by omega) 2
  omega

variable [DecidableEq K]

def solve (g₀ : Kernels) (a : Axis T) (r : Axis (Axes T I))
    (U : Finset T) (u₀ : Store (Axes T I) K) :=
  let x := extract a r u₀
  let y := Fixed.solve g₀ a r x.value U (a.len+1)
  (⟨y.value,x.cost+y.cost+steps [.read,.read,.read,.jump,.read,.read,.read,.read,.read,
    .read,.read,.read,.add,.jump,.write]⟩ : Result (Fixed.Answer T (Axes T I)))

theorem solve_ok (g : MM.Realizes g₀ ε S T' C D)
    (a : Axis T) (r : Axis (Axes T I)) (h : Service.Size r.len N M d)
    (s : Seat A c U p w P u₀.toBed L) (w : rate T' C D ε N ≤ γ) :
    let y := solve g₀ a r U u₀
    Fixed.Done s.layout.table U (a.len+1) y.value ∧
      y.cost ≤ 300*N^2+15*γ*N^2*M+15 := by
  obtain ⟨e,c⟩ := extract_ok a r s h
  obtain ⟨_,t,z⟩ := Fixed.solve_bounds g a r (DTree.Root.served s).2 U (a.len+1)
  rw [r.length_eq] at h
  have f := Nat.cast_le (α:=ℝ) |>.mp ((z.trans (Fixed.budget_trace g t)).trans
    (paid g (width h) Fixed.width_pos h.cover w))
  dsimp only [solve]
  rw [e]
  exact ⟨t.done,Nat.add_le_add_right (Nat.add_le_add c f) 15⟩

end
end FastLDMI.Tier.Maximum
