import FastLDMI.Tier.Maximum.Picker

/-! # Selection and cost from a single root execution -/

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

variable [DecidableEq K] {r : Axis (Axes T I)}
    {j : Stream.Report (Axes T I) K r.len} {Z : Route.Locus policy j.events}
    {x : Traverse.State (Axes T I) K} {i a₁ b₁ : ℕ}
    {f : Install.Snapshot T I K} {J₀ : Finset (Fin r.len)}

theorem supply (b : Budget g₀ ε S T' C D r.len N M d γ) :
    Provision r g₀ ε S T' C D N M d γ
      (Admission.sparseTax C D ε N M r.len) :=
  ⟨b.size,b.real,Admission.service.trans b.project,Admission.sparse_paid b.size b.project⟩


theorem picker_view (g₀ : Kernels) (a : Axis T) (r : Axis (Axes T I)) (pos : 0 < r.len)
    (U : Finset T) (u₀ : Store (Axes T I) K) (x : Traverse.State (Axes T I) K)
    (j : Stream.Report (Axes T I) K r.len) :
    let h := j.axis.symm ⟨0,pos⟩
    let y := solve g₀ a r U u₀
    let z := exchange g₀ a (Index.ofAxis r) h u₀ y.value.1 y.value.2.1 j.axis x
      (Route.load r x).val j.events
    (picker g₀ a r pos U u₀ x j).val = (y.value.1,z.value) ∧
      (picker g₀ a r pos U u₀ x j).time ≤ (Route.load r x).time + y.cost + z.cost + 64 := by
  have aux (a b c : ℕ) : a + 1 + (1+b+1+(3+(3+(3+(2+(2+(4+(1+c+1+4)))))))) ≤ a+b+c+64 := by
    omega
  exact ⟨rfl,aux (Route.load r x).time (solve g₀ a r U u₀).cost
    (exchange g₀ a (Index.ofAxis r) (j.axis.symm ⟨0,pos⟩) u₀
      (solve g₀ a r U u₀).value.1 (solve g₀ a r U u₀).value.2.1 j.axis x
      (Route.load r x).val j.events).cost⟩

set_option maxHeartbeats 120000 in
theorem picker_ok (b : Budget g₀ ε S T' C D r.len N M d γ)
    (a : Axis T) (s : Seat A c U p w P u₀.toBed L)
    (e : Stream.Output r policy u₀ Y 0 0 x j a₁ b₁)
    (z : Z.stage 0 = x) (h : Z.contact = Route.roots (Z.stage 0))
    (o : Z.stage j.tape.length = beginFrom u₀ Y) :
    (picker g₀ a r b.size.pos U u₀ x j).Ensures (Selection s Z) (tariff γ N M) := by
  subst x
  obtain ⟨m,y⟩ := solve_ok b.real a r b.size s b.search
  obtain ⟨l,r₀,d₀⟩ := dimensions e
  have scale := Admission.promoted b.real b.size
  rw [r.length_eq] at scale
  obtain ⟨⟨g,v⟩,w⟩ := exchange_ok b.real scale s m.regular o l a (Index.ofAxis r)
    (j.axis.symm ⟨0,b.size.pos⟩) j.axis h
  rw [← r.length_eq] at w
  rw [Nat.zero_sub] at r₀ d₀
  have t := exchange_paid b r₀ d₀ w
  obtain ⟨a₀,a₁⟩ := picker_view g₀ a r b.size.pos U u₀ (Z.stage 0) j
  rw [Route.load_val,←h] at a₀ a₁
  unfold Pulse.Ensures
  rw [a₀]
  refine ⟨⟨largest s a m,g,v⟩,?_⟩
  exact picker_bound (pos b) (by have := b.size.high; omega) (small b)
    (Route.load_time r (Z.stage 0)) y t a₁

end
end FastLDMI.Tier.Maximum
