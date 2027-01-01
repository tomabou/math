import FastLDMI.Tier.Maximum.Pivot

/-! # Maximum-cardinality pivot on a complete ordinary store -/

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
    {j : Stream.Report (Axes T I) K r.len} {Z : Route.Locus (entire M) j.events}
    {x : Traverse.State (Axes T I) K} {i a₁ b₁ : ℕ}
    {f : Install.Snapshot T I K} {J₀ : Finset (Fin r.len)}

open Install Flux

def charge (γ N M : ℕ) := 7000000*γ*N^2*M

def execute (a : Axis T) (b : Axis I) (r : Axis (Axes T I)) (pos : 0 < r.len)
    (g : Kernels) (M : ℕ) (U : Finset T) (p : T → ℤ) (w : I → ℤ)
    (f : Snapshot T I K) := do
  let h ← Pulse.ref g.menu
  let t ← Pulse.ref f.tree
  let y ← Pulse.ref f.bank
  let u ← Stream.expand r h r.len (entire M) t y
  complete a b r pos g U p w f t u

theorem allowance_max (b : Budget g₀ ε S T' C D n N M d γ) :
    units γ N M d N 0 ≤ 2*γ*(N^2*M) := by
  refine (Nat.mul_le_mul_left γ (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left (N^2) b.size.limited) _) 0)).trans_eq ?_
  ring

theorem expenditure {v x : ℕ} (b : Budget g₀ ε S T' C D n N M d γ)
    (r : v ≤ 60000*units γ N M d N 0)
    (q : x ≤ tariff γ N M + 32 + 10000*units γ N M d N 0) :
    2+(2+(2+(v+1+x))) ≤ charge γ N M := by
  have g := allowance_max b
  have t : 0 < γ*(N^2*M) :=
    Nat.mul_pos (pos b) (Nat.mul_pos (pow_pos (by have := b.size.large; omega) _) (by
      have := b.size.high; omega))
  unfold tariff at q
  unfold charge
  simp only [Nat.mul_assoc] at g q ⊢
  omega

theorem execute_ok (b : Budget g₀ ε S T' C D r.len N M d γ)
    (a₀ : Axis T) (b₀ : Axis I)
    (s : Seat A c U p w P u₀.toBed L) (v : Cache P Y All u₀ L)
    (a : EmptyOn Y All) (n : Known c Y) :
    (execute a₀ b₀ r b.size.pos g₀ M U p w ⟨c,Y,u₀⟩).Ensures
      (Result M s) (charge γ N M) := by
  have h := (supply b).all
  obtain ⟨i,j,e,u⟩ := Stream.expand_spec r h.window.depth v (.free a) h.window.bound h.scale.opening
  have y := Reform.geometry e h.window.bound
  obtain ⟨g,o⟩ := complete_ok b a₀ b₀ s v a n e
  rw [Nat.zero_sub,Nat.zero_sub] at u
  exact ⟨g,expenditure b (u.trans (Service.opening h.rates h.fit y.size
    (Nat.zero_le N) 0)) o⟩

end
end FastLDMI.Tier.Maximum
