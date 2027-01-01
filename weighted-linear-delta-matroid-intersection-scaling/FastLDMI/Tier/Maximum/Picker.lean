import FastLDMI.Tier.Maximum.Budget

/-! # Paired calls to the fixed-table solver and projection -/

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

def Largest (s : Seat A c U p w P u₀.toBed L) (t : Finset T) :=
  t ⊆ U ∧ ∀ y d, y ⊆ U → Reg s.layout.table (axes y d) → y.card ≤ t.card

theorem largest (s : Seat A c U p w P u₀.toBed L) (a : Axis T)
    {y : Blocking.Fixed.Answer T (Axes T I)}
    (h : Blocking.Fixed.Done s.layout.table U (a.len+1) y) :
    Largest s y.1 := by
  have w := card_le_univ y.1
  rw [← a.length_eq] at w
  exact ⟨h.subset,h.optimal (by have := h.cards; omega)⟩

def picker (g₀ : Kernels) (a : Axis T) (r : Axis (Axes T I)) (pos : 0 < r.len)
    (U : Finset T) (u₀ : Store (Axes T I) K) (x : Traverse.State (Axes T I) K)
    (j : Stream.Report (Axes T I) K r.len) := do
  let B ← Route.load r x
  let y ← Pulse.invoke (solve g₀ a r U u₀)
  let t ← Pulse.fst y
  let w ← Pulse.snd y
  let sel ← Pulse.fst w
  let σ ← Pulse.ref j.axis
  let F ← Pulse.ref j.events
  let h ← Pulse.read σ.symm ⟨0,pos⟩
  let out ← Pulse.invoke (exchange g₀ a (Index.ofAxis r) h u₀ t sel σ x B F)
  Pulse.join t out

structure Selection (s : Seat A c U p w P u₀.toBed L)
    (Z : Route.Locus policy j.events) (y : Finset T × Finset (Fin r.len)) : Prop where
  maximum : Largest s y.1
  choice : Install.Proposal Z j.axis u₀.B y.1 y.2
  instruct : Informs Z j.axis j.tape.length (Sectional.pull j.axis y.2)

def tariff (γ N M : ℕ) := 6001000*γ*N^2*M

theorem picker_bound {v y m n N t : ℕ} (g : 0 < γ) (p : 0 < M)
    (w : n+1 ≤ N) (a : m ≤ 84*(n+1)^2) (b : v ≤ 300*N^2+15*γ*N^2*M+15)
    (c : y ≤ 6000002*γ*N^2*M) (l : t ≤ m + v + y + 64) : t ≤ tariff γ N M := by
  have d : (n+1)^2 ≤ N^2 := Nat.pow_le_pow_left w 2
  have k : 1 ≤ N^2 := Nat.succ_le_of_lt (pow_pos (by omega) 2)
  have h : N^2 ≤ γ*N^2*M := (Nat.le_mul_of_pos_left _ g).trans (Nat.le_mul_of_pos_right _ p)
  unfold tariff
  simp only [Nat.mul_assoc] at h b c ⊢
  omega

end
end FastLDMI.Tier.Maximum
