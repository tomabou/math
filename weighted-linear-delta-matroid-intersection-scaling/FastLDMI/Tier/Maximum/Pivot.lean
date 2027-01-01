import FastLDMI.Tier.Maximum.Commit

/-! # The maximum request and the corresponding dense pivot -/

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

theorem pivot_ok (b : Budget g₀ ε S T' C D r.len N M d γ)
    (a₀ : Axis T) (b₀ : Axis I)
    (s : Seat A c U p w P u₀.toBed L) (v : Cache P Y All u₀ L)
    (a : EmptyOn Y All) (n : Known c Y)
    (e : Stream.Output r (entire M) u₀ Y 0 0 x j a₁ b₁)
    (z : Z.stage 0 = x) (h : Z.contact = Route.roots (Z.stage 0))
    (o : Z.stage j.tape.length = beginFrom u₀ Y)
    {y : Finset T × Finset (Fin r.len)} (q : Selection s Z y) :
    (Service.pivot a₀ b₀ r b.size.pos g₀ .dense r.len c p w x j y).Ensures
      (Result M s) (17 + 10000 * units γ N M d N 0) := by
  subst x
  rcases y with ⟨t,J₀⟩
  have f := (supply b).all
  have g := Reform.geometry e f.window.bound
  obtain ⟨u,m⟩ := Install.run_spec a₀ b₀ q.choice f.scale.installation h o s e.material g .dense
  unfold Pulse.Ensures
  rw [Service.pivot_val,Service.pivot_time]
  exact ⟨committed f.window s v a n u h o q,
    Nat.add_le_add_left (m.trans (pivot_budget b e J₀)) _⟩

def complete (a : Axis T) (b : Axis I) (r : Axis (Axes T I)) (pos : 0 < r.len)
    (g : Kernels) (U : Finset T) (p : T → ℤ) (w : I → ℤ)
    (f : Snapshot T I K) (u₀ : Store (Axes T I) K)
    (u : Traverse.State (Axes T I) K × Stream.Report (Axes T I) K r.len) := do
  let x ← Pulse.fst u
  let j ← Pulse.snd u
  let d ← picker g a r pos U u₀ x j
  let c ← Pulse.ref f.saved
  Service.pivot a b r pos g .dense r.len c p w x j d

theorem complete_ok (b : Budget g₀ ε S T' C D r.len N M d γ)
    (a₀ : Axis T) (b₀ : Axis I)
    (s : Seat A c U p w P u₀.toBed L) (v : Cache P Y All u₀ L)
    (a : EmptyOn Y All) (n : Known c Y)
    (e : Stream.Output r (entire M) u₀ Y 0 0 x j a₁ b₁) :
    (complete a₀ b₀ r b.size.pos g₀ U p w ⟨c,Y,u₀⟩ u₀ (x,j)).Ensures
      (Result M s) (tariff γ N M + 32 + 10000 * units γ N M d N 0) := by
  obtain ⟨Z,z,h,o⟩ := Replay.coordinates e
  rw [←z] at h
  obtain ⟨q,d₀⟩ := picker_ok b a₀ s e z h o
  obtain ⟨l,t₀⟩ := pivot_ok b a₀ b₀ s v a n e z h o q
  have aux {m u v w : ℕ} (d : m ≤ v) (t : u ≤ 17+w) :
      3+(3+(m+1+(2+u))) ≤ v+32+w := by omega
  exact ⟨l,aux d₀ t₀⟩

end
end FastLDMI.Tier.Maximum
