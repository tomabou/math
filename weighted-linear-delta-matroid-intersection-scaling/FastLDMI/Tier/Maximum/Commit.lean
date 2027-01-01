import FastLDMI.Tier.Maximum.Meter

/-! # Complete installation from a maximum solution -/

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

structure Result (M : ℕ) (s : Seat A c U p w P u₀.toBed L)
    (v : Finset T × Install.Snapshot T I K) : Prop where
  maximum : Largest s v.1
  effect : Flux.Effect (entire M) A c U v.1 p w v.2
  location : Location u₀ v.2.tree
  normal : ∀ a, Normal a v.2.bank All v.2.tree
  shift : Meter.Shift univ u₀ v.2.tree 0

theorem committed (cfg : Admits (Axes T I) (entire M) r.len r.len)
    (s : Seat A c U p w P u₀.toBed L) (v : Cache P Y All u₀ L)
    (a : EmptyOn Y All) (n : Known c Y)
    (u : Committed Z r j.axis u₀.B (Trial.overlay j.matrix (Z.stored j.axis)) c t p w J₀ f)
    (h : Z.contact = Route.roots (Z.stage 0))
    (o : Z.stage j.tape.length = beginFrom u₀ Y) (q : Selection s Z (t,J₀)) :
    Result M s (t,f) := by
  have g := Flux.large Z.bottom
  refine ⟨q.maximum,Flux.effect u q.choice h o s v n q.maximum.1,
    ⟨u.groups g cfg.depth o,fun x l tr => u.position g cfg.depth o x l tr⟩,
    fun x => u.full x rfl,?_⟩
  obtain ⟨_,_,_,y,b,_,d⟩ := u.trace
  change Meter.Shift univ u₀ f.tree 0
  rw [d]
  exact rebuild_depth _ y b rfl o a

theorem pivot_budget (b : Budget g₀ ε S T' C D r.len N M d γ)
    (e : Stream.Output r (entire M) u₀ Y 0 0 x j a₁ b₁)
    (t : Finset (Fin r.len)) :
    Install.costBound C D ε N r.len r.len j.tape.length r.len M d d
      (t.card + (Stream.mandatory j.events j.tape.length).card) .dense ≤
      10000 * units γ N M d N 0 := by
  have cfg := (supply b).all
  have g := Reform.geometry e cfg.window.bound
  apply Service.installed cfg.rates cfg.fit g.size _ 0
  have y := e.axes
  have w := card_le_univ t
  rw [Fintype.card_fin] at w
  have := small b
  omega

end
end FastLDMI.Tier.Maximum
