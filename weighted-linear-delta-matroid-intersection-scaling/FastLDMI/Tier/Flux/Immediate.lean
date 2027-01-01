import FastLDMI.Tier.Flux.Persistence

/-! # A zero-width cut visits small ordinary parts and leaves all records intact -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Flux
open Polar Arbor Pulse Rewrite Install Traverse Sectional MM MM.Schur
noncomputable section
variable {V I K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k : ℕ} {r : Axis V} {e : V ≃ Fin m} {i j h : V}
  {M B J L : Matrix V V K} {P : Book V K} {U : Store V K}
  {x : Traverse.State V K} {D : Finset V} {T : Finset (Fin m)} {θ : V → V}
  {F : Stream.Jobs V K k} {v : Reform.Archive K k m} {α : Fin k}
  {Y : Bin V K} {b : Bed V K} {c : V → Twig V K}

variable {P₀ : Book V K} {O : Polar.Change V K} {l t : ℤ}
  {policy : Policy} {z : Route.Locus policy F} {X : Stream.Square K m k}
  {a b₀ : ℕ} {R : Rect K k m} {u u₀ : Store V K}
  {j₀ : ℕ} {d : j₀ ≤ k} {y : Traverse.State V K} {w : Traverse.Entry V K}
  {s : V → K}


open Inventory

variable {j : V} {v' : Traverse.View V K} {a₀ b₁ p q : ℕ}
  {es : List (Traverse.Entry V K)}

theorem small (w : Opened policy x a₀ b₁ h l v') (u : policy.limit = some 0) :
    size (x.part h) < policy.threshold := by
  by_contra! e
  have g := w.allowed e 0 u
  have n := w.valid.nonneg h
  have p := w.positive
  omega

theorem unopened (w : Opened policy x a₀ b₁ h l v') (u : policy.limit = some 0) :
    withdraw x h v' = (0,0) ∧
      ∀ i, (Traverse.descend x h l v').bank.owner i = x.bank.owner i := by
  have n := w.valid.small (small w u) h w.fixed
  cases w.disk with
  | packet _ pin => rw [pin h w.fixed] at n; contradiction
  | ordinary =>
    refine ⟨rfl,fun i => ?_⟩
    simp [Traverse.descend,restoreBank,direct,Bin.owner]

theorem unchanged (w : Traverse.Walk policy y p q es x a₀ b₁) (u : policy.limit = some 0) :
    a₀ = p ∧ b₁ = q ∧ ∀ i, y.bank.owner i = x.bank.owner i := by
  induction w with
  | nil => exact ⟨rfl,rfl,fun _ => rfl⟩
  | snoc _ z a b ih =>
    obtain ⟨g,v⟩ := unopened z u
    rw [g] at a b
    exact ⟨a.trans ih.1,b.trans ih.2.1,fun i => (ih.2.2 i).trans (v i)⟩

theorem owner_same (a : Route.Step policy x w y) (u : policy.limit = some 0)
    (i : V) : x.bank.owner i = y.bank.owner i := by
  cases a with | openAt v => exact (unopened v u).2 i

theorem stationary (z : Route.Locus policy F) (u : policy.limit = some 0)
    (i : V) (s : ℕ) (d : s ≤ k) : (z.stage 0).bank.owner i = (z.stage s).bank.owner i := by
  induction s with
  | zero => rfl
  | succ s ih =>
    refine (ih (Nat.le_of_succ_le d)).trans ?_
    exact owner_same (z.step ⟨s,d⟩) u i

theorem unowned (w : Traverse.Valid policy x a₀ b₁) (i : V)
    (h : ¬folded (x.nodes (x.m i))) : x.bank.owner i = none := by
  apply w.local_empty (i:=i) _ i rfl
  intro p
  obtain ⟨_,_,_,_,_,_,y⟩ := Traverse.mem_boundary.mp p
  exact h (by rw [y]; trivial)


end
end FastLDMI.Tier.Flux
