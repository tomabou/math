import FastLDMI.Tower.Pile

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Tower
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u v : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {w : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {r : V → Twig V K} {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing Stash
variable {X Y Z : List (Stash.Trace V)} {e : Stash.Trace V}
open Ridge
variable {j₀ : Fin k} {c : Fin k → ℕ} {m₀ m₁ : ℕ}
open Small
open Motion Stability
variable {d : Motion.Decision V K} {α : ℤ} {μ : V → V}
variable  {G : Finset V}
variable {I : Finset V}
variable {J : Finset V} {F : V → List (Stash.Trace V)} {ρ : List (Event V K)}
variable {o' : Event V K} {ζ : Option (Event V K)}


/-- Consecutive large growth steps either add a new layer or replace
the very top of an existing layer. -/
inductive Impact (C : Finset V) (x y : Store V K) (o : Event V K) : Option (Event V K) → Prop
  | fresh (low : o.low = x.toBed)
      (higher : ∀ i ∈ o.scope, stack C y i = snap o :: stack C x i) :
      Impact C x y o none
  | extend (o' : Event V K) (crown : Crown C x o')
      (same : o'.scope = o.scope) (low : o'.low = o.low)
      (higher : ∀ i ∈ o.scope, (stack C y i).tail = (stack C x i).tail) :
      Impact C x y o (some o')

structure Rise (M a : ℕ) (D C E : Finset V) (x y : Store V K) (o : Event V K)
    (ζ : Option (Event V K)) (t : ℕ) : Prop where
  crown : Crown C y o
  sub : o.scope ⊆ E
  big : M < o.scope.card
  half : a < 2*o.scope.card
  size : o.scope.card ≤ a
  coarser : ∀ i ∈ o.scope, ∀ j ∈ C, x.m j = x.m i → j ∈ o.scope
  cap : C.card ≤ a
  step : Impact C x y o ζ
  funds : Affords M a D C o.scope x y t
  norm : ∀ ρ, Reach E o.scope o.low.q ρ → Reach E o.scope y.q (o::ρ)

theorem meet (l : G ⊆ C) (r : I ⊆ C) (e : C.card ≤ a) (g : a < 2*G.card) (s : a < 2*I.card) :
    ∃ i ∈ G, i ∈ I := by
  by_contra! h
  have t : Disjoint G I := disjoint_left.mpr h
  have := (card_union_of_disjoint t).symm.le.trans (card_le_card (union_subset l r))
  omega

namespace Rise
variable (r₀ : Rise M a D C E x y o ζ v)
include r₀

theorem first : Pile M a D C E y o [] v := by
  refine ⟨r₀.crown,r₀.sub,⟨o.scope,Subset.refl _,?_⟩,empty _ _ _,r₀.norm _ (empty _ _ _)⟩
  have w := r₀.crown
  cases r₀.step with
  | fresh _ j =>
    exact launch r₀.half rfl r₀.big r₀.size r₀.funds j
      (fun i b => debt_tail _)
  | extend q _ l _ r =>
    apply launch (F:=fun i => (stack C x i).tail) r₀.half rfl r₀.big r₀.size r₀.funds
    · exact fun i b => (w.form b).trans (congrArg _ (r i b))
    exact fun _ _ => le_rfl

theorem subset (p : Pile M a D C E x o' ρ t) : o'.scope ⊆ o.scope := by
  obtain ⟨i,g,d⟩ := meet p.crown.sub r₀.crown.sub r₀.cap p.bottom r₀.half
  exact fun j u => r₀.coarser i d j (p.crown.sub u)
    ((p.crown.root u).trans (p.crown.root g).symm)

theorem previous {o₁ : Event V K} (p : Pile M a D C E x o' ρ t)
    (w : Crown C x o₁) (e : o₁.scope = o.scope) : o' = o₁ := by
  have l := r₀.subset p p.crown.hub
  rw [← e] at l
  have d := (p.crown.root p.crown.hub).symm.trans (w.root l)
  have r : o'.scope = o₁.scope := by rw [p.crown.group,w.group,d]
  exact (p.crown.same r d).trans w.check.symm
end Rise


end
end FastLDMI.Tower
