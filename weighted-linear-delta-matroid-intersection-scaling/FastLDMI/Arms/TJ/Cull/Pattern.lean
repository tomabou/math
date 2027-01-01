import FastLDMI.Arms.TJ.Cull.Brush

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Cull

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {M : I → Symbol I K} {ρ η τ : I → K} {i j k b : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {l r t : List (Label I K)} {o : Order I} {n : ℕ}

variable [DecidableEq K] {X Y : Symbol I K}
  {s t w G H : Finset I} {a c d : I} {m : ℕ} {α : K}
  {l₀ l₁ : Trail I K} {ar : Term I K}
structure Pattern (P : Script I K) (a b k : I) (z : Trail I K) : Prop where
  diff : a ≠ b
  left : a ∉ z.reads
  right : b ∉ z.reads
  fresh : z.Fresh
  run : ∀ ρ, z.run ρ (ρ a) (ρ b) = ⟨fire ρ P,ρ k⟩

variable {x y u : K} {g : Bool} {tag : I × I}

namespace Pattern

def trialSpace (U : Finset I) (a b : I) : Plane K :=
  Plane.prod (decide (a ∈ U)) (decide (b ∈ U))

theorem enough (h : Allowed U ρ) : (trialSpace U a b).Has (ρ a) (ρ b) :=
  Plane.mem_prod.mpr ⟨eligible h,eligible h⟩

def chosen (U : Finset I) (a b : I) (z : Trail I K) := z.prune U (trialSpace U a b)

theorem install (p : Pattern P a b k l₀) (h : Allowed U ρ)
    (xy : (trialSpace U a b).Has x y) :
    ∃ η, Allowed U η ∧ l₀.run ρ x y = ⟨fire η P,η k⟩ := by
  obtain ⟨u,w⟩ := Plane.mem_prod.mp xy
  let η := Function.update (Function.update ρ a x) b y
  refine ⟨η,override (override h u) w,?_⟩
  have e (i) (m : i ∈ l₀.reads) : ρ i = η i := by
    unfold η
    rw [Function.update_of_ne (show i ≠ b from fun n => p.right (n ▸ m)),
      Function.update_of_ne (show i ≠ a from fun n => p.left (n ▸ m))]
  have f := p.run η
  rw [Trail.congr e]
  rw [←f]
  simp [η,p.diff]

theorem access (p : Pattern P a b k l₀) (u : a ∈ Z) (v : b ∈ Z)
    (r : l₀.reads ⊆ Z) : Permit Z (P.deck [] tag) := by
  apply Permit.deck
  intro ρ η e
  have g := Trail.congr (t:=l₀) (fun _ m => e _ (r m)) (ρ a) (ρ b)
  rw [p.run,e _ u,e _ v,p.run] at g
  exact congrArg Trail.Out.checks g

end Pattern

end Cull

end
end FastLDMI.Arms.TJ
