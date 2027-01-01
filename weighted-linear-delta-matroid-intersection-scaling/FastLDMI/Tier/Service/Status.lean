import FastLDMI.Tier.Service.Query

/-! # Postconditions on the actual materialized snapshot -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Service
open Polar Arbor Sectional Numeric Scaling Traverse Pulse Rewrite Install Numeric.Dynamic Flux
noncomputable section
variable {T I K : Type} [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] [Field K]
  {A : Mat (Axes T I) K} {c : Record I} {U t : Finset T} {p : T → ℤ} {w : I → ℤ}
  {P Q : Book (Axes T I) K} {u u₀ : Store (Axes T I) K} {Y Z : Bin (Axes T I) K}
  {M N : Polar.Change (Axes T I) K} {C d : Finset I}
  {D : Finset (Axes T I)} {x : Traverse.State (Axes T I) K}
  {S : Selection (Axes T I) K} {o : Axes T I → ℤ}

variable {m k : ℕ} {e : Axes T I ≃ Fin m} {r : Axis (Axes T I)}
  {F : Stream.Jobs (Axes T I) K k} {J : Finset (Fin m)}
  {X : Stream.Square K m k} {R : Matrix (Fin k) (Fin m) K} {v : Reform.Archive K k m}
  {policy : Policy} {z : Route.Locus policy F} {θ : Axes T I → Axes T I}

variable {a b : ℕ} {L G W d₀ H M₀ N₀ u' s' : ℕ}
  {S₀ T₀ B₀ C₀ ε : ℝ} {g₀ : MM.Kernels}
  {f : Snapshot T I K} {j : Stream.Report (Axes T I) K r.len}


variable {V : Type} {B : Numeric.Tree T V} {α : I → ℤ} {y y' : Face T I K}
  {want : Bool} {o₀ v₀ w₀ : Finset I} {base : I → Mark} {g : Snapshot T I K}

variable {a₀ : Axis T} {b₀ : Axis I} {pick : Picker T I K} {tax : Tariff}
  {l d₁ l₁ d₂ n c₁ c₂ k₀ : ℕ} {mode : Adapt.Mode} {y₀ : Snapshot T I K}

def Location (u₀ u : Store (Axes T I) K) :=
  (∀ i j, u.m i = u.m j ↔ u₀.m i = u₀.m j) ∧
    ∀ {G : Type} {g : Axes T I → G} {dist : G → G → ℤ},
      Placed g dist u₀.toBed → (∀ i, dist (g i) (g i) = 0) →
      (∀ i j k, dist (g i) (g k) ≤ dist (g i) (g j) + dist (g j) (g k)) →
        Placed g dist u.toBed

def Continuation (policy : Policy) (y₀ f : Snapshot T I K) :=
  ∀ {old}, Reached old y₀ → ExtendsPolicy old policy →
    y₀.saved.visible ⊆ f.saved.visible ∧
      ∀ o, o ∆ y₀.saved.saved ⊆ y₀.saved.visible →
        Extends o y₀.saved.saved f.saved.saved

structure Done (A : Mat (Axes T I) K) (policy : Policy) (want : Bool)
    (U t : Finset T) (p : T → ℤ) (w : I → ℤ)
    (y₀ f : Snapshot T I K) (a b l d : ℕ) : Prop where
  location : Location y₀.tree f.tree
  effect : t ⊆ U ∧ (want = true → t.card = 2) ∧ (want = false → t = ∅) ∧
    Effect policy A y₀.saved U t p w f
  deeper : want = false → Continuation policy y₀ f
  stock : ∃ i j, Inventory.Account policy.threshold f.bank All i j ∧
    i ≤ l+2*policy.threshold ∧ j ≤ d+(Fintype.card (Axes T I))^2
  debit : l ≤ a ∧ d ≤ b
  capped : policy.limit = some 0 → l = a ∧ d = b

theorem Done.complete (u : Done A policy want U t p w y₀ f a b l d₁)
    (s : policy.limit = none) : Inventory.Account policy.threshold f.bank All 0 0 := by
  obtain ⟨_,_,_,h⟩ := u.effect
  exact .free (h.empty s)

theorem Done.bare (u : Done A policy false U t p w y₀ f a b l d₁) :
    Effect policy A y₀.saved U ∅ p w f := by
  obtain ⟨_,_,k,h⟩ := u.effect
  exact k rfl ▸ h

variable [DecidableEq K]

theorem done (u : Committed z r e u₀.B X c t p w J f)
    (a : z.stage k = beginFrom u₀ Y) (g : z.contact = Route.roots (z.stage 0))
    (o : policy.within 0) (d : 0 < policy.threshold) (h : r.len ≤ policy.threshold^2)
    (s : Selects want U Y u₀ z e t J)
    (n : Known c Y) (y : Seat A c U p w P u₀.toBed M) (v : Cache P Y All u₀ M)
    (m : Traverse.Valid policy (z.stage 0) l d₁)
    {a₁ : ℕ} (b₁ : l ≤ a₁ ∧ d₁ ≤ b) (j : policy.limit = some 0 → l = a₁ ∧ d₁ = b) :
    Done A policy want U t p w ⟨c,Y,u₀⟩ f a₁ b l d₁ := by
  have r₀ := large z.bottom
  refine ⟨⟨u.groups r₀ o a,fun q x t => u.position r₀ o a q x t⟩,
    ⟨s.1,s.2.1,fun h => (s.2.2.1 h).1,
      Flux.effect u s.2.2.2 g a y v n s.1⟩,?_,?_,b₁,j⟩
  · intro x _ u₁ w₁
    exact ⟨remains u a u₁ w₁,fun _ w₂ => continues u (s.2.2.1 x).2 n w₂⟩
  have t₀ := u.account m r₀ h d
  rw [r.length_eq] at t₀
  exact t₀


end
end FastLDMI.Tier.Service
