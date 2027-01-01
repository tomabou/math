import FastLDMI.Tier.Trail.Report
import FastLDMI.Tier.Request.Install

/-! # Amortized support bound independent of the installation representation -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Request
open Polar Arbor Sectional Numeric Scaling Traverse Pulse Rewrite Install Numeric.Dynamic Flux Service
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

variable [DecidableEq K]
  {J₀ : Finset (Fin r.len)} {z₀ : Route.Locus policy j.events}


theorem after {X : Stream.Square K r.len j.tape.length}
    (u : Committed z₀ r j.axis u₀.B X c t p w J₀ f)
    (d : Limit (Axes T I) policy H r.len)
    (a₁ : Normal policy.threshold Y All u₀)
    (s₁ : DTree.Informs z₀ j.axis j.tape.length (pull j.axis J₀))
    (s : Selects want U Y u₀ z₀ j.axis t J₀)
    (n : Known c Y) (y : Seat A c U p w P u₀.toBed M) (v : Cache P Y All u₀ M)
    (e : Stream.Output r policy u₀ Y a b x j l d₁)
    (q : z₀.stage 0 = x) (z : z₀.contact = Route.roots (z₀.stage 0))
    (o : z₀.stage j.tape.length = beginFrom u₀ Y) :
    let r₀ := (Stream.mandatory j.events j.tape.length).card
    Done A policy want U t p w ⟨c,Y,u₀⟩ f a b l d₁ ∧ Trail.Report policy w want ⟨c,Y,u₀⟩ f ∧
      Charge policy r.len a b l d₁ j.tape.length J₀.card r₀ (flips c.saved f.saved.saved) := by
  subst x
  have g := Reform.geometry e d.bound.bound
  have r₀ := Flux.count u s.2.2.2 z o y v d.bound.width d.bound.threshold
  have d₀ := e.walk.bottom.1
  have k : l ≤ a ∧ d₁ ≤ b := by
    obtain ⟨h₁,h₂⟩ := e.walk.paid
    exact ⟨h₁.symm ▸ Nat.le_add_right _ _, h₂.symm ▸ Nat.le_add_right _ _⟩
  have b₁ (zero : policy.limit = some 0) : l = a ∧ d₁ = b := by
    obtain ⟨x,y,_⟩ := Flux.unchanged e.walk zero
    exact ⟨x.symm,y.symm⟩
  have t₀ : t.card ≤ 2 := by
    cases want
    · simp [(s.2.2.1 rfl).1]
    exact (s.2.1 rfl).le
  refine ⟨?_,⟨u.carried a₁ o,Trail.extend u s s₁ z o y v⟩,⟨g.size,(card_le_univ J₀).trans_eq (Fintype.card_fin _),?_,e.axes,k.1,k.2⟩⟩
  · exact done u o z d.bound.depth d.bound.threshold d.bound.width s n y v d₀ k b₁
  · exact r₀.trans (Nat.add_le_add_right (Nat.add_le_add_right t₀ _) _)

end
end FastLDMI.Tier.Request
