import FastLDMI.Tier.Service.Price

/-! # Pivot correctness and its support-sensitive charge on this traversal -/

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

variable [DecidableEq K]
  {J₀ : Finset (Fin r.len)} {z₀ : Route.Locus policy j.events}

theorem pivot_spec (a₀ : Axis T) (b₀ : Axis I) (mode : Adapt.Mode)
    (h : Scale g₀ ε S₀ T₀ B₀ C₀ r.len N₀ H M₀ u' s')
    (d : Admits (Axes T I) policy H r.len)
    (s : Selects want U Y u₀ z₀ j.axis t J₀)
    (n : Known c Y) (y : Seat A c U p w P u₀.toBed M) (v : Cache P Y All u₀ M)
    (e : Stream.Output r policy u₀ Y a b x j l d₁)
    (q : z₀.stage 0 = x) (z : z₀.contact = Route.roots (z₀.stage 0))
    (o : z₀.stage j.tape.length = beginFrom u₀ Y) :
    let p₀ := pivot a₀ b₀ r h.installation.pos g₀ mode H c p w x j (t,J₀)
    let r₀ := (Stream.mandatory j.events j.tape.length).card
    Done A policy want U p₀.val.1 p w ⟨c,Y,u₀⟩ p₀.val.2 a b l d₁ ∧
      Charge policy r.len a b l d₁ j.tape.length J₀.card r₀
        (flips c.saved p₀.val.2.saved.saved) ∧
      p₀.time ≤ 17 + Install.costBound B₀ C₀ ε N₀ r.len r.len j.tape.length H M₀ u' s'
        (J₀.card + r₀) mode := by
  subst x
  have g := Reform.geometry e d.bound
  obtain ⟨u,m⟩ := Install.run_spec a₀ b₀ s.2.2.2 h.installation z o y e.material g mode
  have r₀ := Flux.count u s.2.2.2 z o y v d.width d.threshold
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
  dsimp only
  rw [pivot_val,pivot_time]
  refine ⟨?_,⟨g.size,(card_le_univ J₀).trans_eq (Fintype.card_fin _),?_,e.axes,k.1,k.2⟩,?_⟩
  · exact done u o z d.depth d.threshold d.width s n y v d₀ k b₁
  · exact r₀.trans (Nat.add_le_add_right (Nat.add_le_add_right t₀ _) _)
  exact Nat.add_le_add_left m _


end
end FastLDMI.Tier.Service
