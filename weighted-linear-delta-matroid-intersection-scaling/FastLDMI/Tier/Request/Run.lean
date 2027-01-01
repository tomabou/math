import FastLDMI.Tier.Request.Continue

/-! # The sparse call including traversal and masked projection -/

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



theorem run_spec
    (h : Scale g₀ ε S₀ T₀ B₀ C₀ r.len N₀ H policy.threshold u' s')
    (d : Limit (Axes T I) policy H r.len)
    (a₁ : Normal policy.threshold Y All u₀)
    (s : DTree.Root.Proves pick a₀ b₀ r policy tax) (k : Local pick)
    (n : Known c Y) (y : Seat A c U p w P u₀.toBed M)
    (v : Cache P Y All u₀ M) (ledger : Inventory.Account policy.threshold Y All a b)
    (goal : want = true → Success y) :
    let z := run a₀ b₀ r h.installation.pos g₀ policy H pick want U p w ⟨c,Y,u₀⟩
    ∃ l d k j r₀, Done A policy want U z.val.1 p w ⟨c,Y,u₀⟩ z.val.2 a b l d ∧
      Trail.Report policy w want ⟨c,Y,u₀⟩ z.val.2 ∧
      Charge policy r.len a b l d k j r₀ (flips c.saved z.val.2.saved.saved) ∧
      z.time ≤ Dues.price B₀ C₀ ε tax N₀ r.len k policy.threshold u' s' (a-l) (b-d) j r₀ := by
  obtain ⟨j,l,d₀,e,o,q,w₀⟩ := Dues.expand_spec r d.bound.depth v ledger d.limit h.opening
  have g := continue_spec h d a₁ s k n y v goal e o
  rw [← q] at g
  obtain ⟨f,r₀,u,g,a,b⟩ := g
  exact ⟨l,d₀,_,f,r₀,u,g,a,elapsed w₀ b⟩

end
end FastLDMI.Tier.Request
