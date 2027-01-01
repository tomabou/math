import FastLDMI.Tier.Service.Continue

/-! # The common opening request, including the two inventory withdrawals -/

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

theorem elapsed {a b x y w : ℕ} (u : a ≤ x) (v : b ≤ y+32+w) :
    2 + (2 + (2 + (a + 1 + b))) ≤ x+y+64+w := by omega

theorem run_spec (mode : Adapt.Mode)
    (h : Scale g₀ ε S₀ T₀ B₀ C₀ r.len N₀ H M₀ u' s')
    (d : Admits (Axes T I) policy H r.len)
    (s : Solves pick a₀ b₀ r policy tax)
    (n : Known c Y) (y : Seat A c U p w P u₀.toBed M)
    (v : Cache P Y All u₀ M) (ledger : Inventory.Account policy.threshold Y All a b)
    (goal : want = true → Success y) :
    let z := run a₀ b₀ r h.installation.pos g₀ mode H pick policy want U p w ⟨c,Y,u₀⟩
    ∃ l d k j r₀, Done A policy want U z.val.1 p w ⟨c,Y,u₀⟩ z.val.2 a b l d ∧
      Charge policy r.len a b l d k j r₀ (flips c.saved z.val.2.saved.saved) ∧
      z.time ≤ amount B₀ C₀ ε tax N₀ r.len k H M₀ u' s' (a-l) (b-d) j r₀ mode := by
  obtain ⟨l,d₀,j,e⟩ := Stream.expand_spec r d.depth v ledger d.bound h.opening
  obtain ⟨f,r₀,u,a,b⟩ := continue_spec mode h d s n y v goal j
  exact ⟨l,d₀,_,f,r₀,u,a,elapsed e b⟩

end
end FastLDMI.Tier.Service
