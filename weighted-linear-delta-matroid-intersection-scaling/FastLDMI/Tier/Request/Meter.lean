import FastLDMI.Tier.Request.Run

/-! # Release the packet potential and charge the support actually flipped -/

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



variable {γ : ℕ}

theorem account (s : Provision r g₀ ε S₀ T₀ B₀ C₀ N₀ policy.threshold u' γ tax)
    (g : Limit (Axes T I) policy H r.len)
    (d : Done A policy want U t p w y₀ f a b l d₁)
    (e : Charge policy r.len a b l d₁ k n c₁ (flips y₀.saved.saved f.saved.saved))
    (time : c₂ ≤ Dues.price B₀ C₀ ε tax N₀ r.len k policy.threshold u' (depth H) (a-l) (b-d₁) n c₁) :
    Service.Result A policy want U t p w y₀ f γ N₀ policy.threshold (depth H)
      (stowed γ N₀ policy.threshold a b) c₂ := by
  obtain ⟨a',b',f,y,q⟩ := d.stock
  rw [← r.length_eq] at q
  obtain ⟨u,v,g',w⟩ := d.effect
  have h := s.size.short (show H ≤ 2*policy.threshold by have := g.floor; omega)
  exact ⟨d.location,u,v,g',w,d.deeper,_,⟨a',b',f,rfl⟩,
    Dues.paid s.rates h s.size.height e s.projection rfl y q time⟩

theorem metered (b : Provision r g₀ ε S₀ T₀ B₀ C₀ N₀ policy.threshold u' γ tax)
    (d : Limit (Axes T I) policy H r.len)
    (a₁ : Normal policy.threshold Y All u₀)
    (s : DTree.Root.Proves pick a₀ b₀ r policy tax) (k : Local pick)
    (n : Known c Y) (y : Seat A c U p w P u₀.toBed M)
    (v : Cache P Y All u₀ M) (ledger : Accounted policy.threshold γ N₀ policy.threshold Y l)
    (goal : want = true → Success y) :
    let z := run a₀ b₀ r b.size.pos g₀ policy H pick want U p w ⟨c,Y,u₀⟩
    Service.Result A policy want U z.val.1 p w ⟨c,Y,u₀⟩ z.val.2 γ N₀ policy.threshold (depth H) l z.time ∧
      Trail.Report policy w want ⟨c,Y,u₀⟩ z.val.2 := by
  obtain ⟨a,d₀,e,rfl⟩ := ledger
  have h := b.size.thin b.kernels (show H ≤ 2*policy.threshold by have := d.floor; omega)
  obtain ⟨_,_,_,_,_,f,u,x,h⟩ := run_spec h d a₁ s k n y v e goal
  exact ⟨account b d f x h,u⟩

end
end FastLDMI.Tier.Request
