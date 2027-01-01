import FastLDMI.Tier.Request.Lift

/-! # Sparse pivot preservation and amortized support bound -/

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


theorem pivot_spec (a₀ : Axis T) (b₀ : Axis I)
    (h : Scale g₀ ε S₀ T₀ B₀ C₀ r.len N₀ H policy.threshold u' s')
    (d : Limit (Axes T I) policy H r.len)
    (a₁ : Normal policy.threshold Y All u₀)
    (s₁ : DTree.Informs z₀ j.axis j.tape.length (pull j.axis J₀))
    (o₁ : Focus.Sorted policy j.tape)
    (s : Selects want U Y u₀ z₀ j.axis t J₀)
    (n : Known c Y) (y : Seat A c U p w P u₀.toBed M) (v : Cache P Y All u₀ M)
    (e : Stream.Output r policy u₀ Y a b x j l d₁)
    (q : z₀.stage 0 = x) (z : z₀.contact = Route.roots (z₀.stage 0))
    (o : z₀.stage j.tape.length = beginFrom u₀ Y) :
    let p₀ := pivot a₀ b₀ r h.installation.pos g₀ policy H c p w x (Dues.masked policy r u₀.B j) (t,J₀)
    let r₀ := (Stream.mandatory j.events j.tape.length).card
    Done A policy want U p₀.val.1 p w ⟨c,Y,u₀⟩ p₀.val.2 a b l d₁ ∧
      Trail.Report policy w want ⟨c,Y,u₀⟩ p₀.val.2 ∧
      Charge policy r.len a b l d₁ j.tape.length J₀.card r₀
        (flips c.saved p₀.val.2.saved.saved) ∧
      p₀.time ≤ 17 + Dues.finish B₀ C₀ ε N₀ r.len j.tape.length J₀.card r₀
        policy.threshold u' s' := by
  subst x
  let B₀' : Finset T → Snapshot T I K → Prop := fun t f =>
    Done A policy want U t p w ⟨c,Y,u₀⟩ f a b l d₁ ∧
      Trail.Report policy w want ⟨c,Y,u₀⟩ f ∧
      Charge policy r.len a b l d₁ j.tape.length J₀.card
        (Stream.mandatory j.events j.tape.length).card (flips c.saved f.saved.saved)
  have u := finish a₀ b₀ h d a₁ s₁ s.2.2.2 y v e o₁ z o
  have q := u.post (W:=B₀' t) (fun _ f => after f d a₁ s₁ s n y v e rfl z o)
  obtain ⟨⟨f,g,m⟩,time⟩ := lift (A₀:=B₀') a₀ b₀ h.installation.pos g₀ policy H c p w
    (z₀.stage 0) (Dues.masked policy r u₀.B j) t J₀ q
  exact ⟨f,g,m,time⟩

end
end FastLDMI.Tier.Request
