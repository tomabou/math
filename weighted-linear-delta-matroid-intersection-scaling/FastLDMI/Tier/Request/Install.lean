import FastLDMI.Tier.Request.Program

/-! # Proof of the sparse installation branch -/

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



theorem finish (a₀ : Axis T) (b₀ : Axis I)
    (h : Scale g₀ ε S₀ T₀ B₀ C₀ r.len N₀ H policy.threshold u' s')
    (d : Limit (Axes T I) policy H r.len)
    (a₁ : Normal policy.threshold Y All u₀)
    (s : DTree.Informs z₀ j.axis j.tape.length (pull j.axis J₀))
    (q : Proposal z₀ j.axis u₀.B t J₀)
    (y : Seat A c U p w P u₀.toBed M) (v : Cache P Y All u₀ M)
    (e : Stream.Output r policy u₀ Y a b x j l d₁)
    (o₁ : Focus.Sorted policy j.tape) (n : z₀.contact = Route.roots (z₀.stage 0))
    (o : z₀.stage j.tape.length = beginFrom u₀ Y) :
    (install r a₀ b₀ g₀ h.installation.pos policy H c t p w
      (z₀.stage 0) j.axis j.events (Focus.primary policy r j.axis j.events u₀.B) J₀).Ensures
      (Committed z₀ r j.axis u₀.B (Trial.overlay j.matrix (z₀.stored j.axis)) c t p w J₀)
      (Dues.finish B₀ C₀ ε N₀ r.len j.tape.length J₀.card
        (Stream.mandatory j.events j.tape.length).card policy.threshold u' s') := by
  unfold install Dues.finish
  apply (prepare h d a₁ s q y v e o₁ n o).then_do
  intro v t₀
  exact Install.compact a₀ b₀ t₀ (Dues.length r e.walk) q c p w

end
end FastLDMI.Tier.Request
