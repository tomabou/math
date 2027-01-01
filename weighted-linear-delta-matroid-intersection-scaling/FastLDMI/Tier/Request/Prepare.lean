import FastLDMI.Tier.Clip.Execute
import FastLDMI.Tier.Dues.Settlement
import FastLDMI.DTree.Service
import FastLDMI.Tier.Service.Ready

/-! # Sparse projection uses only the tape and its two index maps -/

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



def Local (pick : Picker T I K) :=
  ∀ a b r want U y₀ x j policy, pick a b r want U y₀ x (Dues.masked policy r y₀.tree.B j) =
    pick a b r want U y₀ x j

theorem local_picker (q : DTree.Processor K) :
    Local (DTree.Root.pick T I q) := by
  intro a b r want U y₀ x j policy
  rfl

theorem funds (q : Proposal z e u₀.B t J)
    (s : DTree.Informs z e k (pull e J))
    (n : z.contact = Route.roots (z.stage 0))
    (o : z.stage k = beginFrom u₀ Y)
    (b : Seat A c U p w P u₀.toBed M) (l : Cache P Y All u₀ M) :
    Dues.funds z r e u₀.B X J := by
  intro y₀ R h
  have x : Rewrite.Witness P c U p w := b.input
  have y : Exposed (z.stage 0) (∅ : Finset I) := by simp [Exposed]
  obtain ⟨θ,a⟩ := q.choice
  exact Track.charged h s n a (y.unmarked P) o (x.compatible _ _ _) l

structure Limit (V : Type) [Fintype V] (policy : Policy) (H m : ℕ) : Prop where
  limit : policy.limit = some H
  floor : H ≤ policy.threshold
  bound : Admits V policy (H+policy.threshold) m

theorem prepare
    (h : Scale g₀ ε S₀ T₀ B₀ C₀ r.len N₀ H policy.threshold u' s')
    (d : Limit (Axes T I) policy H r.len)
    (a₁ : Normal policy.threshold Y All u₀)
    (s : DTree.Informs z₀ j.axis j.tape.length (pull j.axis J₀))
    (q : Proposal z₀ j.axis u₀.B t J₀)
    (y : Seat A c U p w P u₀.toBed M) (v : Cache P Y All u₀ M)
    (e : Stream.Output r policy u₀ Y a b x j l d₁)
    (o₁ : Focus.Sorted policy j.tape) (n : z₀.contact = Route.roots (z₀.stage 0))
    (o : z₀.stage j.tape.length = beginFrom u₀ Y) :
    (Dues.produce g₀ h.installation.pos H policy r j.axis J₀ j.events (z₀.stage 0)
      (Focus.primary policy r j.axis j.events u₀.B)).Ensures
      (Dues.agrees z₀ r j.axis u₀.B (Trial.overlay j.matrix (z₀.stored j.axis)) J₀)
      (Dues.bill B₀ C₀ ε N₀ r.len j.tape.length (Dues.degree J₀ j.events) policy.threshold u' s') := by
  refine Dues.produce_spec h.installation (q.candidate y o e.material) n ?_
    (a₁.thin o) (Reform.geometry e d.bound.bound) (by have := d.floor; omega) ?_ ?_
    (funds q s n o y v)
  · rw [e.records]
    exact Pass.regular e.walk o₁
  · rw [e.records]
    exact Visible.covered_of_walk e.walk d.bound.bound
  rw [e.records]
  exact Contact.height j.axis e.walk d.limit

end
end FastLDMI.Tier.Request
