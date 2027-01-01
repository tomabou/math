import FastLDMI.Audit.Mass.Basic
import FastLDMI.Tier.Install.Commit

/-! # Unsigned price mass at the final replay stage -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Audit.Mass
open Polar Arbor Tier Tier.Sectional Numeric Scaling Tier.Traverse Pulse
open Tier.Rewrite Tier.Install
noncomputable section
set_option synthInstance.maxSize 2200
set_option maxRecDepth 3100

variable {T I K : Type} [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] [Field K]
  [DecidableEq K]
  {A : Mat (Axes T I) K} {c : Tier.Record I} {U t : Finset T} {p : T → ℤ} {w : I → ℤ}
  {P : Tier.Book (Axes T I) K} {u₀ : Store (Axes T I) K} {Y : Bin (Axes T I) K}
  {M : Polar.Change (Axes T I) K} {x : Traverse.State (Axes T I) K}
  {r : Axis (Axes T I)} {f : Snapshot T I K} {policy : Policy}

variable {m k : ℕ} {e : Axes T I ≃ Fin m}
  {F : Stream.Jobs (Axes T I) K k} {J : Finset (Fin m)}
  {X : Stream.Square K m k} {z : Route.Locus policy F}

theorem mass_comp {V W : Type} [Fintype V] [Fintype W] (e : V ≃ W) (q : W → ℤ) :
    mass (q ∘ e) = mass q := e.sum_comp (fun i => |q i|)

/-- The physical row prices after the last splice are the final plan read
back in the original indexing. The replay preserves the signed profile.
The empty visibility predicate suffices for reading the price field. -/
theorem installed (s : Committed z r e u₀.B X c t p w J f)
    (h : z.contact = Route.roots (z.stage 0)) (o : z.stage k = beginFrom u₀ Y) :
    mass f.tree.q = mass u₀.q := by
  obtain ⟨v,R,θ,g,b,_,eq⟩ := s.trace
  let Q : Tier.Book (Axes T I) K :=
    { mate := FastLDMI.mate, pay := 0, mat := 0, offset := 0, visible := fun _ => False }
  have j : Unmarked Q (z.stage 0) := fun _ _ => id
  have a := (Live.all g h b j).price
  rw [eq]
  change mass (rebuild r Q.mate (z.stage 0) e F v (pull e J) θ).q = _
  rw [a]
  change mass (Replay.plan z e J v k ∘ e) = _
  rw [mass_comp,preserves g.full_price]
  change mass ((z.stage k).q ∘ e.symm) = _
  rw [mass_comp,o]
  rfl

end
end FastLDMI.Audit.Mass
