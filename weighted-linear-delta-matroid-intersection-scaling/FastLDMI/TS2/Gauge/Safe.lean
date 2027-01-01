import FastLDMI.TS2.Gauge.Motion
import FastLDMI.TS2.Virtual.Scan

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Gauge

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {D : V → Prop} {y z : Store V K} {o : V → ℤ}
    {t : Twig V K} {R J : Matrix V V K}

open Star (unitVec)
variable {b₀ : V} {f g₀ : V → K}

open Motion Scan Port
variable {m : V → V} {D : Decision V K} {s : Scan.State (H V) K}
    {r₀ : ℤ}

open Gliding Gliding.Transit Gliding.Patch
variable {s₀ d θ u : ℤ} {r : V → Prop} {X Y : Polar.Change V K}

open Gliding.Cruise Gliding.SpanRun

theorem fromSource {Q : Tier.Book V K}
    (p : Transit.Step Q .empty r {h} s₀ θ y X D)
    (o : (∃ s, Departure y {h} s Q .empty X D 1 s₀ θ) ∨
      ∃ a z f, InForce y a {h} s₀ z ∧ Calm y a ∧ Glide Q .empty {h} s₀ θ y X a f ∧
        D = cruise y.m a f) :
    Sees y.m (tight y.q y.B) h D := by
  rcases o with ⟨s,w⟩|⟨a,z,f,w,c,v,k⟩
  · rw [w.reads]
    exact actual w.valid.input.base w.stopped w.scan
  rw [k]
  exact Virtual.sees w v c

end Gauge

end
end FastLDMI.TS2
