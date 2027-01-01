import FastLDMI.TS2.Gauge.Safe
import FastLDMI.TS2.Gauge.Walk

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

open Gliding Gliding.Transit Gliding.Patch
variable {s₀ d θ u : ℤ} {r : V → Prop} {X Y : Polar.Change V K}

theorem shield (P : Input V K) (h : V) : Safe (Tier.plain P) h := by
  intro s θ y X r D p
  exact fromSource p p.source

end Gauge

end
end FastLDMI.TS2
