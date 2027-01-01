import FastLDMI.TS2.Gauge.Balance
import FastLDMI.Window.Dock.Ice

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

theorem pull_mul (M L : Matrix V V K) (f : V → K) :
    pull (M*L) f = pull L f ᵥ* M⁻¹ := by
  rw [pull,pull,Matrix.mul_inv_rev,vecMul_vecMul]

def Safe (Q : Tier.Book V K) (h : V) :=
  ∀ {s θ y X r D}, Transit.Step Q .empty r {h} s θ y X D →
    Sees y.m (tight y.q y.B) h D

def Progress (f : V → K) (h : V) (l d : ℤ) (y : Store V K) (L : Matrix V V K) :=
  Floor y.q (pull L f) (rate y.q h l d)

theorem progress (a : Packet P h b₀ f) (F : Arbor.Forest P All y L)
    (k : Transit.Step (Tier.plain P) .empty r {h} s₀ θ y X D)
    (v : Safe (Tier.plain P) h)
    (j : Bound P h b₀ f d) (p : Progress f h l d y L) :
    Progress f h l d (move P.mate y D 1) (Tier.combined P.mate y D 1 * L) := by
  have r₁ := balance a F k.valid (v k) j p
  have q : (move P.mate y D 1).q h = y.q h - 1 :=
    moving_price (P:=P) k.valid h (mem_singleton_self h)
  have b : (undo (stage P.mate y D 1)).forward⁻¹ = (undo (stage P.mate y D 1)).back :=
    k.motion.pending.undo_ok.inv
  rw [Progress,pull_mul,Tier.combined,Matrix.mul_inv_rev,k.motion.consistent.inv,
    b,← vecMul_vecMul,rate,q]
  exact transfer r₁ k.motion.pending.allowed

theorem realign (a : Packet P h b₀ f) (F : Arbor.Forest P All y L)
    (k : Canopy.Reshape (Tier.plain P) .empty r y z M) (p : Progress f h l d y L) :
    Progress f h l d z (M*L) := by
  rw [Progress,pull_mul,rate,Sprint.single_price k.mirror F h a.one]
  exact transfer p k.mirror.compatible.inv.filt

end Gauge

end
end FastLDMI.TS2
