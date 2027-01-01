import FastLDMI.PressAudit.Gives
import FastLDMI.PressAudit.Banks
import FastLDMI.Global.Slate.Map

/-! Substitution in the actual routing program, preserving the clock for every input. -/

namespace FastLDMI.PressAudit
open LDMI Steps
open scoped Matrix

noncomputable section
variable {V U W H K A B : Type}

open Global Global.Finder
namespace Archive

/-- Read-only sheet and a reserved bank. The pair of handles replaces
the single reference to `live`. -/
structure Prepared (V U W K : Type) where
  sheet : Clay.Sheet V U W K
  reserve : U → W

/-- Value invariant. Equality of contents does not identify the two
banks, which were separately initialized by `build`. -/
def initial (w : Clay.Sheet V U W K) : Prepared V U W K := ⟨w,w.live⟩

variable [DecidableEq V] [DecidableEq U] [DecidableEq W]

def route (v : Axis V) (ω : Axis W) (a : Axis U) (d : Depot.Grid V W)
    (C : Finset V) (h : V) (x : Arbor.Bed V K) (φ : V → K) (L : ℤ)
    (e : U → V) (z : U) (l : List V) (j : V) (g : ℕ) := do
  let ind ← charge (Slate.index v a e z)
  let k ← charge (Pulse.read ind h)
  let b ← charge (Pulse.read ind j)
  let m ← charge (Pulse.ref x.m)
  let side ← charge (Slate.rim a v e m j)
  let p ← charge (Depot.extract v ω d C m j g)
  let u ← charge (Pulse.ref d.real)
  let r ← charge (Pulse.ref d.owner)
  let live ← events (gather a e u)
  let back ← charge (Spoke.gather ω r ind)
  let _ ← charge (Pulse.ref e)
  let _ ← charge (Pulse.ref x)
  let _ ← charge (Pulse.ref φ)
  let _ ← charge (Pulse.ref L)
  let _ ← charge (Pulse.ref l)
  charge (Pulse.ref (Prepared.mk
    (Clay.Sheet.mk e ind k b x φ L l side p live.1 back) live.2))

theorem route_ok (v : Axis V) (ω : Axis W) (a : Axis U) (d : Depot.Grid V W)
    (C : Finset V) (h : V) (x : Arbor.Bed V K) (φ : V → K) (L : ℤ)
    (e : U → V) (z : U) (l : List V) (j : V) (g : ℕ) :
    Gives initial (route v ω a d C h x φ L e z l j g)
      (Slate.route v ω a d C h x φ L e z l j g) := by
  rw [route,Slate.route]
  iterate 7
    apply Gives.same
    intro
  apply Gives.same
  intro _
  apply Gives.link (g := fun x => (x,x))
  · exact gather_ok _ _ _
  intro _
  exact ⟨rfl,rfl⟩

end Archive

end
end FastLDMI.PressAudit
