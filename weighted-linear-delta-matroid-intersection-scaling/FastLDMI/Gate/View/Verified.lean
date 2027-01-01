import FastLDMI.Gate.View.Scene
import FastLDMI.Gate.Verified

/-! # Every verified root-search invocation has a finite view execution

Both domain facts are logical consequences of the geometric input
invariant. The procedure itself and its charged time are unchanged.
-/
open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Gate.View
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small Redo Platter
noncomputable section
set_option synthInstance.maxSize 2300
set_option maxRecDepth 3700
set_option maxHeartbeats 380000
set_option linter.unusedSectionVars false

variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] {c t f M γ g w : ℕ} {ε C : ℝ}
    {d : Plan ε (Axes T I) K} {h : Compressed.Catalog}
    {tt : Axis T} {ii : Axis I}

def safe (d : Platter.Concrete.Settings (Axes T I) K) (x : Platter.In T I K) : Prop :=
  let mate := (Pulse.tab d.axis Platter.opposite).val
  Safe d mate x.1 x.2.1 x.2.2.1 x.2.2.2.2.1

theorem search_safe {F : Chart T I K} {X : Store (Axes T I) K}
    {L : Square T I K} {Y : Badge.Info (Axes T I) K} {z}
    (s : Scene d M γ f t c g w (plant F) X L Y z) (lim : ℕ) :
    safe (Platter.Concrete.erase d) (X,physical (plant F) Y,z,F.live,g,lim) := by
  change Safe (Platter.Concrete.erase d) (Pulse.tab d.axis Platter.opposite).val
    X (physical (plant F) Y) z g
  rw [(Platter.opposite_ok d.axis).1]
  exact scene s _

theorem verified (u : Compressed.Uniform h C ε) {data : Data T I}
    (r : Room d tt ii data.M) (p : Design d data.M f t c) (γ : ℕ) :
    Plate.Verified (restrict (fun x => Gate.ready (Platter.Concrete.erase d) tt ii h (dim d) x ∧
      safe (Platter.Concrete.erase d) x)
      (procedure (Platter.search d tt ii u (dim d)))) data d.N γ
      (coeff d γ f t c C * d.N * data.M) := by
  have base := Platter.verified (data:=data) u r p γ
  refine Gate.strengthen (fun x => Gate.ready (Platter.Concrete.erase d) tt ii h (dim d) x ∧
    safe (Platter.Concrete.erase d) x) base ?_
  intro F X L Y z a strict initial range q g
  have s : Scene d data.M γ f t c q.goal (2*q.root) (plant F) X L Y z :=
    ⟨p,a.alt,honest strict,a.forest,initial,range,q.cover,Nat.mul_pos (by decide) q.pos⟩
  exact ⟨Gate.search_ready u tt ii s a.alt a.matched strict (r.fits g)
    (Chart.capBound data q) (r.permits_all g _), search_safe s (Chart.capBound data q)⟩

end
end FastLDMI.Gate.View
