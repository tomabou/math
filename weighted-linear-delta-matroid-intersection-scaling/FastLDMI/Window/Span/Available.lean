import FastLDMI.Window.Span.Persist

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace SpanRun
open Cruise
open Patch Foil Total Watch
open MM (Result)
open Polar.Bundle Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k : V} {F J t : Finset V} {m : V → V} {q : V → ℤ}
  {u θ c : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {u₀ : Axis (H V)} {n b d : ℕ}
  {R T : V → Prop} {D δ : Decision V K} {order : List V} {κ : ℕ}
  {f g : V → K} {z₁ : Trace (H V)} {r : H V → ℕ} {s : State (H V) K}variable {a : V → Star.Kind} {l : ℤ} {H' : V → Prop}

theorem intact (p : Tier.Cache P Y All x M) : Quiet x :=
  fun i => (p.stored i trivial).no_packet

theorem pending (e : Flight.Begin P Y t c θ x M) : Tier.Pending P Y x M θ := by
  have p := e.cache
  refine ⟨fun i => p.fixed i trivial,?_,fun _ _ => p.block _ _ trivial trivial,
    p.alt (Span.all V),fun _ _ => p.border _ _ trivial trivial,p.allowed (Span.all V)⟩
  intro i h
  have v := p.stored i trivial
  have w := e.clear i trivial
  have s : region All x.m (x.m i) = (fun j => x.m j = i) := by
    ext j; simp [region,All,h]
  rw [s,h] at v w
  exact .closed ⟨v,w⟩

theorem steadyRelease (e : Flight.Begin P Y t c θ x M) : release x = x :=
  (intact e.cache).release_eq (pending e)

theorem zero_drift (p : Tier.Cache P Y All x M) : drift x = 0 := by
  funext i
  rcases i with i|i
  · exact shear_none (intact p i)
  rfl

theorem reached (w : InForce x a t c z₁) (e : Flight.Begin P Y t c θ x M) :
    Arrival x t := by
  refine ⟨⟨P,Y,M,θ,pending e⟩,w.base,?_⟩
  intro h y f b u
  rw [intact e.cache h] at u
  contradiction

theorem frontier (w : InForce x a t c z₁) (p : Calm x a)
    (e : Flight.Begin P Y t c θ x M) : Frontier x t z₁ := by
  refine ⟨reached w e,?_,w.order,?_⟩
  · intro h y f b u
    rw [intact e.cache h] at u
    contradiction
  rw [steadyRelease e,zero_drift e.cache]
  have k := (e.cache.active e.active).base.proper
  exact ⟨k,k,rfl,w.distant p,fun _ _ _ _ n => (n rfl).elim,fun _ n => (n rfl).elim,
    fun _ _ _ => by simp⟩

end SpanRun

end
end FastLDMI.Gliding
