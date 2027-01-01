import FastLDMI.Window.Cruise.Route

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Cruise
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

def Quiet (x : Store V K) := ∀ i, Arbor.below x i = none

theorem Quiet.undo (e : Quiet x) : Arbor.undo x = Carry.pending x.m 0 := by
  unfold Quiet at e
  simp only [Arbor.undo,e,Carry.pending];rfl

theorem Quiet.names (e : Quiet x) : (release x).m = x.m := by
  funext i; change scatter _ _ = _
  rw [scatter,e]

theorem Quiet.nodes (e : Quiet x) : (release x).nodes = x.nodes := by
  funext i; change recover _ _ = _
  rw [recover,e]

theorem Quiet.kept (e : Quiet x) (p : Tier.Pending P Y x M θ) : (release x).B = x.B := by
  have k : Tier.internal x = 0 := by
    ext i j
    simp [Tier.internal,e i]
  change reload _ = _
  rw [p.split,k,add_zero,e.undo,identity]

theorem Quiet.release_eq (e : Quiet x) (p : Tier.Pending P Y x M θ) : release x = x := by
  have t : release x = ⟨⟨(release x).m,(release x).q,(release x).B⟩,(release x).nodes⟩ :=
    rfl
  rw [t,e.kept p,e.nodes,e.names];rfl

theorem Quiet.working (p : Tier.Move P Y x M D u θ)
    (e : Quiet (stage P.mate x D u)) : Quiet (compose P.mate x D u) :=
  fun i => (Patch.packet_eq p i).trans (e i)

theorem Quiet.combined (e : Quiet (stage P.mate x D u)) :
    Tier.combined P.mate x D u = D.forward := by
  rw [Tier.combined,e.undo,Decision.forward,Carry.zero_mix,add_zero,Matrix.one_mul]

end Cruise

end
end FastLDMI.Gliding
