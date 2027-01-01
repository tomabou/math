import FastLDMI.Window.Reporter.Transfer

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Motion Conform Canopy
noncomputable section
namespace Reporter
open Patch Foil DTree
open MM (Result)
open Star Scan Polar.Bundle Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k : V} {E F J t : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {R T : V → Prop} {C J' : Finset V}
  {D δ δ' : Decision V K} {order : List V} {b₀ : Bed V K} {κ : ℕ} {π : Foil.Plate V K} {ρ : V → V → MM.Result K}
  {z₁ : Trace (H V)} {a₀ : Clerk (H V) K} {r : H V → ℕ} {α : H V} {H₀ : Index (H V)}
variable {u₀ : Axis (H V)} {a : Indexing V} {hi lo : List (H V)}

variable {y₀ : Clerk (H V) K × (H V → Bool)} {τ τ' : Carry.Ledger V K}
  {s : State (H V) K}

def publish (v : Axis V) (u₀ : Axis (H V)) (r : H V → ℕ) (t : Finset V)
    (a : Motor.Frames V K) (τ' : Carry.Ledger V K) :=
  let c := report v u₀ a.earlier.m a.later.m a.earlier.q a.revert r a.burst t
    (τ'.old a.later.m a.revert) (τ'.now a.later.m)
  (⟨c.value,c.cost + steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.write,.write,.write]⟩ :
      Result (Clerk (H V) K × (H V → Bool)))

theorem publish_ok (u₀ : Axis (H V)) (p : order.Perm v.indices)
    (w : Departure x t s P Y L D u c θ)
    (h : Supply Y R x D order d (τ.read x.m))
    (i : Carry.Updated b P.mate x D u τ τ') :
    let c₀ := publish v u₀ (rank order) t (Motor.frames P.mate x D u) τ'
    Signed (stage P.mate x D u) t order c₀.value b ∧
      c₀.cost ≤ 330*(v.len+1)+Gain.fall x D (move P.mate x D u)*(120*(v.len+1)) := by
  have e := masked w.motion h
  rw [← i.table] at e
  have f := i.valid.current e
  rw [same_B w.motion] at f
  have a := i.older w.motion h.high
  have y := report_ok u₀ (arrival w.motion w.valid) (coverage w.motion h) p a f
  let z := compose P.mate x D u
  let ρ := τ'.old (move P.mate x D u).m (undo z)
  let ρ' := τ'.now (move P.mate x D u).m
  change let r := report v u₀ z.m (scatter z) z.q (undo z) (rank order) (Motor.opened z) t ρ ρ'
         Signed _ _ _ r.value b ∧ r.cost + 30 ≤ _
  rw [show scatter z = _ from released w.motion,show undo z = _ from equal_undo w.motion,
    show Motor.opened z = _ from exposed w.motion]
  refine ⟨y.1,le_trans (Nat.add_le_add_right y.2 30) ?_⟩
  have j := Gain.burst w.motion
  rw [exposed w.motion] at j
  have := Nat.mul_le_mul_right (120*(v.len+1)) j
  omega

end Reporter

end
end FastLDMI.Gliding
