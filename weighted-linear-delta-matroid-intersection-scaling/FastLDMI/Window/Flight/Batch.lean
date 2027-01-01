import FastLDMI.Window.Flight.Clip

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Flight
open Patch Foil DTree Total Watch Ride Canopy
open MM (Result)
open Polar.Bundle Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {i j h k : V} {F J t : Finset V} {m : V → V} {q : V → ℤ}
  {u θ c : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {u₀ : Axis (H V)} {n b d : ℕ}
  {R T : V → Prop} {D : Decision V K} {order : List V} {κ : ℕ}
  {z₁ : Trace (H V)} {r : H V → ℕ} {α : H V}
  {E E' : Data (H V) K} {a a' : Papers (H V) K} {s s₀ : State (H V) K}
  {p : Keys (H V)} {g : Notebook (H V) K} {U : Sheet (H V) K}
  {τ τ' : Carry.Ledger V K} {β : MM.Bank} {ε γ : ℝ} {N : ℕ} {o : Setup P Y x L t c θ}
  {J₀ : Result (ResultOf V K)}

variable {y₀ y₁ : Cab V K}

variable {a₀ k₀ k₁ : ℕ} {W : Polar.Change V K}variable {u₁ u₂ : Session.Capsule V K}
variable {out out' : Output V K} {a₁ : Layering.View V K} {fee : ℕ}

def tax (n b fee : ℕ) :=
  let l := Layering.allowance n b fee
  let r := fee+600
  l + budgeted n b r + (l+30) + 50 + 34*(r*(n+1)^2*b)

theorem batch_ok (cfg : Batched.Batch β ε γ N v.len b)
    (u₀ : Axis (H V)) (e : PermitAll P Y (· ∈ F) t c θ x L n d) (h : d ≤ b*b) :
    let a := batch v u₀ β cfg.pos P.mate Y.owner F t c d x
    let k := tax v.len b (Queue.cost γ ε N)
    Finished P Y (· ∈ F) t c θ x L n d k a.value ∧ a.cost ≤ k := by
  let k := Queue.cost γ ε N
  let l := Layering.allowance v.len b k
  let w := Layering.orient v β cfg.pos Y.owner F d x
  let y := ride v u₀ β cfg.pos P.mate t c d w.value.tree w.value.raw w.value.order
  let z := clip v β cfg.pos Y.owner F (prepend w.value y.value)
  obtain ⟨⟨A,q⟩,m⟩ := Layering.orient_ok cfg e.given.cache
    (e.closed (Nat.zero_le d) .zero) (fun i => Canopy.incoming e.normal _ i d) h
  have p : Loaded v Y (· ∈ F) w.value.order d w.value.tree w.value.raw :=
    ⟨q.ordered,q.alt,q.high,fun i => (q.deep i).depth⟩
  obtain ⟨a,o⟩ := ride_ok cfg u₀ (opened e q) p h
  obtain ⟨r,t⟩ := clip_ok cfg e (middle (out:=y.value) e q a) h
  refine ⟨r.weaken ?_,?_⟩
  · dsimp only [tax,Session.rate]
    omega
  change w.cost + y.cost + z.cost + 50 ≤ _
  exact (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add m o) t) _).trans
    (Nat.le_add_right _ _)

end Flight

end
end FastLDMI.Gliding
