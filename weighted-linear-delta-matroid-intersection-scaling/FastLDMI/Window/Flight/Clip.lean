import FastLDMI.Window.Flight.Middle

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

def clip (v : Axis V) (β : MM.Bank) (h : 0 < b) (owner : V → Option V)
    (F : Finset V) (y : Output V K) :=
  let z := Layering.orient v β h owner F y.1 y.2.1
  (⟨(y.1,z.value.tree,Layering.combine y.2.2 z.value.act),z.cost+steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.write,.write,.write,.write,.write]⟩ :
      Result (Output V K))

theorem clip_ok (cfg : Batched.Batch β ε γ N v.len b)
    (e : PermitAll P Y (· ∈ F) t c θ x L n d)
    (p : Hot P Y (· ∈ F) t c θ x L n d κ out) (h : d ≤ b*b) :
    let a := clip v β cfg.pos Y.owner F out
    let l := Layering.allowance v.len b (Queue.cost γ ε N)
    Finished P Y (· ∈ F) t c θ x L n d (κ+l+5) a.value ∧ a.cost ≤ l+30 := by
  obtain ⟨k,l,f,M,A,w,y⟩ := p
  obtain ⟨⟨B,z⟩,u⟩ := Layering.orient_ok cfg (w.beginAt e.given).cache
    (e.closed k w) f (k.trans h)
  exact ⟨⟨k,l,Canopy.normal z.deep,_,_,w.align z.shape,y.join z.capsule⟩,
    Nat.add_le_add_right u 30⟩

def batch (v : Axis V) (u₀ : Axis (H V)) (β : MM.Bank) (h : 0 < b)
    (mate : V → V) (owner : V → Option V) (F t : Finset V) (c : ℤ) (d : ℕ)
    (x : Store V K) :=
  let o := Layering.orient v β h owner F d x
  let y := ride v u₀ β h mate t c d o.value.tree o.value.raw o.value.order
  let z := clip v β h owner F (prepend o.value y.value)
  (⟨z.value,o.cost+y.cost+z.cost+steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.write,.write,.write,.write,.write]⟩ :
      Result (Output V K))

end Flight

end
end FastLDMI.Gliding
