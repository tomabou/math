import FastLDMI.Window.Ride.Boot

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Ride
open Patch Foil DTree Total Watch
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

variable {a₀ k₀ k₁ : ℕ} {W : Polar.Change V K}

def settle (v : Axis V) (β : MM.Bank) (h : 0 < b) (a : Cab V K) :=
  let y := Carry.finish v β h a.ledger a.top.m
  let z := Layering.Tables.external v a.top.m y.value.1
  (⟨(a.top.atB z.val,y.value.2),y.cost+z.time+steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.write,.write,.write,.write,.write,.write,.write]⟩ :
      Result (Store V K × Session.Capsule V K))

structure Outcome (P : Tier.Book V K) (Y : Tier.Bin V K) (R : V → Prop)
    (t : Finset V) (c θ : ℤ) (x : Store V K) (L : Polar.Change V K)
    (d j k : ℕ) (y : Store V K × Session.Capsule V K) : Prop where
  bound : j ≤ d
  end_pt : j = d ∨ ¬ Stopped y.1.m (tight y.1.q y.1.B) t
  treks : ∃ M A, Trek P Y R t c θ x L j y.1 M A ∧
    ∀ X, (y.2 X).Ensures (· = X * A⁻¹) k

theorem settle_ok (cfg : Batched.Batch β ε γ N v.len b)
    (a : Ends P Y R t c θ x L b order 0 d k₀ y₀) (h : d ≤ b*b) :
    let z := settle v β cfg.pos y₀
    let r := Session.rate γ ε N
    let w := 34*(r*(v.len+1)^2*b)
    Outcome P Y R t c θ x L d k₀ w z.value ∧
      z.cost + spent v.len b r y₀ ≤ w + 40*(v.len+1)^2 + 30 := by
  obtain ⟨e,E,F,y,u,t⟩ := a
  obtain ⟨M,q⟩ := u.treks
  rw [zero_add] at q
  obtain ⟨g,l,o⟩ := Carry.finish_ok cfg u.paid
    (by rw [u.turns,zero_add];exact e.trans h)
  obtain ⟨m,r⟩ := Layering.Tables.external_ok v y.m
    (Carry.finish v β cfg.pos y₀.ledger y.m).value.1
  dsimp only [settle,spent]
  rw [u.top,show (plate y).m = y.m from rfl]
  refine ⟨?_,?_⟩
  · rw [m,g,←u.mask]
    exact ⟨e,t,M,_,q,o⟩
  dsimp only [steps,List.length_cons,List.length_nil]
  omega

end Ride

end
end FastLDMI.Gliding
