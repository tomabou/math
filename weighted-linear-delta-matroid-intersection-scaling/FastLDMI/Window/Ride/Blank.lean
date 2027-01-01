import FastLDMI.Window.Ride.Pass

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

private def pad {U L : Type} (v : Axis U) (p : U → L) :=
  Spool.fill v fun i => ⟨p i,steps [.read,.read,.read,.write,.write,.write]⟩

private theorem pad_cost {U L : Type} (v : Axis U) (p : U → L) :
    (pad v p).cost ≤ 7+v.len*11 :=
  (Spool.fill_ok v _ p (n:=6) (fun _ => rfl) (fun _ => le_rfl)).2

def blank (u₀ : Axis (H V)) (e : Bank (H V) K) :=
  let a₁ := pad u₀ fun _ => (0:K)
  let a₂ := pad u₀ fun _ => (none:Sheets (H V))
  let a₃ := pad u₀ fun _ => (0:ℕ)
  let a₄ := pad u₀ fun _ => (none:Option (H V))
  let a₅ := pad u₀ id
  let a₆ := pad u₀ fun _ => reset (H V)
  let a₇ := pad u₀ fun _ => true
  (⟨⟨⟨e,e,a₁.value,a₂.value⟩,⟨a₃.value,a₄.value,a₅.value⟩,a₆.value,a₇.value⟩,
    a₁.cost+a₂.cost+a₃.cost+a₄.cost+a₅.cost+a₆.cost+a₇.cost+steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.write,.write,.write,.write,.write,.write]⟩ : Result (Papers (H V) K))

theorem blank_ok (u₀ : Axis (H V)) (e : Bank (H V) K) :
    (blank u₀ e).value = cold e ∧ (blank u₀ e).cost ≤ 90+u₀.len*77 := by
  refine ⟨rfl,?_⟩
  dsimp only [blank]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (pad_cost _ _) (pad_cost _ _))
      (pad_cost _ _)) (pad_cost _ _)) (pad_cost _ _)) (pad_cost _ _)) (pad_cost _ _)) _)
  dsimp only [steps,List.length_cons,List.length_nil];omega

end Ride

end
end FastLDMI.Gliding
