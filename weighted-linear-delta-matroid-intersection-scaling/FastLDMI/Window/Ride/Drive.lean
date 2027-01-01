import FastLDMI.Window.Ride.Trek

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

def drive (v : Axis V) (u₀ : Axis (H V)) (β : MM.Bank) (h : 0 < b) (mate : V → V)
    (r : H V → ℕ) (t : Finset V) : ℕ → ℤ → Cab V K → Result (ℕ × Cab V K)
  | 0,_,y => ⟨(0,y),steps [.read,.jump,.read,.read,.write]⟩
  | d+1,c,y =>
    let j := Cab.audit v u₀ r t c y
    if j.value.found then
      ⟨(0,y),j.cost + steps [.read,.jump,.read,.read,.read,.read,.read,.read,.read,.read,
        .read,.read,.read,.jump,.read,.read,.write,.write,.write,.write]⟩
    else
      let a := commit v u₀ β h mate r t y j.value 1
      let z := drive v u₀ β h mate r t d (c-1) a.value
      ⟨(z.value.1+1,z.value.2),j.cost + a.cost + z.cost + steps [
        .read,.jump,.read,.read,.read,.read,.read,.read,.read,.read,
        .read,.read,.read,.jump,.read,.read,.read,.read,.read,.read,
        .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
        .add,.add,.read,.read,.read,.add,.read,.write,.write,.write]⟩

structure Vehicle (P : Tier.Book V K) (Y : Tier.Bin V K) (R : V → Prop)
    (t : Finset V) (c θ : ℤ) (x : Store V K) (L : Polar.Change V K)
    (b : ℕ) (order : List V) (a d : ℕ) (E : Data (H V) K) (F : Finset V)
    (y : Store V K) (y₀ : Cab V K) extends Ready b Y R t order d y E F y₀ : Prop where
  turns : y₀.ledger.s.turns b = a
  treks : ∃ M, Trek P Y R t c θ x L a y M (y₀.ledger.operator y.m)

structure Ends (P : Tier.Book V K) (Y : Tier.Bin V K) (R : V → Prop)
    (t : Finset V) (c θ : ℤ) (x : Store V K) (L : Polar.Change V K)
    (b : ℕ) (order : List V) (a d : ℕ) (j : ℕ) (y₀ : Cab V K) : Prop where
  bound : j ≤ d
  output : ∃ E F y, Vehicle P Y R t c θ x L b order (a+j) (d-j) E F y y₀ ∧
    (j = d ∨ ¬ Stopped y.m (tight y.q y.B) t)

theorem Ends.join {j : ℕ}
    (z : Ends P Y R t c θ x L b order (a₀+1) d j y₀) :
    Ends P Y R t c θ x L b order a₀ (d+1) (j+1) y₀ := by
  obtain ⟨m,E,F,y,u,h⟩ := z
  exact ⟨Nat.succ_le_succ m,E,F,y,by simpa only [Nat.add_right_comm a₀ 1 j,
    Nat.succ_sub_succ_eq_sub] using u,h.imp_left (congrArg Nat.succ)⟩

end Ride

end
end FastLDMI.Gliding
