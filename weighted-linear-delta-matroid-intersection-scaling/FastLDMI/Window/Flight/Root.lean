import FastLDMI.Window.Flight.Batch
import FastLDMI.Numeric.Dispatch.Weights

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

open Numeric.Dispatch

def lookup (d : ℕ) : ℕ → Result ℕ
  | 0 => ⟨0,steps [.read,.jump,.read,.write]⟩
  | j+1 =>
    let p := if (j+1)*(j+1) ≤ d then (⟨j+1,steps [.read,.write]⟩ : Result ℕ) else lookup d j
    ⟨p.value,p.cost + steps [.read,.jump,.read,.read,.read,.mul,.read,.jump,.add,.read,.write,.write]⟩

theorem lookup_ok (d j : ℕ) :
    (lookup d j).value = min j d.sqrt ∧ (lookup d j).cost ≤ 4+12*j := by
  induction j with
  | zero => exact ⟨(Nat.zero_min _).symm,le_rfl⟩
  | succ j ih =>
    rw [lookup]
    by_cases h : (j+1)*(j+1) ≤ d
    · rw [if_pos h,min_eq_left (Nat.le_sqrt.mpr h)]
      exact ⟨rfl,show 2+12 ≤ 4+12*(j+1) by omega⟩
    rw [if_neg h]
    have r : d.sqrt < j+1 := Nat.sqrt_lt.mpr (by omega)
    rw [min_eq_right r.le]
    obtain ⟨e,t⟩ := ih
    rw [min_eq_right (show d.sqrt ≤ j by omega)] at e
    exact ⟨e,show (lookup d j).cost+12 ≤ _ by omega⟩

def bySize (v : Axis V) (β : MM.Bank) (mate : V → V) (owner : V → Option V)
    (F t : Finset V) (c : ℤ) (d : ℕ) (x : Store V K) :=
  let a := lookup d d
  let o := batch v (v.sum v) β (Nat.succ_pos a.value) mate owner F t c d x
  (⟨o.value,a.cost+o.cost+steps [
    .read,.read,.read,.read,.read,.add,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.write,.write,.write,.write]⟩ : Result (Output V K))

theorem bySize_eq (v : Axis V) (β : MM.Bank) (mate : V → V) (owner : V → Option V)
    (F t : Finset V) (c : ℤ) (d : ℕ) (x : Store V K) :
    bySize v β mate owner F t c d x =
    let a := lookup d d
    let o := batch v (v.sum v) β (root_pos d) mate owner F t c d x
    ⟨o.value,a.cost+o.cost+20⟩ := by
  exact congrArg (fun i : ℕ =>
    let o := batch v (v.sum v) β (Nat.succ_pos i) mate owner F t c d x
    (⟨o.value,(lookup d d).cost+o.cost+20⟩ : Result (Output V K)))
    ((lookup_ok d d).1.trans (min_eq_right (Nat.sqrt_le_self d)))

end Flight

end
end FastLDMI.Gliding
