import FastLDMI.Window.Ride.Commit
import FastLDMI.Tier.Unit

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

inductive Trek (P : Tier.Book V K) (Y : Tier.Bin V K) (R : V → Prop)
    (t : Finset V) (c θ : ℤ) (x : Store V K) (L : Polar.Change V K) :
    ℕ → Store V K → Polar.Change V K → Matrix V V K → Prop
  | zero : Trek P Y R t c θ x L 0 x L 1
  | step {j y M A D s}
      (p : Trek P Y R t c θ x L j y M A)
      (w : Departure y t s P Y M D 1 (c-j) (θ-j))
      (r : ProperMotion P y t D) (h : ∀ i, ¬ R i → D.mode i = .off) :
      Trek P Y R t c θ x L (j+1) (move P.mate y D 1)
        (Tier.moved P.mate y M D 1) (Tier.combined P.mate y D 1 * A)

structure Entry (P : Tier.Book V K) (Y : Tier.Bin V K) (R : V → Prop)
    (t : Finset V) (c θ : ℤ) (x : Store V K) (L : Polar.Change V K) (n a : ℕ) : Prop where
  cache : Tier.Cache P Y All x L
  clear : Tier.Clear Y All x θ
  active : Active P.toInput x t c
  loose : ∀ i, Canopy.Before n Y R x i a

structure Permit (P : Tier.Book V K) (Y : Tier.Bin V K) (R : V → Prop)
    (t : Finset V) (c θ : ℤ) (x : Store V K) (L : Polar.Change V K) (n k : ℕ) : Prop where
  entry : Entry P Y R t c θ x L n 0
  range : (k : ℤ) ≤ θ
  legal : ∀ {j y M A D s}, j < k → Trek P Y R t c θ x L j y M A →
    Departure y t s P Y M D 1 (c-j) (θ-j) →
    ProperMotion P y t D ∧ (∀ i, ¬ R i → D.mode i = .off)

theorem Trek.entry (e : Entry P Y R t c θ x L n 0)
    (p : Trek P Y R t c θ x L a₀ y M A) :
    Entry P Y R t (c-a₀) (θ-a₀) y M n a₀ := by
  induction p with
  | zero => simpa only [Nat.cast_zero,sub_zero] using e
  | @step j y M A D s p w r h ih =>
    obtain ⟨v,q⟩ := Patch.advance_ok w.motion
    rw [Nat.cast_add,Nat.cast_one,←sub_sub,←sub_sub]
    refine ⟨v,q,⟨ih.active.single,?_⟩,Patch.level w.motion ih.loose h⟩
    intro i a
    change (advance P.mate y D 1).q i % 2 = _
    rw [Arbor.moving_price (P:=P.toInput) w.valid i a]
    have := ih.active.parity i a
    omega

end Ride

end
end FastLDMI.Gliding
