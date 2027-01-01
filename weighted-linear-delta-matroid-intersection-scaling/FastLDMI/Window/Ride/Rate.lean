import FastLDMI.Window.Ride.Board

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

def coefficient (n b : ℕ) :=
  200000000000000000 * (b+1 + ((n+n)+(n+n)).log2)

theorem term (n b : ℕ) :
    terminal (n+n) (Reporter.tariff b) ≤ coefficient n b * (n+1)^2 := by
  unfold Watch.terminal Watch.base Total.fee setupT Cost.price unit Reporter.tariff Carry.price coefficient
  ring_nf
  omega

theorem composite (n b k i j h : ℕ) :
    let t := k+(n+1)*((2*i+j)+h)
    850*(n+1)+(600+2*Carry.price b)*t+
      100*(n+1)*(1+(2*i+j))+
      (330*(n+1)+j*(120*(n+1))+40 +
        Watch.branch (n+n) (Reporter.tariff b) (1+2*h+3*j)) + 100 ≤
      coefficient n b * (n+1+t) := by
  dsimp only
  unfold Watch.branch Watch.base Total.fee setupT Cost.price unit Reporter.tariff Carry.price coefficient
  ring_nf
  omega

theorem budget (v : Axis V) (b : ℕ) (z₀ : Tier.Move P Y x L D u θ) :
    let y := move P.mate x D u
    850*(v.len+1)+(600+2*Carry.price b)*Motor.rank v.len x.m D+
      100*(v.len+1)*(1+Gain.events x y D)+draw v.len b x D y+100 ≤
      coefficient v.len b * (v.len+1+Gain.work v.len x y D) := by
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Gain.receipt z₀ v.len)) _) _) _) _)
  dsimp only [draw]
  rw [show Fintype.card (H V) = v.len+v.len by rw [v.length_eq];simp [H]]
  exact composite v.len b (Gain.joins x D) (Gain.rise x D) (Gain.fall _ _ _) (Gain.dim _ _ _)

end Ride

end
end FastLDMI.Gliding
