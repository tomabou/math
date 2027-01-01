import FastLDMI.Window.Flight.Price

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

structure Fleet (β : MM.Bank) (ε γ : ℝ) : Prop where
  fast : MM.Bank.Performance β ε γ
  sound : β.Good
  sign : 0 ≤ ε

def tariff (γ ε : ℝ) (N : ℕ) := Queue.cost γ ε (4*(N+1))

def price (γ ε : ℝ) (N : ℕ) := stamp N (tariff γ ε N)

def series (γ ε : ℝ) (N n d : ℕ) := price γ ε N * (n+1)^2 * root d

theorem Fits (f : Fleet β ε γ) (m : n ≤ N) (j : d ≤ n+1) :
    Batched.Batch β ε γ (4*(N+1)) n (root d) := by
  have x : root d * root d ≤ 4*(n+1) := by
    by_cases t : d = 0
    · rw [t,show root 0 = 1 by rfl];omega
    rw [←sq]
    exact (root_sq (by omega)).trans (Nat.mul_le_mul_left _ j)
  exact ⟨f.fast,f.sound,root_pos _,f.sign,by omega,by omega⟩

theorem increases (γ ε : ℝ) (n N : ℕ) (j : d ≤ b) :
    series γ ε N n d ≤ series γ ε N n b := by
  apply Nat.mul_le_mul_left
  exact Nat.succ_le_succ (Nat.le_sqrt.mpr ((Nat.sqrt_le d).trans j))

theorem bySize_ok (f : Fleet β ε γ) (m : v.len ≤ N)
    (e : PermitAll P Y (· ∈ F) t c θ x L n d) (j : d ≤ v.len+1) (l : d ≤ b) :
    let y := bySize v β P.mate Y.owner F t c d x
    let k := series γ ε N v.len b
    Finished P Y (· ∈ F) t c θ x L n d (k-80) y.value ∧ y.cost + 80 ≤ k := by
  obtain ⟨z,u⟩ := batch_ok (Fits f m j) (v.sum v) e (Nat.lt_succ_sqrt d).le
  have p := (tax_bound v.len _ N (tariff γ ε N) m (root_pos d)).trans (increases γ ε v.len N l)
  change 4+12*(v.len+1)+tax v.len (root d) (Queue.cost γ ε (4*(N+1)))+20+80 ≤ _ at p
  have a := (lookup_ok d d).2
  rw [bySize_eq]
  dsimp only
  exact ⟨z.weaken (by omega),by omega⟩

end Flight

end
end FastLDMI.Gliding
