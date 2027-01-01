import FastLDMI.Window.Flight.Segments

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

theorem chunks (d n : ℕ) : d ≤ (n+1) * (d/(n+1)+1) := by
  have g := Nat.mod_add_div d (n+1)
  have t : d % (n+1) < n+1 := Nat.mod_lt d (Nat.succ_pos n)
  rw [Nat.mul_succ]
  omega

theorem cap (n d N : ℕ) (m : n ≤ N) (w : d ≤ N) :
    series γ ε N n d * (d/(n+1)+1) ≤ 2 * series γ ε N N d := by
  have h : (n+1) * (d/(n+1)+1) ≤ 2*(N+1) := by
    rw [Nat.mul_succ]
    have a := Nat.mul_div_le d (n+1)
    omega
  calc
    _ = price γ ε N * root d * ((n+1) * ((n+1) * (d/(n+1)+1))) := by unfold series;ring
    _ ≤ price γ ε N * root d * ((N+1) * (2*(N+1))) := by gcongr
    _ = _ := by unfold series;ring

def travel (v : Axis V) (β : MM.Bank) (mate : V → V) (owner : V → Option V)
    (F t : Finset V) (c : ℤ) (d : ℕ) (x : Store V K) :=
  runs v β mate owner F t d c d x

def rate (γ ε : ℝ) (N : ℕ) := 2 * price γ ε N

theorem travel_ok (f : Fleet β ε γ) (m : v.len ≤ N)
    (e : PermitAll P Y (· ∈ F) t c θ x L n d) (w : d ≤ N) :
    let y := travel v β P.mate Y.owner F t c d x
    let k := rate γ ε N * (N+1)^2 * root d
    Finished P Y (· ∈ F) t c θ x L n d k y.value ∧ y.cost ≤ k := by
  obtain ⟨p,h⟩ := runs_ok f m e (a₀:=d) (by omega) (chunks d _) le_rfl
  have a := cap (γ:=γ) (ε:=ε) v.len d N m w
  rw [show 2 * series γ ε N N d = rate γ ε N * (N+1)^2 * root d by unfold rate series;ring] at a
  exact ⟨p.weaken a,h.trans a⟩

end Flight

end
end FastLDMI.Gliding
