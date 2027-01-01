import FastLDMI.Window.Carry.Start
import FastLDMI.Window.Layering.Tables

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Motion Conform Canopy
noncomputable section
namespace Carry
open Patch Foil MM
open Gain (full)
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k : V} {E F J t : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {C R T : V → Prop}
  {D δ δ' : Decision V K} {order : List V} {b₀ : Bed V K} {κ : ℕ} {π : Foil.Plate V K} {ρ : V → V → MM.Result K}

open Queue
variable {flag : Bool} {il : List V} {a₀ p₀ : Slot V K} {slots : List (Slot V K)}

open Session (Live)
variable {s s' : Live V K} {d₀ : MM.Bank} {ε α : ℝ} {N₀ : ℕ}

variable {τ τ' : Ledger V K}

open Layering.Tables

theorem single (D : Decision V K) (X : Matrix V V K) (i j : V) :
    (X*D.back) i j = X i j-X i (D.group j)*D.rate j := by
  rw [Decision.back,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_apply,Matrix.mul_apply,
    Finset.sum_eq_single (D.group j)]
  · simp [Decision.mix]
  · intro k p q
    simp [Decision.mix,Ne.symm q]
  simp

def right (v : Axis V) (D : Decision V K) (X : Matrix V V K) :=
  square v fun i j => Pulse.invoke (⟨X i j-X i (D.group j)*D.rate j,
    steps [.read,.read,.read,.read,.read,.read,.read,.read,.jump,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.mul,.mul,.add,.write]⟩ : Result K)

theorem right_ok (v : Axis V) (D : Decision V K) (X : Matrix V V K) :
    (right v D X).Ensures (· = X * D.back) (40*(v.len+1)^2) := by
  refine ⟨?_,square_cost v (fun _ _ => by exact Nat.le_of_ble_eq_true rfl)⟩
  ext i j
  exact (single D X i j).symm

def dense (X : Matrix V V K) (i j : V) :=
  (⟨X i j,steps [.read,.read,.read,.read,.read,.write]⟩ : Result K)

def material (v : Axis V) (D : Decision V K) (X : Matrix V V K) :=
  square v fun i j => Pulse.invoke (lookup false D (dense X) i j)

theorem material_ok (v : Axis V) (D : Decision V K) (X : Matrix V V K) :
    (material v D X).Ensures (· = D.transformed X) (100*(v.len+1)^2) := by
  have r := lookup_ok false D (show Motor.Probes (dense X) X 6 from fun _ _ => ⟨rfl,le_rfl⟩)
  refine ⟨?_,?_⟩
  · ext i j
    exact (r i j).1
  unfold material Layering.Tables.square
  apply le_trans (Pulse.tab_le v (fun i => Pulse.tab_le v (fun j =>
    Nat.add_le_add_left (r i j).2 1)))
  ring_nf;omega

end Carry

end
end FastLDMI.Gliding
