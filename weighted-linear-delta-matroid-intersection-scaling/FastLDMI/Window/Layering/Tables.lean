import FastLDMI.Window.Layering.Run

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Conform Foil Spool Stride
noncomputable section
namespace Layering
open Canopy MM
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C H J D E : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l t : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {R T : V → Prop} {c : V → Twig V K} {p : Twig V K}
  {d₀ d₁ : Board V K} {order order' refs roots : List V}
namespace Tables

open Pulse

def square (v : Axis V) (p : V → V → Pulse K) : Pulse (Matrix V V K) :=
  tab v fun i => tab v (p i)

theorem square_val (v : Axis V) (p : V → V → Pulse K) :
    (square v p).val = Matrix.of fun i j => (p i j).val := rfl

theorem square_cost (v : Axis V) {p : V → V → Pulse K}
    (u : ∀ i j, (p i j).time ≤ 30) : (square v p).time ≤ 40*(v.len+1)^2 := by
  apply le_trans (tab_le v fun i => tab_le v (u i))
  ring_nf
  omega

def fresh (v : Axis V) (X : Matrix V V K) := square v fun i j => do
  let row ← read X i
  read row j

def blank (v : Axis V) := square v fun _ _ => ref (0:K)

theorem fresh_ok (v : Axis V) (X : Matrix V V K) :
    (fresh v X).Ensures (· = X) (40*(v.len+1)^2) :=
  ⟨rfl,square_cost _ fun _ _ => by exact Nat.le_of_ble_eq_true rfl⟩

theorem blank_ok (v : Axis V) :
    (blank (K:=K) v).Ensures (· = 0) (40*(v.len+1)^2) :=
  ⟨rfl,square_cost _ fun _ _ => by exact Nat.le_of_ble_eq_true rfl⟩

def external (v : Axis V) (m : V → V) (X : Matrix V V K) :=
  square v fun i j => do
    let s ← read m i
    let t ← read m j
    let b ← equal v s t
    Pulse.test b (fun _ => ref 0) (fun _ => do
      let row ← read X i
      read row j)

theorem external_ok (v : Axis V) (m : V → V) (X : Matrix V V K) :
    (external v m X).Ensures (· = remainder m X) (40*(v.len+1)^2) := by
  constructor
  · ext i j
    simp only [external,square_val,Matrix.of_apply,bind_val,test_val]
    by_cases q : m i = m j
    · simp [Pulse.read,equal,q,remainder,diagonal_in]
    simp [Pulse.read,equal,q,remainder,diagonal_out]
  unfold external
  apply square_cost; intro i j
  simp only [bind_time,test_time]
  split <;> exact Nat.le_of_ble_eq_true rfl

end Tables

end Layering

end
end FastLDMI.Gliding
