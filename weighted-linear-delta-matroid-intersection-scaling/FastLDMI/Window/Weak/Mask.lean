import FastLDMI.Window.Weak.Permit

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Tier
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {n m b κ : ℕ} {θ c : ℤ} {x y : Store V K} {P : Book V K} {Y : Bin V K}
  {L M : Polar.Change V K} {t : Finset V} {g : V → V} {A : Matrix V V K}

namespace Weak
open Patch Conform Tier.Sectional Total
variable {z : Store V K} {i j h : V} {W : Polar.Change V K}
  {B X : Matrix V V K} {R : V → Prop} {D : Decision V K}
  {u : ℤ} {s : Scan.State (Polar.H V) K} {a d N : ℕ} {F : Finset V}
  {v : Axis V} {β : MM.Bank} {ε γ : ℝ}

open Pulse

theorem complete (v : Axis V) (i : V) : i ∈ v.indices := by
  rw [←List.mem_toFinset,v.complete]; exact mem_univ _

def testCell (v : Axis V) (g : V → V) (t : Finset V) (i j : V) : Pulse Bool := do
  let h ← bit t j
  test h (fun _ => do
    let a ← Pulse.read g j
    let b ← Pulse.read g i
    equal v a b) (fun _ => ref false)

def scanRow (v : Axis V) (g : V → V) (t : Finset V) (i : V) (l : List V) : Pulse Bool :=
  roll l (testCell v g t i) false fun a b => test a (fun _ => ref true) (fun _ => ref b)

def rows (v : Axis V) (g : V → V) (t : Finset V) :=
  mask v fun i => scanRow v g t i v.indices

theorem scanRow_ok (v : Axis V) (g : V → V) (t : Finset V) (i : V) (l : List V) :
    (scanRow v g t i l).val = true ↔ ∃ j ∈ l, j ∈ t ∧ g j = g i := by
  induction l with
  | nil => simp [scanRow,roll]
  | cons j l ih =>
    simp only [scanRow,roll_val,List.foldr_cons,test_val,testCell,bind_val,bit,
      Pulse.read,equal,ref_val] at ih ⊢
    simp at ih
    by_cases e : j ∈ t <;> by_cases k : g j = g i <;> simp [e,k,ih]

theorem rows_ok (v : Axis V) (g : V → V) (t : Finset V) :
    ∀ i, i ∈ (rows v g t).val ↔ ¬Idle g t i := by
  intro i
  simp only [rows,mask_val,Axis.mem_bits,scanRow_ok,complete,true_and]
  simp [Idle]

theorem rows_cost (v : Axis V) (g : V → V) (t : Finset V) :
    (rows v g t).time ≤ 4+v.len*(3+v.len*29+4) := by
  apply mask_le
  intro i
  apply roll_le (n:=20) (m:=3)
  · intro j
    simp only [testCell,bind_time,test_time,bit]
    split <;> exact Nat.le_of_ble_eq_true rfl
  intro x y;cases x <;> exact le_rfl

end Weak

end
end FastLDMI.Gliding
