import NR15.SweepScan.Contribution
import NR15.SweepScan.Open
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rake

open NR53 NR53.Front NR15.Scan Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {seed : Desk F} {z : Front.Job F} {K : Mem Bool} {σ w : Mem ℕ}
variable {c : Window} {d : Desk F} {e : Window}

def fuel (x : Front.Data F) := 80*(x.1.1+1)*(x.1.2+1)

theorem fuel_le (x : Front.Data F) (σ : Mem ℕ) :
    ticket x σ ≤ fuel x := by
  unfold ticket effort fuel
  have v := Nat.mul_le_mul_left (x.1.1+1) (Nat.add_le_add_right (cells_le (keep x σ) x.1.2) 1)
  have w := Nat.mul_le_mul_left (x.1.2+1) (Nat.add_le_add_right (cells_le (keep x σ) x.1.1) 1)
  linarith only [v,w]

theorem less (x : Front.Data F) (σ : Mem ℕ) :
    x.1.1 + 1 + x.1.2 ≤ ticket x σ := by
  unfold ticket effort
  have r := Nat.le_mul_of_pos_right (x.1.1+1) (Nat.succ_pos (cells (keep x σ) x.1.2))
  have s := Nat.le_mul_of_pos_right (x.1.2+1) (Nat.succ_pos (cells (keep x σ) x.1.1))
  rw [Nat.succ_eq_add_one] at r s
  omega

theorem fix_fuel : Fixed F (fun x : Draft F => fuel x.1) := by circuit

def program (p : Sound x) (f : Fit x h σ) : Pool.Program F :=
  ⟨⟨setup x,x,h,σ,setup x,start x,.ready (first p f)⟩,fuel x,
   Nat.le_of_succ_le ((total_le f _ _).trans (fuel_le ..))⟩


end NR15.Rake
