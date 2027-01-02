import NR15.SweepScan.Bargain
import NR53.CabinetCharge
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Loom

open NR53 NR53.Front NR15.Rake Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X V : Type} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {y : Drive F} {z : MapData F} {f : Mem ℕ}

abbrev Layout := ℕ × ℕ × Ids × Ids

def skip (f : Mem ℕ) (h i : ℕ) := !(decide (f i = h))

def layout (n m : ℕ) (f : Mem ℕ) (h : ℕ) : Layout :=
  (n,m,enumerate (skip f h) n,enumerate (skip f h) m)

def part (d : Layout) := d.2.1*d.2.2.1.1
def size (d : Layout) := part d + d.2.2.2.1*d.1
def index (d : Layout) (k : ℕ) :=
  if k < part d then
    (k / d.2.2.1.1, d.2.2.1.2 (k % d.2.2.1.1))
  else
    (d.2.2.2.2 ((k-part d) / d.1), (k-part d) % d.1)

def enumerated (d : Layout) (i j : ℕ) :=
  ∃ k < size d, index d k = (i,j)

def live (n m : ℕ) (f : Mem ℕ) (h i j : ℕ) :=
  i < m ∧ j < n ∧ (f i ≠ h ∨ f j ≠ h)

theorem product (p : i < n) (q : j < m) :
    j+m*i < n*m ∧ (j+m*i)/m = i ∧ (j+m*i)%m = j := by
  have w : 0 < m := Nat.zero_lt_of_lt q
  refine ⟨?_,?_,?_⟩
  · calc j+m*i < m+m*i := by omega
         _ = (i+1)*m := by ring
         _ ≤ n*m := Nat.mul_le_mul_right m p
  · rw [Nat.add_mul_div_left _ _ w,Nat.div_eq_of_lt q,zero_add]
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt q]

theorem sides (p : k < n*m) : k/m < n ∧ k%m < m := by
  have t : 0 < m := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt p)
  exact ⟨(Nat.div_lt_iff_lt_mul t).mpr p,Nat.mod_lt _ t⟩


end NR15.Loom
