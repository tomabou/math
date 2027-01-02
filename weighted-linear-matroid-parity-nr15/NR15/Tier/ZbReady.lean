import NR15.Tier.ZbFree
import NR15.Tier.YePicker
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ruler
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Front Phys Branched Branched.Refill
open Postorder.Split Contacts.Remap
open NR15.Radius
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k o t m b l r : ℕ}
  {x y : Refill.File F} {vs ws : Fast.Ranges} {marks : Mem Bool} {μ : Fin n → Prop}
  {i j : Fin n} {δ : ℤ} {v : Fast.Totals} {earliest : Mem ℕ}
  {root : Fin n → Fin n} {H H' : Form F (Fin n → F)} {color : Fin n → Bool}
  {ι : Type*} {T : ι → ℝ}
variable [NeZero n]
local notation "R" => Old.route root x H
local notation "S" => Old.route root y H'
local notation "dv" => Prod.fst vs
local notation "ks" => cut dv k
local notation "ke" => cut dv (k+1)



def heights (n : ℕ) (vs : Fast.Ranges) (v : Fast.Totals) (earliest : Mem ℕ) :=
  tab 0 n (fun i => budget vs v earliest i vs.1.1)

def caps (x : Refill.File F) (vs : Fast.Ranges) (marks : Mem Bool) :=
  heights x.width vs (Fast.totals x) (entries x.width vs marks)

theorem test_iff (h : Fast.Good x vs) (d : x.width = n)
    (z : ∀ i : Fin n, marks i.val = true ↔ μ i)
    (q : RunsTo (R) color x.count) (u : 0 ≤ δ) :
    TestAt (R) (S) (checkpoints dv) μ δ o i ↔
      (S).tall (o+1) i + δ < (caps x vs marks i.val:ℤ) := by
  rw [caps,d,heights,tab_in _ _ i.isLt]
  constructor
  · rintro ⟨_,⟨k,e,rfl⟩,b,v⟩
    rw [← enough h d z q e b] at v
    exact lt_of_lt_of_le v (Int.ofNat_le.mpr (growing _ e))
  intro r
  have := duration_nonneg (S) (o+1) i
  obtain ⟨l,f,b,v⟩ := attained (i:=i) h d z q le_rfl (by omega)
  exact ⟨l,f,b,r.trans_le v⟩

end NR15.Ruler
