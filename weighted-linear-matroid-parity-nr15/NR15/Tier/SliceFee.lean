import NR15.Tier.SliceView
import NR15.Tier.CellPay
/-! The final certificate and per-subproblem charge only inspect
the data shared by the global and restricted computation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal.Cell
open NR53 SignedTerminal NR15.Digit
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
variable (r : Passes F σ) (s : SignedTerminal.Solver r)

variable (d : Cell F)

def skeleton (x : Hand F) := changeGrid x (0,0)
def localRequest := (skeleton d.x,(Wire.Reader.prepare (file d.x)).2)
def localTicket := ticket d.x (Wire.Reader.prepare (file d.x)).2

theorem local_fee : d.reduced.fee r s = d.fee r s := rfl
theorem local_proof :
    d.Result (d.reduced.output r s) (d.reduced.finish r s) := by
  have e := d.reduced.proof r s
  exact ⟨e.length,e.sparse,e.records,e.compact,e.size,e.tiers,e.arms⟩

theorem local_cost : Wire.Partial.price d.localTicket ≤ yard d.x := by
  obtain ⟨E,V,_,_,_,T,D,g,M,c,_⟩ := d.shelved
  let k := rows d.x + (slots d.x).1
  let n := 2*pairs d.x
  have u : k ≤ rack d.x := by
    have := d.site.wire_bound c
    unfold rack
    dsimp only [k]
    omega
  change wideTime (9/4+1/4) k (k+n) ≤ Panel.rate (rack d.x) (rack d.x) n
  have v : (k:ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (d.site.slots_positive.trans_le (Nat.le_add_left ..)))
  rw [wideTime,show (9/4+1/4:ℝ)-1 = 1/2+1 by norm_num,Real.rpow_add_one v,
    Panel.rate,Nat.cast_add k n,mul_comm _ (_ ^ (1/2:ℝ)),mul_assoc]
  have w : (k:ℝ) ≤ rack d.x := by exact_mod_cast u
  refine mul_le_mul (Real.rpow_le_rpow (by positivity) w (by norm_num)) ?_ (by positivity) (by positivity)
  exact mul_le_mul (w.trans (le_add_of_nonneg_left (by positivity)))
    (by rw [add_comm];gcongr) (by positivity) (by positivity)

end NR15.Tier.Deal.Cell

