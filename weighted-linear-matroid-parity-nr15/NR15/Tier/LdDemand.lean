import NR15.Tier.SrCount
import NR15.Tier.SrCursor
import NR15.Tier.SyCircuit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest.Review
open NR53 Finset Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {solver : Sparse.Input F → Sparse.Stage F}
set_option maxHeartbeats 800000

namespace Cursor

def ask (u : Cursor F) (mark : Mem Bool) (i : ℕ) : Bool :=
  decide (u.file.table.2 i ≠ u.1.init i) && mark i

theorem ask_spec (u : Cursor F) :
    (enumerate (ask u u.mark) u.width).1 = u.1.demand u.2 := by
  let a := enumerate (ask u u.mark) u.width
  have g : Lists (ask u u.mark) u.width a := enumerate_spec _ _
  have d (i : ℕ) : i ∈ u.1.delta u.2 ↔ i < u.width ∧ ask u u.mark i = true := by
    rw [Data.delta_mem]
    simp only [ask,Bool.and_eq_true,decide_eq_true_eq]
  change a.1 = (u.1.delta u.2).card
  rw [← card_range a.1]
  apply card_bij (fun i _ => a.2 i)
  · exact fun i h => (d _).mpr (g.valid i (mem_range.mp h))
  · exact fun i h j k e => g.inject i (mem_range.mp h) j (mem_range.mp k) e
  · intro j h
    obtain ⟨b,c⟩ := (d j).mp h
    obtain ⟨i,k,e⟩ := g.all _ b c
    exact ⟨i,mem_range.mpr k,e⟩

theorem paid_demand (a : ι → Cursor F) :
    Paid F a (fun i => (a i).1.demand (a i).2) (fun i => (a i).base) := by
  let X := Cursor F × Mem Bool
  have q : Fixed F (fun z : X × ℕ => ask z.1.1 z.1.2 z.2) := by wireStep
  have f := fixed_width (Fixed.var (F:=F) (X:=X)).fst.fst
  exact ((Paid.input.pair (base_mark a)).seq (f.enumerate q _
    (fun i => (a i).base_pos) (fun i => (a i).width_base))).fst.congr (fun i => ask_spec _)

end Cursor
end NR53.Repair.Actual.Forest.Review
