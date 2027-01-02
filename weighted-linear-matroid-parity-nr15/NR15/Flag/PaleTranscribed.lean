import NR15.Flag.PaleTriplet
import NR15.Flag.PaleDuplicate
import NR15.Flag.PaleSlipRows
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Pale.Slip
open NR53 NR15.Run NR15.Tier NR53.Phys.Bands
open NR15.Flag.Numerical NR15.Root.DNS Bundle Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {k l n m i j : ℕ} {P : Mem ℕ} {a b : ArrayIn F}


namespace Imitated
variable (v : Imitated P a b)
include v

theorem duplicate : Batch.Duplicate P (draft a) (draft b) := by
  have r (i : ℕ) (e : i < a.1.2.2.1) :
      Batch.row (draft b) i = item (project b) i ∧
        Batch.row (draft a) i = item (project a) i :=
    ⟨row (e.trans_eq v.amount.symm),row e⟩
  refine ⟨v.handle,v.base,v.amount,v.seat,v.fee,?_,?_,?_,?_,?_⟩
  · intro i e
    change i < a.1.2.2.1 at e
    rw [(r i e).1,(r i e).2]
    have w := v.items _ e
    have t : 3*i+2 < total a.1 := by unfold total;omega
    simp only [item,v.same_response (show 3*i < total a.1 by omega),
      v.same_response (show 3*i+1 < total a.1 by omega),v.same_response t]
    exact congrArg₂ Prod.mk rfl (congrArg₂ Prod.mk
      (congrArg₂ Prod.mk w.firstTrial rfl) (congrArg₂ Prod.mk w.nextTrial rfl))
  · intro i e
    rw [(r i e).1,(r i e).2]
    exact (v.items i e).first
  · intro i e
    rw [(r i e).1,(r i e).2]
    exact (v.items i e).next
  · intro i e
    rw [(r i e).1,(r i e).2]
    exact (v.items i e).tag
  intro i e
  rw [(r i e).1,(r i e).2]
  exact (v.items i e).pay
end Imitated
end NR15.Flag.Ordered.Pale.Slip
