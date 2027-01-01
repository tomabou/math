import FastLDMI.Execution.Rows.Run
import FastLDMI.Execution.Rows.Trim
import FastLDMI.Execution.Rows.Withdraw

/-! # Reading the same finite book populated by the catalog sweep -/

open LDMI
namespace FastLDMI.Global.Slate.Rows
open Pulse
noncomputable section

open Manual Arbor

variable {V W K : Type} [DecidableEq V] {v : Axis V}

/-- The stored bit table and the register can be consumed without
reconstituting an unbounded table. -/
theorem consume {S : Script V W K} (H : ∀ b ∈ S, Serves v b.n)
    (k : Seek.Mask V) (R : Register V W K) :
    ∃ a : List (Key v W K), a.map Subtype.val = S ∧
      (trim (limit v k) a).time = (Lineup.trim k S).time ∧
      (trim (limit v k) a).val.map Subtype.val = (Lineup.trim k S).val ∧
      withdraw (limit v R) (trim (limit v k) a).val =
        Global.Passage.withdraw R (Lineup.trim k S).val := by
  obtain ⟨a,rfl⟩ := annotate H
  obtain ⟨e,t⟩ := trim_eq k a
  exact ⟨a,rfl,t,e,by rw [withdraw_eq,e]⟩

variable [Field K] [DecidableEq K] [Fintype V] [Fintype W] [DecidableEq W]

/-- Start with the old script, without assuming the presence of a
catalog. Fill it once and run the new search on the resulting rows.
The original costs are recovered separately, including both allocations. -/
theorem book_search {c : Vault.Settings V W} {A S : Script V W K}
    {E : Finset V} {U T : Store V K} {Q : Input V K} {M : Matrix V V K}
    (o : Whole c.v c.γ c.d E U A) (g : Whole c.v c.γ c.d E T S)
    (r : Forest Q (Isle.inside E) T M) (D : Finset V) :
    ∃ a : List (Key c.v W K), ∃ s : List (Ticket c.v W K),
      a.map Subtype.val = A ∧ s.map forget = S ∧
      (catalog c.v a).time = (Manual.catalog c.v A).time ∧
      (run c.v D (catalog c.v a).val s).time = (Seek.run c.v D (written A) S).time ∧
      (run c.v D (catalog c.v a).val s).val = limit c.v (Seek.out c.v D (written A) S) ∧
      (run c.v D (catalog c.v a).val s).time ≤ 510*(c.v.len+1)^2 := by
  obtain ⟨a,u,e,t⟩ := catalog_whole o
  obtain ⟨s,w,j,k,b⟩ := run_whole g r D (written A)
  exact ⟨a,s,u,w,t,by rw [e,k],by rw [e,j],by rw [e]; exact b⟩

end
end FastLDMI.Global.Slate.Rows

