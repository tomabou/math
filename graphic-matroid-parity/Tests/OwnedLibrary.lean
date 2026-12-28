import GMP.Ownership.Access
import GMP.Bounded.Program

/-! # Explicit layouts for all three checked sparse routines -/

namespace GMP.Execution.Ownership.Library

open Layout Bounded

variable (F : Type)

abbrev backing : Layout F Cost.Backing :=
  .pair .index (.pair .index (.table .index))

theorem typed_header :
    Typed (Bounded.header F) (.pair .index .index)
      (.pair .index (.pair .index (.pair .index .index))) := by
  with_unfolding_all repeat' constructor

theorem typed_load :
    Typed (.observe (Bounded.load F)) (.pair (backing F) .index) .index := by
  with_unfolding_all repeat' constructor

theorem typed_update :
    Typed (Bounded.update F) (.pair (backing F) (.pair .index .index)) (backing F) := by
  with_unfolding_all repeat' constructor

def owned (k : ℕ) : Bundle := .pair .empty (.pair .empty (.header k .empty))

variable [Field F] [DecidableEq F]

/-- Rejected requests leave the old buffer in place. Successful calls
consume its owner once and return that same owner with the edited data.
Neither kind of call allocates a second buffer. -/
theorem same_owner (a : Cost.Backing) (i v k t : ℕ) :
    let z := run (Bounded.update F) (a,i,v) ⟨.pair (owned k) (.pair .empty .empty),t⟩
    z.bank = ⟨owned k,t⟩ := by
  simp only [Bounded.update,run,decideBranch,ScalarTerm.eval,ReadView.run,Index.run,op]
  by_cases h : i < a.1 <;> simp only [h,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false]
  all_goals with_unfolding_all rfl

/-- One and the same run observes the checked access discipline, realizes
the logical update, uses the stated events and returns the unique owner. -/
theorem checked_update {s : Cost.Sparse} {a : Cost.Backing} (h : s.Models a)
    (i v k t : ℕ) (hk : k < t) :
    let z := run (Bounded.update F) (a,i,v) ⟨.pair (owned k) (.pair .empty .empty),t⟩
    (Bounded.update F).Defined (a,i,v) ∧
    (Bounded.update F).Executes (a,i,v) z.result ∧
    Cost.Sparse.Models (Table.write (s,i,v)).1 z.result.1 ∧
    z.result.2 = updateEvents s.size i ∧
    z.result.2.length = (if i < s.size then 50 else 2) ∧
    z.bank = ⟨owned k,t⟩ ∧ z.bank.Unique ∧
    (backing F).Fits z.result.1 z.bank.owners := by
  let init : Bank := ⟨.pair (owned k) (.pair .empty .empty),t⟩
  have distinct : init.Unique := by
    intro j
    simp only [init,owned,Bundle.count,issued]
    split_ifs <;> omega
  have table : Fits (Layout.table .index : Layout F _) a.2.2 (.header k .empty) := by
    with_unfolding_all exact ⟨k,.empty,rfl,blank_rows .index _⟩
  have zero (z : ℕ) : Fits (Layout.index (F := F)) z .empty := blank_empty
  have ok := ((zero a.1).pair ((zero a.2.1).pair table)).pair ((zero i).pair (zero v))
  obtain ⟨runs,fits,valid,_,_⟩ := (typed_update F).preserved ok distinct
  refine ⟨update_domain F h i v,runs,?_,?_,?_,same_owner F a i v k t,valid,fits⟩
  all_goals rw [(run_good _ _ _).same]
  · exact (update_run F h i v).1
  · exact (update_run F h i v).2
  rw [(update_run F h i v).2,Blocks.write_length]

end GMP.Execution.Ownership.Library
