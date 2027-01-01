import FastLDMI.Audit.Outside.Calls

/-!
# A single call graph for state, note stream and replay charges

The upper bound covers the append of every short note. The event list
is used only in the proof, never as an input to the new execution.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.Once
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I K D P Q : Type} [LinearOrder I] [Field K]
    {α : Cable I P} {β : Cable I Q} {u : Chip I K α β}
    {M : Station.Inbox I K}

variable {s : u.State} {xs : List α.Wire} {ys : List β.Wire}
    {a : Spool.Bill I} {win : Bool}
    {events : List (StageEvent I α.Wire β.Wire u.State)} {last : Option u.State}

theorem line_ok (j : Short u)
    (h : Log (u.driver M) s xs ys win a events last) :
    ∃ r, Line u M s xs ys win r ∧ r.value = events.flatMap (u.note M) ∧
       r.cost ≤ u.lineFee M (events,last) := by
  induction h with
  | @wait s fn h =>
    have z := (need h).1
    refine ⟨_,.wait (issued _ z),rfl,?_⟩
    simp only [Chip.lineFee,Chip.lastFee,Chip.pollFee,z,List.map_nil,List.sum_nil,
      zero_add,le_refl]
  | @receive s fn x xs ys w b l last h _ ih =>
    obtain ⟨r,v,e,c⟩ := ih
    obtain ⟨z,rfl⟩ := need h
    let q := u.take M s x
    let bill := receiveCharge u s q.value.1 (u.poll M s).cost q.cost
    obtain ⟨g,d⟩ := store_ok ((j M s).2 x) bill r
    refine ⟨_,.receive (issued _ z) (issued q rfl) v,?_,?_⟩
    · rw [g,List.flatMap_cons,e];rfl
    simp only [Chip.lineFee,List.map_cons,List.sum_cons,input_fee h] at c ⊢
    rw [Nat.add_assoc (_+Flow.watchPrice) _ _]
    exact d.trans (Nat.add_le_add_left c _)
  | @send s e t xs ys w b l last h _ ih =>
    obtain ⟨r,v,f,c⟩ := ih
    let bill := sendCharge u s t e (u.poll M s).cost
    obtain ⟨g,d⟩ := store_ok (j M s).1 bill r
    rw [← optPush_eq]
    refine ⟨_,.send (issued _ (give h)) v,?_,?_⟩
    · rw [g,List.flatMap_cons,f];rfl
    simp only [Chip.lineFee,List.map_cons,List.sum_cons,output_fee h] at c ⊢
    rw [Nat.add_assoc (_+Flow.watchPrice) _ _]
    exact d.trans (Nat.add_le_add_left c _)
  | @hit s e t y h m =>
    let bill := sendCharge u s t e (u.poll M s).cost
    obtain ⟨g,d⟩ := store_ok (j M s).1 bill ⟨[],0⟩
    refine ⟨_,.hit (issued _ (give h)) m,?_,?_⟩
    · rw [g,List.flatMap_cons];rfl
    simp only [Chip.lineFee,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,output_fee h,
      Chip.lastFee]
    exact d.trans (by simp only [Nat.add_zero];exact le_rfl)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware.Once
