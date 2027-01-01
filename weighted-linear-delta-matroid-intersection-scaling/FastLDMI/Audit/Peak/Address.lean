import FastLDMI.Audit.Peak.Prepare
import FastLDMI.Execution.Control.LiteIndex

/-! # Comparison to the paid inventory for the numeric row order -/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
open LDMI Micro Arms.Dag Spool Control FastLDMI.Steps
noncomputable section

variable {n k w : ℕ} {H : Finset (Fin n)}

theorem gather_le (H : Finset (Fin n)) (w : ℕ) (h : k ≤ n) (z : Inventory n) :
    (gather H w k h z).events.length ≤ 3+k*13 := by
  induction k generalizing z with
  | zero => exact le_rfl
  | succ k ih =>
    have t : (prepend H w z ⟨k,h⟩).events.length ≤ 9 := by
      unfold prepend; split <;> simp
    rw [gather]
    have b := ih (Nat.le_of_succ_le h) (prepend H w z ⟨k,h⟩).value
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

theorem enumeration (H : Finset (Fin n)) (w : ℕ) (old : Fin n → Option (ℕ × ℕ)) :
    let p := prepare H w old
    p.value.items = (enumerate (numericOrder n) H).value ∧
    Stored w p.value ∧ p.events.length ≤ (enumerate (numericOrder n) H).cost := by
  refine ⟨?_,?_,?_⟩
  · change (gather H w n le_rfl ⟨[],old⟩).value.items = _
    have h : headKeys (show n ≤ n from le_rfl) = List.finRange n := by
      change (List.finRange n).map id = _
      exact List.map_id _
    rw [list,h,List.append_nil]
    rfl
  · exact Stored.all (z:=⟨[],old⟩) (by simp [Stored]) _ _
  · have t := gather_le H w (show n ≤ n from le_rfl) ⟨[],old⟩
    simp only [prepare,enumerate,List.length_append,List.length_cons,List.length_nil,Axis.length_eq,
      Fintype.card_fin]
    scalar_charges

theorem address_ok {s : Domain (Fin n)} (g : s.Valid)
    (H : Finset (Fin n)) (old : Fin n → Option (ℕ × ℕ)) (i : Fin n) (h : i ∈ H) :
    let p := prepare H s.width old
    p.value.addr i = some (bandOf s.width i,address i s.width) ∧
      bandOf s.width i < s.levels ∧ address i s.width < s.width := by
  obtain ⟨mem,v,_⟩ := enumeration H s.width old
  have b := v i (by rw [mem]; exact entries_mem.mpr h)
  have u : i.val = (Bank.rank i).val := numericOrder_dense n i
  rw [u] at b
  have p := Arithmetic.Index.page g i
  exact ⟨b,p.2.1,p.2.2.1⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
