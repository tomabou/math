import FastLDMI.Audit.GaleRows.Rows

/-! One shared flag table for the two passes. The unused block is untouched. -/

namespace FastLDMI.Audit.GaleRows
open LDMI MM Steps
noncomputable section

variable {V K : Type} [DecidableEq V] [Field K]

variable (d : Axis V) (r : List V) (s : Finset V) (B : Matrix V V K) (x : Page V K)

def build : Result (Page V K) :=
  let t := columns r s B d.indices x
  let y := rows d s B r t.value
  ⟨y.value,ticks [.load,.literal,.index,.branch] + t.cost + ticks [.jump] + y.cost⟩

theorem build_marked (i : V) :
    (build d r s B x).value.marked i = decide (i ∈ r) := by
  simp [build,rows_marked,columns_marked,d.contains i]

theorem build_entries (i j : V) :
    (build d r s B x).value.rows i j =
      if i ∈ r ∨ j ∈ r then (Gale.cell s B i j).val else x.rows i j := by
  simp only [build,rows_entries,columns_entries,d.contains i,true_and]
  by_cases e : i ∈ r <;> simp [e]

theorem untouched {i j : V} (hi : i ∉ r) (hj : j ∉ r) :
    (build d r s B x).value.rows i j = x.rows i j := by
  simp [build_entries,hi,hj]

theorem build_cost : (build d r s B x).cost = (Gale.trim d r s B).time := by
  let t := Pulse.tab d (fun i => Pulse.edit r 0 fun j _ => Gale.cell s B i j)
  let a := columns r s B d.indices x
  have e : 4 + a.cost = t.time := congrArg (4 + ·) (columns_time r s B d.indices x)
  change 4 + a.cost + 1 + (rows d s B r a.value).cost =
    t.time + 1 + (Pulse.edit r t.val (fun i _ => Pulse.tab d (Gale.cell s B i))).time
  rw [e,rows_time d s B r a.value t.val]

theorem trim_at (i j : V) :
    (Gale.trim d r s B).val i j =
      if i ∈ r ∨ j ∈ r then (Gale.cell s B i j).val else 0 := by
  let t := Pulse.tab d (fun i => Pulse.edit r 0 fun k _ => Gale.cell s B i k)
  change (Pulse.edit r t.val (fun a _ => Pulse.tab d (Gale.cell s B a))).val i j = _
  rw [edit_value (fun a => Pulse.tab d (Gale.cell s B a))]
  by_cases h : i ∈ r
  · simp [h,Pulse.tab_val]
  rw [if_neg h]
  change (Pulse.edit r 0 (fun k _ => Gale.cell s B i k)).val j = _
  rw [edit_value (Gale.cell s B i)]
  simp [h]

end
end FastLDMI.Audit.GaleRows
