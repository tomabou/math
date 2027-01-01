import FastLDMI.Audit.GaleRows.Columns

/-! Replace the selected rows in full, setting one flag for each. -/

namespace FastLDMI.Audit.GaleRows
open LDMI MM Steps
noncomputable section

variable {V K : Type} [DecidableEq V] [Field K]

variable (d : Axis V) (s : Finset V) (B : Matrix V V K)

/-- Each step takes the next index, tabulates a full row, then writes
the pointer and the bit to separate slots. No lookup of prior data. -/
def rows : List V → Page V K → Result (Page V K)
  | [], x => ⟨x,ticks [.tag,.branch,.load]⟩
  | i :: l, x =>
    let a := Pulse.tab d (Gale.cell s B i)
    let y := rows l
      ⟨Function.update x.marked i true,Function.update x.rows i a.val⟩
    ⟨y.value,ticks [.tag,.branch,.load,.load,.load,.load,.load,.jump] + a.time +
      ticks [.load,.load,.store,.literal,.load,.store,.load,.jump] + y.cost⟩

theorem rows_time (l : List V) (x : Page V K) (z : V → V → K) :
    (rows d s B l x).cost =
      (Pulse.edit l z (fun i _ => Pulse.tab d (Gale.cell s B i))).time := by
  induction l generalizing x z with
  | nil => rfl
  | cons i l ih =>
    let a := Pulse.tab d (Gale.cell s B i)
    let y : Page V K := ⟨Function.update x.marked i true,Function.update x.rows i a.val⟩
    let f := fun j (_ : V → K) => Pulse.tab d (Gale.cell s B j)
    have w := ih y (Function.update z i a.val)
    change 8 + a.time + 8 + (rows d s B l y).cost =
      2 + (2 + (2 + ((3 + 1 + (a.time + 1 + 4)) + 1 +
        (Pulse.edit l (Function.update z i a.val) f).time)))
    rw [w]
    simp only [f]
    omega

theorem rows_marked (l : List V) (x : Page V K) (i : V) :
    (rows d s B l x).value.marked i = if i ∈ l then true else x.marked i := by
  induction l generalizing x with
  | nil => simp [rows]
  | cons j l ih =>
    rw [rows]
    simp only [ih,List.mem_cons]
    by_cases h : i = j
    · subst j
      simp
    · simp [h]

theorem rows_entries (l : List V) (x : Page V K) (i j : V) :
    (rows d s B l x).value.rows i j =
      if i ∈ l then (Gale.cell s B i j).val else x.rows i j := by
  induction l generalizing x with
  | nil => simp [rows]
  | cons k l ih =>
    rw [rows]
    simp only [ih,List.mem_cons]
    by_cases h : i = k
    · subst k
      simp [Pulse.tab_val]
    · simp [h]

end
end FastLDMI.Audit.GaleRows
