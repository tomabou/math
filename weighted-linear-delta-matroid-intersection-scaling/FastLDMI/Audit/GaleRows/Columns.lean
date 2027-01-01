import FastLDMI.Audit.GaleRows.Write

/-! Initialize the shared bit array and write just the requested columns. -/

namespace FastLDMI.Audit.GaleRows
open LDMI MM Steps
noncomputable section

variable {V K : Type} [DecidableEq V] [Field K]

/-- The pointers in the row directory are disjoint. All initial bit and
field values are arbitrary. An update to a row reuses its storage. -/
structure Page (V K : Type) where
  marked : V → Bool
  rows : V → V → K

variable (r : List V) (s : Finset V) (B : Matrix V V K)

/-- Loop test, next index and row pointer, bit overwrite and index step.
The scalar writes of the row take place in `write`. -/
def columns : List V → Page V K → Result (Page V K)
  | [], x => ⟨x,0⟩
  | i :: l, x =>
    let a := write (Gale.cell s B i) r (x.rows i)
    let y := columns l
      ⟨Function.update x.marked i false,Function.update x.rows i a.value⟩
    ⟨y.value,ticks [.branch,.fetch,.fetch,.store,.index] + a.cost + y.cost⟩

theorem columns_time (l : List V) (x : Page V K) :
    (columns r s B l x).cost = Scan.Machine.Code.visits
      (fun i => (Pulse.edit r 0 (fun j _ => Gale.cell s B i j)).time) l := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    rw [columns,Scan.Machine.Code.visits]
    simp only [ih,← write_time (Gale.cell s B i) r (x.rows i) 0]
    simp only [ticks,List.length_cons,List.length_nil]
    omega

theorem columns_marked (l : List V) (x : Page V K) (i : V) :
    (columns r s B l x).value.marked i = if i ∈ l then false else x.marked i := by
  induction l generalizing x with
  | nil => simp [columns]
  | cons j l ih =>
    rw [columns]
    simp only [ih,List.mem_cons]
    by_cases h : i = j
    · subst j
      simp
    · simp [h]

theorem columns_entries (l : List V) (x : Page V K) (i j : V) :
    (columns r s B l x).value.rows i j =
      if i ∈ l ∧ j ∈ r then (Gale.cell s B i j).val else x.rows i j := by
  induction l generalizing x with
  | nil => simp [columns]
  | cons k l ih =>
    rw [columns]
    simp only [ih,List.mem_cons]
    by_cases h : i = k
    · subst k
      by_cases e : j ∈ r <;> simp [write_value,e]
    · simp [h]

end
end FastLDMI.Audit.GaleRows
