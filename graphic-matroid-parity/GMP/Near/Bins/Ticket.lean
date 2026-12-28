import GMP.Near.Bins.Rule

/-!
# Returning the chosen bin number

A missing representative is checked before the call. Both a
negative result and a missing representative select the empty
bin, whose address is zero.
-/

namespace GMP.Near.Bins

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Fixed

abbrev Ticket := ℕ × Bool × Task

def ticket (x : Epoch) (l b : ℕ) : Ticket :=
  let i := representative x.1 b
  (b,decide (i < length x.1),l,record (file x.1) i)

variable {E : Type}

def choose (b : ℕ) (hit : Bool) :=
  branch (ret hit) (fun _ => ret b) (fun _ => ret 0)

theorem choose_eq (b : ℕ) (v : Bool) : choose b v = (if v then b else 0,1) := by
  cases v <;> rfl

def decideAt (g : Gate E) (z : E × Ticket) :=
  Cost.bind (g.call (z.1,z.2.2.2)) (choose z.2.1)

def lookup (g : Gate E) (z : E × Ticket) :=
  branch (ret z.2.2.1) (fun _ => decideAt g z) (fun _ => ret 0)

theorem checkedChoice : Checked Bit (fun z : (E × Ticket) × Bool =>
    keep z.1 (choose z.1.2.1 z.2)) := by
  have yes : Move Bit (fun z : (E × Ticket) × Bool => (z.1,z.1.2.1)) :=
    .comp .fst (.save .index (.fst (.snd .arg)))
  have no : Move Bit (fun z : (E × Ticket) × Bool => (z.1,(0 : ℕ))) :=
    .comp .fst (.save .index (.lit .index 0))
  exact branchKeep (e := fun z : (E × Ticket) × Bool => z.1)
    (y := fun z => ret z.1.2.1) (z := fun _ => ret 0)
    (.value .bit (.snd .arg)) (.value yes) (.value no)

theorem checkedDecideAt (g : Gate E) :
    Checked Bit (fun v => keep v (decideAt g v)) := by
  have pre : Move Bit (fun v : E × Ticket => ((v.2.1,v.2.2.1),v.1,v.2.2.2)) := by
    certify_cost
  have post : Move Bit (fun v : (ℕ × Bool) × (E × Task) × Bool =>
      ((v.2.1.1,v.1.1,v.1.2,v.2.1.2),v.2.2)) := by certify_cost
  exact .pipe (.output (.input pre (.frame g.check)) post) checkedChoice

theorem checkedLookup (g : Gate E) :
    Checked Bit (fun v => keep v (lookup g v)) := by
  have no : Move Bit (fun v : E × Ticket => (v,(0 : ℕ))) := .save .index (.lit .index 0)
  exact branchKeep (e := fun v : E × Ticket => v) (y := decideAt g) (z := fun _ => ret 0)
    (.value .bit (.fst (.snd (.snd .arg)))) (checkedDecideAt g) (.value no)

variable {x : Epoch} {S : Snapshot E} {R : Rule x} {g : Gate E} {e : E} {C l b : ℕ}

theorem lookup_spec (ok : Correct x) (h : Testing R S g C) (valid : S.valid e)
    (hl : l < R.copies) (hb : b < totalBins x.1) :
    let z := lookup g (e,ticket x l b)
    Link R l b z.1 ∧ z.2 ≤ C+3 := by
  by_cases hi : representative x.1 b < length x.1
  · obtain ⟨eq,cost⟩ := h _ valid l hl _ hi
    simp only [lookup,branch,ret,ticket,decide_eq_true_eq,ite_eq_left hi,
      decideAt,Cost.bind,choose_eq]
    exact ⟨by_rep ok hl hb _ eq,by omega⟩
  simp only [lookup,branch,ret,ticket,decide_eq_true_eq,ite_eq_right hi]
  exact ⟨missing ok hi hb,by omega⟩

end GMP.Near.Bins
