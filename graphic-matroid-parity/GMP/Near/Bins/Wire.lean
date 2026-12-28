import GMP.Near.Bins.Ticket

/-!
# Building the copy-specific lists of references
-/

namespace GMP.Near.Bins

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Fixed

abbrev Config := Epoch × Queue × ℕ
abbrev Wire (E : Type) := Config × E

def issue (z : Config × ℕ) :=
  let q := z.1.2.1
  let n := q.size
  let l := z.2/n
  let t := z.2%n
  let b := (locate q t).1
  ticket z.1.1 l b

def issueFormula : Formula Bit issue := by fixed_formula

variable {E : Type}

def amount (v : Wire E) := v.1.2.2*v.1.2.1.size

def amountFormula (E : Type) : Formula Bit (amount (E := E)) := by fixed_formula

def wire (g : Gate E) (v : Wire E × ℕ) :=
  Cost.bind (issueFormula.run (v.1.1,v.2)) fun cmd => lookup g (v.1.2,cmd)

def links (g : Gate E) := many (amountFormula E) (wire g)

theorem checkedWire (g : Gate E) : Checked Bit (fun v => keep v (wire g v)) := by
  have pre : Move Bit (fun z : (Wire E × ℕ) × Ticket =>
      ((z.1.1.1,z.1.2),z.1.1.2,z.2)) := by certify_cost
  have post : Move Bit (fun z : (Config × ℕ) × (E × Ticket) × ℕ =>
      ((z.1.1,z.2.1.1),z.1.2,z.2.2)) := by certify_cost
  have done : Move Bit (fun z : Wire E × ℕ × ℕ => ((z.1,z.2.1),z.2.2)) := .unassoc
  exact .bind (.input (.pair (.fst (.fst .arg)) (.snd .arg)) issueFormula.check)
    (.output (.input pre (.frame (checkedLookup g))) (.comp post done))

theorem checkedLinks (g : Gate E) : Checked Bit (fun v => keep v (links g v)) :=
  checkedMany (amountFormula E) (checkedWire g)

variable {x : Epoch} {q : Queue} {S : Snapshot E} {R : Rule x}
    {g : Gate E} {e : E} {C l t M : ℕ}

def capacity (R : Rule x) := R.copies*slots x

def Linked (R : Rule x) (q : Queue) (k y : ℕ) :=
  Link R (k/slots x) (locate q (k%slots x)).1 y

theorem wire_spec (cost : ∀ z, (issueFormula.run z).2 ≤ M)
    (ok : Correct x) (ready : Queued x q) (h : Testing R S g C) (valid : S.valid e)
    (k : ℕ) (lt : k < capacity R) :
    let y := wire g (((x,q,R.copies),e),k)
    Linked R q k y.1 ∧ y.2 ≤ M+C+4 := by
  have pos : 0 < slots x := Nat.pos_of_ne_zero fun eq => by
    rw [capacity,eq,Nat.mul_zero] at lt; omega
  have div := (Nat.div_lt_iff_lt_mul pos).mpr lt
  have hb := ready.legal ok (Nat.mod_lt k pos)
  obtain ⟨link,pay⟩ := lookup_spec ok h valid div hb
  have := cost ((x,q,R.copies),k)
  simp only [wire,Cost.bind,issueFormula.value,issue,ready.size]
  exact ⟨link,by omega⟩

end GMP.Near.Bins
