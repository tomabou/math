import GMP.Hues.Lookup

/-!
# A single private-class probe

Converting the forbidden color into a reference, reading the class
number, updating the cursors and selecting the answer are executed
by a single checked procedure.
-/

namespace GMP.Hues.Private

open GMP.Cost GMP.Panels GMP.Queries GMP.Near

abbrev Desk := Roster × Hues.State
abbrev Key := Header × Classes.Ban

def find (p : Desk × Key) : Run (Desk × ℕ) :=
  let x := p.1.1
  let z := p.1.2
  Cost.bind (addressCode.run p.2.1) fun a =>
  Cost.bind (Sparse.probe (x.1,a)) fun b =>
  Cost.bind (reference (z,p.2.2)) fun r =>
  let v := frame inspectList (x.1,((x.2.1,z),x.2.2),b,r)
  ((((v.1.1,v.1.2.1.1.1,v.1.2.1.2),v.1.2.1.1.2),v.1.2.2),v.2)

theorem find_checked : Checked Bit find := by
  certify_cost [addressCode.check,Sparse.probe_checked (F := Bit),reference_expr,
    Checked.frame (W := Sparse) inspect_checked]

theorem find_bound : ∃ c, ∀ {N : ℕ} {u : Front (Fin N)} {z : Hues.State} {a : Data}
    {x : Roster}, Ready a u x → Hues.Valid u z → ∀ y : Header, ∀ ban : Classes.Ban,
    let v := find ((x,z),y,ban)
    Ready a u v.1.1.1 ∧ v.1.1.2 = z ∧ Union.Result (selected a u y ban) v.1.2 ∧
      v.2 + bank v.1.1.1 ≤ bank x + c := by
  obtain ⟨c,hc⟩ := inspect_bound
  obtain ⟨d,hd⟩ := addressCode.bounded
  refine ⟨c+d+59,?_⟩
  rintro N u z a x ⟨g,w,h⟩ ok y ban
  obtain ⟨good,hit,pay⟩ := hc h ok y ban
  obtain ⟨eq,ready⟩ := h.updated good
  have addr := hd y
  have ref := reference_cost (z,ban)
  simp only [find,Cost.bind,addressCode.value,Sparse.probe_eq,frame]
  refine ⟨ready,eq,hit,?_⟩
  have e : ∀ p : Console,
      (lists u z x.2.1 w).bank p = bank (x.1,p.1.1,p.2) := by
    intro p
    exact Nat.zero_add _
  rw [e] at pay
  omega

end GMP.Hues.Private
