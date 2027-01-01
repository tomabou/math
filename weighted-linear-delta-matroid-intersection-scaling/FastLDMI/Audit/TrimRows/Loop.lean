import FastLDMI.Audit.TrimRows.Source

/-! Along the real recurrence, record the matrix and mask supplied to each search and the charged matrix result of each successful advance. These observations never feed a program branch. -/

namespace FastLDMI.Audit.TrimRows
open LDMI Blocking MM
open scoped Matrix
noncomputable section

variable {T I K A : Type} [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I]
    [Field K] [DecidableEq K]

open FixedFrames

structure Log (T I K : Type) where
  out : Result (Fixed.Answer T I)
  inputs : List (Table T I K × Finset T)
  receipts : List (Result (Table T I K))

def loop (c : Device T I) :
    ℕ → Table T I K → Finset T → ℕ → Log T I K
  | 0,_,_,_ =>
    let r := Fixed.emptyAnswer c.tt c.ii
    ⟨⟨r.value,r.cost+1⟩,[],[]⟩
  | n+1,M,live,cap =>
    if cap = 0 then
      let r := Fixed.emptyAnswer c.tt c.ii
      ⟨⟨r.value,r.cost+2⟩,[],[]⟩
    else
      let x := search c M live cap
      match x.value with
      | none =>
        let r := Fixed.emptyAnswer c.tt c.ii
        ⟨⟨r.value,r.cost+x.cost+3⟩,[(M,live)],[]⟩
      | some a =>
        let y := Fixed.advanceState c.g c.tt c.ii M live a
        let z := loop c n y.value.1 y.value.2 (cap-a.p.gains)
        let r := Fixed.append c.tt c.ii a z.out.value
        ⟨⟨r.value,x.cost+y.cost+z.out.cost+r.cost+9⟩,
          (M,live)::z.inputs,⟨y.value.1,y.cost⟩::z.receipts⟩

theorem loop_eq (c : Device T I) (n : ℕ) (M : Table T I K) (live : Finset T) (cap : ℕ) :
    (loop c n M live cap).out = Fixed.loop c.g c.tt c.ii n M live cap := by
  induction n generalizing M live cap with
  | zero => rfl
  | succ n ih =>
    rw [loop,Fixed.loop]
    split
    · rfl
    · simp only [search_eq]
      cases (Fixed.search c.g c.tt c.ii M live cap).value with
      | none => rfl
      | some a => simp only [ih]

def debits (tt : Axis T) (ii : Axis I) (p : Log T I K) :=
  (p.receipts.map Result.cost).sum + p.inputs.length * work tt ii

def Paid (c : Device T I) (M : Table T I K) (x : Log T I K) : Prop :=
  List.IsPrefix (x.inputs.map Prod.fst) (M :: x.receipts.map Result.value) ∧
  (∀ q ∈ x.receipts, Filled q) ∧ debits c.tt c.ii x ≤ x.out.cost

omit [Fintype T] [Fintype I] [DecidableEq K] in
theorem empty_paid (c : Device T I) (M : Table T I K) (q : Result (Fixed.Answer T I)) :
    Paid c M ⟨q,[],[]⟩ := by
  exact ⟨⟨[M],rfl⟩,by simp,by simp [debits]⟩

end
end FastLDMI.Audit.TrimRows
