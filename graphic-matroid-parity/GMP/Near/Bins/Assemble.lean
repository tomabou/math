import GMP.Near.Bins.Schedule

/-!
# Assembling the two cursor layers

The original mask is updated in place. Only the selected outer
reference table receives fresh cursors. The inner cursor table
is moved unchanged.
-/

namespace GMP.Near.Bins

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode

abbrev Saved := Mask × Prefix.Table
abbrev Parts (E : Type) := Saved × Data E × Schedule
abbrev Start (E : Type) := (Cuts × ℕ) × Memory E

variable {E : Type}

def assemble (v : Parts E) : Run (Backend E) :=
  let data := v.2.1
  let batch := v.2.2
  Cost.bind (update (batch.1.1,v.1.1)) fun mask =>
  Prefix.mount ((batch.1.2,(((data.1.1,mask),data.2),v.1.2)),batch.2)

def lineUp (v : Start E) : Saved × Data E :=
  ((v.2.1.1.2,v.2.2),((home v.2,v.1.1),v.1.2),v.2.1.2)

def launch (g : Gate E) (v : Start E) :=
  let z := lineUp v
  Cost.bind (schedule g z.2) fun y => assemble (z.1,z.2,y)

theorem checkedAssemble : Checked Bit (assemble (E := E)) := by
  have pre : Move Bit (fun v : Parts E =>
      ((v.2.1.1.1,v.2.1.2,v.1.2,v.2.2.1.2,v.2.2.2),v.2.2.1.1,v.1.1)) := by
    certify_cost
  have post : Move Bit (fun v : (Epoch × E × Prefix.Table × Prefix.Links × Prefix.Directory)
      × Queue × Mask =>
      ((v.1.2.2.2.1,(((v.1.1,v.2.2),v.1.2.1),v.1.2.2.1)),v.1.2.2.2.2)) := by
    certify_cost
  exact .pipe (.input pre (.frame checkedUpdate)) (.input post Prefix.checkedMount)

theorem checkedLaunch (g : Gate E) : Checked Bit (launch g) := by
  have move : Move Bit (lineUp (E := E)) := by unfold lineUp home; certify_cost
  exact .pipe (.input move (.frame (checkedSchedule g))) checkedAssemble

def backendBank (S : Snapshot E) (A B : ℕ) (b : Backend E) :=
  S.bank b.1.2.1.2 + A*Prefix.total b.1.2.2 + B*Prefix.total b.2

def Present {x : Epoch} (R : Rule x) (S : Snapshot E) (A B : ℕ) (b : Backend E) :=
  ∃ d r f, Compiled R d r f ∧ (population S x d r f A B).valid b

variable {s : File} {S : Snapshot E} {c : Cuts} {m : Memory E} {y : Schedule}

def issueCost {x : Epoch} (R : Rule x) (B : ℕ) :=
  9+5*slots x+9*(R.copies*heads x)+2*B*capacity R

theorem assemble_spec (h : Primed s S c m) (A B : ℕ) {R : Rule (home m,c)}
    (ok : Correct (home m,c)) (done : Scheduled R y) :
    let start := lineUp ((c,R.copies),m)
    let z := assemble (start.1,start.2,y)
    Present R S A B z.1 ∧ z.1.1.2.1.2 = m.1.2 ∧
      z.2+backendBank S A B z.1 ≤ memoryBank S A m+issueCost R B := by
  obtain ⟨d,inner,stored⟩ := h.table
  have made : Compiled R d y.1.2 y.2 :=
    ⟨ok,inner,done.outer,y.1.1,done.queued,done.routed⟩
  obtain ⟨mask,paint⟩ := refreshed ok done.queued h.mask
  have fit := done.outer.listed ok ((pool (home m,c) S).layer d A) done.routed
  obtain ⟨outer,pay⟩ := Prefix.install_spec fit B
  rw [done.outer.size,done.outer.mass ok] at pay
  refine ⟨⟨d,y.1.2,y.2,made,⟨rfl,⟨rfl,mask,h.valid⟩,stored⟩,outer⟩,rfl,?_⟩
  simp only [lineUp,assemble,Prefix.mount,Cost.bind,keep,backendBank,memoryBank,issueCost]
  omega

end GMP.Near.Bins
