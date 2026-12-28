import GMP.Panels.Accurate
import GMP.Panels.Private
import GMP.Panels.Retire

/-!
# Numerical service and the checked selection of a probe

An ordinary pair uses at most five full searches. An ambiguous high
exit paired with its private entrance uses at most two restricted
searches. The classification and the orientation of the private pair
are computed by a checked routine before either procedure is invoked.
-/

namespace GMP.Panels.Dispatch

open GMP.Cost Colors

structure Service (S : Type) where
  directory : Directory S
  classify : Routine Bit (S × Keys) (S × Bool × Bool)

abbrev Response (S : Type) := (ℕ × ℕ) × S × Signal
abbrev Selected (S : Type) := Keys × S × Bool × Bool

variable {S : Type} {n : ℕ} (D : Service S)

def restricted (p : S × Keys) : Run (Response S) :=
  frame (privateCompare D.directory.seek) (p.2.2,p)

def ordinary (p : S × Keys) : Run (Response S) :=
  frame (comparator D.directory.seek).run (p.2.2,p)

def select (p : Selected S) : Run (Response S) :=
  branch (ret p.2.2.1)
    (fun _ => branch (ret p.2.2.2)
      (fun _ => restricted D (p.2.1,p.1.1,p.1.2.2,p.1.2.1))
      (fun _ => restricted D (p.2.1,p.1)))
    (fun _ => ordinary D (p.2.1,p.1))

def probe (p : S × Keys) : Run (Response S) :=
  Cost.bind (frame D.classify.run (p.2,p)) (select D)

theorem restricted_checked : Checked Bit (restricted D) := by
  certify_cost [Checked.frame (W := ℕ × ℕ) (privateCompare_checked D.directory.seek)]

theorem ordinary_checked : Checked Bit (ordinary D) := by
  certify_cost [Checked.frame (W := ℕ × ℕ) (comparator D.directory.seek).checked]

theorem select_checked : Checked Bit (select D) := by
  certify_cost [restricted_checked D,ordinary_checked D]

theorem probe_checked : Checked Bit (probe D) := by
  certify_cost [Checked.frame (W := Keys) D.classify.checked,select_checked D]

variable (B : Board (Fin n)) (u : Front (Fin n)) (i j : Fin n)

/-- A request to the rectangle one level below the two positions. -/
def keys : Keys := (B.level i - 1,i.val,j.val)

def lookup : Lookup (Fin n) :=
  ⟨u,Fin.val,Fin.val,Fin.val_injective,Fin.val_injective,B.A i,B.A j⟩

variable (C : Catalog D.directory n)

def RegularAccess : Prop :=
  SearchSpec D.directory.seek (keys B i j) (lookup B u i j) (C.valid u) ∧
  Paid D.directory.seek (keys B i j) (C.valid u) (C.credit u) C.price

def LimitedAccess : Prop :=
  B.forced i j ∧ PrivateSpec D.directory.seek (keys B i j)
    (lookup B u i j) (C.valid u) (C.credit u) C.price

/-- The requested service contract is conditional on the actual
classification result. The alternate probe is not executed. -/
def Access (tag : Bool × Bool) : Prop :=
  if tag.1 then
    if tag.2 then LimitedAccess D B u j i C else LimitedAccess D B u i j C
  else RegularAccess D B u i j C

structure Supports : Prop where
  levels : C.level = B.level
  classify : ∀ u s, C.valid u s → B.Accurate u → ∀ i j, B.Reach i j → u.Request i j →
    0 < B.level i →
    let z := D.classify.run (s,keys B i j)
    C.valid u z.1.1 ∧ Access D B u i j C z.1.2 ∧
      z.2 + C.credit u z.1.1 ≤ C.credit u s + C.price

/-- The reply may be written in either orientation of the two columns.
The caller consumes it in the orientation reported in the reply. -/
def Resolved (z : Response S) : Prop :=
  C.valid u z.2.1 ∧
  ∃ a b : Fin n, ((a = i ∧ b = j) ∨ (a = j ∧ b = i)) ∧ z.1 = (a.val,b.val) ∧
    ∃ e, Answered B.A u u a b e ∧ Indicates Fin.val e z.2.2

end GMP.Panels.Dispatch
