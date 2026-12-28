import GMP.Panels.Preserve
import GMP.Panels.Interface
import GMP.Structures.Auto

/-!
# Individual entries used in realizing a successful chain

An entry reads the residual between two global indices. At each
index the flag distinguishes a virtual position from its actual
counterpart. The latter can be a cofactor, a zero placeholder,
or the same direct position.
-/

namespace GMP.Panels.Commit

open GMP.Cost UMP.Root

abbrev Spot := Bool × ℕ
abbrev Cell := ℕ × Spot × Spot
abbrev Link := ℕ × Bool × Spot × Spot

/-- The trial reader evaluates a single original position in scan
order. Its opposite position retains its current representation. -/
structure Entry (S : Type) where
  full : Routine Bit (S × Commit.Cell) (S × Bit)
  plain : Routine Bit (S × Link) (S × Bit)

abbrev Index (n : ℕ) := Bool × Fin n

variable {S R T : Type} {n : ℕ}

/-- Proof-level interpretation of the two kinds of global names. -/
structure Names (n : ℕ) (R : Type) where
  unit : Fin n → R
  actual : Fin n → R

def Names.atFlag (N : Names n R) (x : Index n) : R :=
  if x.1 then N.actual x.2 else N.unit x.2

def address (x : Index n) : Spot := (x.1,x.2.val)

structure Funds (S : Type) where
  valid : S → Prop
  credit : S → ℕ
  price : ℕ

structure Charge (F : Funds S) (s t : S) (paid limit : ℕ) : Prop where
  valid : F.valid t
  cost : paid + F.credit t ≤ F.credit s + limit

abbrev Pays (F : Funds S) (s : S) (out : Run (S × T)) (k : ℕ) :=
  Charge F s out.1.1 out.2 k

namespace Charge

variable {F : Funds S} {s t u : S} {k d e a b : ℕ}

theorem refl (h : F.valid s) : Charge F s s 0 0 := ⟨h,by simp⟩

theorem combine (x : Charge F s t a k) (y : Charge F t u b d) :
    Charge F s u (a+b) (k+d) :=
  ⟨y.valid,by have := x.cost; have := y.cost; omega⟩

theorem pad (x : Charge F s t a k) (bound : b + k ≤ a + d) : Charge F s t b d :=
  ⟨x.valid,by have := x.cost; omega⟩

end Charge

/-- The row flag decides whether the first parameter names the row
or the column of the requested entry. -/
def strand (A : Table R R) (row : Bool) (x a : R) : Bit :=
  if row then A a x else A x a

def contact (d : ℕ) (row : Bool) (x a : Spot) : Run Commit.Cell :=
  branch (ret row) (fun _ => ret (d,a,x)) (fun _ => ret (d,x,a))

variable (E : Entry S)

def probe (z : S × Link) : Run (S × Bit) :=
  Cost.bind (contact z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) fun c =>
  E.full.run (z.1,c)

theorem probe_checked : Checked Bit (probe E) := by
  unfold probe contact
  certify_cost [E.full.checked]

variable (F : Funds S) (N : Names n R) (B : Board R)

/-- One individual read, permitting changes of representation. -/
def Reads (d : ℕ) (i j : Index n) : Prop :=
  ∀ s, F.valid s →
    let z := E.full.run (s,d,address i,address j)
    Pays F s z F.price ∧ z.1.2 = B.A (N.atFlag i) (N.atFlag j)

def TrialTouch (d : ℕ) (row : Bool) (x a : Index n) (value : Bit) : Prop :=
  ∀ s, F.valid s →
    let z := E.plain.run (s,d,row,address x,address a)
    Pays F s z (F.price+2) ∧ z.1.2 = value

def Touch (d : ℕ) (row : Bool) (x a : Index n) : Prop :=
  if row then Reads E F N B d a x else Reads E F N B d x a

variable {E F N B} {s : S} {d : ℕ} {row : Bool} {x a : Index n}

theorem Touch.run (h : Touch E F N B d row x a) (ok : F.valid s) :
    let z := probe E (s,d,row,address x,address a)
    Pays F s z (F.price+2) ∧ z.1.2 = strand B.A row (N.atFlag x) (N.atFlag a) := by
  cases row
  · obtain ⟨pay,val⟩ := h s ok
    refine ⟨?_,val⟩
    apply pay.pad
    change 1 + (E.full.run (s,d,address x,address a)).2 + 1 + _ ≤ _
    omega
  · obtain ⟨pay,val⟩ := h s ok
    refine ⟨?_,val⟩
    apply pay.pad
    change 1 + (E.full.run (s,d,address a,address x)).2 + 1 + _ ≤ _
    omega

end GMP.Panels.Commit
