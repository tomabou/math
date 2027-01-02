import NR15.Cascade.Algebra

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cascade

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest Matrix Finset
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open NR53.Branched NR53.Branched.Refill NR15.Spur NR15.Hull
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b l t k : ℕ} {κ : Replace.Packet F} {m : Mem Bool}
  {p₀ : Mem ℕ} {D : Postorder.Split.Table}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {f : ι → Replace.Packet F} {g : ι → Mem Bool}
  {p : ι → Mem ℕ} {a : ι → Postorder.Split.Table}
  {n₀ d₀ h₀ N₀ Q₀ k₀ q₀ t₀ : ι → ℕ} {e : ι → Bool}
  {scale : ι → Mouth.Scale} {key : ι → Mem ℕ}

open NR15.Fathom
variable {A : Type} {z : ι → A} {x : ι → Refill.File F}
    {vs : ι → Fast.Ranges} {sel : ι → Mem Bool} {u : ι → Grid F × Grid F}
    {b₀ : ι → ℕ} {q : ι → Log.Pair F} {v : ι → Bool}

variable {l₀ : ι → ℕ}


abbrev Data (F : Type) := (((ℕ × ℕ) × ℕ) × (Splice.Strip F × Mem Bool)) × Mouth.Scale × Mem ℕ

def data (n d H : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (y : Mem ℕ) (m : Mem Bool) (s : Mouth.Scale) (key : Mem ℕ) : Data F :=
  ((((n,d),H),(κ,D,y),m),s,key)

def ship (x : Data F) (e h : Bool) : Ship F :=
  ((x.1.1.1,x.2.1),x.1.2,(x.2.2,e,h))

def marked (x : Data F) (e : Bool) (u : Grid F × Grid F) :=
  let j := x.1.2.1
  Hull.response x.1.1.1.1 x.1.1.1.2 x.1.1.2 j.1 j.2.1 j.2.2 x.1.2.2 e u

def forward (x : Data F) (u : Grid F × Grid F) :=
  Rudder.direct (ship x true false) (marked x true u)

def rewind (x : Data F) (u : Grid F × Grid F) :=
  let z := Rudder.direct (ship x false false) u
  marked x false (Cut.reverse (ship x false true) x.1.1.2 z)

structure Charges (δ : ℝ) (N H Q b : ℕ) (t : ℝ) : Prop where
  bill : Hull.price δ N H Q ≤ t
  out : (b:ℝ) ≤ t

theorem Charges.base {t : ℝ} (c : Charges δ N H Q b t)
    (a : Hull.Permit n d N H Q κ D p₀ m) (w : 0 < δ) : Spur.price δ N H Q ≤ t := by
  have r := a.budget w.le
  exact (le_mul_of_one_le_left (zero_le_one.trans r)
    (show (1:ℝ) ≤ ((logFactor N + 1:ℕ):ℝ) by simp)).trans c.bill


end NR15.Cascade
