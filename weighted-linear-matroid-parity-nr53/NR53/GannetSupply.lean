import NR53.SilentOriginPrice
import NR53.HeraldAccess
import NR53.HeraldGrant

/-! A physical scan source is checked only against the observations needed by the three branches. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Bundle
open Front Panel Scope OrderTree Front.Look Splice Recall
variable {F X : Type} [Field F] [DecidableEq F]
  {a : Data F} {p : Tablet F} {b : Directory} {m : Manual F} {h : Splice.Settings F}
  {f f' : LineUp F} {s : ShiftSource F} {z : Pause F} {d : Ids}
  {i j k l t : ℕ}

open Front.Look.ScanEnv
variable {c c' : Reserve.Config F} {g : Splice.Settings F} {d₁ : Ids} {ℓ : ℕ}
  {w : Queue F} {u : Badge} {r : Mem ℕ} {q : Mem Bool}

abbrev ScanSupply (F : Type) := MapData F × TransferPrice × Mem (Pile F)

def provision (x : Cabinet F) (n β : ℕ) (u : ScanSupply F) : ShiftSource F :=
  ((u.1,x.1.1.1.1.1.2,n,β),u.2.1,u.2.2,elapsed x)

def FitsSupply (u : ScanSupply F) (x : Cabinet F) (n β : ℕ) :=
  ScanSame (provision x n β u).1 (Look.setup x n β) ∧
    shiftsOf (provision x n β u) = shiftsOf (shiftSource x n β)

def directSupply (x : Cabinet F) (n : ℕ) : ScanSupply F :=
  ((bareConfig (Look.setup x n 0)).1,(shiftSource x n 0).2.1,(shiftSource x n 0).2.2.1)

theorem direct_fits (x : Cabinet F) (n β : ℕ) : FitsSupply (directSupply x n) x n β :=
  ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩

end NR53.Reserve.Bundle
