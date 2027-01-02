import NR15.Flag.CourseTags

/-! Transfer the root cards into physical order. The sparse
writes leave the original pivot addresses free. A nonpivot
with no stored arm belongs to a binary terminal component. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Vault
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R : ℕ}



open Course Sight
variable {δ : ℝ} {u : Bool}

variable {i j k h l t : ℕ}

abbrev Entry := ℕ × ℤ × ℕ
abbrev Index := Mem Entry
abbrev Shelf (F : Type) := Fold.Panel F × Course.State F
def dir (z : Shelf F) := (Fold.Panel.directory z.1).1
def cap (z : Shelf F) := (dir z).1
def card (z : Shelf F) (k : ℕ) : Card := z.2.2.1.1.1 k
def mark (c : Card) (i : ℕ) : Entry :=
  (Bundle.count c.1-i, Bundle.price c.1 i, Bundle.token c.1 i)
def put (z : Shelf F) (k : ℕ) (Y : Index) :=
  let c := card z k
  if Fold.firstAt (dir z) k = 0 then
    scatter (Bundle.count c.1) c.2 (mark c) Y
  else Y
def stream (z : Shelf F) := scan (fun _ => (0,0,0)) (put z)
def index (z : Shelf F) := stream z (cap z)
def boss (M : Fold.Panel F) (i : ℕ) := (Fold.Panel.cabinet M).1.1.1.1.2.1 i
def amount (M : Fold.Panel F) (i : ℕ) := (Fold.Panel.cabinet M).1.1.1.2 i
def note (M : Fold.Panel F) (Y : Index) (i : ℕ) : Entry :=
  if i = boss M i then (0,amount M i,0) else
  if (Y i).1 = 0 then (1,amount M i,Fold.Panel.serial M (boss M i)) else Y i
def ids (Z : TagTree.Array) (c : Entry) (n : ℕ) : Ids :=
  if c.1 = 0 then (0,fun _ => 0) else TagTree.read Z c.2.2 n
def data (z : Shelf F) (i : ℕ) := note z.1 (index z) i
def tags (z : Shelf F) (n i : ℕ) := ids z.2.2.1.1.2 (data z i) n
def labels (z : Shelf F) (N n : ℕ) := tab (0,fun _ => 0) N (tags z n)

theorem step (z : Shelf F) (t : ℕ) : stream z (t+1) = put z t (stream z t) := rfl

end NR15.Flag.Ordered.Bottom.Pass.Vault
