import NR15.Flag.FlatRead
import NR15.Flag.FlatPaid
import NR15.Flag.RelayFinish

/-! The common numerical representation of input stars for an
internal solver call and for the last root pass. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Deck
open NR53 NR15.Run Finset NR15.Root.DNS Numerical
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {L : Type} [DecidableEq L] {N n j : ℕ}
    {ι : Type} {T : ι → ℝ}


abbrev Entry := (ℕ × Bool × ℤ) × Bundle.Packet
abbrev Input := Ids × Mem Entry
abbrev Info := (Bool × ℕ) × (ℕ × ℤ) × ℕ
abbrev Directory := Flatten.Table Info
abbrev Storage := ((Ids × Mem Bool) × Mem ℕ) × (Mem ℕ × Mem ℤ) × Mem ℕ

def row (x : Input) := x.2
def size (r : Entry) := Bundle.count r.2+1
def addr (r : Entry) (j : ℕ) := if j = 0 then r.1.1 else Bundle.name r.2 (j-1)
def color (r : Entry) (j : ℕ) := if j = 0 then r.1.2.1 else Bundle.black r.2 (j-1)
def ord (r : Entry) (j : ℕ) := if j = 0 then 0 else size r - j
def amount (r : Entry) (j : ℕ) := if j = 0 then r.1.2.2 else Bundle.price r.2 (j-1)
def ref (r : Entry) (j : ℕ) := if j = 0 then 0 else Bundle.token r.2 (j-1)
def value (r : Entry) (j : ℕ) : Info :=
  ((color r j,r.1.1),(ord r j,amount r j),ref r j)
def start (_ : Input) : Info := ((false,0),(0,0),0)
def width (p : Input × ℕ) := size (p.1.2 p.2)
def address (p : (Input × ℕ) × ℕ) := addr (p.1.1.2 p.1.2) p.2
def item (p : (Input × ℕ) × ℕ) := value (p.1.1.2 p.1.2) p.2
def index : Input → Directory := Flatten.table Prod.fst width start address item
def length (x : Input) := ∑ j ∈ range x.1.1, (width (x,x.1.2 j)+1)

def pick {Y : Type} (empty : Y) (f : Info → Y) (x : Directory) :=
  scatter x.1.1 x.1.2 (fun j => f (x.2 (x.1.2 j))) (fun _ => empty)
def unpack (x : Directory) : Storage :=
  (((x.1,pick false (·.1.1) x),pick 0 (·.1.2) x),
    (pick 0 (·.2.1.1) x,pick 0 (·.2.1.2) x),pick 0 (·.2.2) x)
def build (x : Input) := unpack (index x)

theorem pick_at {Y : Type} {S : Finset ℕ} {x : Directory} (e : Y) (f : Info → Y)
    (u : Stack.Lists x.1 S) (t : n ∈ S) : pick e f x n = f (x.2 n) := by
  obtain ⟨i,r,rfl⟩ := u.exists t
  exact scatter_on (dest:=x.1.2) (f:=fun j => f (x.2 (x.1.2 j))) r
    (fun k _ b => congrArg (fun i => f (x.2 i)) b.symm)

end NR15.Flag.Ordered.Deck

