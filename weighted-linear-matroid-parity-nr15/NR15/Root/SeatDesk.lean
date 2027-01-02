import NR15.Root.AlbumPlay

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Seat
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Roll NR15.Root.Booth NR15.Root.Loom NR15.DP NR53.Skew Matrix Module
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {v : ℕ → I → F} {f g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {K : Matrix I I F} {owner : I → I} {ρ : I → ℕ} {G : Finset I} {e : I → ℕ}
    {X D V R : Finset ℕ} {S T Q U : Finset I}
    {J J₁ J₂ : Net.Plan} {B : Block I F} {W : Stages I F} {Y : Sequence I F}

variable {w : Rack I F}

open DNS DNS.Spine
open NR15.Root.Index (Schema device)
variable {v₁ : Seed F} {f₁ : Mem F} {pre : Leads F} {C : Wires.Code F}
    {Δ : Mem F × Grid F} {j₀ k₀ : I}


variable {Z Z' : List (Net.Token I F)} {t t' : Net.Token I F}
    {H : PathList I F} {Y₀ : Cards I (PathList I F)} {Y₁ : Real I (PathList I F)}
    {Q₁ : Real I (Gate I F)} {M₁ : Set (I → F)} {l₀ : Section I F} {U₁ : List I}

/-- A chronological table. Each row belongs to the interval [head, limit).
The output wire is shared exactly within a first-kind interval. -/
abbrev Cell := (Bool × ℕ × ℕ) × (Lamp × Lamp) × Stack
abbrev Desk := ℕ × Mem Cell
abbrev Rows (I F : Type) := Mem (Item I (Gate I F))

def head (x : Desk) (i : ℕ) := (x.2 i).1.2.1
def limit (x : Desk) (i : ℕ) := (x.2 i).1.2.2
def arms (x : Desk) (i : ℕ) := (x.2 i).1.1
def inbound (x : Desk) (i : ℕ) := (x.2 i).2.1.1
def outbound (x : Desk) (i : ℕ) := (x.2 i).2.1.2
def label (x : Desk) (i : ℕ) := (x.2 i).2.2

def slot (x : Desk) (i : ℕ) := if arms x i then i+1 else limit x i
def twin (x : Desk) (i : ℕ) := 2*x.1-slot x i
def back (x : Desk) (i : ℕ) := 2*x.1-(i+1)
def baseAt (x : Desk) (i : ℕ) := if i < x.1 then i else back x i
def rootAt (x : Desk) (i : ℕ) :=
  if decide (i < x.1) && arms x i then head x i else i
def floorAt (x : Desk) (i : ℕ) := head x (baseAt x i)
def lampAt (x : Desk) (i : ℕ) :=
  if i < x.1 then inbound x i else outbound x (back x i)
def transitAt (x : Desk) (i : ℕ) := decide (1 < i) && decide (i < x.1)
def pinAt (x : Desk) (i : ℕ) :=
  transitAt x (back x i) && decide (twin x (back x i) = i)
def active (x : Desk) (i : ℕ) := transitAt x i || pinAt x i
def folder (x : Desk) (i : ℕ) := if transitAt x i then label x i else Stack.zero

def pegs (x : Desk) := Ico 2 x.1 ∪ (Ico 2 x.1).image (twin x)
def vector (x : Desk) (Y : Rows I F) (i : ℕ) :=
  if transitAt x i then (Y i).1.1 else if pinAt x i then (Y (back x i)).1.2 else 0
def support (x : Desk) (Y : Rows I F) (i : ℕ) :=
  if transitAt x i then (Y i).2 else ∅

def ribbon (x : Desk) : Strip :=
  ((x.1,tab (0,false,0) (2*x.1) (lampAt x)),(tab false (2*x.1) (active x),
    tab 0 (2*x.1) (floorAt x)),tab 0 (2*x.1) (rootAt x),tab 0 x.1 (twin x))

def rack (x : Desk) (Y : Rows I F) (v : Bool × ℤ) : Rack I F :=
  ⟨x.1, pegs x, floorAt x, twin x, rootAt x, vector x Y, support x Y, wire (ribbon x), v⟩

def sheets (x : Desk) := tab Stack.zero x.1 (folder x)

variable {x : Desk}

theorem transit_iff : transitAt x i = true ↔ i ∈ Ico 2 x.1 := by
  simp only [transitAt,Bool.and_eq_true,decide_eq_true_eq,mem_Ico]; rfl

end NR15.Root.Seat
