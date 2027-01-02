import NR15.Root.MainPlan
import NR15.Root.SeatAppend

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.TF
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur NR15.Root.Loom NR15.Root.Seat

variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {K : Matrix I I F} {h : I → I} {e : I → ℕ} {χ : I → Bool} {p : I → ℤ}
    {S T U V G : Finset I} {v : Seed F} {f g : I → F} {ρ : I → ℕ}
    {L M : List (Section I F)} {i j k : I} {a b m n d r q : ℕ}
    {A : Inventory F} {w : Label F} {x : Request F} {u : Kit F} {y : Package F}

local notation "sz" => Fintype.card I

abbrev Round (F : Type) := ((Request F × Inventory F) × ℕ) × Kit F

def set (x : Request F) (A : Inventory F) (n : ℕ) (u : Kit F) : Round F := (((x,A),n),u)
def start (x : Request F) (A : Inventory F) := set x A 0 (vacant F x.2.1)
def input (y : Round F) := y.1.1.1
def list (y : Round F) := y.1.1.2
def line (y : Round F) := (list y).2 y.1.2
def done (y : Round F) := decide ((list y).1 ≤ y.1.2)
def recurse (y : Round F) := (line y).2.1
def feed (y : Round F) (b : Batch F) : Round F :=
  set (input y) (list y) (y.1.2+1) (accept y.2 b)

def directArg (x : Request F) (w : Label F) (a : ℕ) : UnitArg :=
  ((w.1,x.1.2.1,w.2.2.1),shade x.1.1.1,x.1.2.2,a)
def childArg (x : Request F) (w : Label F) (a : ℕ) : Request F :=
  request (M1.slide x.1.1.1 w.1) w.2.2.2 x.1.2.1 x.1.2.2 a false 0
def receiveArg (x : Request F) (w : Label F) (v : Package F) : ChildArg F :=
  (v,shade x.1.1.1,x.1.2.2,w.2.2.1)
def resultArg (x : Request F) (u : Kit F) : Station F :=
  station u.1 x.1.1.1 x.1.1.2 u.2.2 u.2.1 x.2.2.1 x.2.2.2

def init (F : Type) [Field F] [DecidableEq F] : Job F (Request F) (Round F) :=
  ((Partition.plan F).along id (by circuit)).seq
    (Job.step (fun y => start y.1 y.2) (by circuit))

def shift (F : Type) [Field F] [DecidableEq F] : Job F (Round F × Batch F) (Round F) :=
  ((Job.fast _ _ quick_accept).along (fun y => (y.1.2,y.2)) (by circuit)).seq
    (Job.step (fun y => set (input y.1.1) (list y.1.1) (y.1.1.1.2+1) y.2) (by circuit))

def lap (F : Type) [Field F] [DecidableEq F] : Job F (Round F) (Round F) :=
  ((Job.fast _ _ quick_prepare).along (fun r => directArg (input r) (line r) r.2.2.1)
    (by circuit)).seq (shift F)

def spawn (F : Type) [Field F] [DecidableEq F] : Job F (Round F) (Round F × Round F) :=
  (init F).along (fun r => childArg (input r) (line r) r.2.2.1) (by circuit)

def merge (F : Type) [Field F] [DecidableEq F] : Job F (Round F × Package F) (Round F) :=
  ((Job.fast _ _ quick_receive).along
    (fun r => receiveArg (input r.1) (line r.1) r.2) (by circuit)).seq <|
    (Job.step (fun v => (v.1.1,v.2)) (by circuit)).seq (shift F)

def machine (F : Type) [Field F] [DecidableEq F] : Nest.Processor F (Round F) (Package F) :=
  ⟨done,by circuit,recurse,by circuit,lap F,spawn F,
    (Job.step (fun r => resultArg (input r) r.2) (by circuit)).seq (enter F),merge F⟩

end NR15.Root.TF
