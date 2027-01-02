import NR15.Pursuit.Walk

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Descent

open NR53 NR53.Front NR53.Phys NR53.Repair NR15.Slope NR15.Meter NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n H N k d t R i₀ j₀ l b : ℕ}
  {i j r : Fin n} {x : Source F n} {S E U V : Set (Fin n)}
  {a a₀ a₁ a₂ : Bank.Old F n} {y y₀ y₁ : Panel F} {m f : Mem Bool}
  {p : Mouth.Scale} {book book' : Mem Bank.Page}
  {ι : Type*} {T : ι → ℝ}
open NR15.Pursuit
variable {v v' : Pursuit.Job F} {A : Mem Chain.Strip}

abbrev SetUp := (Mouth.Scale × Mem Bool) × ℕ
abbrev Ask (F : Type) := SetUp × Panel F
abbrev Call (F : Type) := Ask F × ℕ
abbrev Receipt (F : Type) := Panel F × Chain.Strip

def ask (x : Source F n) (m : Mem Bool) (y : Panel F) : Ask F := (((x.scale,m),x.cap),y)
def scanAt (w : Ask F) := Slope.scan w.1.1.1 w.1.1.2 (fun _ => true) 0 w.2.1
def choose (w : Ask F) := locate (scanAt w)
def size (w : Ask F) := w.2.1.dims.1

def first (c : Call F) : Slope.Move F := (c.1.2,c.2-1,c.1.1.2)
def length (c : Call F) := tally (scanAt c.1) (c.1.2.1.pin (c.2-1))

def empty : Mem Bank.Page := fun _ => ((fun _ => false),0,(fun _ => 0),fun _ => 0)
def load (c : Call F) : Pursuit.Job F :=
  (((c.1.1.1,(Slope.head (first c)).1,length c),c.1.1.2),c.1.2,(0,empty),c.2)

def scale (p : Mouth.Scale) (s : ℕ) : Mouth.Scale := (p.1,p.2.1,(s+1)/2)
def target (v : Pursuit.Job F) (p : ℕ) : Chain.Strip :=
  Chain.strip (scale v.1.1.1.1 v.1.1.2.2) v.1.2 v.2.2.1.2 0 v.2.2.1.1 p
def take (c : Call F) (v : Pursuit.Job F) : Receipt F :=
  (v.2.1,target v (c.1.2.2.1 (c.2-1)))

def send : Row (Call F) (Receipt F) := fun c r t =>
  (size c.1:ℝ)+1 ≤ t ∧ ∃ v, series (load c) v t ∧ r = take c v


end NR15.Descent
