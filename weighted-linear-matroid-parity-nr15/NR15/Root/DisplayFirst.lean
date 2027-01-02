import NR15.Root.DisplayPop

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Display
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Hall Pipe
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {ι : I → ℕ} {χ : I → Bool} {W S U : Finset I} {K : Matrix I I F}
  {x y : I} {f : I → F} {h : I → I} {ρ : I → ℕ} 
  {L N : Flag.Sequence I F} {A : Wires.Result F} {e : ℕ → Role I F}
  {B C : Gate.Board} {D : Port.Factors F} {z z' : Carrier.Notes F}
  {R V T H J E P : Finset ℕ} {i j k l m n a t b : ℕ} {r g : ℕ → ℕ}
open Carrier
variable {α β : Bool}  

variable {Y Y' : Cards F} {τ : Gate.Tape} {ends : Bool → I} {mask : Mem Bool}

variable {B' : Gate.Board} {Y₀ : Cards F} {z₀ : Notes F}

variable {s q : Stack} {paint : Mem Bool} {D₁ : List I}

variable {wire : Wires.Flagged F} {owner : Mem ℕ} {control : Mem F} {P₀ : Port.Factors F}
open NR15.Flag.Ordered.TF (emitted)

def width (n : ℕ) (dark : Bool) := n + if dark then 1 else 0
def proxy (a n : ℕ) (dark : Bool) (i : ℕ) := if dark then a+n else i

def firstPlace (a t b m x : ℕ) (dark : Bool) (u : Wires.Flagged F) (i : ℕ) : Gate.Place :=
  let n := Wires.len u.1
  if i < a+n then
    Gate.place (m+i,Wires.palette u.1 (slotIndex a n i))
      (if dark then m+(a+n) else x,false) i (wall t a n i) b
  else Gate.place (m+i,true) (x,true) i (t+n+1) b

def firstCard (a : ℕ) (s : Stack) (dark : Bool) (u : Wires.Flagged F)
    (owner : Mem ℕ) (c : Mem F) (i : ℕ) : Card F :=
  let n := Wires.len u.1
  if i < a+n then
    card 1 a (proxy a n dark i) s (Wires.arms u (slotIndex a n i),owner,c)
  else card 3 a i Stack.zero (blankInk F)

abbrev First (F : Type) := (Gate.Board × Cards F) ×
  ((ℕ × ℕ) × ℕ × ℕ × Bool) × (Stack × Wires.Flagged F) × Mem ℕ × Mem F

def places (u : First F) :=
  firstPlace (Gate.extent u.1.1) u.2.1.1.1 u.2.1.1.2 u.2.1.2.1 u.2.1.2.2.1
    u.2.1.2.2.2 u.2.2.1.2
def book (u : First F) := firstCard (Gate.extent u.1.1)
  u.2.2.1.1 u.2.1.2.2.2 u.2.2.1.2 u.2.2.2.1 u.2.2.2.2
def room (u : First F) := width (Wires.len u.2.2.1.2.1) u.2.1.2.2.2
def first (u : First F) :=
  push u.1.1 u.1.2 (room u) (places u) (book u)

theorem quick_first : Quick F room (first (F:=F)) :=
  quick_push (B:=fun u : First F => u.1.1) (Y:=fun u => u.1.2) (by circuit) (by circuit)
    (by circuit) (a:=places) (y:=book) (by circuit) (by circuit)

end NR15.Root.Display
