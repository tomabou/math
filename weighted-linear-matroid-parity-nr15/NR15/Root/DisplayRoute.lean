import NR15.Root.DisplayMarks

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
  {x y : I} {f : I → F} {h : I → I} {ρ : I → ℕ} {u : Flag.Note I F}
  {L N : Flag.Sequence I F} {A : Wires.Result F} {e : ℕ → Role I F}
  {B C : Gate.Board} {D : Port.Factors F} {z z' : Carrier.Notes F}
  {R V T H J E P : Finset ℕ} {i j k l m n a t b : ℕ} {r g : ℕ → ℕ}
open Carrier
variable {α β : Bool}  {p q Z : ℕ}

variable {Y : Cards F} {s : Stack}
abbrev Lamps := Mem Bool × Mem ℕ × Mem Bool
abbrev Rotor (F : Type) :=
  ((Gate.Board × Cards F) × Lamps) × (ℕ × ℕ × ℕ) × Mem Bool

def rotor (B : Gate.Board) (Y : Cards F) (G : Lamps) (l t n : ℕ) (u : Mem Bool) : Rotor F :=
  (((B,Y),G),(l,t,n),u)

def isOld (x : Rotor F) (i : ℕ) := Gate.existsAt x.1.1.1 i x.2.1.2.1
def used (x : Rotor F) (i : ℕ) := x.2.2 (key x.1.1.2 i)
def arm (x : Rotor F) (i : ℕ) := decide (kind x.1.1.2 i = 2)
def pin (x : Rotor F) (i : ℕ) := Gate.outgoing x.1.1.1 i
def turn (x : Rotor F) (i : ℕ) :=
  isOld x i && used x i && arm x i && x.1.2.1 (pin x i)
def hold (x : Rotor F) (i : ℕ) :=
  (isOld x i && !(used x i)) || turn x i

def headAt (x : Rotor F) (i : ℕ) := x.1.2.2.1 (pin x i)
def changeAt (x : Rotor F) (i : ℕ) : Port.Name := (headAt x i,x.1.2.2.2 (headAt x i))

def nextAt (x : Rotor F) (i : ℕ) : Gate.Place :=
  let w := x.1.1.1.2.2 i
  Gate.place (if turn x i then changeAt x i else w.1.1) w.1.2 w.2.1 w.2.2.1 x.2.1.2.2

def cardAt (x : Rotor F) (i : ℕ) : Card F :=
  let v := x.1.1.2 i
  if turn x i then (v.1,v.2.1,leafStore F (pin x i) (headAt x i)) else v

def emptyPlace := Gate.place (0,false) (0,false) 0 0 0
def change (x : Rotor F) := tab false x.2.1.1 (turn x)
def record (x : Rotor F) := tab (vacant F) x.2.1.1 (cardAt x)

def steer (x : Rotor F) : Gate.Board :=
  Gate.board x.2.1.1 (Gate.sources x.1.1.1) (tab false x.2.1.1 (hold x))
    (tab emptyPlace x.2.1.1 (nextAt x))

def route (x : Rotor F) := (steer x,record x,change x)

theorem quick_route :
    Quick F (fun x : Rotor F => x.2.1.1) route := by
  refine Quick.pair (Quick.pair (Quick.fixed _ (by circuit)) (Quick.pair ?_ ?_))
    (Quick.pair ?_ ?_)
  · exact Index.tabQuick (by circuit) (by circuit)
      (show Fixed F (fun z : Rotor F × ℕ => hold z.1 z.2) by circuit)
  · exact Index.tabQuick (by circuit) (by circuit)
      (show Fixed F (fun z : Rotor F × ℕ => nextAt z.1 z.2) by circuit)
  · exact Index.tabQuick (by circuit) (by circuit)
      (show Fixed F (fun z : Rotor F × ℕ => cardAt z.1 z.2) by circuit)
  · exact Index.tabQuick (by circuit) (by circuit)
      (show Fixed F (fun z : Rotor F × ℕ => turn z.1 z.2) by circuit)

end NR15.Root.Display
