import NR15.Root.DisplayLabels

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

open Ledger
variable {Y : Cards F}
def leafStore (F : Type) [Field F] (i j : ℕ) : Ink F :=
  ((1,fun _ => i),fun _ => j,store (fun _ => 0) i 1)

theorem leaf_eq : leafStore F i j = Ledger.leaf F i j := by
  unfold leafStore Ledger.leaf
  congr 2

def blankInk (F : Type) [Field F] : Ink F := (Stack.zero,fun _ => 0,fun _ => 0)
def vacant (F : Type) [Field F] : Card F := card 0 0 0 Stack.zero (blankInk F)

def home (m : ℕ) (B : Gate.Board) (Y : Cards F) : Board.Turn.House F :=
  (tab (blankInk F) (Gate.extent B) (inkAt Y),
    tab false (Gate.extent B) (fun i => decide (kind Y i < 3)),
    tab false (Gate.extent B) (fun i => decide (Gate.outgoing B i < m)),
    tab 0 (Gate.extent B) (Gate.outgoing B),
    tab 0 (Gate.extent B) (reprAt Y))

abbrev HouseArg (F : Type) := ℕ × Gate.Board × Cards F

theorem quick_home :
    Quick F (fun x : HouseArg F => Gate.extent x.2.1) (fun x => home x.1 x.2.1 x.2.2) := by
  refine Quick.pair ?_ (Quick.pair ?_ (Quick.pair ?_ (Quick.pair ?_ ?_)))
  · exact Index.tabQuick (by circuit) (by circuit)
      (show Fixed F (fun x : HouseArg F × ℕ => inkAt x.1.2.2 x.2) by circuit)
  · exact Index.tabQuick (by circuit) (by circuit)
      (show Fixed F (fun x : HouseArg F × ℕ => decide (kind x.1.2.2 x.2 < 3)) by circuit)
  · exact Index.tabQuick (by circuit) (by circuit)
      (show Fixed F (fun x : HouseArg F × ℕ => decide (Gate.outgoing x.1.2.1 x.2 < x.1.1)) by circuit)
  · exact Index.tabQuick (by circuit) (by circuit)
      (show Fixed F (fun x : HouseArg F × ℕ => Gate.outgoing x.1.2.1 x.2) by circuit)
  · exact Index.tabQuick (by circuit) (by circuit)
      (show Fixed F (fun x : HouseArg F × ℕ => reprAt x.1.2.2 x.2) by circuit)

end NR15.Root.Display
