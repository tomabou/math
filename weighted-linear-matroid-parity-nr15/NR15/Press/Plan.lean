import NR15.Press.Output

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Press

open NR53 NR53.Branched NR53.Branched.Restart NR53.Branched.Refill NR53.Front NR53.Phys
open NR53.Ordinary NR53.Phys.Reader NR53.Postorder.Split NR53.Postorder.Split.Pages
open NR53.Postorder.Split.Pages.Compressed NR53.Phase NR53.Wedge NR53.Branched.Rescan.Period
open scoped Classical symmDiff
open Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {n m r p h k b i j d l c D : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {w : Fin p → ℤ} {L : Prices r h}
  {a : Layout p S n} {v : Addr} {e u : Ordinary.Answer}
  {z : Depot F} {x : Tableau F} {d₀ : Packing.IndexStack F} {y : Branched.Sheet F}

structure Setup (δ : ℝ) (y : Branched.Sheet F) (m k n b D : ℕ) : Prop where
  room : Room δ m k n
  allowance : 14*y.1.1.1.1.1.2 + 5 ≤ m*m
  size : y.1.1.1.1.1.1 + m*m + y.2.1.1.1 + y.2.1.1.2.1 + 4 ≤ n
  span : 0 < y.1.1.1.1.1.1
  actual : m + moves y ≤ k
  records : tickets y.1 ≤ n
  piles : logFactor (ceiling y) ≤ 8*logFactor n
  tall : Stature (operand y).2.width (Bands.colors (operand y).2.width (operand y).1)
      b D (operand y).2.1
  level : 4*b+5+D ≤ m

theorem plan (g : Setup δ y m k n b D) (Z : List (Fin (operand y).2.width))
    (w : OpenInput (operand y).1 (operand y).2 Z)
    (e₀ : #(Bands.rowSet (operand y).2.width (operand y).1) = y.1.1.1.1.1.2)
    (p₀ : Z.length ≤ 2*y.1.1.1.1.1.2)
    (c : (operand y).2.width = y.1.1.1.1.1.1) (u₀ : (operand y).2.count ≤ tickets y.1) :
    Canvas.Allowance (operand y) Z.length n m (4*b+5+D) (ceiling y) := by
  have a := g.allowance
  have z := g.size
  refine ⟨LocalPath.shallow w g.tall,?_,?_,g.level,by omega,u₀.trans g.records,g.piles⟩
  · unfold Canvas.slots Canvas.runs;omega
  · unfold Canvas.runs;omega


end NR15.Press
