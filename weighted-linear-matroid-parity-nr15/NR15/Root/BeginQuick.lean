import NR15.Root.BeginCanvas

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Begin
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {ι : I → ℕ} {χ : I → Bool} {W S U : Finset I} {K : Matrix I I F}
  {x y : I} {h : I → I} {ρ : I → ℕ} {φ : ℕ → I}
  {v : Port.View F} {B : Gate.Board} {D : Port.Factors F} {z : Carrier.Notes F}
  {R : Finset ℕ} {i j k l m n t b : ℕ} {mask : Mem Bool}
open Hall Pipe Display

abbrev Env (F : Type) := Port.View F × ℕ × Port.Factors F
def draw (x : Env F) := canvas x.1 x.2.1 x.2.2
theorem quick_draw : Quick F (fun x : Env F => Port.total x.1) draw := by
  unfold draw canvas Cargo.draw
  refine Quick.pair (Quick.pair (Quick.pair ?_ ?_) (Quick.fixed _ (by circuit)))
    (Quick.fixed _ (by circuit))
  · refine Quick.pair (Quick.fixed _ (by circuit)) (Quick.pair ?_ ?_)
    · exact Index.tabQuick (by circuit) (by circuit)
        (show Fixed F (fun x : Env F × ℕ => decide (Port.kind x.1.1 x.2 = 0)) by circuit)
    exact Index.tabQuick (by circuit) (by circuit)
      (show Fixed F (fun x : Env F × ℕ => item x.1.1 x.1.2.1 x.2) by circuit)
  exact Index.tabQuick (by circuit) (by circuit)
    (show Fixed F (fun x : Env F × ℕ => card F x.2) by circuit)

open Gallery
abbrev Initial (F : Type) := Port.View F × Phase.Pair F × Cargo.Canvas F
def ask (x : Initial F) : Carrier.Args F :=
  ((capacity x.1,Cargo.mass x.2.2),x.2.1.1.2,Cargo.notes x.2.2)

theorem quick_consume : Quick F (fun x : Initial F => capacity x.1 + Cargo.mass x.2.2)
    (fun x => consume x.1 x.2.1 x.2.2) :=
  Carrier.quick_overlay.compose (show Fixed F (ask (F:=F)) by circuit)

end NR15.Root.Board.Begin
