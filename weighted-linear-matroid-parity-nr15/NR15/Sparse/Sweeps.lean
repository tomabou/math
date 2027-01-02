import NR15.Sparse.Swing
import NR15.Sparse.Second
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shuttle

open NR53 Matrix Finset Module NR53.Wedge NR53.Skew Spin Spin.Deferred
open NR53.Branched Spin.Deferred.Ledger Wedge.Recover
open Spin.Deferred.Circuit
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y : Type}
  {m n r k j o i h : ℕ} {T U : I → ℝ} {a : I → X}
  {V : Type} [Fintype V] [DecidableEq V] {g : V} {B : Base V n} {D : V → Act F n}
  {e : Fin m ↪ Fin n} {H : Form F (Fin m → F)} {σ : Fin m → Bool}
  {l : List V} {d : Desk F} {b : Flip.Board F} {x : Flank F}

def first (x : Flank F) := rectangle x.list.1 x.source.1
  (fun i j => swing x.desk (x.list.2 i) (fun k => Flip.cell x.source k j))

theorem first_eq {M : Form F (Fin (span n) → F)}
    (h : Plated x (span n) (stageColor x.desk.screen B D) M)
    (u : Closing x.desk e B D k σ H) (t : CutList l) (a : i < x.list.1)
    (j : Fin (span n)) :
    first x i j.val = x.left i j.val := by
  let y : Fin (span n) := ⟨x.list.2 i,(h.rows.valid i a).1⟩
  rw [left_eq (y₁:=y) h u t a rfl,first,rectangle_in _ a (j.isLt.trans_eq h.repr.size.symm)]
  refine (swing_eq u t y _ (fun i => physical M i j) (fun i => h.repr.read i j)).trans ?_
  exact dotProduct_comm _ _

theorem pair_sweeps {M : Form F (Fin (span n) → F)}
    (h : Plated x (span n) (stageColor x.desk.screen B D) M)
    (u : Closing x.desk e B D k σ H) (t : CutList l) :
    second (x,first x) = x.ready.post := by
  refine rectangle_congr ?_
  intro i j a b
  let v : Fin (span n) := ⟨j,b.trans_eq h.repr.size⟩
  have w := second_eq (w:=x.ready) u t a v
  exact (swing_eq u t v (first x i) (fun k => x.left i k.val) (first_eq h u t a)).trans
    ((swing_eq u t v (x.left i) (fun k => x.left i k.val) (fun _ => rfl)).symm.trans w)


end NR15.Shuttle
