import NR15.Sparse.Swing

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

def second (w : Refinement F) :=
  rectangle w.1.list.1 w.1.source.1 (fun i j => swing w.1.desk j (w.2 i))

theorem second_eq {w : Refinement F} (u : Closing w.1.desk e B D k σ H) (t : CutList l)
    (a : i < w.1.list.1) (j : Fin (span n)) :
    swing w.1.desk j.val (w.2 i) = w.entry w.all i j.val := by
  let y := fun b : Fin (span n) => w.2 i b.val
  rw [swing_eq u t _ _ y (fun _ => rfl),Refinement.entry]
  symm
  by_cases f : w.1.desk.active j.val = true
  · rw [ite_eq_left f]
    obtain ⟨g,b,m,rfl⟩ := (u.active j).mp f
    rw [u.middle_axis t g m,incl_dot]
    let x := w.job (B.axis g).val
    have t₀ : w.1.desk.item (original n b).val = (B.axis g).val := u.owned g b m
    have s : w.all (B.axis g).val = x.sheet := Refinement.at_cell (u₀:=w) u g
    rw [t₀,s]
    exact Tile.right (x:=x) (u.stored.localData g) m a
      (fun i => y (original n i)) (fun _ => rfl)
  rw [ite_eq_right f,(u.unused (fun g m => f ((u.active _).mpr ⟨g,m⟩)) l).1,dot_axis]

theorem second_post {w : Refinement F} (u : Closing w.1.desk e B D k σ H) (t : CutList l)
    (size : w.1.source.1 = span n) : second w = w.post := by
  refine rectangle_congr ?_
  exact fun _ j a b => second_eq u t a ⟨j,b.trans_eq size⟩


end NR15.Shuttle
