import NR15.Sparse.Swing
import NR15.Sparse.Budget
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

variable {ds : X → Desk F} {idx : X → ℕ} {f : X × ℕ → F}
theorem pay_swing (p : Fixed F ds) (q : Fixed F idx) (z : Fixed F f)
    (a : I → X) (ht : Budget T)
    (l : ∀ i, (count (ds (a i)) (idx (a i)):ℝ) ≤ T i) :
    Paid F a (fun i => swing (ds (a i)) (idx (a i)) (fun j => f (a i,j))) T := by
  have y : Fixed F (fun x => region (ds x) (idx x)) :=
    (Desk.fixed_leaf p (Desk.fixed_item p q)).fst.fst
  have c : Fixed F (fun x => count (ds x) (idx x)) :=
    (Desk.fixed_active p q).branch y.snd.fst.fst (.num 0)
  let w := Fixed.var (F:=F) (X:=X × ℕ)
  have b := w.fst.seq y
  have u := b.snd.fst.snd.get w.snd
  have j := w.fst.seq q
  have h : Fixed F (fun x : X × ℕ => delta (region (ds x.1) (idx x.1)) (idx x.1) x.2) :=
    ((b.snd.snd.get u).get j).sub
      (Fixed.by_test (u.eq j) (.lit 1) (.lit 0))
  have d := fields c (((w.fst.pair u).seq z).mul h) a ht l
  have e := (Fixed.var.pair q).seq z
  exact ((e.paid a ht).pair d).thenFixed (Fixed.left.add Fixed.right) ht


end NR15.Shuttle
