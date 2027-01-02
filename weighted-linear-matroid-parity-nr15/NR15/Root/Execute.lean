import NR15.Root.Processor

/-! A single uniform loop code executes arbitrary valid instructions
of the closure engine. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Engine
open NR53 NR15.Run NR15.Run.Forest Finset World
variable {F X Y Z : Type} [Field F] [DecidableEq F] {P : Probe X}

def after (x : State X) (y : X) (a : Cell) : State X :=
  let w := x.2
  let k := w.order.1
  let l := w.order.2
  ((x.1.1,y),(attach w.1.1 l k,store w.1.2 k a),w.2.1.fold k,todo w,
    Trail.next w.2.1 (goal w))

set_option maxHeartbeats 800000

theorem pay_bend (u : Bill F P) : Bill F (bend P) := by
  apply Bill.uniform
  intro I a b T h
  have q : Budget T := fun i => (h i).1
  choose z d m v w l y using fun i => (h i).2
  have r := ((show Fixed F (ask (X:=X)) by circuit).paid a q).seq
    ((u.paid (a:=fun i => ask (a i)) m).mono v)
  let j := fun x : State X × Reply X => parts x.1.2 x.2.2
  let c := fun i => Cell.combine (focus (a i).2) (loser (a i).2) (z i).2
  have p := ((Paid.input.pair r).thenFixed (show Fixed F j by unfold j; circuit) q).seq
    (Cell.pay_join.paid (b:=c) fun i => ⟨rfl,q i,w i,l i⟩)
  let f := fun x : State X × X × Cell => after x.1 x.2.1 x.2.2
  exact ((Paid.input.pair (r.fst.pair p)).thenFixed
    (show Fixed F f by unfold f; circuit) q).congr (fun i => (y i).symm)

theorem pay_move (u : Bill F P) : Bill F (move P) := by
  unfold move
  exact fork (by circuit) pay_seek (fork (by circuit) pay_retreat
    (fork (by circuit) (pay_bend u) pay_seek))

theorem pay_step (u : Bill F P) : Bill F (step P) := by
  exact (pay_move u).weaken 1 (fun h => ⟨_,h.2,by simp⟩)

def run (P : Probe X) :=
  Stopped (step P) (fun x => test x.2)

theorem pay (u : Bill F P) : Bill F (run P) :=
  (pay_step u).stop (Fixed.right.seq test_fixed) fun h => ⟨h.1,h.2.1⟩

end NR15.Root.DNS.Engine
