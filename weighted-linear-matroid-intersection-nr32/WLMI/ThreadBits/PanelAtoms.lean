import WLMI.ThreadBits.PanelCells

/-! # One-sided dot, mixture and division operations in the pending panel -/
noncomputable section
namespace WLMI.ThreadBits.Panels
open WLMI.History WLMI.Height WLMI.Panel WLMI.Gauss
open WLMI.PivotBits WLMI.PivotBits.Wide
open WLMI.Twin (tree Value Link)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n d k b m : ℕ} {x : V} {B : Pack K n d k}

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem read (C : Machine K) (A : Tab K k m) (i : Fin k) :
    (C.matrix A).read i.val = (Pending.vec C m).repr (A i) := by
  change (Value.array fun i => (Pending.vec C m).repr (A i)).read i.val = _
  rw [Value.read,dite_eq_left i.isLt]

theorem dots {A : Tab K k m} (hx : x.fst = C.matrix A) (ha : Table C.g (Matrix.of A) b) :
    C.safe b (tree (Panel.dotsCode (K:=K) (k:=k) (m:=m)).program) x := by
  apply C.table
  intro t
  apply C.seq (C.free rfl)
  apply Pending.dot_right (v:=A t) _ (fun i => C.entry ha t i)
  threadOut C
  change x.fst.read t.val = _
  rw [hx,read]

theorem mix {A : Tab K k m} (hx : x.fst = C.matrix A) (ha : Table C.g (Matrix.of A) b) :
    C.safe b (tree (Panel.mixCode (K:=K) (k:=k) (m:=m)).program) x := by
  apply C.table; intro i
  apply C.sigma; intro t
  apply C.times_right (C.free rfl) (C.free rfl)
  threadOut C
  change C.small _ ((x.fst.read t.val).read i.val)
  rw [hx]
  exact C.cells (X:=A) ha t i

theorem divide {y : K} {v : Delay.Vec K m}
    (hy : C.small b (C.code y)) (hv : ∀ i, C.small b (C.code (v i))) :
    C.safe b (tree (Panel.divCode (K:=K) (m:=m)).program)
      (.prod (C.code y) ((Pending.vec C m).repr v)) := by
  apply C.table; intro i
  refine C.times_right ?_ (C.free rfl) ?_
  · apply C.seq (C.free rfl)
    apply C.invert
    threadOut C; exact hy
  · threadOut C
    exact Pending.read C hv i

end WLMI.ThreadBits.Panels
end
