import Rank2.OnlineLocal.DeltaFill

/-! Specialize the generated loop to the two kinds of column.
The column expressions are proof indices, never passed to an iterator
as data. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.DeltaRun
open Online Local Local.Delta Local.Lens
variable {m d : ℕ}

def singleOff (e : Tagger d (2*m)) (u : Records m) (i : Line m) :
    EC (Block.one e.labels.spec (onCols u.spec ∅) i)
        (2048+toll m) (2+Block.rate m+32) :=
  Block.body e (inactiveCol u) (by omega) i

def multiOff (e : Tagger d (2*m)) (u : Records m) (l : List (Line m)) :
    EC (script e.labels.spec (onCols u.spec ∅) l)
        (2048+toll m+(2+Block.rate m+33)) 1 := by
  let f := EC.loop (singleOff e u) l
  let g := f.transfer (b:=1) (d:=2048+toll m+(2+Block.rate m+33))
    (EC.Pays.loop (Block.one_floor e.labels.spec) l) (by omega)
    (by rw [Nat.add_sub_cancel_left,Nat.mul_comm])
  exact g.relabel (by rw [script,Block.loop_eq])

def singleOn (e : Tagger d (2*m)) (u : Records m) (i : Line m) :
    EC (Block.one e.labels.spec (onCols u.spec Finset.univ) i)
        (2048+toll m) (2+Block.rate m+32) :=
  Block.body e (activeCol u) (by omega) i

def multiOn (e : Tagger d (2*m)) (u : Records m) (l : List (Line m)) :
    EC (script e.labels.spec (onCols u.spec Finset.univ) l)
        (2048+toll m+(2+Block.rate m+33)) 1 := by
  let f := EC.loop (singleOn e u) l
  let g := f.transfer (b:=1) (d:=2048+toll m+(2+Block.rate m+33))
    (EC.Pays.loop (Block.one_floor e.labels.spec) l) (by omega)
    (by rw [Nat.add_sub_cancel_left,Nat.mul_comm])
  exact g.relabel (by rw [script,Block.loop_eq])

end Rank2.OnlineLocal.DeltaRun
