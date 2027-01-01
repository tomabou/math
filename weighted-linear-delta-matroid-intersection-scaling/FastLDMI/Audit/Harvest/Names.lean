import FastLDMI.Audit.Harvest.Array
import FastLDMI.Canopy.Names

namespace FastLDMI.Audit.HarvestTrace
open LDMI Sum Harvest Arbor Unroll Redo Numeric Numeric.Entry
noncomputable section

variable {V W : Type} {m k : ℕ}

def indices (z : k+2 ≤ m) : Replay (Harvest.Code.indices z) := by
  unfold Harvest.Code.indices
  exact link (verified (P:=fun t => t = k+1) (plus k 1) fun e h =>
    retag (⟨e,by omega⟩ : Fin m)) fun l =>
    link (retag (⟨k,by omega⟩ : Fin m)) fun r =>
    link (tab (Redo.slots k) fun i => retag (⟨i.val,by omega⟩ : Fin m)) fun u =>
    link (tab (Redo.slots m) fun j => restrict k j.val) fun t =>
    link (pair u t) fun p =>
    link (pair l r) fun q =>
    pair q p

/-- Retyping of the two paid pairs as a slot header. The canonical
specification `Slot.ofBound` occurs in proofs of equalities only. -/
def numbering (z : k+2 ≤ m) : Replay (Harvest.Code.numbering z) := by
  unfold Harvest.Code.numbering
  let d := Slot.ofBound z
  exact verified (indices z) fun t eq =>
    verified (first t) fun x hx =>
    verified (second t) fun y hy =>
      reference (⟨x.1,x.2,y.1,y.2,by rw [hx,hy]; exact d.first,by rw [hx,hy]; exact d.last,
        by rw [hx]; exact d.apart,by rw [hy]; exact d.lookup⟩ : Slot (Fin m) k)

def resolve (d : Slot W k) (q : V → ℤ) (i : V) (a : Fin (k+1)) :
    Replay (Harvest.Code.resolve d q i a) :=
  link (restrict k a.val) fun r =>
  option r (fun _ =>
    link (read q i) fun x =>
    link (parity x) fun b =>
    test b (fun _ => reference d.odd) (fun _ => reference d.even))
    (fun j => link (reference d.key) fun u => read u j)

end
end FastLDMI.Audit.HarvestTrace
