import Rank2.OnlineMeter.Bits

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineMeter
open Online Online.Ordinal
open Forest Forest.Epoch UniformForest UniformForest.Queue
open UniformDense (Post)
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s t p r v : ℕ} {Y : Memory m p} {S : Lane m p} {e : Departure S} {D : Swing e}


def component (D : UniformForest.Sheet m) (g : Slots.Book m m) (i : Fin m) :=
  match (D.read i).owner with
  | none => 0
  | some r => g.count r

theorem component_of (l : Layout Y) {i : Fin m} {j : Y.nodes}
    (h : Y.forest.set j i = true) :
    component l.physical l.grouped i = count (Y.forest.set j) := by
  rw [component,l.valid.name j _ h]
  have ht := (l.fits (Ref.point (atRoot Y j) j rfl)).card
  rw [Ref.idx_point] at ht
  exact ht

theorem component_ok (l : Layout Y) (i : Fin m) :
    component l.physical l.grouped i ≤ m ∧
      Nat.log 2 (component l.physical l.grouped i) = Y.level i := by
  by_cases h : Y.forest.active i = true
  · have hi := Y.cover.owner_mem i h
    rw [component_of l hi,Memory.at_level hi]
    exact ⟨Charge.count_le _,rfl⟩
  have he : (l.physical.read i).owner = none := by
    rw [← l.valid.live] at h
    exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp (Bool.eq_false_iff.mpr h))
  simp only [component,he,Memory.level,dite_eq_right h,Nat.log_zero_right,Nat.zero_le,and_self]

def share (D : UniformForest.Sheet m) (g : Slots.Book m m) (i : Fin m) : Run ℕ :=
  let s := digits m
  let t := digits (component D g i)
  .step (s.val-t.val) (s.work+t.work+128)

theorem share_ok (l : Layout Y) (i : Fin m) :
    Post (share l.physical l.grouped i) (32*limit (m+1)+128) 0
      (· = Nat.log 2 m - Y.level i) := by
  have h := component_ok l i
  unfold share
  refine ⟨?_,?_,le_rfl⟩
  · simp only [Run.step,(digits_ok _).val,h.2]
  exact Nat.add_le_add_right (Nat.add_le_add
    ((digits_ok _).work.trans (Nat.mul_le_mul_left _ (limit_mono ((show m ≤ m+1 from Nat.le_succ m)))))
    ((digits_ok _).work.trans (Nat.mul_le_mul_left _ (limit_mono (h.1.trans ((show m ≤ m+1 from Nat.le_succ m))))))) _
    |>.trans (by omega)

def remaining (D : UniformForest.Sheet m) (g : Slots.Book m m) : Run ℕ :=
  fold (share D g) m le_rfl

theorem remaining_ok (l : Layout Y) :
    Post (remaining l.physical l.grouped) (m*(32*limit (m+1)+128+16)+8) 0
      (· = ∑ i, (Nat.log 2 m - Y.level i)) :=
  fold_ok _ _ _ (share_ok l)

end Rank2.OnlineMeter

