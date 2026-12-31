import Rank2.OnlinePile.Propose
import Rank2.OnlinePile.Accessor
import Rank2.Forest.Simultaneous

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePile
open Online Online.Ordinal
open Forest Forest.Circuit OnlineAssets OnlinePack UniformForest.Travel
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s u v t p r : ℕ} {E : Engine d m (Channel p)} {Z : Code A (Point d)}
variable {D : Depot A m (Channel p) Unit} {x : UniformForest.Road m} {V : Support m}

open Circuit.Job Forest.Retry

theorem pile_volume (hn : 0 < n) (l : List (Work A m p)) (q : DeskAt l) :
    AtLeast (pile E Z n l q) (volume l) := by
  cases n with
  | zero => omega
  | succ n =>
    cases l with
    | nil => exact AtLeast.none _
    | cons j l =>
      rw [pile]
      exact AtLeast.weaken Station.fold_cost (Nat.le_add_left ..)

theorem launch_cost (hn : 0 < n) (jobs : List (Work A m p)) (l : Rules m p) :
    AtLeast (launch E n u Z D l jobs) (m+u+volume jobs) := by
  unfold launch Desk.fold
  refine AtLeast.weaken (AtLeast.keep (AtLeast.none _) (AtLeast.keep
    (AtLeast.pair (AtLeast.none _) (pile_volume hn _ _)) blend_cost)) ?_
  rw [volume_copy];omega

theorem cut_bound {α : Type} (n : ℕ) (l : List α) :
    (cut n l).work ≤ 16*n+8 := by
  induction n generalizing l with
  | zero => exact le_rfl
  | succ n ih =>
    cases l with
    | nil => simp only [cut,Parcel.step];omega
    | cons i l =>
      simp only [cut,Parcel.step]
      have := ih l
      omega

def trim {α : Type} (n : ℕ) (l r : List α) : Parcel (List α) :=
  let x := cut n l
  let y := cut n r
  let t := paste y.val.1 x.val.1
  ⟨t.val,x.work+y.work+t.work+24⟩

theorem trim_ok (u : ℕ) (l r : Rules m p) :
    (trim u l r).val = locked u l r ∧
    (trim u l r).work ≤ 64*(u+1) ∧ (locked u l r).length ≤ 2*u := by
  simp only [trim,(paste_ok _ _).1,(paste_ok _ _).2,(cut_ok u l).1,(cut_ok u r).1,locked,
    List.length_take,List.length_append,true_and]
  have := cut_bound u l
  have := cut_bound u r
  omega

end Rank2.OnlinePile

