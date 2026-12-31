import Rank2.OnlineLocal.Slots
import Rank2.OnlineLocal.Range
import Rank2.OnlineLocal.Compose
import Rank2.Internal.SeatApply

/-! Sorting the incoming slots by the same comparisons as the
source. Every insertion into a nonempty list pays at least once.
That bound pays for a traversal of the sparse input set. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Assign
open Online Local Local.Layout.Seat Large
variable {m q : ℕ} {W : Wire} {K : Type} [Field K] [DecidableEq K]

theorem place_shape (h : K → ℕ) (x : W K) (i : Fin m) (l : List (Fin m)) :
    ∃ t w b, Online.Trace (place (W:=W) i l) h x x t w b ∧
      t.length = l.length+1 ∧ (0 < l.length → 0 < w) := by
  induction l with
  | nil => exact ⟨_,_,_,Online.Trace.ret x [i] h,rfl,by simp⟩
  | cons j l ih =>
    obtain ⟨t,w,b,ht,hu,_⟩ := ih
    let check : Code W Flag := .le (.number i.val) (.number j.val)
    have ha := Online.Trace.ret x (i::j::l) h
    have hb : Online.Trace ((place i l).map (List.cons j)) h x x (j::t)
        (w+0) (max b 0) := ht.bind (Online.Trace.ret _ _ _)
    rw [place]
    by_cases he : (check.run h x).val = true
    · refine ⟨i::j::l,(check.run h x).work+(1+0),max (check.run h x).peak 0,?_,rfl,
        fun _ => by omega⟩
      exact Online.Trace.test (r:=check) (by rw [ite_eq_left he];exact ha)
    refine ⟨j::t,(check.run h x).work+(1+(w+0)),max (check.run h x).peak (max b 0),
      ?_,by simp [hu],fun _ => by omega⟩
    exact Online.Trace.test (r:=check) (by rw [ite_eq_right he];exact hb)

theorem order_shape (h : K → ℕ) (x : W K) (l : List (Fin m)) :
    ∃ t w b, Online.Trace (order (W:=W) l) h x x t w b ∧
      t.length = l.length ∧ l.length ≤ w+1 := by
  induction l with
  | nil => exact ⟨_,_,_,Online.Trace.ret x [] h,rfl,by simp⟩
  | cons i l ih =>
    obtain ⟨t,w,b,ht,hu,hw⟩ := ih
    obtain ⟨r,v,a,hr,hi,hv⟩ := place_shape h x i t
    rw [order]
    refine ⟨r,w+v,max b a,ht.bind hr,by simp [hi,hu],?_⟩
    rw [List.length_cons]
    omega

theorem order_paid (W : Wire) (l : List (Fin m)) :
    EF'.Pays (order (W:=W) l) (l.length-1) := by
  intro K _ _ h x
  obtain ⟨t,w,b,ht,_,hw⟩ := order_shape h x l
  rw [ht.finish];dsimp;omega

def putFirst (W : Wire) (i : Fin m) :
    (l : List (Fin m)) → EF (place (W:=W) i l) 64 1
  | [] => EF.ret [i]
  | j::l =>
    let h : EC (Code.le (.number i.val) (.number j.val) : Code W Flag) 64 0 :=
      .le (.number _) (.number _)
    (EF'.test (view:=id) h (fun _ => EF.ret (i::j::l)) (fun _ =>
      (putFirst W i l).map (f:=List.cons j) (List.cons j) (fun _ => rfl))).pad

def arrange (W : Wire) : (l : List (Fin m)) → EF (order (W:=W) l) 64 (2*l.length+1)
  | [] => EF.ret []
  | i::l =>
    ((arrange W l).bind (out:=id) (f:=place i) (putFirst W i)).pad
      (by simp [Nat.mul_succ])

def sorted (W : Wire) (s : Bag (Fin m)) :
    EF (order (W:=W) (Online.ordered s.view)) (2*price m+128) (price m+24) := by
  let e := EF'.charge s.list s.list_cost (arrange W s.list.val)
  have hs : s.list.val.length = s.count := by rw [s.list_val,length_ordered,s.card]
  let f := e.transfer (d:=2*price m+128) (b:=price m+24) (order_paid _ _)
    (by omega) (by
      rw [hs,show Address.span (Fin m) = m from rfl]
      have ht := Nat.mul_le_mul_left (price m) (show s.count ≤ (s.count-1)+1 by omega)
      rw [Nat.mul_succ] at ht
      rw [show 2*price m+128-64=price m+price m+64 by omega,Nat.add_mul,Nat.add_mul]
      omega)
  exact f.relabel (by rw [s.list_val])

end Rank2.OnlineLocal.Assign
