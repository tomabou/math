import WLMI.ThreadBits.DelayStep
import WLMI.PivotBits.ObserveNear

/-! # Every reached dictionary admits a bounded update, including singular pivots -/
noncomputable section
namespace WLMI.ThreadBits.Pending
open WLMI.History WLMI.Height WLMI.Delay WLMI.Gauss
open WLMI.Twin (tree Link Value)
open WLMI.PivotBits WLMI.PivotBits.Near
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {k l n r b t u a j : ℕ} {z : Store K r n k l} {A D : Mat K r n}

theorem simulated (h : Active z A) (ht : Trace D A) (xs : List (Fin r × Fin n)) :
    Active (simulate z xs) (simulate z xs).1.out ∧ Trace D (simulate z xs).1.out := by
  induction xs generalizing z A with
  | nil =>
    change Active z z.1.out ∧ Trace D z.1.out
    rw [Box.out,h.left]; exact ⟨h,ht⟩
  | cons p xs ih =>
    exact ih (h.next p.1 p.2) (ht.total p.1 p.2)

structure Valid (C : Machine K) (z : Store K r n k l) (a b : ℕ) : Prop where
  joint : Joint C.g (Stored z.1) b
  output : Table C.g z.1.out a
  active : Active z z.1.out

def cellsFee (C : Machine K) (r a t : ℕ) := a+t * Near.rate C.g (budget C.g r a)

theorem valid (hk : 0 < k) (hl : 0 < l) (ha : Table C.g A a)
    (h : Advance (Delay.start hk hl A) z t) :
    Valid C z (budget C.g r a) (cellsFee C r a t) := by
  have hg := h.height hk hl ha
  obtain ⟨xs,_,rfl⟩ := h
  obtain ⟨hv,ht⟩ := simulated (start_active hk hl A) .start xs
  have hp := ht.bound ha
  rw [Fintype.card_fin] at hp
  exact ⟨hg,hp,hv⟩

def historyFee (C : Machine K) (F : MM.Shapes) (r a t : ℕ) :=
  updateFee C F r (budget C.g r a) (cellsFee C r a t)

theorem Valid.update (L : Laws C) (F : MM.Shapes) (hr : 0 < r) (hn : r ≤ n)
    {z : Dict K r n} (h : Valid C z a b) (i : Fin r) (e : Fin n) :
    C.safe (updateFee C F r a b) (tree (Delay.updateCode (K:=K) F hr hn).program)
      (.prod ((store C r n (MM.outer r) (MM.inner r)).repr z) (.prod (.nat i.val) (.nat e.val))) :=
  Pending.update L F hr hn h.joint h.output h.active i e

end WLMI.ThreadBits.Pending
end
