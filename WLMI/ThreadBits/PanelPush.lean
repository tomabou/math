import WLMI.ThreadBits.PanelArithmetic

/-! # Point writes at an arbitrary (possibly singular) pivot -/
noncomputable section
namespace WLMI.ThreadBits.Panels
open WLMI.History WLMI.Height WLMI.Panel WLMI.Gauss WLMI.Model
open WLMI.PivotBits WLMI.PivotBits.Wide
open WLMI.PivotBits.TraceCheck (plain cat fork)
open WLMI.Twin (tree Value Link)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n d k b : ℕ} {x : V} {B : Pack K n d k}

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem push (h : Joint C.g (Values B) b) (t : Fin k) (i : Fin n) (e : Fin (n+n)) (v : ℕ) :
    C.safe (fee C.g k b) (tree (Panel.pushCode (K:=K) (n:=n) (d:=d) (k:=k)).program)
      ((step C n d k).repr (B,t,i,e,v)) := by
  have hm := Nat.le_add_right b ((k+2)*(b+C.g.loss+1))
  apply C.pair (C.free rfl)
  apply C.pair (C.free (cat rfl Pending.change_plain))
  apply C.pair (C.free (cat rfl Pending.change_plain))
  apply C.pair
  · apply C.seq _ (C.free Pending.change_plain)
    apply C.pair (C.free rfl)
    apply C.pair (C.free rfl)
    apply C.seq
    · exact C.mono ((value h t i e v).pair (pivotCol h t i e v)).check hm
    · erw [C.out_pair,(value h t i e v).value,(pivotCol h t i e v).value]
      exact divide (C.bound (h.mono hm) (.inr ⟨i,e,rfl⟩))
        (fun j => C.bound (column h t e) ⟨j,rfl⟩)
  · apply C.seq _ (C.free Pending.change_plain)
    apply C.pair (C.free rfl)
    apply C.pair (C.free rfl)
    exact C.mono (pivotRow h t i e v) hm

end WLMI.ThreadBits.Panels
end
