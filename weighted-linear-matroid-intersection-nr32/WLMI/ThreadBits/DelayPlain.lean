import WLMI.ThreadBits.DelayInspect

/-! # Non-arithmetic writes to the delayed tables -/
noncomputable section
namespace WLMI.ThreadBits.Pending
open WLMI.History WLMI.Delay WLMI.Gauss WLMI.Model
open WLMI.Twin (tree)
open WLMI.PivotBits.TraceCheck (plain)
variable {K X Y : Type} [Field K] [DecidableEq K] {C : Machine K}
    {k l n r b : ℕ} {x : V}

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem cast_program {f g : X → Y} {a : ℕ} (h : Build K f a = Build K g a)
    (p : Build K g a) (he : f = g) :
    tree (h.mpr p).program = tree p.program := by
  subst f
  rfl

theorem change_plain : plain (tree (Build.changeCell (K:=K) (X:=X) (n:=n)).program) = true := by
  unfold Build.changeCell Build.limit Build.table
  simp only [tree,plain]
  rw [cast_program]
  · rfl
  · funext x
    simp only [Function.update_apply]

theorem col_plain : plain (tree (putCol (K:=K) (m:=r) (n:=n)).program) = true := by
  unfold putCol Build.limit Gauss.fill Build.table
  simp only [tree,plain]
  rw [cast_program]
  · rfl
  · funext x
    simp only [Matrix.updateCol_apply]

theorem row_plain : plain (tree (putRow (K:=K) (m:=r) (n:=n)).program) = true := by
  unfold putRow Build.limit Gauss.fill Build.table
  simp only [tree,plain]
  rw [cast_program]
  · rfl
  · funext x
    simp only [Matrix.updateRow_apply]

theorem enlarge (C : Machine K) (r n k l : ℕ) :
    C.safe b (tree (Delay.enlargeCode (K:=K) (r:=r) (n:=n) (k:=k) (l:=l)).program) x := by
  apply C.pair (C.free rfl)
  apply C.pair
  · apply C.seq (C.free rfl)
    exact C.free change_plain
  · exact C.free rfl

theorem amend (C : Machine K) (r n k l : ℕ) :
    C.safe b (tree (Delay.amendCode (K:=K) (r:=r) (n:=n) (k:=k) (l:=l)).program) x := by
  apply C.pair (C.free rfl)
  apply C.pair (C.free rfl)
  apply C.pair (C.free rfl)
  apply C.pair
  · apply C.seq (C.free rfl)
    exact C.free col_plain
  · apply C.seq (C.free rfl)
    exact C.free row_plain

end WLMI.ThreadBits.Pending
end
