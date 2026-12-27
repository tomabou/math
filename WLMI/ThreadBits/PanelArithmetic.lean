import WLMI.ThreadBits.PanelVectors

/-! # Expanded arithmetic at the pivot site of the pending panel -/
noncomputable section
namespace WLMI.ThreadBits.Panels
open WLMI.History WLMI.Height WLMI.Panel WLMI.Gauss WLMI.Model
open WLMI.PivotBits WLMI.PivotBits.Wide
open WLMI.Twin (tree Value Link)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n d k b : ℕ} {x : V} {B : Pack K n d k}

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem value (h : Joint C.g (Values B) b) (t : Fin k) (i : Fin n) (e : Fin (n+n)) (v : ℕ) :
    Runs C b (tree (Panel.valueCode (K:=K) (n:=n) (d:=d) (k:=k)).program)
      ((step C n d k).repr (B,t,i,e,v)) (C.code (Panel.value B i e)) := by
  refine ⟨?_, C.repr (p:=Panel.valueCode) (Twin.Proofs.WLMI.Panel.valueCode C.link) (B,t,i,e,v)⟩
  apply C.seq _ (C.free rfl)
  apply C.pair
  · apply C.seq _ (C.free rfl)
    apply C.pair (C.free rfl)
    apply C.seq (C.free rfl)
    apply Pending.dot C (v:=B.1.X i) _ (fun j => C.bound h (.inl (.inl (.x i j))))
    threadOut C
    exact read C B.1.X i
  · apply Runs.use (.prod ((Pending.vec C k).repr (Panel.U B i)) ((Pending.vec C k).repr (Panel.V B e)))
    · apply Runs.pair
      · apply runU h i <;> exact Runs.plain rfl (by threadOut C; rfl)
      · apply runV h e <;> exact Runs.plain rfl (by threadOut C; rfl)
    · exact Pending.dot C rfl (fun j => C.bound h (.inl (.inl (.u i j))))

theorem negPlain (d : ℕ) :
    TraceCheck.plain (tree (Panel.negCode (K:=K) (m:=d)).program) = true := by
  unfold Panel.negCode Build.limit Build.table
  simp only [tree,TraceCheck.plain]
  rw [Pending.cast_program]
  · rfl
  · funext x
    simp only [Pi.neg_apply,zero_sub]

theorem pivotCol (h : Joint C.g (Values B) b) (t : Fin k) (i : Fin n) (e : Fin (n+n)) (v : ℕ) :
    Runs C b (tree (Panel.columnCode (K:=K) (n:=n) (d:=d) (k:=k)).program)
      ((step C n d k).repr (B,t,i,e,v)) ((Pending.vec C (d+k)).repr (Panel.column B t e)) := by
  refine ⟨?_, C.repr (p:=Panel.columnCode) (Twin.Proofs.WLMI.Panel.columnCode C.link) (B,t,i,e,v)⟩
  apply C.seq _ (C.free rfl)
  apply C.pair (C.free (TraceCheck.cat (TraceCheck.fork (TraceCheck.cat rfl (negPlain d)) rfl) rfl))
  apply C.seq
  · apply C.pair (C.free rfl)
    apply Runs.check (y:=(Pending.vec C k).repr (Panel.V B e))
    apply runV h e <;> exact Runs.plain rfl (by threadOut C; rfl)
  · apply mix _ (P h)
    threadOut C; rfl

theorem pivotRow (h : Joint C.g (Values B) b) (t : Fin k) (i : Fin n) (e : Fin (n+n)) (v : ℕ) :
    C.safe b (tree (Panel.rowCode (K:=K) (n:=n) (d:=d) (k:=k)).program)
      ((step C n d k).repr (B,t,i,e,v)) := by
  apply C.seq _ (C.free rfl)
  apply C.pair (C.free rfl)
  apply C.seq
  · apply C.pair (C.free rfl)
    apply Runs.check (y:=(Pending.vec C k).repr (Panel.U B i))
    apply runU h i <;> exact Runs.plain rfl (by threadOut C; rfl)
  · apply mix _ (Q h)
    threadOut C; rfl

end WLMI.ThreadBits.Panels
end
