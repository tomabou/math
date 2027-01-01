import WLMI.ThreadBits.DelayAtoms

/-! # Small nonlinear operands for queries, including zero and stale rows -/
noncomputable section
namespace WLMI.ThreadBits.Pending
open WLMI.History WLMI.Height WLMI.Delay WLMI.Gauss
open WLMI.Twin (tree Link Value)
open WLMI.PivotBits WLMI.PivotBits.Near
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {k l n r b : ℕ} {z : Box K r n k l}

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

abbrev handle (C : Machine K) (z : Box K r n k l) :=
  (box C r n k l).repr (K:=ℚ) z

theorem slot_read (C : Machine K) (z : Box K r n k l) (v : Fin k) :
    ((handle C z).snd.fst.read v.val) = (slot C r n).repr (z.items v) := by
  change (Value.array fun u => (slot C r n).repr (K:=ℚ) (z.items u)).read v.val = _
  rw [Value.read,dite_eq_left v.isLt]

theorem get_entry (L : Laws C) (h : Joint C.g (Stored z) b) (i : Fin r) (v : Fin k) :
    C.safe b (tree (Delay.entryL (K:=K) (r:=r) (n:=n)).program)
      (.prod (C.matrix z.A) (.prod (.nat i.val) ((handle C z).snd.fst.read v.val))) := by
  rw [slot_read]
  exact entry C L _ _ _ (fun j e a b' h' => C.bound h (.a v j e a b' h'))

theorem slice (L : Laws C) (h : Joint C.g (Stored z) b) (i : Fin r) :
    C.safe b (tree (Delay.leftSlice (K:=K) (r:=r) (n:=n) (k:=k) (l:=l)).program)
      (.prod (handle C z) (.nat i.val)) := by
  apply C.table; intro v
  apply C.seq
  · exact C.free rfl
  simp only [id_eq]
  threadOut C
  exact get_entry L h i v

theorem table (L : Laws C) (h : Joint C.g (Stored z) b) :
    C.safe b (tree (Delay.leftTable (K:=K) (r:=r) (n:=n) (k:=k) (l:=l)).program)
      (handle C z) := by
  apply C.table; intro i
  apply C.table; intro v
  apply C.seq
  · exact C.free rfl
  simp only [id_eq]
  threadOut C
  exact get_entry L h i v

theorem smallL (h : Joint C.g (Stored z) b) : Table C.g z.L b :=
  (joint_cells _).mp (h.sub (by rintro _ ⟨i,j,rfl⟩; exact .l i j))

theorem smallW (h : Joint C.g (Stored z) b) : Table C.g z.W b :=
  (joint_cells _).mp (h.sub (by rintro _ ⟨i,j,rfl⟩; exact .w i j))

theorem Lquery (L : Laws C) (h : Joint C.g (Stored z) b) (i : Fin r) :
    Runs C b (tree (Delay.leftQuery (K:=K) (r:=r) (n:=n) (k:=k) (l:=l)).program)
      (.prod (handle C z) (.nat i.val)) ((vec C k).repr (z.P.row i)) := by
  refine ⟨?_,C.repr (p:=Delay.leftQuery) (Twin.Proofs.WLMI.Delay.leftQuery C.link) (z,i)⟩
  apply C.seq
  · apply C.pair
    · exact C.free rfl
    apply C.seq
    · apply C.pair
      · apply C.seq
        · exact C.pair (slice L h i) (C.free rfl)
        apply right C _ (smallL h)
        threadOut C
        rfl
      · exact C.free rfl
    apply right C _ (smallW h)
    threadOut C
    rfl
  · exact C.free rfl

theorem Rquery (h : Joint C.g (Stored z) b) (j : Fin n) :
    Runs C b (tree (Delay.rightQuery (K:=K) (r:=r) (n:=n) (k:=k) (l:=l)).program)
      (.prod (handle C z) (.nat j.val)) ((vec C k).repr (z.Q.col j)) := by
  refine ⟨?_,C.repr (p:=Delay.rightQuery) (Twin.Proofs.WLMI.Delay.rightQuery C.link) (z,j)⟩
  apply C.seq
  · apply C.pair
    · exact C.free rfl
    apply C.seq
    · apply C.pair
      · exact C.free rfl
      apply C.seq
      · exact C.free rfl
      apply left C _ (smallW h)
      threadOut C
      rfl
    apply left C _ (smallL h)
    threadOut C
    rfl
  · exact C.free rfl

end WLMI.ThreadBits.Pending
end
