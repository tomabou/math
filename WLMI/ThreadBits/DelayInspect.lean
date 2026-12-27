import WLMI.ThreadBits.DelayQueries

/-! # The actual scalar inversion and the delayed dictionary lookup -/
noncomputable section
namespace WLMI.ThreadBits.Pending
open WLMI.History WLMI.Height WLMI.Delay WLMI.Gauss
open WLMI.Twin (tree Link Value)
open WLMI.PivotBits WLMI.PivotBits.Near
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {k l n r b : ℕ} {z : Box K r n k l} {x : V}

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem lookup (L : Laws C) (h : Joint C.g (Stored z) b) (i : Fin r) (e : Fin n) :
    Runs C b (tree (Delay.inspect (K:=K) (r:=r) (n:=n) (k:=k) (l:=l)).program)
      (.prod (handle C z) (.prod (.nat i.val) (.nat e.val))) (C.code (z.out i e)) := by
  refine ⟨?_,C.repr (p:=Delay.inspect) (Twin.Proofs.WLMI.Delay.inspect C.link) (z,i,e)⟩
  apply C.seq
  · apply C.pair
    · exact C.free rfl
    apply C.seq
    · apply C.pair
      · apply C.seq
        · exact C.free rfl
        threadOut C
        exact (Lquery L h i).check
      · exact C.free rfl
    apply dot C (v:=z.P.row i) _ (fun j => C.bound h (.p i j))
    erw [C.out_pair]
    change C.out (.seq _ _) _ = _
    rw [C.out_seq]
    threadOut C
    exact (Lquery L h i).value
  · exact C.free rfl

theorem coeff (h : C.small b x) :
    C.safe b (tree (Delay.coeffCode (K:=K)).program) x := by
  apply C.seq
  · apply C.pair
    · exact C.free rfl
    · apply C.inv
      · rfl
      · erw [C.out_copy]; exact h
  · exact C.free rfl

theorem diag (h : C.small b x) :
    C.safe b (tree (Delay.diagCode (K:=K)).program) x := by
  apply C.branch
  · exact C.free rfl
  · exact C.free rfl
  apply C.inv
  · rfl
  · erw [C.out_copy]; exact h

theorem scaleQ (h : Joint C.g (Stored z) b) (e : Fin n)
    (hx : x.fst = (vec C k).repr (z.Q.col e)) :
    C.safe b (tree (Delay.alphaCode (K:=K) (k:=k)).program) x := by
  apply C.table; intro v
  apply C.seq
  · apply C.pair
    · apply C.times_right
      · exact C.free rfl
      · exact C.free rfl
      · threadOut C
        change C.small b (x.fst.read v.val)
        rw [hx]
        exact read C (v:=z.Q.col e) (fun j => C.bound h (.q j e)) v
    · exact C.free rfl
  · exact C.free rfl

end WLMI.ThreadBits.Pending
end
