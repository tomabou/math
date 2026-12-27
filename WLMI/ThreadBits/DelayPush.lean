import WLMI.ThreadBits.DelayPlain

/-! # All nonlinear operands before the checkpoint test -/
noncomputable section
namespace WLMI.ThreadBits.Pending
open WLMI.History WLMI.Height WLMI.Delay WLMI.Gauss
open WLMI.Twin (tree Link Value)
open WLMI.PivotBits WLMI.PivotBits.Near
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {k l n r b : ℕ} {z : Box K r n k l} {x : V}

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def arg (C : Machine K) (z : Box K r n k l) (u : Fin k) (v : Fin l) (i : Fin r) (e : Fin n) : V :=
  .prod (handle C z) (.prod (.nat u.val) (.prod (.nat v.val) (.prod (.nat i.val) (.nat e.val))))

theorem write (L : Laws C) (h : Joint C.g (Stored z) b)
    (u : Fin k) (v : Fin l) (i : Fin r) (e : Fin n) (hx : C.small b x) :
    C.safe b (tree (Delay.writeCode (K:=K) (r:=r) (n:=n) (k:=k) (l:=l)).program)
      (.prod (arg C z u v i e) x) := by
  apply C.seq
  · apply C.pair
    · apply C.seq
      · apply C.pair (C.free rfl)
        apply C.pair (C.free rfl)
        apply C.pair (C.free rfl)
        apply C.pair (C.free rfl)
        apply C.pair
        · apply C.seq (C.free rfl)
          erw [C.out_snd]
          exact coeff hx
        · apply C.seq (C.free rfl)
          erw [C.out_snd]
          exact diag hx
      · exact enlarge C _ _ _ _
    · apply C.pair (C.free rfl)
      apply C.pair
      · apply C.seq
        · apply C.pair
          · apply C.seq (C.free rfl)
            threadOut C
            exact (Rquery h e).check
          · apply C.pair (C.free rfl)
            apply C.seq (C.free rfl)
            erw [C.out_snd]
            exact coeff hx
        apply scaleQ h e
        erw [C.out_pair]
        change C.out (.seq _ _) _ = _
        rw [C.out_seq]
        threadOut C
        exact (Rquery h e).value
      · apply C.seq
        · apply C.pair
          · apply C.seq (C.free rfl)
            threadOut C
            exact (Lquery L h i).check
          · exact C.free rfl
        · exact C.free rfl
  · exact amend C _ _ _ _

theorem push (L : Laws C) (h : Joint C.g (Stored z) b) (ho : Table C.g z.out b)
    (u : Fin k) (v : Fin l) (i : Fin r) (e : Fin n) :
    C.safe b (tree (Delay.pushCode (K:=K) (r:=r) (n:=n) (k:=k) (l:=l)).program)
      (arg C z u v i e) := by
  apply C.seq
  · apply C.pair (C.free rfl)
    apply C.seq (C.free rfl)
    threadOut C
    exact (lookup L h i e).check
  erw [C.out_pair,C.out_copy,C.out_seq]
  threadOut C
  change C.safe b _ (.prod (arg C z u v i e)
    (C.out (tree (Delay.inspect (K:=K) (r:=r) (n:=n) (k:=k) (l:=l)).program)
      (.prod (handle C z) (.prod (.nat i.val) (.nat e.val)))))
  rw [(lookup L h i e).value]
  exact write L h u v i e (C.entry (X:=z.out) ho i e)

theorem perform (L : Laws C) {y : Store K r n k l}
    (h : Joint C.g (Stored y.1) b) (ho : Table C.g y.1.out b)
    (i : Fin r) (e : Fin n) :
    Runs C b (tree (Delay.perform (K:=K) (r:=r) (n:=n) (k:=k) (l:=l)).program)
      (.prod ((store C r n k l).repr y) (.prod (.nat i.val) (.nat e.val)))
      ((store C r n k l).repr (Delay.push y.1 y.2.1 y.2.2 i e,y.2)) := by
  refine ⟨?_,C.repr (p:=Delay.perform) (Twin.Proofs.WLMI.Delay.perform C.link) (y,i,e)⟩
  apply C.pair
  · apply C.seq (C.free rfl)
    threadOut C
    exact push L h ho y.2.1 y.2.2 i e
  · exact C.free rfl

end WLMI.ThreadBits.Pending
end
