import WLMI.BodyHeight.Dense
import WLMI.BodyHeight.RealTrace

/-! # The two scaled arguments sent to the dense and thin lift routines

The caller supplies a rank table. No bound on the numerical scale carried
by the message is required. The hypotheses on the called subprograms speak
only about executions with the same marked input slot.
-/
noncomputable section
namespace WLMI.BodyHeight
open History Twin WeightBits
variable {w : Fin n → ℚ} {u d m q k r l t : ℕ} {L : List Event} {x : V}
  {K : Type} [Field K] [DecidableEq K] {a b c : Twin.Tree}

def LiftSafe (w : Fin n → ℚ) (u d : ℕ) (c : Twin.Tree) :=
  ∀ (L : List Event) (x : V), Segment w u d L → Args (Level w u L d) x.snd.fst.snd.fst →
    Segment w u d (L ++ ev c x)

theorem LiftSafe.run (h : LiftSafe w u d c) (hs : Segment w u d L)
    (hr : Args (Level w u L d) x.fst.snd.snd.fst)
    (ha : Tame w u d a) (hb : Tame w u d b) :
    Segment w u d (L ++ ev (.seq (.pair a (.pair (.seq (.atom .fst) (.atom .snd)) b)) c) x) := by
  apply Segment.seq
  apply h
  · apply Segment.pair
    apply Segment.pair
    apply hb.after
    exact plain_segment rfl (ha.after hs _)
  · rw [out_pair,Value.snd,out_pair,Value.fst]
    exact hr.extend _

local macro "send_scales" h:ident hs:ident hr:ident j:ident e:ident hd:ident : tactic =>
  `(tactic| (
    apply LiftSafe.run $h $hs $hr
    · exact plain_tame rfl
    · iterate 2
        apply Tame.pair
        · exact plain_tame rfl
      apply Tame.pair
      · apply scale_code _ $j _ $hd
        exact plain_tame rfl
      · apply Tame.pair
        · apply scale_code _ $e _ $hd
          exact plain_tame rfl
        · exact plain_tame rfl))

theorem dense_reply (T : Flag.Glass K (q+m) t) (j e : ℕ) (hd : 1 ≤ d)
    (h : LiftSafe w u d (tree (Height.Local.noteCode (n:=q) (m:=m) T).program))
    (hs : Segment w u d L) (hr : Args (Level w u L d) x.fst.snd.snd.fst) :
    Segment w u d (L ++ ev (tree (Height.Local.dReplyCode (n:=q) (m:=m) (l:=l) T j e).program) x) := by
  send_scales h hs hr j e hd

theorem thin_reply (T : Skin.Kit K (q+m) r t) (U : Skin.Lookup K q m k)
    (i : Fin (q+m)) (j e : ℕ) (hd : 1 ≤ d)
    (h : LiftSafe w u d (tree (Skin.riseCode T U i).program))
    (hs : Segment w u d L) (hr : Args (Level w u L d) x.fst.snd.snd.fst) :
    Segment w u d (L ++ ev (tree (Skin.answerCode (l:=l) T i U j e).program) x) := by
  apply Segment.pair
  apply LiftSafe.run h
  · exact plain_segment rfl hs
  · exact hr.extend _
  · exact plain_tame rfl
  · iterate 2
      apply Tame.pair
      · exact plain_tame rfl
    apply Tame.pair
    · apply scale_code _ j _ hd
      exact plain_tame rfl
    · apply Tame.pair
      · apply scale_code _ e _ hd
        exact plain_tame rfl
      · exact plain_tame rfl

end WLMI.BodyHeight
