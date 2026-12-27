import WLMI.BodyHeight.Cursor
import WLMI.BodyHeight.Buffers
import WLMI.BodyHeight.Selector

/-! # Checking the width updates in the implemented ticket queue -/
noncomputable section
namespace WLMI.BodyHeight
open History Twin WeightBits
variable {w : Fin n → ℚ} {u d m q t a t' a' : ℕ} {K : Type} [Field K] [DecidableEq K]
  {B : Ball.Book K m q t a} {T : Ball.Line K m q t' a'} {L : List Event} {x : V}

theorem lookup_ticket (h : SafeStore w u d B) :
    Tame w u d (tree (Ball.lookCode B).program) := by
  apply Tame.seq
  · iterate 5
      apply Tame.pair
      · exact plain_tame rfl
    apply Tame.pair <;> apply Tame.seq _ h.peek <;> exact plain_tame rfl
  · exact plain_tame rfl

theorem amount_additive {a : Twin.Tree} :
    Additive w u L (out (.branch a (.atom .one) (.atom .zero)) x) := by
  rw [out_branch]
  split
  · exact Additive.one
  · exact Additive.zero

theorem width_result {a b c z : Twin.Tree}
    (h : Additive w u (L ++ ev a x ++ ev b x ++ ev c x) (out c x)) :
    Width w u (L ++ ev (.pair a (.pair (.pair b c) z)) x)
      (out (.pair a (.pair (.pair b c) z)) x) := by
  rw [ev_pair,ev_pair,ev_pair,←List.append_assoc,←List.append_assoc,←List.append_assoc,
      out_pair,out_pair,out_pair]
  exact h.extend _

theorem change_cursor (hb : SafeStore w u d B) (ht : SafeLine w u d T)
    (hs : Segment w u d L) (hw : Width w u L x.snd.fst) :
    Produces w u d L (tree (Ball.changeCode B T).program) x (Width w u) := by
  constructor
  · suffices h : Tame w u d (tree (Ball.changeCode B T).program) from h.after hs _
    have look := lookup_ticket hb
    apply Tame.pair
    · exact plain_tame rfl
    · apply Tame.pair
      · apply Tame.pair
        · apply Tame.seq _ ht.change
          apply Tame.pair
          · exact plain_tame rfl
          · apply Tame.pair
            · exact plain_tame rfl
            · apply Tame.seq _ look
              exact plain_tame rfl
        · apply Tame.seq
          · apply Tame.pair
            · apply Tame.seq
              · apply Tame.pair
                · exact plain_tame rfl
                · apply Tame.branch
                  · apply Tame.option
                    · apply Tame.seq _ look
                      exact plain_tame rfl
                    all_goals exact plain_tame rfl
                  all_goals exact plain_tame rfl
              · exact plain_tame rfl
            · apply Tame.branch
              · apply Tame.option
                · apply Tame.seq _ look
                  exact plain_tame rfl
                all_goals exact plain_tame rfl
              all_goals exact plain_tame rfl
          · exact plain_tame rfl
      · exact plain_tame rfl
  · apply width_result
    apply Additive.sub
    · apply Additive.add
      · exact (hw.extend _).extend _
      · exact amount_additive
    · exact amount_additive

theorem rest_cursor (B : Ball.Book K m q t a) (T : Ball.Line K m q t' a')
    (hs : Segment w u d L) :
    Produces w u d L (tree (Ball.restCode B T).program) x (Width w u) :=
  ⟨plain_segment rfl hs,Additive.zero⟩

theorem attach_cursor (T : Ball.Line K m q t' a') (hb : SafeStore w u d B)
    (hs : Segment w u d L) (hw : Additive w u L x.snd.snd.fst.snd) :
    Produces w u d L (tree (Ball.attachCode B T).program) x (Width w u) := by
  constructor
  · apply Segment.pair
    apply plain_segment rfl
    apply Segment.pair
    apply plain_segment rfl
    apply Segment.seq
    apply hb.change.after
    exact plain_segment rfl hs
  · change Width _ _ _ (out (.pair _ (.pair _ _)) _)
    rw [out_pair,out_pair]
    exact hw.extend _

theorem front_additive {a b c r : Twin.Tree}
    (h : Additive w u L (out c x).snd) :
    Additive w u L (out (.pair a (.pair b (.pair c r))) x).snd.snd.fst.snd := by
  rw [out_pair,Value.snd,out_pair,Value.snd,out_pair,Value.fst]
  exact h

theorem check_cursor (T : Ball.Line K m q t' a') (hb : SafeStore w u d B)
    (hs : Segment w u d L) :
    Produces w u d L (tree (Ball.checkCode B T).program) x (Width w u) := by
  apply Produces.branch
  · apply Produces.seq
    apply rest_cursor
    apply plain_segment rfl
    apply Tame.after _ hs
    apply Tame.option
    · apply Tame.seq _ hb.peek
      exact plain_tame rfl
    all_goals exact plain_tame rfl
  · apply Produces.seq
    apply attach_cursor T hb
    · apply plain_segment rfl
      apply Tame.after _ hs
      apply Tame.option
      · apply Tame.seq _ hb.peek
        exact plain_tame rfl
      all_goals exact plain_tame rfl
    · apply front_additive
      change Additive _ _ _ (out (.pair _ _) _).snd
      rw [out_pair]
      exact Additive.zero

theorem enter_cursor (T : Ball.Line K m q t' a') (hb : SafeStore w u d B)
    (hs : Segment w u d L) :
    Produces w u d L (tree (Ball.enterCode B T).program) x (More w u) := by
  apply Produces.option
  · apply Produces.right
    · exact plain_tame rfl
    · exact plain_segment rfl hs
  · intro y
    apply Produces.left
    exact check_cursor T hb (plain_segment rfl hs)

end WLMI.BodyHeight
