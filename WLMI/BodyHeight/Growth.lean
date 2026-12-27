import WLMI.BodyHeight.Tickets

/-!
# The two multiplications in a growth decision

Volume increments use the current width as a factor. The volume test
uses the supplied rate. Neither step requires bounding the volume itself
at the level used for these two factors.
-/
noncomputable section
namespace WLMI.BodyHeight
open History Twin WeightBits
variable {w : Fin n → ℚ} {u d m q t a t' a' : ℕ} {K : Type} [Field K] [DecidableEq K]
  {B : Ball.Book K m q t a} {T : Ball.Line K m q t' a'} {L : List Event} {x y : V}
  {A C D E F G : Twin.Tree}

theorem Segment.timesL (h : Segment w u d (L ++ ev (.pair A C) x))
    (ha : Args (Level w u L d) (out A x)) :
    Segment w u d (L ++ ev (.seq (.pair A C) (.atom .rtimes)) x) := by
  apply h.finish
  rw [out_pair]
  exact Or.inl ((ha.extend _).weight (Level.seed .zero))

theorem Segment.timesR (h : Segment w u d (L ++ ev (.pair A C) x))
    (hc : Args (Level w u L d) (out C x)) :
    Segment w u d (L ++ ev (.seq (.pair A C) (.atom .rtimes)) x) := by
  apply h.finish
  rw [out_pair]
  exact Or.inr ((hc.extend _).weight (Level.seed .zero))

def volume (A C D : Twin.Tree) : Twin.Tree :=
  .seq (.pair A (.seq (.pair C D) (.atom .rtimes))) (.atom .add)

theorem volume_safe (hs : Segment w u d L) (hd : 1 ≤ d)
    (ha : plainTree A = true) (hc : plainTree C = true) (he : plainTree D = true)
    (hw : Additive w u L (out D x)) :
    Segment w u d (L ++ ev (volume A C D) x) := by
  apply Segment.seq
  apply plain_segment rfl
  apply Segment.pair
  apply Segment.timesR
  · apply Segment.pair
    exact plain_segment he (plain_segment hc (plain_segment ha hs))
  · exact (hw.extend _).args.mono (fun _ hv => hv.mono hd)

theorem safe_test (hs : Segment w u d L) (hd : 1 ≤ d)
    (ha : plainTree A = true) (hc : plainTree C = true) (he : plainTree D = true)
    (hf : plainTree E = true) (hg : plainTree F = true)
    (hw : Additive w u L (out D x)) (hr : Args (Level w u L d) (out F x)) :
    Segment w u d (L ++ ev (.seq (.pair E (.seq (.pair F (volume A C D)) (.atom .rtimes)))
      (.atom .le)) x) := by
  apply Segment.seq
  apply plain_segment rfl
  apply Segment.pair
  apply Segment.timesL
  · apply Segment.pair
    exact volume_safe (plain_segment hg (plain_segment hf hs)) hd ha hc he ((hw.extend _).extend _)
  · exact hr.extend _

theorem choose_cursor (T : Ball.Line K m q t' a') (hb : SafeStore w u d B) (hd : 1 ≤ d)
    (hs : Segment w u d L) (hr : RateArg w u d L x.fst.fst) (hw : Width w u L x.fst.snd) :
    Produces w u d L (tree (Ball.decideCode B T).program) x (Width w u) := by
  apply Produces.branch
  · apply Produces.seq
    apply rest_cursor
    apply plain_segment rfl
    apply safe_test hs hd rfl rfl rfl rfl rfl
    · exact hw
    · exact hr
  · apply Produces.seq
    apply attach_cursor T hb
    · iterate 4
        apply Segment.pair
      apply plain_segment rfl
      iterate 3
        apply Segment.pair
      apply plain_segment rfl
      apply volume_safe _ hd rfl rfl rfl
      · exact (((((hw.extend _).extend _).extend _).extend _).extend _).extend _
      · iterate 5
          apply plain_segment rfl
        apply safe_test hs hd rfl rfl rfl rfl rfl
        · exact hw
        · exact hr
    · apply front_additive
      exact (hw.extend _).extend _

end WLMI.BodyHeight
