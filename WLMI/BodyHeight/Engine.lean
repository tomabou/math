import WLMI.BodyHeight.Growth
import WLMI.BodyHeight.Fitter

/-! # Forest-engine certificate and the concrete fitter family -/
noncomputable section
namespace WLMI.BodyHeight
open History Twin WeightBits
variable {w : Fin n → ℚ} {u d m q t a t' a' J b : ℕ} {K : Type} [Field K] [DecidableEq K]
  {B : Ball.Book K m q t a} {T : Ball.Line K m q t' a'} {L : List Event} {x y : V}

theorem grow_cursor (hb : SafeStore w u d B) (ht : SafeLine w u d T) (hd : 1 ≤ d)
    (hs : Segment w u d L) (hr : RateArg w u d L x.fst) (hw : Width w u L x.snd) :
    Produces w u d L (tree (Ball.growCode B T).program) x (Width w u) := by
  apply Produces.option
  · apply Produces.seq
    apply rest_cursor
    apply plain_segment rfl
    apply Segment.seq
    apply ht.best.after
    exact plain_segment rfl hs
  · intro y
    apply choose_cursor T hb hd
    · apply Segment.seq
      apply ht.best.after
      exact plain_segment rfl hs
    · exact hr.extend _
    · exact hw.extend _

theorem fresh_cursor (hb : SafeStore w u d B) (ht : SafeLine w u d T) (hd : 1 ≤ d)
    (hs : Segment w u d L) (hr : RateArg w u d L x.fst) (hw : Width w u L x.snd) :
    Produces w u d L (tree (Ball.freshStepCode B T).program) x (More w u) := by
  apply Produces.branch
  · apply Produces.left
    exact grow_cursor hb ht hd (plain_segment rfl hs) (hr.extend _) (hw.extend _)
  · apply Produces.seq
    exact enter_cursor T hb (plain_segment rfl (plain_segment rfl hs))

theorem action (hb : SafeStore w u d B) (ht : SafeLine w u d T) (hd : 1 ≤ d) :
    Turn w u d (tree (Ball.actionCode B T).program) := by
  intro L x y hs hr hw
  apply Produces.option
  · apply fresh_cursor hb ht hd (plain_segment rfl hs)
    · exact hr.extend _
    · exact hw.extend _
  · intro z
    apply Produces.left
    apply Produces.seq
    apply change_cursor hb ht (plain_segment rfl (plain_segment rfl hs))
    change Width _ _ _ (out (.pair _ (.pair _ _)) _).snd.fst
    rw [out_pair,Value.snd,out_pair,Value.fst]
    exact (hw.extend _).extend _

theorem boot_cursor (T : Ball.Line K m q t' a') (hb : SafeStore w u d B)
    (hs : Segment w u d L) :
    Produces w u d L (tree (Ball.startCode B T).program) x (Width w u) := by
  apply Produces.seq
  apply rest_cursor
  apply Segment.pair
  apply Segment.pair
  apply plain_segment rfl
  apply Segment.seq
  apply hb.make.after
  exact plain_segment rfl (plain_segment rfl hs)

theorem Segment.fallback {A C D : Twin.Tree} (h : Segment w u d (L ++ ev C x))
    (ha : Tame w u d A) (hb : Tame w u d D) :
    Segment w u d (L ++ ev (.option C A D) x) := by
  unfold ev
  rw [observe,events_bind,ev_delay,←List.append_assoc]
  split
  · exact ha.after h _
  · exact hb.after h _

theorem partition (hb : SafeStore w u d B) (ht : SafeLine w u d T) (hd : 1 ≤ d)
    (hs : Segment w u d L) (hr : Args (Level w u L d) x.snd.snd) :
    Segment w u d (L ++ ev (tree (Ball.partitionCode B T).program) x) := by
  apply Segment.seq
  apply Segment.seq
  apply hb.unload.after
  apply Segment.fallback
  · apply (action hb ht hd).repeat
    · change RateArg _ _ _ _ (out (.pair _ _) _)
      rw [out_pair]
      exact hr.extend _
    · apply boot_cursor T hb
      apply Segment.pair
      apply Segment.seq
      apply ht.make.after
      exact plain_segment rfl (plain_segment rfl hs)
  · apply Tame.seq _ hb.make
    exact plain_tame rfl
  · exact plain_tame rfl

theorem engines (hd : 1 ≤ d) : GeneratedEngines w u d K m q J := by
  intro hm hn hm' hn' L x hs hr
  let B : Ball.Book K m q (100*(J+1)*m) (100*(J+1)) := Buffer.balanced J hm hm'
  let T : Ball.Line K m q (200*(J+1)*q) (200*(J+1)) := Fast.selector J hn hn'
  exact partition (B:=B) (T:=T) (balanced J hm hm') (selector J hn hn') hd hs hr

theorem fit (hn : 0 < q) (hb : b ≤ 2*q) (hj : q+q+q ≤ 2^J) (hp : 0 < J) :
    Tame w u 6 (tree (Flag.fitter (K:=K) hn hb hj hp).code.program) :=
  fit_generated hn hb hj hp le_rfl (engines (by decide))

theorem concrete_search (hn : 0 < q) (hj : q+q+q ≤ 2^J) (hp : 0 < J) (D j b : ℕ) :
    Tame w u 6 (tree (Flag.planCode D (fun i (h : i ≤ q) =>
      Flag.fitter (K:=K) hn (by omega) hj hp) j b).program) :=
  search D _ j b (by decide) (fun _ _ => fit _ _ _ _)

end WLMI.BodyHeight
