import WLMI.BodyHeight.LiftInputs

/-! # A supplied rank table suffices at the two dense verification boundaries -/
noncomputable section
namespace WLMI.BodyHeight
open History Twin WeightBits
variable {w : Fin n → ℚ} {u d m q t : ℕ} {K : Type} [Field K] [DecidableEq K]

theorem note (T : Flag.Glass K (q+m) t)
    (ht : Tame w u d (tree T.program))
    (hs : Tame w u d (tree (Flag.ratesCode (K:=K) (n:=q) (m:=m)).program))
    (hf : Forwards w u d (tree (Flag.ratesCode (K:=K) (n:=q) (m:=m)).program)) :
    LiftSafe w u d (tree (Height.Local.noteCode (n:=q) (m:=m) T).program) := by
  have frame : Tame w u d (tree (Flag.frameCode (n:=q) (m:=m) T).program) := by
    apply Tame.seq _ ht
    exact plain_tame rfl
  intro L x h hr
  apply Segment.seq
  apply Segment.seq
  apply filtered
  · iterate 7
      apply Segment.pair
    apply Segment.seq
    apply Segment.seq
    apply hs.after
    apply Segment.pair
    apply Segment.seq
    apply rank_polish
    · apply plain_segment rfl
      apply Segment.seq
      apply frame.after
      iterate 2
        apply plain_segment rfl
      apply Segment.seq
      apply hs.after
      iterate 7
        apply plain_segment rfl
      apply Segment.pair
      apply Segment.seq
      apply frame.after
      exact plain_segment rfl (plain_segment rfl h)
    · change Args _ (out (.pair _ (.pair _ _))
        (out (.atom .fst) (out (.pair _ _) _))).snd.fst
      rw [out_pair,Value.snd,out_pair,Value.fst,out_pair, out_atom .fst,
          Instruction.apply,Value.fst]
      exact ((((((((((hr.extend _).extend _).extend _).extend _).extend _).extend _).extend _).extend _).extend _).extend _).extend _
  · change Args _ (out (.pair _ (.pair _ (.pair _ (.pair _ _))))
      (out (.pair _ _) _)).snd.snd.snd.fst.snd.fst
    iterate 3
      rw [out_pair,Value.snd]
    rw [out_pair,Value.fst,out_pair]
    exact (hr.extend _).extend _
  · change Args _ (out (.pair _ (.pair _ (.pair _ (.pair _ (.pair _ (.pair _
      (.pair (.seq _ _) _))))))) (out (.pair _ _) _)).snd.snd.snd.snd.snd.snd.fst
    iterate 6
      rw [out_pair,Value.snd]
    rw [out_pair,Value.fst,out_seq]
    apply hf
    change Args _ (out (.pair _ _) (out (.pair _ _) _)).snd
    rw [out_pair,Value.snd,out_pair]
    exact (hr.extend _).extend _

end WLMI.BodyHeight
