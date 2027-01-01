import WLMI.BodyHeight.ThinRates

/-! # Reducing the lift hypotheses to rank propagation and the supplied matrix routines -/
noncomputable section
namespace WLMI.BodyHeight
open History Twin WeightBits
variable {w : Fin n → ℚ} {u d m q k r t : ℕ} {L : List Event} {x : V}
  {K : Type} [Field K] [DecidableEq K]

/-- A local sufficient condition on an erased selector. The predicate is
stronger than transfer on well-typed arrays, since the input may be malformed. -/
def Forwards (w : Fin n → ℚ) (u d : ℕ) (c : Twin.Tree) :=
  ∀ (L : List Event) (x : V), Args (Level w u L d) x.snd →
    Args (Level w u L d) (out c x)

theorem rise (T : Skin.Kit K (q+m) r t) (U : Skin.Lookup K q m k) (i : Fin (q+m))
    (hu : Tame w u d (tree U.program))
    (hl : Tame w u d (tree T.lens.code.program))
    (hc : Tame w u d (tree (Skin.clipCode T).program))
    (hp : Tame w u d (tree (Skin.planCode T i).program))
    (hs : Tame w u d (tree (Skin.seeCode (n:=q) (m:=m) T).program))
    (hf : Forwards w u d (tree (Skin.seeCode (n:=q) (m:=m) T).program)) :
    LiftSafe w u d (tree (Skin.riseCode T U i).program) := by
  intro L x h hr
  apply Segment.seq
  apply shape T U hu hl hc
  · iterate 5
      apply Segment.pair
    apply Segment.seq
    apply hs.after
    apply Segment.pair
    apply Segment.seq
    apply rank_polish
    · apply plain_segment rfl
      apply Segment.seq
      apply hp.after
      apply plain_segment rfl
      apply Segment.seq
      apply hs.after
      apply Segment.pair
      apply plain_segment rfl
      apply Segment.seq
      apply hp.after
      iterate 4
        apply plain_segment rfl
      apply Segment.seq
      apply hp.after
      exact plain_segment rfl h
    · change Args _ (out (.pair _ (.pair _ _)) _).snd.fst
      rw [out_pair,Value.snd,out_pair,Value.fst]
      exact ((((((hr.extend _).extend _).extend _).extend _).extend _).extend _).extend _
  · change Args _ (out (.pair _ (.pair _ _)) _).snd.fst.snd.fst
    rw [out_pair,Value.snd,out_pair,Value.fst]
    exact hr.extend _
  · change Args _ (out (.pair _ (.pair _ (.pair _ (.pair _ (.pair (.seq _ _) _))))) _).snd.snd.snd.snd.fst
    iterate 4
      rw [out_pair,Value.snd]
    rw [out_pair,Value.fst,out_seq]
    apply hf
    change Args _ (out (.pair _ _) _).snd
    rw [out_pair,Value.snd]
    exact hr.extend _

end WLMI.BodyHeight
