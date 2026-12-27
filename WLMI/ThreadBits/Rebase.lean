import WLMI.ThreadBits.WideBasis

/-! # Actual evaluations of both branches of the checked return projection -/
noncomputable section
namespace WLMI.ThreadBits.Wide
open WLMI.History WLMI.Height WLMI.Gauss WLMI.Skin WLMI.Flag
open WLMI.Twin (tree vec same)
variable {K : Type} [Field K] [DecidableEq K]
variable {n m r t b k a d s c u j l : ℕ} {C : Machine K} {F : MM.Family a a a (a+a+d)}

variable {T : Kit K n r t}

theorem rebase (ht : Ready C F T) (D : Board K n r) (x : Vec K n)
    (hd : Held C n r b j D) (hx : Letters C.g x j) :
    C.safe (rebaseFee C F n r b j) (tree (rebaseCode T).program)
      ((basis C n r).repr (D,x)) := by
  apply C.pair _ (C.free rfl)
  apply C.seq _ (C.free rfl)
  apply Runs.use ((Woodbury.both C n r).repr (K:=ℚ) (terms D x))
  ·
    apply Runs.pair
    · apply Runs.plain; rfl; threadOut C
      rfl
    · apply Runs.pair
      · apply Runs.seq (y:=.prod (C.matrix D.Z) (C.matrix (Wood.cols (K:=K) D.slots)))
        · apply Runs.pair
          · apply Runs.plain; rfl; threadOut C
            rfl
          · apply Runs.seq (y:=(positions n r).repr (K:=ℚ) D.slots)
            · apply Runs.plain; rfl; threadOut C
              rfl
            · exact makeCols C _
        · exact sub C _ _
      · apply Runs.pair
        · apply Runs.seq (y:=.prod (C.matrix D.Y) (Start.field C (x-D.beta)))
          · apply Runs.pair
            · apply Runs.plain; rfl; threadOut C
              rfl
            · exact ⟨C.free rfl,C.repr (p:=deltaBoard)
                (Twin.Proofs.WLMI.ThreadBits.Wide.deltaBoard C.link) (D,x)⟩
          · exact (Start.scale D.Y (x-D.beta) hd.back).mono (le_max_left ..)
        · apply Runs.seq (y:=.prod ((positions n r).repr D.slots) ((Dense.colors n).repr D.active))
          · apply Runs.plain; rfl; threadOut C
            rfl
          · exact makeMap C _ _
  · exact fields ht D x hd hx

theorem keepRank (ht : Ready C F T) (D : Board K n r) (y : Notes (Fin n)) (x : Vec K n)
    (hd : Held C n r b j D) (hx : Letters C.g x j) :
    C.safe (rebaseFee C F n r b j) (tree (Height.Test.keepRankCode T).program)
      ((keepIn C n r).repr ((D,y),x)) := by
  apply Runs.use ((Woodbury.both C n r).repr (K:=ℚ) (terms D x))
  ·
    apply Runs.pair
    · apply Runs.plain; rfl; threadOut C
      rfl
    · apply Runs.pair
      · apply Runs.seq (y:=.prod (C.matrix D.Z) (C.matrix (Wood.cols (K:=K) D.slots)))
        · apply Runs.pair
          · apply Runs.plain; rfl; threadOut C
            rfl
          · apply Runs.seq (y:=(positions n r).repr (K:=ℚ) D.slots)
            · apply Runs.plain; rfl; threadOut C
              rfl
            · exact makeCols C _
        · exact sub C _ _
      · apply Runs.pair
        · apply Runs.seq (y:=.prod (C.matrix D.Y) (Start.field C (x-D.beta)))
          · apply Runs.pair
            · apply Runs.plain; rfl; threadOut C
              rfl
            · exact ⟨C.free rfl,C.repr (p:=deltaKeep)
                (Twin.Proofs.WLMI.ThreadBits.Wide.deltaKeep C.link) ((D,y),x)⟩
          · exact (Start.scale D.Y (x-D.beta) hd.back).mono (le_max_left ..)
        · apply Runs.seq (y:=.prod ((positions n r).repr D.slots) ((Dense.colors n).repr D.active))
          · apply Runs.plain; rfl; threadOut C
            rfl
          · exact makeMap C _ _
  · exact C.seq (C.pair (C.free rfl) (fields ht D x hd hx)) (C.free rfl)

end WLMI.ThreadBits.Wide
