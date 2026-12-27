import WLMI.ThreadBits.Rebase

/-! # Final checked lift with fresh letters on every tape -/
noncomputable section
namespace WLMI.ThreadBits.Wide
open WLMI.History WLMI.Height WLMI.Gauss WLMI.Skin WLMI.Flag
open WLMI.Twin (tree vec same)
variable {K : Type} [Field K] [DecidableEq K]
variable {n m r t b k a d s c u j l : ℕ} {C : Machine K} {F : MM.Family a a a (a+a+d)}

abbrev guarded (C : Machine K) (n r l : ℕ) :=
  Twin.pair (Shape.letters C l) (slab C n r)
abbrev finalDraw (C : Machine K) (n r l : ℕ) :=
  Twin.pair (guarded C n r l) (Start.words n l)

theorem finish {T : Kit K n r t} (ht : Ready C F T)
    (z : Height.Test.KeptW K n r l) (hd : Held C n r b j z.1.2.1)
    (hs : Letters C.g (letter z.1.1) j) :
    Runs C (rebaseFee C F n r b j) (tree (Height.Test.finishWCode (l:=l) T).program)
      ((finalDraw C n r l).repr z)
      ((Twin.opt (Shape.wOut C n r)).repr (Height.Test.finishW z)) := by
  refine ⟨?_,C.repr (p:=Height.Test.finishWCode (l:=l) T)
    (Twin.Proofs.WLMI.Height.Test.finishWCode C.link T T ht.mirror) z⟩
  let x := letter z.1.1 ∘ z.2
  let q := (keepIn C n r).repr (K:=ℚ) (z.1.2,x)
  apply C.branch
  · apply Runs.use q
    · apply Runs.pair
      · apply Runs.plain; rfl; threadOut C
        rfl
      · apply Runs.seq (y:=.prod (Start.field C z.1.1) ((Start.words n l).repr z.2))
        · apply Runs.plain; rfl; threadOut C
          rfl
        · exact Start.draw C z.1.1 z.2
    · exact keepRank ht z.1.2.1 z.1.2.2 x hd (hs.comp z.2)
  · apply C.seq _ (C.free rfl)
    apply Runs.use q
    · apply Runs.pair
      · apply Runs.plain; rfl; threadOut C
        rfl
      · apply Runs.seq (y:=.prod (Start.field C z.1.1) ((Start.words n l).repr z.2))
        · apply Runs.plain; rfl; threadOut C
          rfl
        · exact Start.draw C z.1.1 z.2
    · apply C.pair _ (C.free rfl)
      apply Runs.use ((basis C n r).repr (K:=ℚ) (z.1.2.1,x))
      · apply Runs.plain; rfl; threadOut C
        rfl
      · exact rebase ht _ _ hd (hs.comp z.2)
  · exact C.free rfl

end WLMI.ThreadBits.Wide
