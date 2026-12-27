import WLMI.ThreadBits.LiftRise

/-! # The complete return from a wide child, including the failed-check branch -/
noncomputable section
namespace WLMI.ThreadBits.Wide
open WLMI.History WLMI.Height WLMI.Gauss WLMI.Skin WLMI.Flag
open WLMI.Twin (tree vec same)
variable {K : Type} [Field K] [DecidableEq K]
variable {n m r t b k a d s c u j l : ℕ} {C : Machine K} {F : MM.Family a a a (a+a+d)}

abbrev written (C : Machine K) (n m r l : ℕ) :=
  Twin.pair (Shape.wIn C (n+m) r l) (Shape.memo n)
abbrev replyIn (C : Machine K) (n m r l : ℕ) :=
  Twin.pair (written C n m r l) (Start.words m l)

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

theorem answer {T : Kit K (n+m) r t} (L : Laws C) (ht : Returning C F T)
    (i : Fin (n+m)) {U : Lookup K n m u} (hu : LookupSafe C U k) (q e : ℕ)
    (z : Skin.Written K n m r l) (v : Vec (Word l) m)
    (ha : PackOK C.g j b z.1.2.1) (hs : Letters C.g (letter z.1.1) j)
    (hc : replyFee C F (n+m) r b j ≤ k) (hq : q ≤ k) (he : e ≤ k) (hr : Ranks k z.2.2.1) :
    C.safe k (tree (Skin.answerCode (l:=l) T i U q e).program)
      ((replyIn C n m r l).repr (z,v)) := by
  let A := z.1.2.1
  let w := z.1.2.2.1
  let h := z.1.2.2.2.1
  let a := z.1.2.2.2.2
  let s := z.1.1
  apply C.pair (C.free rfl)
  apply Runs.use ((riseIn C n m r).repr (K:=ℚ) (A,z.2,w,h,2^q*a,2^e*a,letter s ∘ v))
  · iterate 4
      apply Runs.pair
      · apply Runs.plain; rfl; threadOut C
        rfl
    apply Runs.pair
    · apply Dense.scale C L _ q hq
      apply Runs.plain; rfl; threadOut C
      rfl
    · apply Runs.pair
      · apply Dense.scale C L _ e he
        apply Runs.plain; rfl; threadOut C
        rfl
      · apply Runs.seq (y:=.prod (Start.field C s) ((Start.words m l).repr v))
        · apply Runs.plain; rfl; threadOut C
          rfl
        · exact Start.draw C s v
  · exact rise L ht i hu A z.2 w h _ _ _ ha (hs.comp v) hr hc


theorem reply {T : Kit K (n+m) r t} (L : Laws C) (ht : Returning C F T)
    (i : Fin (n+m)) {U : Lookup K n m u} (hu : LookupSafe C U k) (q e : ℕ)
    (z : Skin.Written K n m r l) (v : Vec (Word l) m)
    (ha : PackOK C.g j b z.1.2.1) (hs : Letters C.g (letter z.1.1) j)
    (hc : replyFee C F (n+m) r b j ≤ k) (hq : q ≤ k) (he : e ≤ k) (hr : Ranks k z.2.2.1) :
    C.safe k (tree (Height.Test.replyWCode (l:=l) T i U q e).program)
      ((replyIn C n m r l).repr (z,v)) := by
  let x := letter z.1.1 ∘ v
  apply C.branch
  · apply Runs.use ((wCheck C n m r).repr (K:=ℚ) (z.1.2.1,z.2,x))
    · apply Runs.pair
      · apply Runs.plain; rfl; threadOut C
        rfl
      · apply Runs.pair
        · apply Runs.plain; rfl; threadOut C
          rfl
        · apply Runs.seq (y:=.prod (Start.field C z.1.1) ((Start.words m l).repr v))
          · apply Runs.plain; rfl; threadOut C
            rfl
          · exact Start.draw C z.1.1 v
    · exact test ht i _ ha (hs.comp v) hc
  · exact C.seq (answer L ht i hu q e z v ha hs hc hq he hr) (C.free rfl)
  · exact C.free rfl

end WLMI.ThreadBits.Wide
