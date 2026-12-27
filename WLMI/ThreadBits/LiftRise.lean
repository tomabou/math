import WLMI.ThreadBits.LiftShape

/-! # Rebuilding the parent with independent regular and hint plans -/
noncomputable section
namespace WLMI.ThreadBits.Wide
open WLMI.History WLMI.Height WLMI.Gauss WLMI.Skin WLMI.Flag
open WLMI.Twin (tree vec same)
variable {K : Type} [Field K] [DecidableEq K]
variable {n m r t b k a d s c u j l : ℕ} {C : Machine K} {F : MM.Family a a a (a+a+d)}

open WLMI.Model WLMI.Model.Build

abbrev riseIn (C : Machine K) (n m r : ℕ) :=
  Twin.pair (Shape.pack C (n+m) r) (Twin.pair (Shape.memo n) (Twin.pair (Shape.wt (n+m))
    (Twin.pair (Shape.colors (n+m)) (Twin.pair (same (A:=ℝ))
      (Twin.pair (same (A:=ℝ)) (vec (Fin m) C.link))))))

set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

theorem rise {T : Kit K (n+m) r t} (L : Laws C) (ht : Returning C F T)
    (i : Fin (n+m)) {U : Lookup K n m u} (hu : LookupSafe C U k)
    (A : Pack K (n+m) r) (d : Memo n) (w : Wt (n+m)) (h : Colors (n+m))
    (c e : ℝ) (x : Vec K m) (ha : PackOK C.g j b A) (hx : Letters C.g x j)
    (hd : Ranks k d.2.1) (hk : replyFee C F (n+m) r b j ≤ k) :
    C.safe k (tree (riseCode T U i).program) ((riseIn C n m r).repr (A,d,w,h,c,e,x)) := by
  let a := atom (.copy (X:=RiseIn K n m r)) (K:=K)
  let b' := a.proj₂.proj₁
  let h' := a.proj₂.proj₂.proj₂.proj₁.seq (headCode (m:=m))
  let v := a.proj₂.proj₂.proj₂.proj₂.proj₂.proj₂
  let f := (pair a.proj₁ (pair b'.proj₁ v)).seq (planCode T i)
  let g := (pair a.proj₁ (pair h' v)).seq (planCode T i)
  let H : Colors n := headV (m:=m) h
  let D := Skin.plan i A d.1 x
  let B := Skin.plan i A H x
  let p := changeColor H d.2.1 d.2.2.2 c e
  let l : Wt m := Skin.see T.lens D d.2.1
  let y : Wt m := Skin.see T.lens B p
  let z := (riseIn C n m r).repr (K:=ℚ) (A,d,w,h,c,e,x)
  have hp : buildFee C F (n+m) r b j ≤ k := by unfold replyFee at hk; omega
  have hr : reachFee C F r (boardBits C (n+m) r b j) ≤ k := by unfold replyFee at hk; omega
  have he : Held C (n+m) r (boardBits C (n+m) r b j) j D := (planWhole i _ _ _ ha hx).held


  have hh : Runs C k (tree h'.program) z ((Shape.colors n).repr H) := by
    apply Runs.seq (y:=(Shape.colors (n+m)).repr (K:=ℚ) h)
    · apply Runs.plain; rfl; simp only [a]; threadOut C
      rfl
    · exact Dense.head C h
  have hf : Runs C k (tree f.program) z ((board C (n+m) r).repr D) := by
    apply Runs.seq (y:=(parts C n r m).repr (K:=ℚ) (A,d.1,x))
    · apply Runs.plain; rfl; simp only [v,b',a]; threadOut C
      rfl
    · exact (plan ht.toReady i _ _ _ ha hx).mono hp
  have hg : Runs C k (tree g.program) z ((board C (n+m) r).repr B) := by
    apply Runs.seq (y:=(parts C n r m).repr (K:=ℚ) (A,H,x))
    · apply Runs.pair
      · apply Runs.plain; rfl; simp only [a]; threadOut C
        rfl
      · apply Runs.pair hh
        apply Runs.plain; rfl; simp only [v,a]; threadOut C
        rfl
    · exact (plan ht.toReady i _ _ _ ha hx).mono hp

  apply Runs.use ((shapeIn C n m r).repr (K:=ℚ) (D,d,w,c,l,y))
  · apply Runs.pair hf
    iterate 3
      apply Runs.pair
      · apply Runs.plain; rfl; threadOut C
        rfl
    apply Runs.pair
    · apply Runs.seq (y:=(seeIn C n m r).repr (K:=ℚ) (D,d.2.1))
      · apply Runs.pair hf
        apply Runs.plain; rfl; threadOut C
        rfl
      · exact (see ht D _ he).mono hr
    · apply Runs.seq (y:=(seeIn C n m r).repr (K:=ℚ) (B,p))
      · apply Runs.pair hg
        apply Runs.seq (y:=(Dense.retouch n).repr (K:=ℚ) (H,d.2.1,d.2.2.2,c,e))
        · apply Runs.pair hh
          apply Runs.plain; rfl; threadOut C
          rfl
        · exact Dense.polish C L H d.2.1 d.2.2.2 c e hd
      · exact (see ht B _ (planWhole i _ _ _ ha hx).held).mono hr
  · exact shape L ht hu D d w c l y he hd (hd.see T.lens D) hr

end WLMI.ThreadBits.Wide
