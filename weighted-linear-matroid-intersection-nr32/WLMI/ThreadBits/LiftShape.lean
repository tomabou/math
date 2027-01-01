import WLMI.ThreadBits.LiftGate
import WLMI.ColorHeight.DenseReply

/-! # The mask and price operations performed after seeing the two lens outputs -/
noncomputable section
namespace WLMI.ThreadBits.Wide
open WLMI.History WLMI.Height WLMI.Gauss WLMI.Skin WLMI.Flag
open WLMI.Twin (tree vec same)
variable {K : Type} [Field K] [DecidableEq K]
variable {n m r t b k a d s c u j l : ℕ} {C : Machine K} {F : MM.Family a a a (a+a+d)}

open WLMI.Model WLMI.Model.Build WLMI.BodyHeight

abbrev full (n m : ℕ) := Twin.pair (Shape.memo n)
  (Twin.pair (Shape.wt (n+m)) (Twin.pair (same (A:=ℝ)) (Twin.pair (Shape.wt m) (Shape.wt m))))
abbrev shapeIn (C : Machine K) (n m r : ℕ) := Twin.pair (board C (n+m) r) (full n m)
def LookupSafe (C : Machine K) (U : Lookup K n m u) (k : ℕ) :=
  ∀ x, C.safe k (tree U.program) x

set_option maxHeartbeats 750000
set_option maxRecDepth 4096

theorem shape {T : Kit K (n+m) r t} (L : Laws C) (ht : Returning C F T)
    {U : Lookup K n m u} (hu : LookupSafe C U k)
    (D : Board K (n+m) r) (d : Memo n) (w : Wt (n+m)) (c : ℝ) (y v : Wt m)
    (hd : Held C (n+m) r b j D) (hd' : Ranks k d.2.1)
    (hy : Args (Priced k) ((Shape.wt m).repr y)) (hr : reachFee C F r b ≤ k) :
    C.safe k (tree (shapeCode T U).program) ((shapeIn C n m r).repr (D,d,w,c,y,v)) := by
  let z := atom (.snd (X:=Board K (n+m) r) (Y:=FullIn n m)) (K:=K)
  let l := z.proj₂.proj₂.proj₂.proj₁
  let s := (pair z.proj₁.proj₂.proj₁ l).seq stretchCode
  let x := (shapeIn C n m r).repr (K:=ℚ) (D,d,w,c,y,v)
  let p := Flag.stretch d.2.1 y
  let M := T.lens.find D.Y (Board.rd p)
  let z' : TrimIn K (n+m) r := (D,Skin.target d.1 d.2.1 y,p,M)


  have hs : Runs C k (tree s.program) x ((Shape.price (n+m)).repr p) := by
    apply Runs.seq (y:=.prod ((Shape.price n).repr d.2.1) ((Shape.wt m).repr y))
    · apply Runs.plain; rfl; simp only [l,z]; threadOut C
      rfl
    · exact stretch C d.2.1 y
  have hf : Runs C k (.atom .fst) x ((board C (n+m) r).repr D) := Inverse.left C _ _
  apply C.pair
  · apply Runs.use ((trimIn C (n+m) r).repr (K:=ℚ) z')
    · apply Runs.pair hf
      apply Runs.pair
      · apply Runs.seq (y:=.prod ((Shape.memo n).repr d) ((Shape.wt m).repr y))
        · apply Runs.plain; rfl; threadOut C
          rfl
        · exact row C d y
      · exact hs.pair (get ht D p hd.back hr hf hs)
    · exact clip ht z' hd (ht.selects _ _) ((le_max_right ..).trans hr)
        ((le_max_right ..).trans ((le_max_left ..).trans hr))
  · apply C.pair hs.check
    apply C.pair
    · exact C.seq (C.free rfl) (hu _)
    · apply C.seq (C.free rfl)
      apply L.rank_lift (q:=n) (m:=m)
      · threadOut C; exact hd'.args
      · threadOut C; exact hy

end WLMI.ThreadBits.Wide
