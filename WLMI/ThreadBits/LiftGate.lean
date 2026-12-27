import WLMI.ThreadBits.Clipped

/-! # The all-tape return guard with its own board, lens selections and support tests -/
noncomputable section
namespace WLMI.ThreadBits.Wide
open WLMI.History WLMI.Height WLMI.Gauss WLMI.Skin WLMI.Flag
open WLMI.Twin (tree vec same)
variable {K : Type} [Field K] [DecidableEq K]
variable {n m r t b k a d s c u j l : ℕ} {C : Machine K} {F : MM.Family a a a (a+a+d)}

open WLMI.Model WLMI.Model.Build
abbrev wCheck (C : Machine K) (n m r : ℕ) :=
  Twin.pair (Shape.pack C (n+m) r) (Twin.pair (Shape.memo n) (vec (Fin m) C.link))
def replyFee (C : Machine K) (F : MM.Family a a a (a+a+d)) (n r b j : ℕ) :=
  1 + buildFee C F n r b j + reachFee C F r (boardBits C n r b j)

theorem get {T : Kit K n r t} (ht : Returning C F T) (D : Board K n r) (p : Price n)
    (h : Table C.g D.Y b) (hk : reachFee C F r b ≤ k)
    {x : V} {f q : Twin.Tree}
    (hf : Runs C k f x ((board C n r).repr D))
    (hq : Runs C k q x ((Shape.price n).repr p)) :
    Runs C k (.seq (.pair (.seq (.seq f (.atom .snd)) (.atom .fst))
        (.seq q (tree (redCode (K:=K) (n:=n)).program))) (tree T.lens.code.program))
      x ((result C r).repr (T.lens.find D.Y (Board.rd p))) := by
  apply Runs.seq (y:=(Picker.matrixWeight C n r).repr (K:=ℚ) (D.Y,Board.rd p))
  · apply Runs.pair
    · exact (hf.seq (Inverse.right C _ _)).seq (Inverse.left C _ _)
    · exact hq.seq ⟨C.free rfl,C.repr (p:=redCode)
        (Twin.Proofs.WLMI.Skin.redCode C.link) p⟩
  · exact (query ht _ _ h).mono ((le_max_left ..).trans hk)

set_option maxHeartbeats 750000
set_option maxRecDepth 4096

theorem test {T : Kit K (n+m) r t} (ht : Returning C F T) (i : Fin (n+m))
    (z : Height.Test.WIn K n m r) (ha : PackOK C.g j b z.1) (hx : Letters C.g z.2.2 j)
    (hk : replyFee C F (n+m) r b j ≤ k) :
    C.safe k (tree (Height.Test.wideCode (n:=n) (m:=m) T i).program)
      ((wCheck C n m r).repr z) := by
  let a := atom (.fst (X:=Pack K (n+m) r) (Y:=Memo n × Vec K m)) (K:=K)
  let v := atom (.snd (X:=Pack K (n+m) r) (Y:=Memo n × Vec K m)) (K:=K)
  let f := (pair a (pair v.proj₁.proj₁ v.proj₂)).seq (planCode T i)
  let y := (pair f v.proj₁.proj₂.proj₁).seq (seeCode T)
  let q := (pair v.proj₁.proj₂.proj₁ y).seq stretchCode
  let D := Skin.plan i z.1 z.2.1.1 z.2.2
  let t := z.2.1.2.1
  let w : Wt m := Skin.see T.lens D t
  let p := Flag.stretch t w
  let x := (wCheck C n m r).repr (K:=ℚ) z
  have hd : Held C (n+m) r (boardBits C (n+m) r b j) j D :=
    (planWhole i _ _ _ ha hx).held
  have hr : reachFee C F r (boardBits C (n+m) r b j) ≤ k := by unfold replyFee at hk; omega
  have hf : Runs C k (tree f.program) x ((board C (n+m) r).repr D) := by
    apply Runs.seq (y:=(parts C n r m).repr (K:=ℚ) (z.1,z.2.1.1,z.2.2))
    · apply Runs.plain; rfl; simp only [a,v]; threadOut C
      rfl
    · exact (plan ht.toReady i _ _ _ ha hx).mono (by unfold replyFee at hk; omega)


  have hw : Runs C k (tree v.proj₁.proj₂.proj₁.program) x ((Shape.price n).repr t) := by
    apply Runs.plain; rfl; simp only [v]; threadOut C
    rfl
  have hy : Runs C k (tree y.program) x ((Shape.wt m).repr w) :=
    (hf.pair hw).seq ((see ht D t hd).mono hr)
  have hq : Runs C k (tree q.program) x ((Shape.price (n+m)).repr p) :=
    (hw.pair hy).seq (stretch C t w)
  let M := T.lens.find D.Y (Board.rd p)
  let z' : TrimIn K (n+m) r := (D,Skin.target z.2.1.1 t w,p,M)
  apply C.branch _ _ (C.free rfl)
  · exact C.seq (C.pair (C.free rfl) hf.check) (C.free rfl)
  · apply Runs.use ((trimIn C (n+m) r).repr (K:=ℚ) z')
    · apply Runs.pair hf
      apply Runs.pair
      · apply Runs.seq (y:=.prod ((Shape.memo n).repr z.2.1) ((Shape.wt m).repr w))
        · apply Runs.pair _ hy
          apply Runs.plain; rfl; threadOut C
          rfl
        · exact row C z.2.1 w
      · exact hq.pair (get ht D p hd.back hr hf hq)
    · exact inspect ht z' hd.front ((le_max_right ..).trans hr) (by unfold replyFee at hk; omega)

end WLMI.ThreadBits.Wide
