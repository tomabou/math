import WLMI.ColorHeight.DenseReadout

/-! # The complete price return with both dense normalizations -/
noncomputable section
namespace WLMI.ThreadBits.Dense
open WLMI.History WLMI.Height WLMI.Flag WLMI.BodyHeight
open WLMI.Twin (tree vec same)
variable {K : Type} [Field K] [DecidableEq K] (C : Machine K)
variable {n m b j t k l : ℕ} {price : ℕ → ℕ}

abbrev retouch (n : ℕ) := Twin.pair (colors n) (Twin.pair (ranks n)
  (Twin.pair (ranks n) (Twin.pair (same (A:=ℝ)) (same (A:=ℝ)))))

theorem polish (L : Laws C) (a : Colors n) (p q : Price n) (u v : ℝ)
    (hp : Ranks k p) :
    Runs C k (tree (Flag.touchCode (K:=K) (n:=n)).program) ((retouch n).repr (a,p,q,u,v))
      ((ranks n).repr (changeColor a p q u v)) :=
  ⟨L.rank_polish (q:=n) hp.args,C.repr (p:=Flag.touchCode)
    (Twin.Proofs.WLMI.Flag.touchCode C.link) (a,p,q,u,v)⟩

theorem head (a : Colors (n+m)) :
    Runs C k (tree (Flag.headCode (K:=K) (X:=Bool) (n:=n) (m:=m)).program)
      ((colors (n+m)).repr a) ((colors n).repr (headV (n:=n) (m:=m) a)) :=
  ⟨C.free rfl,C.repr (p:=Flag.headCode (n:=n) (m:=m))
    (Twin.Proofs.WLMI.Flag.headCode C.link same) a⟩

set_option maxHeartbeats 1000000 in
theorem note (L : Laws C) {T : Glass K (n+m) t} (ht : Ready C T price)
    (A : Family K (n+m)) (d : Memo n) (w : Wt (n+m)) (h : Colors (n+m))
    (u v : ℝ) (x : Flag.Vec K m) (ha : Table C.g A b) (hx : Letters C.g x j)
    (hc : charge C price b j ≤ k) (hr : Ranks k d.2.1) :
    C.safe k (tree (Height.Local.noteCode (n:=n) (m:=m) T).program)
      ((bundle C n m).repr (A,d,w,h,u,v,x)) := by
  let H := Flag.frame A d.1 x
  let a : Colors n := headV (n:=n) (m:=m) h
  let J := Flag.frame A a x
  let z := changeColor a d.2.1 d.2.2.2 u v
  apply Runs.use (.prod ((bundle C n m).repr (A,d,w,h,u,v,x)) ((family C (n+m)).repr H))
  · apply Runs.pair
    · exact Runs.plain rfl (C.out_copy _)
    · apply Runs.seq (y:=(axes C n m).repr (A,d.1,x))
      · apply Runs.plain; rfl; threadOut C
        rfl
      · exact (frame C ht A d.1 x ha hx).mono hc
  · apply Runs.use ((data C n m).repr (A,x,H,d,w,u,Flag.rates H d.2.1,Flag.rates J z))
    · iterate 6
        apply Runs.pair
        · apply Runs.plain; rfl; threadOut C <;> rfl
      apply Runs.pair
      · apply Runs.seq (y:=.prod ((family C (n+m)).repr H) ((ranks n).repr d.2.1))
        · apply Runs.plain; rfl; threadOut C
          rfl
        · exact rate C H d.2.1
      · apply Runs.seq (y:=(bundle C n m).repr (A,d,w,h,u,v,x))
        · exact Runs.plain rfl (C.out_fst _)
        apply Runs.seq (y:=.prod ((family C (n+m)).repr J) ((ranks n).repr z))
        · apply Runs.pair
          · apply Runs.seq (y:=(axes C n m).repr (A,a,x))
            · apply Runs.pair
              · exact Runs.plain rfl (C.out_fst _)
              · apply Runs.pair
                · apply Runs.seq (y:=(colors (n+m)).repr h)
                  · apply Runs.plain; rfl; threadOut C
                    rfl
                  · exact head C h
                · apply Runs.plain; rfl; threadOut C
                  rfl
            · exact (frame C ht A a x ha hx).mono hc
          · apply Runs.seq (y:=(retouch n).repr (a,d.2.1,d.2.2.2,u,v))
            · apply Runs.pair
              · apply Runs.seq (y:=(colors (n+m)).repr h)
                · apply Runs.plain; rfl; threadOut C
                  rfl
                · exact head C h
              · apply Runs.plain; rfl; threadOut C
                rfl
            · exact polish C L a d.2.1 d.2.2.2 u v hr
        · exact rate C J z
    · exact filtered C L A x H d w u (Flag.rates H d.2.1) (Flag.rates J z) hx
        ((le_max_left ..).trans hc) hr (hr.rates H)

end WLMI.ThreadBits.Dense
