import WLMI.ThreadBits.Inspection

/-! # Both sides of the mixed factorization are filtered at a price cut -/
noncomputable section
namespace WLMI.ThreadBits.Wide
open WLMI.History WLMI.Height WLMI.Gauss WLMI.Skin WLMI.Flag
open WLMI.Twin (tree vec same)
variable {K : Type} [Field K] [DecidableEq K]
variable {n m r t b k a d s c u j l : ℕ} {C : Machine K} {F : MM.Family a a a (a+a+d)}

theorem clip {T : Kit K n r t} (ht : Returning C F T) (z : TrimIn K n r)
    (h : Held C n r b j z.1) (hs : Chosen z.1.Y z.2.2.2.1)
    (hk : Product.fee C F.rule (r+r) b ≤ k) (hl : Inverse.price C F (r+r) b ≤ k) :
    C.safe k (tree (clipCode T).program) ((trimIn C n r).repr z) := by
  let N := z.2.2.2.1
  apply C.pair
  · apply C.seq _ (C.free rfl)
    apply C.pair _ (C.free rfl)
    apply Runs.use (.prod (C.matrix z.1.X) (C.matrix N))
    · apply Runs.plain; rfl; threadOut C
      rfl
    · exact C.mono (ht.one.front _ _ h.front) hk
  · apply C.pair _ (C.free rfl)
    apply C.seq _ (C.free rfl)
    apply C.pair _ (C.free rfl)
    apply Runs.use (.prod (C.matrix (N⁻¹ : Sq K r)) (C.matrix z.1.Y))
    · apply Runs.pair
      · apply Runs.seq (y:=C.matrix N)
        · apply Runs.plain; rfl; threadOut C
          rfl
        · exact (ht.one.invert N (chosenTable h.back hs)).mono hl
      · apply Runs.plain; rfl; threadOut C
        rfl
    · exact C.mono (ht.back _ _ h.back) hk

theorem row (C : Machine K) (d : Memo n) (y : Wt m) :
    Runs C k (tree (rowCode (K:=K) (n:=n) (m:=m)).program)
      (.prod ((Shape.memo n).repr d) ((Shape.wt m).repr y))
      ((Shape.wt (n+m)).repr (Skin.target d.1 d.2.1 y)) :=
  ⟨C.free rfl,C.repr (p:=rowCode) (Twin.Proofs.WLMI.Flag.rowCode C.link) (d,y)⟩

theorem stretch (C : Machine K) (p : Price n) (y : Wt m) :
    Runs C k (tree (stretchCode (K:=K) (n:=n) (m:=m)).program)
      (.prod ((Shape.price n).repr p) ((Shape.wt m).repr y))
      ((Shape.price (n+m)).repr (Flag.stretch p y)) :=
  ⟨C.free rfl,C.repr (p:=stretchCode) (Twin.Proofs.WLMI.Flag.stretchCode C.link) (p,y)⟩

end WLMI.ThreadBits.Wide
