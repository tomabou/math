import WLMI.ThreadBits.Renew

/-! # The guarded projection to the wide child, on every private bit string -/
noncomputable section
namespace WLMI.ThreadBits.Wide
open WLMI.History WLMI.Height WLMI.Gauss WLMI.Skin WLMI.Flag
open WLMI.Twin (tree vec same)
variable {K : Type} [Field K] [DecidableEq K]
variable {n m r t b k a d s c l u j : ℕ} {C : Machine K} {F : MM.Family a a a (a+a+d)}

abbrev weight (n : ℕ) := vec (Fin n) (same (A:=ℝ))
abbrev message (C : Machine K) (n r l : ℕ) := Twin.pair (vec (Fin l) C.link)
  (Twin.pair (pack C n r) (Twin.pair (weight n) (Twin.pair (Dense.colors n) (same (A:=ℝ)))))
abbrev offer (C : Machine K) (n r l : ℕ) := Twin.pair (message C n r l) (Start.words n l)

theorem send {T : Kit K (n+m) r t} (ht : Ready C F T)
    (z : Height.Test.OfferW K (n+m) r l)
    (ha : PackOK C.g j b z.1.2.1) (hs : Letters C.g (Flag.letter z.1.1) j) :
    Runs C (renewFee C F (n+m) r b j)
      (tree (Height.Test.sendWCode (l:=l) (n:=n) (m:=m) T).program)
      ((offer C (n+m) r l).repr z)
      ((Twin.opt (message C n r l)).repr (Height.Test.sendW m z)) := by
  refine ⟨?_,C.repr (p:=Height.Test.sendWCode (l:=l) (n:=n) (m:=m) T)
    (Twin.Proofs.WLMI.Height.Test.sendWCode C.link T T ht.mirror) z⟩
  let x := Flag.letter z.1.1 ∘ z.2
  let q := ((pack C (n+m) r).repr (K:=ℚ) z.1.2.1).prod (Start.field C x)
  have hc := (renew ht z.1.2.1 x ha (hs.comp z.2)).check
  apply C.branch
  · apply C.seq
    · apply C.pair
      · exact C.free rfl
      · apply C.seq
        · apply Runs.use q
          · apply Runs.pair
            · apply Runs.plain; rfl; threadOut C
              rfl
            · apply Runs.seq (y:=.prod (Start.field C z.1.1) ((Start.words (n+m) l).repr z.2))
              · apply Runs.plain; rfl; threadOut C
                rfl
              · exact Start.draw C z.1.1 z.2
          · exact hc
        · exact C.free rfl
    · exact C.free rfl
  · apply C.seq
    · apply C.pair
      · exact C.free rfl
      · apply C.pair
        · apply Runs.use q
          · apply Runs.pair
            · apply Runs.plain; rfl; threadOut C
              rfl
            · apply Runs.seq (y:=.prod (Start.field C z.1.1) ((Start.words (n+m) l).repr z.2))
              · apply Runs.plain; rfl; threadOut C
                rfl
              · exact Start.draw C z.1.1 z.2
          · exact C.seq (C.pair hc (C.free rfl)) (C.free rfl)
        · exact C.free rfl
    · exact C.free rfl
  · exact C.free rfl

end WLMI.ThreadBits.Wide
