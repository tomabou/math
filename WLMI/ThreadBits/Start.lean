import WLMI.ThreadBits.Initial

/-! # Every compiled start and every word vector, with no distinctness condition -/
noncomputable section
namespace WLMI.ThreadBits.Start
open WLMI.History WLMI.Height WLMI.Gauss
open WLMI.Twin (tree vec same)
variable {K : Type} [Field K] [DecidableEq K]
variable {n r t b j l R k : ℕ}

abbrev words (n l : ℕ) : Twin.Link (Fin n → Flag.Word l) (Fin n → Flag.Word l) :=
  vec (Fin n) (vec (Fin l) same)

theorem draw (C : Machine K) (s : Flag.Alphabet K l) (v : Fin n → Flag.Word l) :
    Runs C k (tree (Flag.drawCode (K:=K) (l:=l) (m:=n)).program)
      (.prod (field C s) ((words n l).repr v)) (field C (Flag.letter s ∘ v)) :=
  ⟨C.free rfl,C.repr (p:=Flag.drawCode) (Twin.Proofs.WLMI.Flag.drawCode C.link) (s,v)⟩

theorem start {C : Machine K} {Q : MM.Square} {T : Skin.Kit K n r t} (ht : Equipped C Q T)
    (R : ℕ) (s : Flag.Alphabet K l) (x : Input K r n) (v : Fin n → Flag.Word l)
    (ha : Table C.g (Matrix.of x.1) b) (hf : Table C.g (Matrix.of x.2.1) b)
    (hs : Letters C.g (Flag.letter s) j) :
    C.safe (price C Q n r b j) (tree (Skin.Final.startCode (l:=l) T R).program)
      (.prod ((C.withLetters r n l).repr (s,x)) ((words n l).repr v)) := by
  apply C.pair
  · exact C.free rfl
  · apply C.pair
    · apply C.seq
      · apply Runs.use (.prod (C.matrix x.1) (.prod (C.matrix x.2.1) (field C (Flag.letter s ∘ v))))
        · apply Runs.pair
          · apply Runs.plain; rfl; threadOut C
            rfl
          · apply Runs.pair
            · apply Runs.plain; rfl; threadOut C
              rfl
            · apply Runs.seq (y:=.prod (field C s) ((words n l).repr v))
              · apply Runs.plain; rfl; threadOut C
                rfl
              · exact draw C s v
        · exact initTrace ht (Matrix.of x.1) (Matrix.of x.2.1) _ ha hf (hs.comp v)
      · exact C.free rfl
    · exact C.free rfl

theorem startCode (C : Machine K) (L : Laws C) (Q : MM.Square) (hr : 0 < r)
    (R : ℕ) (s : Flag.Alphabet K l) (x : Input K r (Dummy.size r n))
    (v : Fin (Dummy.size r n) → Flag.Word l)
    (ha : Table C.g (Matrix.of x.1) b) (hf : Table C.g (Matrix.of x.2.1) b)
    (hs : Letters C.g (Flag.letter s) j) :
    C.safe (price C Q (Dummy.size r n) r b j)
      (tree (Skin.Final.startCode (l:=l) (Skin.Final.startKit (K:=K) Q hr n) R).program)
      (.prod ((C.withLetters r (Dummy.size r n) l).repr (s,x)) ((words (Dummy.size r n) l).repr v)) :=
  start (equip C L Q hr n) R s x v ha hf hs

end WLMI.ThreadBits.Start
