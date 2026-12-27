import WLMI.ThreadBits.Twice
import WLMI.ThreadBits.Start

/-! # Both calls of the solver and their actual common initialization -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
namespace WLMI.ThreadBits
open History Height LV Epilogue Skin.Final FieldHeight
open Twin (Joint tree)
variable {R : Resources} {r n k j l b t : ℕ}
  {K : Type} [Field K] [DecidableEq K] {C : Machine K}

def origin (r' : ℕ) (s : Flag.Alphabet K l) (x : Input K r n) : Origin K l r' :=
  ⟨n,r,Matrix.of x.1,Matrix.of x.2.1,s⟩

theorem opening_trace (L : Laws C) (Q : MM.Square) (hr : 0 < r) {r' : ℕ} (hm : r ≤ r')
    (s : Flag.Alphabet K l) (x : Input K r (Dummy.size r n))
    (p : Skin.Call K (Dummy.size r n) r' l)
    (hp : Joint C.link (Shape.wIn C _ _ _) (Shape.memo _) p p)
    (hw : Wide C (origin r' s x) k p)
    (ha : Table C.g (Matrix.of x.1) b) (hb : Table C.g (Matrix.of x.2.1) b)
    (hs : Letters C.g (Flag.letter s) j)
    (hj : Start.price C Q (Dummy.size r n) r b j ≤ k) :
    JTrace C k
      ((Flag.randomize (startCode (l:=l) (startKit Q hr n) r')).link (Skin.Split.twice p))
      ((C.withLetters r (Dummy.size r n) l).repr (s,x)) := by
  let T := startKit (K:=K) Q hr n
  let A := startCode (l:=l) T r'
  have hA := Twin.Proofs.WLMI.Flag.randomize C.link (C.withLetters r (Dummy.size r n) l)
    (Shape.request C _ _ _) A A (Twin.Proofs.WLMI.Skin.Final.startCode C.link T T
      (Twin.Proofs.WLMI.Skin.Final.startKit Q C.link hr n) r')
  apply JTrace.link L hA
  · apply JTrace.randomize
    intro v
    exact C.mono (Start.startCode C L Q hr r' s x v ha hb hs) hj
  intro v
  exact hw.twice L hp _ ((origin r' s x).start T hm x.2.2 v)

end WLMI.ThreadBits
