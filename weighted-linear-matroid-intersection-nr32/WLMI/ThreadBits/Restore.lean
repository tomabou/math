import WLMI.ThreadBits.Handles

/-! # The low-rank loop returns through both saved charts in order -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace WLMI.ThreadBits
open History Height Height.Flow LV WLMI.Gauss WLMI.Flag WLMI.Skin Model
open Twin (Joint tree)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r l t a b c u J j k g D m i s d e : ℕ}
    {O : Origin K l r} {P : Policy}
variable {T : Split.Tools K n r l P k J g t b}

namespace Equipped

open Model.Build

theorem restore (h : Equipped C O j i T) (L : Laws C)
    (eT : Twin.Records.WLMI.Skin.Split.Tools C.link T T)
    (z : Split.Both K n r l) (hz : O.wFrames z) (y : Memo n) :
    JTrace C j (Split.restore T) (.prod ((Shape.wBoth C n r l).repr z) ((Shape.memo n).repr y)) := by
  let A : Twin.Link (Split.Both K n r l × Memo n) (Split.Both K n r l × Memo n) :=
    Twin.pair (Shape.wBoth C n r l) (Shape.memo n)
  let X := Split.Both K n r l
  let p := (T.sew.input
    (pair (atom (.fst (X:=X) (Y:=Memo n))).proj₂ (atom .snd))).carry
  have hp : Joint C.link A (Twin.pair A (Shape.memo n)) p p := by
    unfold p
    exact Twin.Proofs.WLMI.ThreadBits.restoreHead C.link T T eT
  apply JTrace.link L hp (u:=(z,y))
  · apply JTrace.carry
    apply JTrace.inputValue _ _ (h.kept z.2 hz.2 y)
    apply Runs.plain
    · rfl
    · erw [C.out_pair,C.out_seq,C.out_fst,C.out_snd,C.out_snd]; rfl
  · intro v
    unfold p
    erw [Flow.carry]
    apply JTrace.inputValue _ _ (h.kept z.1 hz.1 (out (T.sew.input (pair (atom (.fst (X:=X) (Y:=Memo n))).proj₂ (atom .snd))) (z,y) v))
    apply Runs.plain
    · rfl
    · erw [C.out_pair,C.out_seq,C.out_seq,C.out_fst,C.out_fst,C.out_fst,C.out_snd]; rfl

end Equipped
end WLMI.ThreadBits
