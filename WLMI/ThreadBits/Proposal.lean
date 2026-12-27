import WLMI.ThreadBits.Equipment

/-! # Following the solver's actual first proposal through the cut -/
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

theorem first (h : Equipped C O j i T) (L : Laws C)
    (eT : Twin.Records.WLMI.Skin.Split.Tools C.link T T)
    {p : Skin.Return K n r l} (hp : SendWide C O j p)
    (x : Split.Round K n r l) (hx : O.wRound x) :
    JTrace C j (Split.openStage T p) ((Shape.wRound C n r l).repr x) := by
  apply JTrace.carry
  have a := Twin.Proofs.WLMI.Skin.Split.prep C.link T T eT
  apply JTrace.link L a (JTrace.exit Split.askCode (h.initial x hx).carry rfl)
  intro v
  apply JTrace.follow
  · apply JTrace.carry
    unfold Split.prep
    erw [Flow.post,Flow.carry]
    let y := out T.initial x v
    let z := (Split.ask y.1 x.1 y.2).2.2
    apply JTrace.inputValue _ _ (hp z hx)
    apply Runs.plain
    · rfl
    · threadOut C; rfl
  · intro z
    exact C.pair (C.free rfl) (C.seq (C.free rfl) (C.free (h.combine _)))

end Equipped
end WLMI.ThreadBits
