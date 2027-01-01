import WLMI.ThreadBits.Visits

/-! # Passing the actual first answer to the second optimization call -/
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 8192
namespace WLMI.ThreadBits
open History Height LV WLMI.Flag WLMI.Skin
open Twin (Joint tree)
variable {K : Type} [Field K] [DecidableEq K] {n r l k j : ℕ}
  {O : Origin K l r} {C : Machine K} {p : Skin.Call K n r l}

theorem Wide.twice (h : Wide C O k p) (L : Laws C)
    (hp : Joint C.link (Shape.wIn C n r l) (Shape.memo n) p p)
    (x : Split.Request K n r l) (hx : x.1 = O.s ∧ O.wide x.2.1) :
    JTrace C k (Split.twice p) ((Shape.request C n r l).repr x) := by
  have h₁ : O.wIn (Split.beginMsg x) := hx
  have hc := Twin.Proofs.WLMI.LV.Jet.carry C.link _ _ p p hp
  apply JTrace.input Split.beginMsgCode x (Twin.Proofs.WLMI.Skin.Split.beginMsgCode C.link)
    (C.free rfl)
  apply JTrace.link L hc (h _ h₁).carry
  intro v
  rw [Flow.carry]
  apply JTrace.input Split.againMsgCode _ (Twin.Proofs.WLMI.Skin.Split.againMsgCode C.link)
    (C.free rfl)
  exact JTrace.exit Split.saveCode (h _ (show O.wIn (Split.againMsg
    (Split.beginMsg x,Flow.out p (Split.beginMsg x) v)) from hx)).carry rfl

end WLMI.ThreadBits
