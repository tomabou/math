import WLMI.ThreadBits.SaveDense
import WLMI.ThreadBits.Reports

/-! # Passing the actual child output to the dense correction -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace WLMI.ThreadBits
open History Height Height.Flow LV WLMI.Gauss WLMI.Flag WLMI.Skin Model
open Twin (Joint tree)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r l t a b c u J j k g D m i s d e : ℕ}
    {O : Origin K l r} {P : Policy}

namespace GlassReady
variable {T : Glass K n t}

theorem finish (h : GlassReady C O j T) (L : Laws C)
    (he : P.error ≤ j) (hm : P.margin ≤ j)
    {p : Flag.Call K n l} {q : Flag.Return K n l}
    (ep : Joint C.link (Shape.dIn C n l) (Shape.memo n) p p)
    (hp : Dense C O j p) (hq : SendDense C O j q)
    (x : Flag.Pending K n l) (hx : O.dNew x.1) :
    JTrace C j (Flag.finish T P p q) ((Shape.dPending C n l).repr x) := by
  have hv := O.dOffered (x:=x) hx
  have eo := Twin.Proofs.WLMI.Flag.offerToCode (n:=n) (l:=l) C.link
  apply JTrace.branch Flag.terminal (C.free rfl)
  · have eu := Twin.Proofs.WLMI.LV.Jet.input C.link _ _ _ p p ep _ _ eo
    have ev := Twin.Proofs.WLMI.LV.Jet.carry C.link _ _ _ _ eu
    apply JTrace.post L ev (JTrace.input Flag.offerToCode x eo (C.free rfl) (hp _ hv)).carry
    intro v
    erw [Flow.carry]
    exact h.last L he hm x hx _
  · exact JTrace.follow (Flag.againCode P t)
      (JTrace.input Flag.offerToCode x eo (C.free rfl) (hq _ hv)).carry (again L he hm)

end GlassReady
end WLMI.ThreadBits
