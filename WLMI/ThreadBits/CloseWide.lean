import WLMI.ThreadBits.ApplyWide
import WLMI.ThreadBits.Handles

/-! # Both the terminal and continuing branches under a common allowance -/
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

theorem finish (h : Equipped C O j i T) (L : Laws C)
    (eT : Twin.Records.WLMI.Skin.Split.Tools C.link T T)
    {p : Skin.Call K n r l} {q : Skin.Return K n r l}
    (ep : Joint C.link (Shape.wIn C n r l) (Shape.memo n) p p)
    (hp : Wide C O j p) (hq : SendWide C O j q)
    (x : Split.Pending K n r l) (hx : O.wPending x) :
    JTrace C j (Split.finish T p q) ((Shape.wPending C n r l).repr x) := by
  have hv := O.wOffered hx
  have eo := Twin.Proofs.WLMI.Skin.Split.offerToCode (n:=n) (l:=l) (r:=r) C.link
  apply JTrace.branch Split.terminal (C.free rfl)
  · apply JTrace.exit Split.report _ rfl
    let u := (p.input Split.offerToCode).carry.applyB (Split.lastCodeD T)
    have eu : Joint C.link (Shape.wPending C n r l)
        (Twin.pair (Shape.kept C n r l) (Shape.memo n)) u u := by
      unfold u
      exact Twin.Proofs.WLMI.ThreadBits.lastInput C.link T T eT p p ep
    apply JTrace.link L eu
    · apply JTrace.follow _ _ (h.last L)
      exact (JTrace.input Split.offerToCode x eo (C.free rfl) (hp _ hv)).carry
    · intro v
      unfold u
      erw [Flow.post,Flow.carry]
      exact h.kept _ (O.wSaved hx _ _) _
  · exact JTrace.follow (Split.againCode T)
      (JTrace.input Split.offerToCode x eo (C.free rfl) (hq _ hv)).carry (h.again L)

end Equipped
end WLMI.ThreadBits
