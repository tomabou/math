import WLMI.ThreadBits.Reports
import WLMI.ThreadBits.Proposal
import WLMI.ThreadBits.CloseWide
import WLMI.ThreadBits.Restore

/-! # Checking all iterations of the actual factored-chart loop -/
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

theorem cycles (h : Equipped C O j i T) (L : Laws C)
    (eT : Twin.Records.WLMI.Skin.Split.Tools C.link T T)
    {p q : Skin.Return K n r l} {z : Skin.Call K n r l}
    (ep : Joint C.link (Shape.wIn C n r l) (Shape.wOut C n r) p p)
    (ez : Joint C.link (Shape.wIn C n r l) (Shape.memo n) z z)
    (eq : Joint C.link (Shape.wIn C n r l) (Shape.wOut C n r) q q)
    (ap : O.wCut p) (aq : O.wCut q)
    (hp : SendWide C O j p) (hz : Wide C O j z) (hq : SendWide C O j q)
    (m : ℕ) :
    SolvedWide C O j i
      ((Jet.nest ((Split.openStage T p).link (T.plot.link (Split.finish T z q)))
        (Split.restore T) Split.backupD m).input Split.fromZero) := by
  let step := (Split.openStage T p).link (T.plot.link (Split.finish T z q))
  have ea := Twin.Proofs.WLMI.Skin.Split.openStage C.link T T eT p p ep
  have eb := Twin.Proofs.WLMI.Skin.Split.Tools.plot C.link T T eT
  have ec := Twin.Proofs.WLMI.Skin.Split.finish C.link T T eT z z ez q q eq
  have es : Joint C.link (Shape.wRound C n r l) (Shape.wEnd C n r l) step step :=
    Twin.Proofs.WLMI.LV.Jet.link C.link _ _ _ _ _ ea _ _
      (Twin.Proofs.WLMI.LV.Jet.link C.link _ _ _ _ _ eb _ _ ec)
  have er := Twin.Proofs.WLMI.Skin.Split.restore C.link T T eT
  have ef := Twin.Proofs.WLMI.Skin.Split.backupD (n:=n) (r:=r) (l:=l) C.link
  have ha : ∀ x, O.wRound x → JTrace C j step ((Shape.wRound C n r l).repr x) := by
    intro x hx
    apply JTrace.link L ea (h.first L eT hp x hx)
    intro v
    have hy := O.wOpen T ap x hx v
    apply JTrace.link L eb (h.plot _ hy)
    intro w
    exact h.finish L eT ez hz hq _ (h.maps _ hy w)
  constructor
  · intro x hx
    apply JTrace.input Split.fromZero x (Twin.Proofs.WLMI.Skin.Split.fromZero C.link) (C.free rfl)
    exact JTrace.nest L (Split.restore T) Split.backupD es er ef (O.wStage h.maps ap z aq)
      ha (fun _ _ => C.free rfl) (h.restore L eT) m hx
  · intro x v
    have ht : ∀ y w, RightRank i (out step y w) := by
      intro y w
      unfold step at w ⊢
      erw [Flow.link,Flow.link]
      exact ranks_wClose h.ranked z q _ _
    erw [Flow.input]
    exact ranked_nest Split.backupD (Split.restore T) ht (ranks_restore h.ranked) _ Ranks.zero m v

end Equipped
end WLMI.ThreadBits
