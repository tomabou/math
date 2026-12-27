import WLMI.ThreadBits.CloseDense
import WLMI.ThreadBits.ProposeDense

/-! # Dense iterations with the same invariant before and after each child call -/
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

theorem cycles (h : GlassReady C O j T) (L : Laws C) (eT : MirrorsGlass C T)
    {p : Flag.Begin K n l} {q : Jet K (Flag.New K n l) (Flag.Ending K n l)}
    (ep : Joint C.link (Shape.dRound C n l) (Shape.dOpened C n) p p)
    (eq : Joint C.link (Shape.dNew C n l) (Shape.dEnd C n l) q q)
    (hp : DenseOpening C O j p) (hq : DenseClosing C O j i q)
    (hi : n+n ≤ 2^i) (m : ℕ) :
    SolvedDense C O j i
      ((Jet.many (p.carry.link q) (Flag.undoCode T) Flag.backupD m).input Flag.fromZero) := by
  let step := p.carry.link q
  have ea := Twin.Proofs.WLMI.LV.Jet.carry C.link _ _ p p ep
  have es : Joint C.link (Shape.dRound C n l) (Shape.dEnd C n l) step step :=
    Twin.Proofs.WLMI.LV.Jet.link C.link _ _ _ _ _ ea _ _ eq
  have er := Twin.Proofs.WLMI.Flag.undoCode C.link T T eT
  have ef := Twin.Proofs.WLMI.Flag.backupD (n:=n) (l:=l) C.link
  have ha : ∀ x, O.dRound x → JTrace C j step ((Shape.dRound C n l).repr x) := by
    intro x hx
    exact JTrace.link L ea (hp.check x hx).carry (fun v => hq.check _ (hp.maps x hx v))
  constructor
  · intro x hx
    apply JTrace.input Flag.fromZero x (Twin.Proofs.WLMI.Flag.fromZero C.link) (C.free rfl)
    exact JTrace.many L (Flag.undoCode T) Flag.backupD es er ef (Maps.link hp.maps hq.maps)
      ha (fun _ _ => C.free rfl) (h.undo eT) m hx
  · intro x v
    have ht : ∀ y w, RightRank i (out step y w) := by
      intro y w
      unfold step at w ⊢
      erw [Flow.link]
      exact hq.output _ _
    erw [Flow.input]
    exact ranked_many Flag.backupD (Flag.undoCode T) ht (fun _ => Ranks.graft _ hi)
      _ Ranks.zero m v

end GlassReady
end WLMI.ThreadBits
