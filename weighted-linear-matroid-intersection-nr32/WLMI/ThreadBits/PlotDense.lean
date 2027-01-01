import WLMI.ThreadBits.CloseDense
import WLMI.ThreadBits.ProposeDense

/-! # From the price planner to both dense continuations -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace WLMI.ThreadBits
open History Height Height.Flow LV WLMI.Gauss WLMI.Flag WLMI.Skin Model
open Twin (Joint tree)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r l t a b c u J j k g D m i s d e : ℕ}
    {O : Origin K l r} {P : Policy}

open Twin (world)
variable {v z : ℕ}

theorem dClose (L : Laws C) (T : ∀ o : Twin.World, Glass o.El n t) (eT : coherent% T)
    (F : ∀ o : Twin.World, Families o.El n J) (eF : coherent% F)
    (hg : sizeOK P n J D g) (p : Flag.CallBound n l P (some g) a b c)
    (q : Flag.Adaptive n l P g u z v d) (k : ℕ)
    (h : GlassReady C O j (T (world K))) (he : P.error ≤ j) (hm : P.margin ≤ j)
    (hi : n+n ≤ 2^i) (hf : PlansCode C j (F (world K)) D k)
    (aq : O.dCut (q.program (world K))) (hp : Dense C O j (p.program (world K)))
    (hq : SendDense C O j (q.program (world K))) :
    DenseClosing C O j i ((Flag.closing_ok T eT F eF hg p q k).program (world K)) := by
  refine ⟨O.dClosing (o:=world K) T eT F eF hg p q k aq,?_,?_⟩
  · intro x hx
    have ef := Twin.Proofs.WLMI.Flag.planInput (l:=l) C.link (F (world K)) (F (world K))
      (eF (world K) (world K) C.link) D k
    apply JTrace.input (Flag.planInput _ D k) x ef
    · exact C.pair (C.free rfl) (C.seq (C.free rfl) (hf _))
    exact h.finish L he hm (p.joint (world K) (world K) C.link) hp hq _ hx

  · intro x v
    change RightRank i (out ((Flag.finish (T (world K)) P (p.program (world K))
      (q.program (world K))).input (Flag.planInput (F (world K)) D k)) x v)
    erw [Flow.input]
    exact ranks_dClose _ P _ _ hi _ _

end WLMI.ThreadBits
