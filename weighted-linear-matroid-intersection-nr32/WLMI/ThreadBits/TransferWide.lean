import WLMI.ThreadBits.TransferReply

/-! # The complete wide round including failure and restoration of the saved parent -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace WLMI.ThreadBits
open History Height Height.Flow LV WLMI.Gauss WLMI.Flag WLMI.Skin Model
open Twin (Joint tree world)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r l t a b c u J j k g D m i s d e q : ℕ}
    {O : Origin K l r} {P Q : Policy}

namespace Transfer
variable {d' : ℕ} {F : MM.Family a a a (a+a+d')} {T : Kit K (n+m) r t} {p : Skin.Call K n r l}
  {U : Lookup K n m u}

def wideFee (C : Machine K) (F : MM.Family a a a (a+a+d')) (O : Origin K l r) (i n : ℕ) :=
  max (firstFee C F O i n)
    (Wide.rebaseFee C F n r (Wide.replyBits C n r (heightAt C O i) i) i)

theorem roundW (L : Laws C) (h : Roots C O i) (ht : Wide.Returning C F T)
    (f : Fin (n+m)) (ep : Joint C.link (Shape.wIn C n r l) (Shape.memo n) p p)
    (hp : SolvedWide C O j i p) (eu : LookupJoint C U) (hu : Wide.LookupSafe C U j)
    (hc : wideFee C F O i (n+m) ≤ j) (hq : q ≤ j) (he : e ≤ j)
    (x : Skin.Message K (n+m) r l) (hx : O.wIn x) :
    JTrace C j (Test.roundW T f U (Height.Local.pass p) q e) ((Shape.wIn C (n+m) r l).repr x) := by
  obtain ⟨hc,hf⟩ := max_le_iff.mp hc
  apply JTrace.bind L (nextJoint (f:=f) (q:=q) (e:=e) ht ep eu)
    (next_checked L h ht ep hp hu hc hq he x hx)
  intro v y hy
  obtain ⟨hs,hd⟩ := next_safe (f:=f) (U:=U) (q:=q) (e:=e) h ht hp x hx v y hy
  have h' : Letters C.g (letter y.1) i := by rw [hs,hx.1]; exact h.letters
  apply JTrace.randomize; intro w
  exact C.mono (Wide.finish ht.toReady (y,w) hd h').check hf

theorem wRound (L : Laws C) (h : Roots C O i) (ht : Wide.Returning C F T)
    (f : Fin (n+m)) (ep : Joint C.link (Shape.wIn C n r l) (Shape.memo n) p p)
    (hp : SolvedWide C O j i p) (eu : LookupJoint C U) (hu : Wide.LookupSafe C U j)
    (hc : wideFee C F O i (n+m) ≤ j) (hq : q ≤ j) (he : e ≤ j) :
    SendWide C O j (Height.Local.wideCall T f U p q e) := by
  intro x hx
  exact JTrace.follow _ (roundW L h ht f ep hp eu hu hc hq he x hx).carry (fun _ => C.free rfl)

end Transfer
end WLMI.ThreadBits
