import WLMI.ThreadBits.OptionalJet

/-! # The child of a successful guarded descent uses the same origin -/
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

abbrev send (T : Kit K (n+m) r t) :=
  randomize (Test.sendWCode (l:=l) (n:=n) (m:=m) T)
abbrev child (T : Kit K (n+m) r t) (p : Skin.Call K n r l) :=
  Test.retain (Test.bind (send T) (Height.Local.pass p))

theorem sendJoint (ht : Wide.Returning C F T) :
    Joint C.link (Shape.wIn C (n+m) r l) (Twin.opt (Shape.wIn C n r l)) (send T) (send T) :=
  Twin.Proofs.WLMI.Flag.randomize C.link _ _ (Test.sendWCode T) (Test.sendWCode T)
    (Twin.Proofs.WLMI.Height.Test.sendWCode C.link T T ht.mirror)

theorem childJoint (ht : Wide.Returning C F T)
    (ep : Joint C.link (Shape.wIn C n r l) (Shape.memo n) p p) :
    Joint C.link (Shape.wIn C (n+m) r l) (Twin.opt (Wide.written C n m r l))
      (child T p) (child T p) := by
  let z := send (l:=l) (n:=n) (m:=m) T
  let u := Height.Local.pass p
  have eu := Twin.Proofs.WLMI.Height.Local.pass C.link p p ep
  have ez := Twin.Proofs.WLMI.Height.Test.bind C.link (Shape.wIn C (n+m) r l) (Shape.wIn C n r l)
    (Shape.memo n) z z (sendJoint ht) u u eu
  exact Twin.Proofs.WLMI.Height.Test.retain C.link (Shape.wIn C (n+m) r l) (Shape.memo n)
    (Test.bind z u) (Test.bind z u) ez


theorem child_safe (T : Kit K (n+m) r t) (hp : SolvedWide C O j i p)
    (x : Skin.Message K (n+m) r l) :
    Test.Safe (child T p) x (fun y => y.1 = x ∧ Ranks i y.2.2.1) := by
  apply Test.Safe.retain (P:=fun d : Memo n => Ranks i d.2.1)
  refine Test.Safe.bind (x:=x) (Q:=fun d : Memo n => Ranks i d.2.1) (p:=send (n:=n) (m:=m) (l:=l) T) (q:=Height.Local.pass p) (P:=fun _ => True) ?_ ?_
  · exact fun _ _ _ => trivial
  intro y _ v d hd
  change out (Height.Local.pass p) y v = some d at hd
  unfold Height.Local.pass at hd
  erw [Flow.post] at hd
  have he := Option.some.inj hd
  rw [← he]
  exact hp.output y v

theorem child_checked (L : Laws C) (h : Roots C O i) (ht : Wide.Returning C F T)
    (hp : SolvedWide C O j i p)
    (hc : Wide.renewFee C F (n+m) r (heightAt C O i) i ≤ j)
    (x : Skin.Message K (n+m) r l) (hx : O.wIn x) :
    JTrace C j (child T p) ((Shape.wIn C (n+m) r l).repr x) := by
  apply JTrace.retain
  apply JTrace.bind L (sendJoint ht)
  · apply JTrace.randomize
    intro v
    have hs : Letters C.g (letter x.1) i := by rw [hx.1]; exact h.letters
    exact C.mono (Wide.send ht.toReady (n:=n) (m:=m) (x,v) (h.wide hx.2) hs).check hc
  intro v y hy
  exact JTrace.follow _ (hp.check y (O.wChild T hx v hy)) (fun _ => C.free rfl)

end Transfer
end WLMI.ThreadBits
