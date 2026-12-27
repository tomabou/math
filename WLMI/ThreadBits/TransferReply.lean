import WLMI.ThreadBits.TransferChild

/-! # The retained message is used only with a rank table emitted by the child -/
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
  {U : Lookup K n m u} {f : Fin (n+m)}

abbrev readout (T : Kit K (n+m) r t) (f : Fin (n+m)) (U : Lookup K n m u)
    (q e : ℕ) := randomize (Test.replyWCode (l:=l) T f U q e)

abbrev decode (T : Kit K (n+m) r t) (f : Fin (n+m)) (U : Lookup K n m u)
    (p : Skin.Call K n r l) (q e : ℕ) := Test.bind (child T p) (readout T f U q e)

def LookupJoint (C : Machine K) (U : Lookup K n m u) :=
  Twin.Program C.link (Twin.pair (Shape.memo n) (Shape.wt m))
    (Shape.price (n+m)) U.program U.program

theorem nextJoint (ht : Wide.Returning C F T)
    (ep : Joint C.link (Shape.wIn C n r l) (Shape.memo n) p p) (eu : LookupJoint C U) :
    Joint C.link (Shape.wIn C (n+m) r l) (Twin.opt (Wide.guarded C (n+m) r l))
      (decode T f U p q e) (decode T f U p q e) := by
  let A := Test.replyWCode (l:=l) T f U q e
  let z := child T p
  let v := readout (l:=l) T f U q e
  have ev := Twin.Proofs.WLMI.Flag.randomize C.link (Wide.written C n m r l)
    (Twin.opt (Wide.guarded C (n+m) r l)) A A
    (Twin.Proofs.WLMI.Height.Test.replyWCode C.link T T ht.mirror f U U eu q e)
  exact Twin.Proofs.WLMI.Height.Test.bind C.link (Shape.wIn C (n+m) r l)
    (Wide.written C n m r l) (Wide.guarded C (n+m) r l) z z (childJoint ht ep) v v ev


def firstFee (C : Machine K) (F : MM.Family a a a (a+a+d')) (O : Origin K l r) (i n : ℕ) :=
  max i (max (Wide.renewFee C F n r (heightAt C O i) i)
    (Wide.replyFee C F n r (heightAt C O i) i))

theorem next_checked (L : Laws C) (h : Roots C O i) (ht : Wide.Returning C F T)
    (ep : Joint C.link (Shape.wIn C n r l) (Shape.memo n) p p)
    (hp : SolvedWide C O j i p) (hu : Wide.LookupSafe C U j)
    (hc : firstFee C F O i (n+m) ≤ j) (hq : q ≤ j) (he : e ≤ j)
    (x : Skin.Message K (n+m) r l) (hx : O.wIn x) :
    JTrace C j (decode T f U p q e) ((Shape.wIn C (n+m) r l).repr x) := by
  obtain ⟨hi,hh⟩ := max_le_iff.mp hc
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hh
  apply JTrace.bind L (childJoint ht ep) (child_checked L h ht hp h₁ x hx)
  intro v y hy
  obtain ⟨hxy,hr⟩ := child_safe T hp x v y hy
  have ha := h.wide hx.2
  have hs : Letters C.g (letter x.1) i := by rw [hx.1]; exact h.letters
  apply JTrace.randomize; intro w
  exact Wide.reply L ht f hu q e y w (hxy.symm ▸ ha) (hxy.symm ▸ hs) h₂ hq he (hr.mono hi)


theorem next_safe (h : Roots C O i) (ht : Wide.Returning C F T)
    (hp : SolvedWide C O j i p) (x : Skin.Message K (n+m) r l) (hx : O.wIn x) :
    Test.Safe (decode T f U p q e) x (fun y => y.1 = x.1 ∧
      Wide.Held C (n+m) r (Wide.replyBits C (n+m) r (heightAt C O i) i) i y.2.1) := by
  refine Test.Safe.bind (q:=readout (l:=l) T f U q e) (child_safe T hp x) ?_
  rintro y ⟨hxy,_⟩
  apply Test.safe_draw
  intro v z hz
  have ha := h.wide hx.2
  have hs : Letters C.g (letter x.1) i := by rw [hx.1]; exact h.letters
  rw [← hxy]
  exact Wide.held_reply ht f q e (y,v) (hxy.symm ▸ ha) (hxy.symm ▸ hs) hz

end Transfer
end WLMI.ThreadBits
