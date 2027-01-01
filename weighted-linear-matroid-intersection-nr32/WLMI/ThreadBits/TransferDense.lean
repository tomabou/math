import WLMI.ThreadBits.OptionalJet

/-! # The actual dense round uses a single guarded normalization on return -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace WLMI.ThreadBits
open History Height Height.Flow LV WLMI.Gauss WLMI.Flag WLMI.Skin Model
open Twin (Joint tree world)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r l t a b c u J j k g D m i s d e q : ℕ}
    {O : Origin K l r} {P Q : Policy}

variable {T : Glass K (n+m) t} {p : Flag.Call K n l} {price : ℕ → ℕ}

theorem dRound (L : Laws C) (h : Roots C O i)
    (ep : Joint C.link (Shape.dIn C n l) (Shape.memo n) p p)
    (hp : SolvedDense C O j i p)
    (eT : MirrorsGlass C T) (ht : Dense.Ready C T price)
    (hc : Dense.charge C price (heightAt C O i) i ≤ j)
    (hq : q ≤ j) (he : e ≤ j) :
    SendDense C O j (Height.Local.denseCall T p q e) := by
  intro x hx
  have ha := (h.dense hx.2).table
  have hs : Letters C.g (letter x.1) i := by rw [hx.1]; exact h.letters
  let A := Flag.offerCode (l:=l) (n:=n) (m:=m) T
  let z := Flag.randomize A
  have ez : Joint C.link (Shape.dIn C (n+m) l) (Shape.dIn C n l) z z :=
    Twin.Proofs.WLMI.Flag.randomize C.link _ _ A A
      (Twin.Proofs.WLMI.Flag.offerCode C.link T T eT)
  have hu : JTrace C j z ((Shape.dIn C (n+m) l).repr x) := by
    apply JTrace.randomize
    exact fun v => C.mono (Dense.offer C ht x v ha hs) hc
  have hv : JTrace C j (z.link p) ((Shape.dIn C (n+m) l).repr x) := by
    apply JTrace.link L ez hu
    intro v; exact hp.check _ (O.dChild T hx v)
  have ev := Twin.Proofs.WLMI.LV.Jet.link C.link (Shape.dIn C (n+m) l) (Shape.dIn C n l)
    (Shape.memo n) z z ez p p ep
  have ew := Twin.Proofs.WLMI.LV.Jet.carry C.link (Shape.dIn C (n+m) l) (Shape.memo n)
    (z.link p) (z.link p) ev
  apply JTrace.link L ew hv.carry
  intro v
  erw [Flow.carry,Flow.link]
  apply JTrace.randomize
  intro u
  exact Dense.reply C L ht q e (x,out p _ _) u ha hs hc hq he
    ((hp.output _ _).mono ((le_max_left ..).trans hc))

end WLMI.ThreadBits
