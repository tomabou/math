import Rank2.Internal.Reduction

/-! Polynomial height estimates. In particular, iteration over all
coordinates uses the absolute height estimate, while iteration over
up to three forced steps is a fixed composition of polynomials. -/
set_option autoImplicit false
noncomputable section
namespace Rank2
open Polynomial

variable {α : Type} {L m k d h j c N H G U : α → ℕ}

theorem Poly.envelope (hp : Poly L h) (hq : Poly L j) :
    Poly L (fun x => max (h x) (j x)) :=
  (hp.add hq).mono (fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..))

theorem Poly.staticPart (hp : Poly L h) (t : ℕ) :
    Poly L (fun x => t*(h x+1)) :=
  (Poly.const L t).mul (hp.add (Poly.const L 1))

theorem Poly.staticMax (hp : Poly L h) (t : ℕ) :
    Poly L (fun x => max (h x) (t*(h x+1))) :=
  hp.envelope (hp.staticPart t)

namespace Internal.Bridge
open Poly

theorem poly_state (pN : Poly L N) (pG : Poly L G) (pU : Poly L U)
    (ph : Poly L h) :
    Poly L (fun x => Storage.stateH (N x) (G x) (U x) (h x)) := by
  have p₂ := Poly.const L 2
  have p₃ := Poly.const L 3
  have pd := (p₂.add (pN.product pG ph ph)).add p₃
  have ps := pN.solve pU pd
  have pr := pN.product pG ph ps
  exact ((p₂.mul ph).add p₃).envelope
    ((ph.add (pN.product pG (pN.product pG ph pr) ph)).add p₃)

theorem poly_read (pk : Poly L k) (ph : Poly L h) :
    Poly L (fun x => Book.readH (k x) (h x)) := by
  have p₂ := Poly.const L 2
  have p₃ := Poly.const L 3
  exact (ph.add (((pk.mul p₂).mul (((ph.add ph).add p₃).add p₃)).add p₂)).add p₃

theorem poly_trial (P : ℕ[X]) (pm : Poly L m) (pk : Poly L k)
    (pc : Poly L c) (pj : Poly L j) :
    Poly L (fun x => Storage.trialH P (m x) (k x) (c x) (j x)) := by
  have px := poly_read pk (pj.staticMax (cap Book.oneRow))
  have pf := px.staticMax ChartPoly.overhead
  have pt := (pm.add (Poly.const L 1)).mul (Poly.const L 6)
  have ps := (pc.envelope pf).envelope (pc.envelope (Poly.eval P ((pc.add pt).add pf)))
  have pu := (Poly.const L 2).mul px
  exact ps.envelope ((pu.add (Poly.const L 3)).envelope
    ((Poly.const L (cap View.missed)).mul (pu.add (Poly.const L 4))))

theorem poly_run (P : ℕ[X]) (pm : Poly L m) (pk : Poly L k)
    (pc : Poly L c) (ph : Poly L h) (pN : Poly L N)
    (pH : Poly L H) (pG : Poly L G) (pU : Poly L U) :
    Poly L (fun x => Storage.runH P (m x) (k x) (c x) (h x)
      (N x) (H x) (G x) (U x)) := by
  have pj := poly_state pN pG pU ph
  have pv := pj.staticMax (cap Book.oneRow)
  have pt := poly_trial P pm pk pc pj
  have pp := (poly_read pk pv).staticMax (cap Book.oneRow)
  have pr := (pv.add (pN.product pH pv pv)).add (Poly.const L 3)
  exact pj.envelope (pt.envelope (pp.envelope pr))

namespace Scene

theorem poly_now (pm : Poly L m) (ph : Poly L h) :
    Poly L (fun x => nowH (m x) (h x)) := by
  have pu := ((Poly.const L 12).envelope ph).staticMax (cap Rate.compute)
  have pp := (pm.add (Poly.const L 1)).mul (pu.add (Poly.const L 3))
  exact ph.envelope (((pu.envelope pp).envelope ph).staticMax (cap tint))

theorem poly_finish (n : ℕ) (pm : Poly L m) (pc : Poly L c) (ph : Poly L h) :
    Poly L (fun x => finishH (m x) (c x) n (h x)) := by
  induction n generalizing h with
  | zero => exact Poly.const L 2
  | succ n ih =>
    have p₂ := Poly.const L 2
    have p₃ := Poly.const L 3
    have pn := poly_now pm ph
    have ps := (ph.staticMax (cap shift3)).envelope (ph.staticPart (cap rotating))
    have pt := ((Poly.const L n).mul (pc.add p₃)).add p₂
    have pb := (ih ps).envelope (ps.envelope ((pc.add pt).add p₃))
    exact (pn.staticMax (cap passes)).envelope
      (p₂.envelope ((pn.staticMax (cap verify)).envelope pb))

theorem poly_close (pm : Poly L m) (pc : Poly L c) (ph : Poly L h) :
    Poly L (fun x => closeH (m x) (c x) (h x)) := by
  have pl := ((poly_now pm ph).staticMax (cap extract)).staticMax (cap (Frag.choose 3))
  exact pl.envelope (poly_finish 3 pm pc pl)

end Scene

theorem poly_absolute (P : ℕ[X]) (pm : Poly L m) (pk : Poly L k)
    (pc : Poly L c) (ph : Poly L h) (pN : Poly L N)
    (pH : Poly L H) (pG : Poly L G) (pU : Poly L U) :
    Poly L (fun x => absoluteH P (m x) (k x) (c x) (h x)
      (N x) (H x) (G x) (U x)) := by
  have pr := poly_run P pm pk pc ph pN pH pG pU
  have pc' := pc.add (Poly.const L 2)
  have px := pc'.envelope pr
  exact pr.envelope ((pc'.add (px.envelope (Scene.poly_close pm pc px))).add (Poly.const L 3))

theorem poly_total (P Q : ℕ[X]) (pm : Poly L m) (pk : Poly L k)
    (pc : Poly L c) (ph : Poly L h) (pd : Poly L d) (pN : Poly L N)
    (pH : Poly L H) (pG : Poly L G) (pU : Poly L U) :
    Poly L (fun x => totalH P Q (m x) (k x) (c x) (h x) (d x)
      (N x) (H x) (G x) (U x)) := by
  have pr := Poly.eval Q (((pc.add ph).add pd).add pm)
  have pi := (pc.add (Poly.const L 2)).envelope (ph.envelope pr)
  exact pi.envelope (poly_absolute P pm pk pc pi pN pH pG pU)

end Internal.Bridge
end Rank2
