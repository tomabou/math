import Rank2.Forest.UpperScan

/-! Peak arithmetic heights for activity, screening, basis
extensions and the two kinds of chart transition. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch.Upper
open Internal Space Meso Meso.Delay Code Run Circuit Loop Polynomial
variable {α : Type} {L m n p c h u w d b t : α → ℕ}
    {j : ∀ i, Design (m i) (n i) (p i)}


theorem draft (hh : Poly L h) : Poly L (fun i => Draft.peak (h i)) :=
  ((Poly.const L 108).mul (hh.add (Poly.const _ 7))).add (Poly.const _ 2)

theorem shape (P Q : ℕ[X]) (hm : Poly L m) (hn : Poly L n) (hc : Poly L c)
    (hh : Poly L h) :
    Poly L (fun i => Rebuild.shapeH P Q (m i) (n i) (c i) (h i)) := by
  have h₂ := Poly.const L 2
  have h₃ := Poly.const L 3
  have hy := ((Poly.const L 648).mul (hh.add (Poly.const _ 7))).add h₂
  have hs := Poly.eval Q (((hc.add (hm.mul h₂)).add hn).add hh)
  have hM := (hn.mul ((hh.add hc).add (Poly.const _ 5))).add h₂
  have ha := ((Poly.const _ 20).mul (more hh hM)).add (Poly.const _ 45)
  have hz := Poly.eval P ((hc.add (hm.mul (Poly.const _ 4))).add ha)
  have hl := more (more hc ha) hz
  have hp := (hh.add ((hc.add (hc.add h₂)).add h₂)).add h₃
  have hr := (hh.add ((hc.add hM).add h₂)).add h₃
  have hb := more (more (more hc hh) hs) (more hl (more hp hr))
  exact more hy (more (more hh hb) (draft hh))

theorem replace (f : Rates) (hm : Poly L m) (hp : Poly L p) (hc : Poly L c)
    (hh : Poly L h) :
    Poly L (fun i => Link.replaceH f (m i) (p i) (c i) (h i)) := by
  have ht := prepared hp hh
  exact more ht (more (shape f.avoidP f.apartP hm hp hc ht) (draft ht))

namespace Room

theorem patch (r : Room L j) (f : Rates) (hh : Poly L h) :
    Poly L (fun i => Swing.patchH f (j i) (h i)) := by
  have h₂ := Poly.const L 2
  have h₃ := Poly.const L 3
  have hb := r.wide
  have hs := r.screen f hh
  have ht := more (r.front f hh) hs
  have hw := h₂.mul (hb.add (h₂.mul hb))
  have ha := Poly.eval f.frameP ((((Poly.const L 4).mul r.side).add hw).add hs)
  exact more ha ((ht.add ((hb.mul (((ht.add ht).add h₂).add h₃)).add h₂)).add h₃)

theorem resumed (r : Room L j) (f : Rates) (hh : Poly L h) :
    Poly L (fun i => Swing.resumeH f (j i) (h i)) :=
  more (more (predicted r.side (r.front f hh)) (r.feed f hh)) (more (r.up f hh) (r.patch f hh))

theorem post (r : Room L j) (f : Rates) (hh : Poly L h) :
    Poly L (fun i => Link.postH f (j i) (h i)) := by
  have ha := more (r.feed f hh) (r.front f hh)
  have hD := draft (r.front f hh)
  have hd := r.full f hh
  exact more (more ha (more hD (more (r.resumed f hh) hd))) (more hd hD)

theorem updated (r : Room L j) (f : Rates) (hc : Poly L c) (hh : Poly L h) :
    Poly L (fun i => Link.updateH f (j i) (c i) (h i)) := by
  have hs := shape f.avoidP f.apartP r.side r.wide hc (r.front f hh)
  have hp := replace f r.side r.right hc hh
  exact more (more (more (r.feed f hh) (r.up f hh)) (more hs (r.post f hh)))
    (more (r.full f hh) hp)

theorem openFirst (r : Room L j) (f : Rates) (hd : Poly L d)
    (hc : Poly L c) (hu : Poly L u) (hh : Poly L h) :
    Poly L (fun i => Loop.openH f (j i) (d i) (c i) (u i) (h i)) :=
  more (replace f r.side r.right hc hh)
    (more (more (r.start f hh hu hc) (r.pass f hh hc hu hd))
      (more (r.updated f hc hh) (r.full f hh)))

theorem complete (r : Room L j) (f : Rates) (hd : Poly L d)
    (hc : Poly L c) (hu : Poly L u) (hh : Poly L h) :
    Poly L (fun i => Loop.wholeH f (j i) (d i) (c i) (u i) (h i)) :=
  r.openFirst f hd hc hu (ceiling r.side hc hu hh)

end Room
end Rank2.Forest.Epoch.Upper

