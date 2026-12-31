import Rank2.Internal.CenterWork

/-! Height estimation. All shift heights are computed from the
absolute coordinates. In particular this does not compose a rational
degree bound once per growth step. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star
open Board Polynomial
open Bridge (poly_read poly_state)

variable {α : Type} {L m k d b h j N G T U : α → ℕ}

theorem poly_radar (pm : Poly L m) : Poly L (fun x => Radar.size (m x)) := by
  simp only [radar_card]
  have p := ((Poly.const L (Fintype.card Key)).mul pm).add
    (((Poly.const L 2).mul pm).add pm)
  have pq := (Poly.const L 2).mul ((Poly.const L (Fintype.card Corners)).add p)
  exact (pq.mul (Poly.const L (Fintype.card Flash.Mark))).add (Poly.const L 3)

theorem poly_invoke (P : ℕ[X]) (pm : Poly L m) (pk : Poly L k)
    (pb : Poly L b) (pj : Poly L j) :
    Poly L (fun x => invokeH (m x) (k x) (b x) (j x) P) := by
  have pv := pj.staticMax (cap Book.oneRow)
  have ph := poly_read pk pv
  have pi := (ph.staticMax (cap Radar.guide)).envelope (ph.staticMax (cap Boxes.norm))
  have pa := (ph.staticMax Radar.baseCap).envelope (pi.staticMax Radar.probeCap)
  have pu := (pb.envelope pa).envelope (Poly.eval P ((pb.add (poly_radar pm)).add pa))
  have pt := (Poly.const L 12).envelope (ph.staticMax (cap Book.oneRow))
  exact pu.envelope ((pv.envelope pb).envelope pt)

theorem poly_grow (P : ℕ[X]) (pm : Poly L m) (pk : Poly L k)
    (pb : Poly L b) (pj : Poly L j) (pN : Poly L N) (pT : Poly L T) :
    Poly L (fun x => growH (m x) (k x) (b x) (j x) (N x) (T x) P) := by
  have pv := pj.staticMax (cap Book.oneRow)
  have ph := poly_read pk pv
  have pn := ph.staticMax (cap Boxes.norm)
  have pt := pj.envelope ((ph.staticMax Reads.fee).envelope
    ((pn.staticMax Reads.fee).envelope (poly_invoke P pm pk pb pj)))
  have pr := (pv.add (pN.product pT pv pv)).add (Poly.const L 3)
  exact pt.envelope pr

theorem poly_peak (ph : Poly L h) : Poly L (fun x => Panel.peak (h x)) :=
  (Poly.const L 12).envelope (ph.staticMax Reads.fee)

theorem poly_close (B : ℕ[X]) (pm : Poly L m) (pk : Poly L k)
    (pb : Poly L b) (pj : Poly L j) :
    Poly L (fun x => closeH (m x) (k x) (b x) (j x) B) := by
  have pv := pj.staticMax (cap Book.oneRow)
  have pf := pb.envelope ((poly_read pk pv).staticMax (cap Boxes.norm))
  have pp := poly_peak pf
  have pq := (Poly.const L 2).mul (pm.mul pm)
  have ps := (pp.envelope (pb.envelope pp)).envelope (Poly.eval B ((pb.add pq).add pp))
  exact pj.envelope (pf.envelope (ps.envelope pp))

theorem poly_point (pN : Poly L N) (pG : Poly L G) (pU : Poly L U)
    (ph : Poly L h) :
    Poly L (fun x => Dense.pointH (N x) (G x) (U x) (h x)) :=
  (poly_state pN pG pU ph).mono (fun _ => le_max_right ..)

theorem poly_short (n : ℕ) (ph : Poly L h) :
    Poly L (fun x => Short.insistH (h x) n) := by
  have ps := ph.staticMax (cap (Frag.choose n))
  have pc := ((Poly.const L n).mul ((ps.add (Poly.const L 12)).add (Poly.const L 3))).add
    (Poly.const L 2)
  exact (ph.add pc).add (Poly.const L 3)

theorem poly_assemble (ph : Poly L h) :
    Poly L (fun x => assembleH (h x)) :=
  (((Poly.const L 12).envelope ph).staticMax (cap RootCell.build)).staticMax (cap Boxes.norm)

end Rank2.Internal.Star
