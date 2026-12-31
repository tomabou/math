import Rank2.Forest.InnerExpense

/-! Uniform height control for both component calls. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Inner
open Internal Circuit Polynomial

structure Params where
  k : ℕ
  d : ℕ
  c : ℕ
  h : ℕ

def Params.total (p : Params) := p.c+p.h+p.d+p.k

theorem pforecast {α : Type} {L k h : α → ℕ} (pk : Poly L k) (ph : Poly L h) :
    Poly L (fun i => Forecast.high (k i) (h i)) :=
  ((((Poly.const L 2).mul ((Poly.const L 1).add pk)).mul
    (((Poly.const L 20).mul ph).add (Poly.const L 51))).add ph).add (Poly.const L 7)

theorem pfind {α : Type} {L k h : α → ℕ} (pk : Poly L k) (ph : Poly L h) :
    Poly L (fun i => findH (k i) (h i)) :=
  ((Poly.const L 23328).mul ((pforecast pk ph).add (Poly.const L 7))).add (Poly.const L 2)

theorem inner_height (a b : ℕ) (P Q : ℕ[X]) :
    ∃ H : ℕ[X], ∀ k d c h,
      examH k d c h P + searchH k d (side k) (side k) (a*side k)
        (b*(4*side k)) c h Q ≤ H.eval (c+h+d+k) := by
  let L := Params.total
  have pk : Poly L Params.k := Poly.basic fun _ => by unfold L Params.total; omega
  have pd : Poly L Params.d := Poly.basic fun _ => by unfold L Params.total; omega
  have pc : Poly L Params.c := Poly.basic fun _ => by unfold L Params.total; omega
  have ph : Poly L Params.h := Poly.basic fun _ => by unfold L Params.total; omega
  have ps := (Poly.const L 2).mul ((Poly.const L 1).add pk)
  have pf := pforecast pk ph
  have pi := (((pc.add pf).add pd).add pk)
  have px := ((ph.add ((Poly.const L 4).mul pc)).add (Poly.const L 20))
  obtain ⟨H,hH⟩ := jump_height a b
  have pj : Poly L (fun i => jumpH (side i.k) (side i.k) (a*side i.k)
      (b*(4*side i.k)) (i.h+4*i.c+20)) := (Poly.eval H (px.add ps)).mono fun i =>
    (Nat.le_add_right ..).trans (hH _ _ _ le_rfl)
  have pg := pj.add (pceiling ps px px)
  obtain ⟨R,hR⟩ := (ph.add (pf.add (Poly.eval P pi))).add
    (ph.add ((pf.add (Poly.eval Q pi)).add (pfind pk pg)))
  exact ⟨R,fun k d c h => hR ⟨k,d,c,h⟩⟩

end Rank2.Forest.Inner
