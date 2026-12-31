import Rank2.Prime.FanWalk

/-! A pair of marks creates a forbidden split. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

namespace Fan

variable {V L : Type} {E : V → V → Prop} {B : V → Prop} {f : V → V → L}
    {x y z a b u v w : V}

namespace Pair
variable (h : Pair E B f x y z)
include h

theorem transfer (hv : Region E B f x y z v) (hw : Away E x y (Rim E B f x y z) w)
    (hx : w ≠ x) (hy : w ≠ y) (ex : E x a) (ey : E y a) (ev : E v a) (ew : E w a) :
    f w v ≠ f w x ∨ f w v ≠ f w y := by
  by_contra! he
  have hne : v ≠ w := fun eq => h.disjoint hw (eq ▸ hv)
  have p := h.member (Walk.last hv)
  have hu := h.constant hv hw
  have h' := hu.trans p.exactly_two
  have hx' := h.good.tri h.bx ex ew ev hx.symm p.xz hne.symm he.1.symm hu.symm
  have hy' := h.good.tri h.by' ey ew ev hy.symm p.yz hne.symm he.2.symm h'.symm
  exact h.disjoint hw (Walk.step hv ev ew ⟨h.good.across p.bz ev ew,hx,hy,
    hx'.trans (Walk.last hv).2.2.2.1,hy'.trans (Walk.last hv).2.2.2.2⟩)

theorem meet (bw : B w) (ex : E x a) (ey : E y a) (ev : E v a)
    (hmark : f w v ≠ f w x ∨ f w v ≠ f w y) : E w a := by
  by_contra hn
  exact hmark.elim (fun h' => h' (h.good.flat bw hn ev ex))
    (fun h' => h' (h.good.flat bw hn ev ey))

theorem spread (hv : Region E B f x y z v) (hu : Region E B f x y z u)
    (hw : Away E x y (Rim E B f x y z) w) (bw : B w)
    (hx : w ≠ x) (hy : w ≠ y) (hmark : f w v ≠ f w x ∨ f w v ≠ f w y) :
    f w u ≠ f w x ∨ f w u ≠ f w y := by
  have p := (Walk.rev hv).trans hu
  clear hu
  induction p with
  | refl => exact hmark
  | @step t a i q e g hi ih =>
    have ht : Region E B f x y z t := Walk.trans hv q
    by_cases he : E w a
    · have hr : Rim E B f x y z a := by
        by_contra hn
        exact h.disjoint hw (h.expand ht e he hn)
      exact h.transfer (Walk.step ht e g hi) hw hx hy hr.1 hr.2.1 g he
    · rwa [h.good.flat bw he g e]

theorem boundary (ha : Touch E (Zone E B f x y z) a) (ew : E w a)
    (nw : ¬Zone E B f x y z w) :
    Rim E B f x y z a ∧ Away E x y (Rim E B f x y z) w := by
  obtain ⟨v,hv,e⟩ := ha
  have hw : Away E x y (Rim E B f x y z) w := by
    by_contra h'
    exact nw ⟨h.good.across hv.1 e ew,h'⟩
  exact ⟨Classical.byContradiction (fun hn => hv.2 (hw.step ew e hn)),hw⟩

theorem absurd : False := by
  have hz : Zone E B f x y z z := ⟨h.bz,fun hw => h.disjoint hw (Walk.refl h.start)⟩
  refine h.good.cut (fun _ hu => hu.1) hz h.bx h.by' h.xy
    (fun h' => h'.2 .left) (fun h' => h'.2 .right) ?_
  intro a b w u ha hb ew nw eu nu
  obtain ⟨⟨ex,ey,v,hv,ev⟩,hw⟩ := h.boundary ha ew nw
  obtain ⟨⟨fx,fy,t,ht,et⟩,-⟩ := h.boundary hb eu nu
  by_cases hx : w = x
  · exact hx.symm ▸ fx
  by_cases hy : w = y
  · exact hy.symm ▸ fy
  have bw := h.good.across h.bx ex ew
  exact h.meet bw fx fy et (h.spread hv ht hw bw hx hy (h.transfer hv hw hx hy ex ey ev ew))

end Pair

end Fan

end Rank2.Prime
