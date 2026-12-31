import Rank2.Prime.FanCut

/-! Three marked vertices force two equal neighborhoods. -/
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

theorem all_touch (hz : f z x ≠ f z y) (e : E x a) (g : E y a) : E z a :=
  Classical.byContradiction (fun hn => hz (h.good.flat h.bz hn e g))

theorem uniform (hz : f z x ≠ f z y) (hv : Part B f x y z v) (e : E v a)
    (ex : E x a) (ey : E y a) (gx : E x b) (gy : E y b) : E v b := by
  have ez := h.all_touch hz ex ey
  have gz := h.all_touch hz gx gy
  by_contra hn
  have hvz : z ≠ v := fun h' => hn (h' ▸ gz)
  have fx := h.good.tri h.bz ez ex e h.xz.symm hvz hv.2.1.symm
    hv.2.2.2.1.symm (h.good.flat hv.1 hn gz gx)
  have fy := h.good.tri h.bz ez ey e h.yz.symm hvz hv.2.2.1.symm
    hv.2.2.2.2.symm (h.good.flat hv.1 hn gz gy)
  exact hz (fx.trans fy.symm)

theorem neighbors (hz : f z x ≠ f z y) (e : E z a) : E x a ∧ E y a := by
  let C (v : V) := B v ∧ ¬Part B f x y z v
  have hc : ∀ ⦃v⦄, C v → B v := fun _ h' => h'.1
  have hx : C x := ⟨h.bx,fun hv => hv.2.1 rfl⟩
  have cross : ∀ ⦃a w⦄, Touch E C a → E w a → ¬C w →
      Part B f x y z w ∧ E x a ∧ E y a := by
    rintro a w ⟨t,ht,et⟩ ew hw
    have p : Part B f x y z w := by
      by_contra hn
      exact hw ⟨h.good.across ht.1 et ew,hn⟩
    exact ⟨p,(h.channel p ew et).resolve_right ht.2⟩

  have hs : (Span E C)ᶜ.Subsingleton := by
    apply h.good.boundary hx
    intro a b v w ha hb ev hv ew hw
    have hu := cross ha ev hv
    have hv' := cross hb ew hw
    exact h.uniform hz hu.1 ev hu.2.1 hu.2.2 hv'.2.1 hv'.2.2
  have hn : ¬C z := fun h' => h'.2 h.start
  have ha : a ∈ Span E C := by
    by_contra ha
    exact h.good.prime.ne e (hs (h.good.reside hc h.bz hn) ha)
  exact (cross (ha.resolve_left (fun h' => (h.good.side e).mp h.bz h'.1)) e hn).2

theorem exactly_two : f z x = f z y := by
  by_contra hz
  have hu : Pair E B f y z x :=
    ⟨h.good,h.by',h.bz,h.bx,h.yz,h.xy.symm,h.xz.symm,h.my.symm,Ne.symm hz⟩
  exact h.good.prime.twin h.xz (fun _ _ _ =>
    ⟨fun e => (hu.neighbors h.mx e).2,fun e => (h.neighbors hz e).1⟩)

end Pair

end Fan

end Rank2.Prime
