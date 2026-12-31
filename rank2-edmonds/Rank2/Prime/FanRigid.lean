import Rank2.Prime.FanZone

/-! Rigidity of labels when a common neighborhood never has exactly one mark. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

namespace Fan

variable {V L : Type} {E : V → V → Prop} {B : V → Prop} {f : V → V → L}
    {x y z a b u v w : V}

namespace Good
variable (h : Good E B f)
include h

theorem no_mark (hx : B x) (hy : B y) (hz : B z) (hxy : x ≠ y)
    (hxz : x ≠ z) (ey : E y a) (ez : E z a) : f x y = f x z := by
  by_contra hn
  have ex : E x a := Classical.byContradiction (fun ex => hn (h.flat hx ex ey ez))
  have hyz : y ≠ z := fun he => hn (he ▸ rfl)
  have hfy : f y x = f y z := by
    by_contra hm
    exact Pair.absurd (x := x) (y := y) (z := z) ⟨h,hx,hy,hz,hxy,hxz,hyz,hn,hm⟩
  have hfz : f z x = f z y := by
    by_contra hm
    exact Pair.absurd (x := x) (y := z) (z := y)
      ⟨h,hx,hz,hy,hxz,hxy,hyz.symm,Ne.symm hn,hm⟩
  exact hn (h.tri hx ex ey ez hxy hxz hyz hfy hfz)

theorem rigid (hx : B x) (hy : B y) (hz : B z) (hxy : x ≠ y)
    (hxz : x ≠ z) : f x y = f x z := by
  by_contra hn
  let C (v : V) := B v ∧ x ≠ v ∧ f x v = f x y
  have hy' : C y := ⟨hy,hxy,rfl⟩
  have bnd : ∀ ⦃a w⦄, Touch E C a → E w a → ¬C w → x = w := by
    rintro a w ⟨v,hv,e⟩ ew hw
    have bw := h.across hv.1 e ew
    by_contra hxw
    exact hw ⟨bw,hxw,(h.no_mark hx bw hv.1 hxw hv.2.1 ew e).trans hv.2.2⟩
  refine h.cut (fun _ hv => hv.1) hy' hx hz hxz (fun h' => h'.2.1 rfl)
    (fun h' => hn h'.2.2.symm) ?_
  intro a b w u ha hb ew hw eu hu
  rw [←bnd ha ew hw,bnd hb eu hu]
  exact eu

end Good

end Fan

end Rank2.Prime
