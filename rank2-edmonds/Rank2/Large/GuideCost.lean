import Rank2.Large.Guide
import Rank2.Large.Powers

/-! Integer bounds at the fine scale r. The total number of moved
labels is charged separately from the number of tested times. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
namespace Rank2.Large.Zones
open Finset
variable {X T C U : Type} [Fintype X] [Fintype T] [Fintype C] [Fintype U]
  {r d a s : ℕ}

theorem search_bound (hr : 1 ≤ r) (hr' : 2000 ≤ r)
    (hx : Fintype.card X ≤ r^3200) (hc : Fintype.card C ≤ 3*r^16)
    (hu : Fintype.card U ≤ r^2880) :
    Mono r (work X C U) 620 6112 := by
  have c := Mono.const r
  have x := Mono.one hx
  have u := Mono.one hu
  have h : Mono r (Fintype.card C) 3 16 := hc
  have h₂ := h.times 2
  have h₁ : Mono r (scanWork C) 124 32 :=
    (h.mul ((h₂.times 6).sum (c 3) hr)).sum (c 7) hr
  have hp : Mono r (price X C U) 54 3200 :=
    (x.times 6).sum (h₂.mul ((u.times 6).sum (c 2) hr)) hr
  have h₃ : Mono r (Look.chunk C U) 153 2896 :=
    ((h₂.mul u).times 25).sum (c 3) hr
  have hu' := Mono.one ((u.times 26).shift ((by decide : 26 ≤ 2000).trans hr'))
  have h₄ : Mono r (Look.charge C U) 171 2896 :=
    (hu'.sum h₃ hr).sum (c 17) hr
  have ht : Mono r (Keys.cost X U) 6 5760 :=
    ((u.mul u).times 3).sum (x.times 3) hr
  have ht' := Mono.one (((h.times 10).sum (c 3) hr).shift
    ((by decide : 33 ≤ 2000).trans hr'))
  have h₅ : Mono r (Look.cost X C U) 532 6112 :=
    (ht.sum (x.times 6) hr).sum (x.mul ((h.mul (h₄.sum ht' hr)).sum (c 4) hr)) hr
  have hs := Mono.one ((hp.sum (x.mul (h₁.sum (c 2) hr)) hr).shift
    ((by decide : 180 ≤ 2000).trans hr'))
  have hh := hs.sum (h₅.sum (x.times 10) hr) hr
  exact le_trans hh (Nat.mul_le_mul_right _ (by decide))

theorem guide_bound (hr : 1 ≤ r) (hr' : 2000 ≤ r)
    (hx : Fintype.card X ≤ r^3200) (ht : Fintype.card T ≤ 2*r^3200)
    (hc : Fintype.card C ≤ 3*r^16) (hu : Fintype.card U ≤ r^2880) (d : ℕ) :
    guideW X T C U d ≤ 660*r^6112 + d*(354*r^6096) := by
  have c := Mono.const r
  have h : Mono r (Fintype.card C) 3 16 := hc
  have t : Mono r (Fintype.card T) 2 3200 := ht
  have hu' := Mono.one hu
  have hh : Mono r (Fintype.card C*2*Dense.cost (Fintype.card U) (Fintype.card T))
      354 6096 := (h.times 2).mul (hu'.mul ((t.times 22).sum (c 15) hr))
  have ht' := Mono.one ((t.times 22).shift ((by decide : 44 ≤ 2000).trans hr'))
  have hs : Mono r (Fintype.card T*22 + Fintype.card C*2*4 + work X C U)
      660 6112 := by
    have hh' := (ht'.sum ((h.times 2).times 4) hr).sum (search_bound hr hr' hx hc hu) hr
    exact le_trans hh' (Nat.mul_le_mul_right _ (by decide))
  apply le_trans _ (Nat.add_le_add (show _ ≤ 660*r^6112 from hs)
    (Nat.mul_le_mul_left d (show _ ≤ 354*r^6096 from hh)))
  rw [guideW,Dense.total,Fintype.card_prod,Fintype.card_bool]
  ring_nf; exact le_rfl

theorem lost_bound (hc : Fintype.card C ≤ 3*r^16)
    (hs : Mono r s a 2464) :
    Mono r (Fintype.card C*2*(s*r^320)*Fintype.card C) (6*a*3) 2816 := by
  have h : Mono r (Fintype.card C) 3 16 := hc
  simpa only [Nat.mul_one] using ((h.times 2).mul (hs.mul (Mono.power r 320))).mul h

theorem index_bound (hr : 1 ≤ r) (hc : Fintype.card C ≤ 3*r^16) :
    Mono r (Fintype.card C * 2 * (5*r^7205+2)) 42 7221 := by
  have h : Mono r (Fintype.card C) 3 16 := hc
  exact (h.times 2).mul (((Mono.power r 7205).scale 5).sum (Mono.const r 2) hr)

end Rank2.Large.Zones
