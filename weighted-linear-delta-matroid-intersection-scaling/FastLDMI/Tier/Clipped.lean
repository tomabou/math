import FastLDMI.Tier.Inventory.Account

/-! # Edge normalization for the physical small-branch cache -/

open Matrix Finset LDMI
namespace FastLDMI.Tier
open Polar Arbor Inventory

variable {V K : Type} [Fintype V] [Zero K]

/-- Only the low price restriction is inspected. The bound at the other
end follows by the shift from this inequality. -/
def ShortRow (C : V → Prop) (h : V) (l : ℤ) (f : V → K) (q : V → ℤ) :=
  ∀ i, C i → f i ≠ 0 → q i ≤ q h + 2*l

/-- RT3 is needed on small ordinary branches only. A sealed boundary
has its own packet and its underlying forest stays in force. -/
inductive Clipped (m : ℕ) : Bin V K → (V → Prop) → V → Twig V K → Prop where
  | point {Y C h} : Clipped m Y C h .point
  | pair {Y C h L J} : Clipped m Y C h (.pair L J)
  | fork {Y C h l f x c}
      (ordinary : ¬Pinned Y C h)
      (row : size C < m → ShortRow C h l f x.q)
      (kids : ∀ i, C i → Clipped m Y (region C x.m (x.m i)) (x.m i) (c (x.m i))) :
      Clipped m Y C h (.fork l f x c)
  | held {Y C h l f x c d}
      (sealed : Pinned Y C h) (entry : Y.read h = some d)
      (kids : ∀ i, C i → Clipped m (Y.under h) (region C d.low.m (d.low.m i))
        (d.low.m i) (d.low.nodes (d.low.m i))) :
      Clipped m Y C h (.fork l f x c)

def Normal (m : ℕ) (Y : Bin V K) (C : V → Prop) (u : Store V K) :=
  ∀ i, C i → Clipped m Y (region C u.m (u.m i)) (u.m i) (u.nodes (u.m i))

end FastLDMI.Tier
