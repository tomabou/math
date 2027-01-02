import NR53.RollData

/-! Recover one layer and the exact predecessor data from
the top of each relevant stack. No runtime field depends on the
choice of an abstract child family. -/
set_option autoImplicit false
namespace NR53.Phys.Roll
open Matrix Finset Skew Skew.Hubs Front
variable {F : Type} [Field F] {n : ℕ}
variable {p s : Fin n → ℤ} {h : Fin n → Pile F} {j i k : Fin n}
  {a root : Fin n → Fin n} {A B : Matrix (Fin n) (Fin n) F} {u : Fin n → Fin n → F}
  {d : Plate F n} {P : Wedge.FamilyOut F (Fin n)} {t : ℕ} {x : Layer F}

structure Shows (x : Layer F) (s p : Fin n → ℤ) (h : Fin n → Pile F)
    (a : Fin n → Fin n) : Prop where
  size : x.1.1.1 = n
  side : ∀ i : Fin n, (if i.val < x.1.1.2 then (1:ℤ) else -1) = s i
  head : ∀ i : Fin n, x.1.2.1 i.val = (a i).val
  price : ∀ i : Fin n, x.2.1 i.val = p i
  saved : ∀ i : Fin n, Pile.Same (x.2.2 i.val) (h i)

namespace Shows
variable (q : Shows x s p h a)
include q

variable (z : Branch s p h a j d P t)
include z

open PlateUse

end Shows
end NR53.Phys.Roll
