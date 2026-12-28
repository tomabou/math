import GMP.Panels.Glyph

namespace GMP.Panels.Charted

open GMP.Graphic GMP.Search UMP.HI UMP.HI.Config Finset

variable {V : Type} [DecidableEq V] {c : Config V}
  {s t : State V Bit} {k : ℕ} {d : Step2 V} {b : V} {e : V × V}
  {M : V → V → Bit} {p : V → Physical.Code V} {f : V × V → V} {x y : V}
  {C E : V → Bit}

open scoped Classical

open GMP.Search.Ordered.Input UMP.HI.Reverse


variable [Fintype V]

def slot (i : Option V) (x : V) : Bit := if i = some x then 1 else 0

theorem probe (M : V → V → Bit) (a b : Option V) :
    (∑ x, slot a x * ∑ y, Physical.bit M x y * slot b y) = Physical.probe M a b := by
  cases a <;> cases b <;> simp [slot,Physical.probe]

theorem read (M : V → V → Bit) (u v : Physical.Code V) :
    ∑ x, glyph u x * ∑ y, Physical.bit M x y * glyph v y = Physical.value M u v := by
  change (∑ x, (slot u.1 x + slot u.2 x) *
    ∑ y, Physical.bit M x y * (slot v.1 y + slot v.2 y)) = _
  simp only [mul_add,add_mul,sum_add_distrib,probe,Physical.value]
  ac_rfl

end GMP.Panels.Charted
