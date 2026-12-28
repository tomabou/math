import GMP.Panels.GlyphCast

namespace GMP.Panels.Charted

open GMP.Graphic GMP.Search UMP.HI UMP.HI.Config Finset

variable {V : Type} [DecidableEq V] {c : Config V}
  {s t : State V Bit} {k : ℕ} {d : Step2 V} {b : V} {e : V × V}
  {M : V → V → Bit} {p : V → Physical.Code V} {f : V × V → V} {x y : V}
  {C E : V → Bit}


open scoped Classical

variable [Fintype V]

def Independent (p : V → Physical.Code V) :=
  ∀ C : V → Bit, (∀ a, ∑ x, C x * glyph (p x) a = 0) →
    ∀ x, glyph (p x) ≠ 0 → C x = 0

theorem initial : Independent (Physical.unit : V → Physical.Code V) := by
  intro C zero x _
  simpa [glyph_unit,atom] using zero x

noncomputable def transfer (d : Step2 V) (t : State V Bit) (C : V → Bit) (x : V) :=
  (if d.old x then C x else 0) +
    if x = d.g then ∑ y, C y * Physical.bit t.A d.tip y else 0

variable (ins : Physical.Insertion c s t d b)
  (chart : Physical.Chart c M s p)

include ins chart

theorem backward (g : p d.g = Physical.unit y) (C : V → Bit) (a : V) :
    ∑ x, transfer d t C x * glyph (p x) a =
      ∑ x, C x * glyph (Physical.patch d M p b x) a := by
  simp only [transfer,add_mul,sum_add_distrib,transform ins chart g,mul_add]
  congr 1
  · exact sum_congr rfl fun _ _ => by split <;> simp
  simp only [ite_mul,zero_mul,sum_ite_eq',mem_univ,↓reduceIte,sum_mul,mul_assoc]

end GMP.Panels.Charted
