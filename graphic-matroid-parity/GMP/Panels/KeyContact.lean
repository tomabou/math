import GMP.Panels.GlyphValue
import GMP.Panels.KeyBlock

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}


noncomputable def spoke (x i : Node n m) := ∑ z, glyph (h.code x) z * h.K0 z i

noncomputable def distant (_h : FrozenChart G s t k a) (x y : Node n m) :=
  if t.block x ≠ t.block y then Pf.contact t x y else 0

noncomputable def audible (z : h.Terminal) (y : Node n m) :=
  ∑ x, h.ordinarySignal z x * h.distant x y

noncomputable def tone (z : h.Terminal) (i : Node n m) :=
  ∑ x, h.ordinarySignal z x * if t.block x ≠ t.block i then h.spoke x i else 0

theorem spoke_sound (sep : t.block x ≠ t.block y) :
    Pf.contact t x y = ∑ i, h.spoke x i * glyph (h.code y) i := by
  rw [show Pf.contact t x y = Physical.value (Change.baseAt G s) (h.code x) (h.code y)
    from (h.physical.sound sep).symm,← Charted.read]
  simp only [spoke,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]
  rfl

theorem spoke_apply (z : h.Terminal) (i : Node n m) :
    ∑ j, h.stencil z j * h.K0 j i = ∑ x, h.ordinarySignal z x * h.spoke x i := by
  simp only [stencil,coefficients,spoke,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

end GMP.Panels.FrozenChart

