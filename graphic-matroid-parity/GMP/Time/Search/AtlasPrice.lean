import GMP.Time.Search.AtlasSensor

/-!
# Uniform work bounds for signature transfers
-/

namespace GMP.Search.Atlas

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry
attribute [local irreducible] dot signature Geometry.encode climb reveal margin outline wash paint punctured gap

variable {s : GMP.Cluster.Store} {p : Tree} {K N H i j e : ℕ}

def Small (K : ℕ) (u : Chain) := Bounded K u.1 ∧ Bounded K u.2

theorem single_price {a b c d : ℕ} (h : a ≤ b) (e : c+b+1 ≤ d) : c+a+1 ≤ d := by omega

theorem double_price {a b c d : ℕ} (h : a ≤ b) (e : c+(d+b+1)+1 ≤ 16384) :
    c+(d+a+1)+1 ≤ 16384 := by omega

theorem tag_price (s : Store) (r : Shape) (e : ℕ) :
    (tag ((s,r),e)).1 < 32 ∧ (tag ((s,r),e)).2 ≤ 127 := by
  refine ⟨signature_lt s e 5 (margin s r).1,?_⟩
  simp only [tag,Cost.bind,margin_cost]
  exact single_price (signature_le s e 5 (margin s r).1) le_rfl

variable {r v : Shape} {u w : Chain} {a : Ink} {z : ℕ}
variable (L : Layout s N K H) (g : Incidence s N)
include L g

theorem roll_price (h : Bounded K r) (v : Shape) (z : ℕ) :
    (roll (((s,r),v),z)).1 < 32 ∧ (roll (((s,r),v),z)).2 ≤ 16384 := by
  refine ⟨climb_lt s (punctured s r) 5 (margin s r).1 z 5 (margin s v).1,?_⟩
  have u := climb_price g (punctured_spec s N r) (h.anchor L).1.1 z 5 (margin s v).1
  simp only [roll,Cost.bind,margin_cost]
  exact double_price u (by decide)

theorem spot_price (h : Bounded K r) (a : Ink) :
    (spot ((s,r),a)).1 < 32 ∧ (spot ((s,r),a)).2 ≤ 16384 := by
  refine ⟨encode_lt s (punctured s r) (paint s a) 5 (margin s r).1,?_⟩
  have u := encode_price g (punctured_spec s N r) (paint_spec s N a) (h.anchor L).1.1
  simp only [spot,Cost.bind,margin_cost]
  exact single_price u (by decide)

theorem beam_price (h : Small K u) (a : Ink) :
    (beam ((s,u),a)).1 < 1024 ∧ (beam ((s,u),a)).2 ≤ 16384 := by
  refine ⟨encode_lt s (gap s u) (paint s a) 10 (outline s u).1,?_⟩
  have y := encode_price g (gap_spec s N u) (paint_spec s N a)
    (outline_cover L h.1 h.2).1
  simp only [beam,Cost.bind,outline_cost]
  exact single_price y (by decide)

theorem slice_price (h : Bounded K r) (w : Chain) (z : ℕ) :
    (slice (((s,r),w),z)).1 < 32 ∧ (slice (((s,r),w),z)).2 ≤ 16384 := by
  refine ⟨encode_lt s (punctured s r) (reveal s 10 (outline s w).1 z) 5 (margin s r).1,?_⟩
  have y := narrow_price g (punctured_spec s N r) (h.anchor L).1.1 10 (outline s w).1 z
  simp only [slice,Cost.bind,margin_cost,outline_cost]
  exact double_price y (by decide)

theorem bisect_price (h : Small K u) (w : Chain) (z : ℕ) :
    (bisect (((s,u),w),z)).1 < 1024 ∧ (bisect (((s,u),w),z)).2 ≤ 16384 := by
  refine ⟨encode_lt s (gap s u) (reveal s 10 (outline s w).1 z) 10 (outline s u).1,?_⟩
  have y := narrow_price g (gap_spec s N u) (outline_cover L h.1 h.2).1
    10 (outline s w).1 z
  simp only [bisect,Cost.bind,outline_cost]
  exact double_price y (by decide)

end GMP.Search.Atlas

