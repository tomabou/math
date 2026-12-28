import GMP.Panels.Advance

/-!
# Virtual and realized copies of the same step

A realized copy has one common side and one variable side. The
variable side is a linear combination of available copies, including
the zero copy for its private link. A prescribed nonzero minor always
has a nonzero summand on that side.
-/

namespace GMP.Panels

open UMP.Root Finset

variable {R J X : Type} {A : Table R J} {I : Finset X}
  {k : X → Bit} {i j : J} {a b : R} {u : X → J} {v : X → R}

theorem Cross.columns (h : Cross (A i) (A j) a b)
    (sum : ∀ r, A i r = ∑ x ∈ I, k x * A (u x) r) :
    ∃ x ∈ I, Cross (A (u x)) (A j) a b := by
  by_contra absent
  apply h
  rw [sum a,sum b,sum_mul,sum_mul]
  refine sum_congr rfl fun x hx => ?_
  have eq : A (u x) a * A j b = A (u x) b * A j a :=
    Classical.byContradiction fun g => absent ⟨x,hx,g⟩
  rw [mul_assoc,eq,mul_assoc]

theorem Cross.rows (h : Cross (A i) (A j) a b)
    (sum : ∀ c, A c a = ∑ x ∈ I, k x * A c (v x)) :
    ∃ x ∈ I, Cross (A i) (A j) (v x) b := by
  by_contra absent
  apply h
  rw [sum i,sum j,sum_mul,mul_sum]
  refine sum_congr rfl fun x hx => ?_
  have eq : A i (v x) * A j b = A i b * A j (v x) :=
    Classical.byContradiction fun g => absent ⟨x,hx,g⟩
  rw [mul_assoc,eq,mul_left_comm]

namespace Board

variable {V : Board X} {B : Board R} {name : X → R} {i j : X}
  {a b : R} {xs : List (X × X)}

/-- The columns and rows visible to the search are a subtable. -/
structure Restriction (V : Board X) (B : Board R) (name : X → R) : Prop where
  injective : Function.Injective name
  levels : ∀ x, V.level x = B.level (name x)
  source : ∀ x, V.source x = B.source (name x)
  table : ∀ x y, V.A x y = B.A (name x) (name y)

namespace Restriction

variable (g : Restriction V B name)
include g

theorem cross {a b : X} : Cross (V.A i) (V.A j) a b ↔
    Cross (B.A (name i)) (B.A (name j)) (name a) (name b) := by
  simp only [Cross,g.table]

theorem route (r : V.Route i j xs) :
    B.Route (name i) (name j) (xs.map (Prod.map name name)) := by
  induction r with
  | leaf l r hi hj ne =>
    exact .leaf ((g.levels _).symm.trans l) ((g.levels _).symm.trans r)
      ((g.source _).symm.trans hi) ((g.source _).symm.trans hj)
      (fun e => ne (g.injective e))
  | up c _ ih => exact .up (g.cross.mp c) ih

theorem possible (r : V.Possible i j) : B.Possible (name i) (name j) := by
  obtain ⟨_,t⟩ := r
  exact ⟨_,g.route t⟩

end Restriction

/-- A low exit has a common incoming column. A high exit has a
common outgoing row. The two descriptions can overlap. -/
def FixedIn (B : Board R) (name : X → R) (x : R) (S : Finset X) (k : X → Bit) : Prop :=
  (∀ a ∈ S, B.A (name a) = B.A x) ∧
  ∀ i, B.A i x = ∑ a ∈ S, k a * B.A i (name a)

def FixedOut (B : Board R) (name : X → R) (x : R) (S : Finset X) (k : X → Bit) : Prop :=
  (∀ a ∈ S, ∀ i, B.A i (name a) = B.A i x) ∧
  ∀ b, B.A x b = ∑ a ∈ S, k a * B.A (name a) b

structure Copies (V : Board X) (B : Board R) (name : X → R)
    extends Restriction V B name where
  siblings : R → Finset X
  weights : R → X → Bit
  roots : ∀ x, B.level x = 0 → B.source x = true →
    (siblings x).Nonempty ∧ ∀ a ∈ siblings x, name a = x
  linear : ∀ x, ((siblings x).Nonempty ∧ B.FixedIn name x (siblings x) (weights x)) ∨
    B.FixedOut name x (siblings x) (weights x)

end Board
end GMP.Panels
