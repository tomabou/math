import NR53.AxisJoin
import NR53.Inspection

/-! A stack per axis. A saved table is an array handle. Retrieving
an old coefficient or a specified old entry requires a constant
number of array accesses, independent of the stack height. -/
set_option autoImplicit false
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge
variable {F : Type} [Field F] {n : ℕ}

/-- The extra three scalars sum saved lengths, lengths at this axis and coefficients. -/
abbrev FrameAt (F : Type) := ℕ × ℕ × F × Data F × ℕ × ℕ × F
/-- The first two entries are the current length and stack height. -/
abbrev Pile (F : Type) := ℕ × ℕ × Mem (FrameAt F)

namespace Pile

def datum (v : FrameAt F) := (v.1,v.2.1,v.2.2.1,v.2.2.2.1)
def top (h : Pile F) := datum (h.2.2 (h.2.1 - 1))

def prefixAt (h : Pile F) (q : ℕ) : ℕ × ℕ × F :=
  if q = 0 then (0,0,0) else (h.2.2 (q-1)).2.2.2.2

def accumulate (h : Pile F) (i j : ℕ) (b : F) :=
  let u := prefixAt h h.2.1
  (u.1+h.1,u.2.1+(if i = j then h.1 else 0),u.2.2+b)

def add (h : Pile F) (a j : ℕ) (b : F) (z : Data F) (i : ℕ) : Pile F :=
  (a,h.2.1+1,store h.2.2 h.2.1 (h.1,j,b,z,accumulate h i j b))
def pop (h : Pile F) : Pile F := ((top h).1,h.2.1-1,h.2.2)
def resize (h : Pile F) (a : ℕ) : Pile F := (a,h.2)

structure Same (g h : Pile F) : Prop where
  len : g.1 = h.1
  height : g.2.1 = h.2.1
  cells : ∀ i < g.2.1, g.2.2 i = h.2.2 i

section
omit [Field F]
variable {g h k : Pile F}

theorem Same.refl (g : Pile F) : Same g g := ⟨rfl,rfl,fun _ _ => rfl⟩

theorem Same.trans (m : Same g h) (e : Same h k) : Same g k :=
  ⟨m.len.trans e.len,m.height.trans e.height,fun i a =>
    (m.cells i a).trans (e.cells i (m.height ▸ a))⟩

theorem Same.last (m : Same g h) (a : 0 < g.2.1) : top g = top h := by
  rw [top,top,m.cells _ (by omega),m.height]

theorem Same.prev (m : Same g h) (a : 0 < g.2.1) : Same (pop g) (pop h) :=
  ⟨by rw [pop,pop,m.last a],by simp [pop,m.height],
    fun i v => m.cells _ (lt_of_lt_of_le v (Nat.sub_le _ 1))⟩

end

@[simp] theorem top_add (g : Pile F) (a j : ℕ) (b : F) (z : Data F) (i : ℕ) :
    top (add g a j b z i) = (g.1,j,b,z) := by simp [top,add,datum]

theorem previous (g : Pile F) (a j : ℕ) (b : F) (z : Data F) (i : ℕ) :
    Same g (pop (add g a j b z i)) := by
  refine ⟨by simp [pop],by simp [pop,add],?_⟩
  intro l v
  simp only [pop,add,store,ite_eq_right v.ne]

end Pile
end NR53.Front
