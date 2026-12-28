import GMP.Panels.Decoder.Solver
import GMP.Tour.Sort

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}


open GMP.Tour

abbrev Event (p : ℕ) := Fin p × Bool

/-- A family of tour intervals. Only the retained tree intervals
must be laminar. The endpoints of all retained edges are distinct. -/
structure Stroke (p : ℕ) where
  tree : Fin p → Bool
  lo : Fin p → ℕ
  hi : Fin p → ℕ
  proper : ∀ i, lo i < hi i
  opens : Function.Injective lo
  closes : Function.Injective hi
  apart : ∀ i j, lo i ≠ hi j
  nested : ∀ i j, tree i = true → tree j = true →
    ¬(lo i < lo j ∧ lo j < hi i ∧ hi i < hi j)

namespace Stroke

variable (S : Stroke p)

def rank : Event p → ℕ := fun e => if e.2 then S.hi e.1 else S.lo e.1
def inside (i : Fin p) (h : ℕ) := S.tree i = true ∧ S.lo i < h ∧ h ≤ S.hi i
def after (i : Fin p) (h : ℕ) := S.tree i = true ∧ S.lo i ≤ h ∧ h < S.hi i

noncomputable def bit (i : Fin p) (h : ℕ) : Bit :=
  if S.inside i h then 1 else 0

noncomputable def atlas (v : Fin (p+1)) (i : Fin p) : Bit :=
  Fin.cases 0 (fun j => S.bit i (S.hi j)) v

theorem rank_inj : Function.Injective S.rank := by
  rintro ⟨i,_|_⟩ ⟨j,_|_⟩ eq
  · exact Prod.ext (S.opens eq) rfl
  · exact (S.apart i j eq).elim
  · exact (S.apart j i eq.symm).elim
  · exact Prod.ext (S.closes eq) rfl

@[simp] theorem low (i : Fin p) : S.rank (i,false) = S.lo i := rfl
@[simp] theorem high (i : Fin p) : S.rank (i,true) = S.hi i := rfl

@[simp] theorem root (i : Fin p) : S.atlas 0 i = 0 := by simp [atlas]
@[simp] theorem vertex (i j : Fin p) : S.atlas i.succ j = S.bit j (S.hi i) := by
  simp [atlas]

theorem zero (i : Fin p) (off : S.tree i = false) (v : Fin (p+1)) : S.atlas v i = 0 := by
  cases v using Fin.cases <;> simp [bit,inside,off]

end Stroke

end GMP.Panels.Decoder

