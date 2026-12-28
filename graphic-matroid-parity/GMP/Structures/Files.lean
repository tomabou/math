import GMP.Structures.Neighbors
import GMP.Structures.Mutations

/-!
# Retrieving neighboring records by stable slot

A slot in the header range is reported as missing. Removing the
record leaves an unconstrained value in the old cell.
-/

namespace GMP.Structures.Files

open GMP.Cost GMP.Structures.Mutations

variable {A F : Type} {M : ℕ} {slot : A → ℕ} {a : Array A} {x y : A}
  {xs l r : List A}

structure Contains (M : ℕ) (slot : A → ℕ) (xs : List A) (a : Array A) : Prop where
  size : a.size = M
  access : ∀ x ∈ xs, a[slot x]? = some x

theorem Contains.fresh (h : Contains M slot xs a) (hx : slot x < M)
    (absent : slot x ∉ xs.map slot) :
    Contains M slot (x::xs) (a.setIfInBounds (slot x) x) := by
  have bound : slot x < a.size := h.size ▸ hx
  refine ⟨by simp [h.size],?_⟩
  intro y hy
  rcases List.mem_cons.mp hy with rfl|e
  · simp [bound]
  · have ne : slot y ≠ slot x := fun e' => absent (List.mem_map.mpr ⟨y,e,e'⟩)
    simp [ne.symm,h.access _ e]

theorem Contains.remove (h : Contains M slot (l++x::r) a) :
    Contains M slot (l++r) (a.setIfInBounds (slot x) x) := by
  refine ⟨by simp [h.size],?_⟩
  intro y hy
  have ay := h.access y (List.mem_append.mpr ((List.mem_append.mp hy).imp_right (List.mem_cons_of_mem x)))
  by_cases e : slot y = slot x
  · have ax := h.access x (by simp)
    rw [e,ax,Option.some.injEq] at ay
    subst y
    simp [(Array.getElem?_eq_some_iff.mp ax).choose]
  · simp [Ne.symm e,ay]

abbrev Fetch (A : Type) := ℕ × ℕ × A × Array A

def probe (p : Fetch A) : Run (Maybe A) :=
  Cost.bind (lt p.2.1 p.1) fun enabled =>
  Cost.bind (read p.2.2.2 p.2.1 p.2.2.1) fun record =>
  ret (enabled,record)

theorem probe_checked [Field F] [DecidableEq F] (h : Scalar F A) :
    Expr F (probe (A := A)) := by certify_cost

def option (v : Maybe A) : Option A := if v.1 then some v.2 else none

theorem Contains.probe_spec (h : Contains M slot xs a) {o : Option A}
    (hi : ∀ v ∈ o, v ∈ xs) (d : A) (k : ℕ) :
    option (probe (M,(o.map slot).getD (M+k),d,a)).1 = o := by
  cases o with
  | none => simp [option,probe,Cost.bind,Cost.lt,ret]
  | some v =>
    have e := h.access v (hi v rfl)
    have hb : slot v < M := by
      rw [← h.size]
      exact (Array.getElem?_eq_some_iff.mp e).choose
    simp [option,probe,Cost.bind,Cost.lt,ret,Cost.read,hb,e]

theorem probe_cost (p : Fetch A) : (probe p).2 = 4 := rfl

end GMP.Structures.Files
