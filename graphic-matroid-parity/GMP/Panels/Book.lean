import GMP.Panels.SearchList
import GMP.Shell.Closures

/-!
# The stable sibling directory and its scalar readers

The global metadata identify the zero copy of a step. Consecutive
offsets at that identifier give the interval of the zero followed
by the units in search order. Permissions are tested during a scan.
-/

namespace GMP.Panels.Commit

open GMP.Cost GMP.Shell

abbrev Book := (Array Meta × Array ℕ) × Drawer

namespace Book

variable (b : Book) (x : ℕ)

def info := Meta.readAt b.1.1 x
def key := (info b x).zeroId
def first := b.1.2[key b x]?.getD 0
def count := b.1.2[key b x + 1]?.getD 0 - first b x
def row := (info b x).entranceHigh && decide (x%2 = 0)
def simple := (info b x).kind < 3

/-- The caller has a direct record or the indicated sibling list.
The two slots of a central record use the same range. -/
structure Lists {n : ℕ} (b : Book) (x : Fin n) (xs : List (Fin n)) : Prop where
  length : count b x.val = xs.length
  listed : Listed b.2 (first b x.val) (x.val % 2) 0 xs

variable {b} {n : ℕ} {x : Fin n} {xs : List (Fin n)} {s : Array ℕ}

theorem lists (a : Array Meta) (r : Siblings) (active : Array Bool)
    (hs : Siblings.Listed a s r)
    (zero : let g := (Meta.readAt a x.val).zeroId; 0 < g ∧ g+1 < a.size)
    (eq : xs.map Fin.val =
      (Siblings.order a s (Meta.readAt a x.val).zeroId).map (· + x.val%2)) :
    Lists ((a,r.1),r.2,active) x xs := by
  let g := (Meta.readAt a x.val).zeroId
  have len := hs.length zero.1 zero.2
  have len' := congrArg List.length eq
  rw [List.length_map,List.length_map] at len'
  refine ⟨?_,?_⟩
  · exact len.symm.trans len'.symm
  intro k y hy
  have h : k < xs.length := (List.getElem?_eq_some_iff.mp hy).choose
  have hk : k < (Siblings.order a s g).length := h.trans_eq len'
  have look := hs.item zero.1 zero.2 k hk
  have moved := congrArg (fun l : List ℕ => l[k]?) eq
  simp only [List.getElem?_map,hy,Option.map_some,look] at moved
  have e := Option.some.inj moved
  rw [Nat.zero_add]
  exact e.symm

end Book

end GMP.Panels.Commit
