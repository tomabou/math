import GMP.Shell.Meta

/-!
# Frozen physical positions

The array uses the one-based search names of `Tree.Chart`.
A zero shell names the root outside all maximal shells. At a maximal
shell's bud, the path field stores the projection of its tip. At an
eligible scanned exit, it stores that exit's projected path.
-/

namespace GMP.Shell

abbrev Position := ℕ × ℕ × Bool × Bool × Bool × ℕ

namespace Position

abbrev level (r : Position) := r.1
abbrev shell (r : Position) := r.2.1
abbrev side (r : Position) := r.2.2.1
abbrev scanned (r : Position) := r.2.2.2.1
abbrev source (r : Position) := r.2.2.2.2.1
abbrev path (r : Position) := r.2.2.2.2.2

def blank : Position := (0,0,false,false,false,0)

def readAt (a : Array Position) (i : ℕ) : Position := a[i]?.getD blank

theorem scalar {F : Type} : Cost.Scalar F Position := by certify_cost

end Position

end GMP.Shell
