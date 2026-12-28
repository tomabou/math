import GMP.Four
import GMP.Tour.Setup

/-!
# The tree-cut axiom in an actual tour

Locations and arguments are permanent tokens. The bits are exactly
the two-comparison bits used by the query program, even at the two
traversals themselves.
-/

namespace GMP.Refresh

open GMP.Tour

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)}
  {rot rank : ℕ → ℕ} {s : ℕ → Bool}

def shade (r : ℕ → ℕ) (x y t : ℕ) := decide (side r x y t)

theorem shade_eq (r : ℕ → ℕ) (x y t u : ℕ) :
    shade r x y t = shade r x y u ↔ (side r x y t ↔ side r x y u) := by
  simp [shade]

theorem between (r : ℕ → ℕ) (x y t : ℕ) :
    side r x y t ↔ min (r x) (r y) < r t ∧ r t ≤ max (r x) (r y) := by
  unfold side
  omega

theorem common {x y u v : ℕ} (r : ℕ → ℕ)
    (a : ¬ Crossing (min (r x) (r y),max (r x) (r y)) (min (r u) (r v),max (r u) (r v)))
    (b : ¬ Crossing (min (r u) (r v),max (r u) (r v)) (min (r x) (r y),max (r x) (r y)))
    (c : r x ≠ r u) (d : r x ≠ r v) (e : r y ≠ r u) (f : r y ≠ r v) (t : ℕ) :
    shade r x y t = shade r x y u ∨ shade r u v t = shade r u v x := by
  simp only [Crossing] at a b
  rw [shade_eq,shade_eq,between,between,between,between]
  omega

abbrev Branch (n m : ℕ) (s : ℕ → Bool) := {i : ℕ // i < 2*m+n ∧ s i = true}
abbrev endAt (n : ℕ) (x : ℕ) := arc (n+1) x

theorem active (r : Realizes G s rot rank)
    {x y : Branch n m s} (h : x ≠ y) (t : ℕ) :
    shade rank (endAt n x false) (endAt n x true) t =
      shade rank (endAt n x false) (endAt n x true) (endAt n y false) ∨
    shade rank (endAt n y false) (endAt n y true) t =
      shade rank (endAt n y false) (endAt n y true) (endAt n x false) := by
  have lam (x y : Branch n m s) := r.tree.wiring.no_alternation r.rotation r.ordered
    (arc_lt _ x.property.1 false) (arc_lt _ y.property.1 false)
  have xy := lam x y
  have yx := lam y x
  simp only [ends,partner_active (show s x = true from x.property.2),
    partner_active (show s y = true from y.property.2),Bool.not_false] at xy yx
  have ne (i j) : rank (endAt n x i) ≠ rank (endAt n y j) := by
    intro eq
    have a := r.ordered.inj _ (arc_lt (n+1) x.property.1 i) _ (arc_lt _ y.property.1 j) eq
    exact h (Subtype.ext (arc_inj.mp a).1)
  exact common rank xy yx (ne _ _) (ne _ _) (ne _ _) (ne _ _) t

def tree (r : Realizes G s rot rank) : Four.Tree ℕ (Branch n m s) where
  side x := shade rank (endAt n x false) (endAt n x true)
  loc x := endAt n x false
  compatible := active r

theorem tree_uses (r : Realizes G s rot rank) (x : Branch n m s) (u v : ℕ) :
    (tree r).Uses u v x ↔ coord rank (endAt n x false) (endAt n x true) u v ≠ 0 := by
  rw [coord_nonzero,Four.Tree.Uses,Four.Path]
  exact not_congr (shade_eq _ _ _ _ _)

end GMP.Refresh
