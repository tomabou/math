import GMP.Queries.Anchor.Launch
import GMP.Queries.Bridge.Through

/-!
# Per-row opening, feeding and closing costs
-/

namespace GMP.Queries.Anchor

open GMP.Structures

theorem sort_poly (c : ℕ) : Poly (fun h => Ordered.cost h c) :=
  (Poly.const (c+60)).add ((Poly.const 42).mul .arg)

theorem inspect_poly : Poly Ordered.priceInspect :=
  (Poly.const 60).add ((Poly.const 76).mul .arg)

theorem digit_poly : Poly (fun h => digitCost h h) :=
  (((Poly.const 31).add inspect_poly).add (.const 14)).add (Poly.arg.mul (.const 38))

theorem walk_poly (d : ℕ) : Poly (fun h => walkCost (digitCost h h) d) := by
  induction d with
  | zero => exact digit_poly.add (.const 5)
  | succ d ih => exact (ih.add ih).add (.const 1)

theorem setup_poly (d : ℕ) : Poly (setupPrice d) := by
  have a : Poly (firstPrice d) :=
    ((Poly.const 12).add ((Poly.const (2^(d+1)+1)).mul (sort_poly _))).add
      ((Poly.const 10).add ((Poly.const 2).mul (walk_poly d)))
  have b : Poly secondPrice :=
    ((Poly.const 33).add ((Poly.const 2).mul ((sort_poly 8).add (.const 30)))).add
      ((Poly.const 38).mul .arg)
  exact (a.add b).add (.const 1)

variable {r c u : ℕ → ℕ}

theorem opening_poly (hr : Poly r) (a d : ℕ) :
    Poly (fun h => openingPrice a d h (r h)) :=
  ((setup_poly d).add (.const 2)).add
    (((Poly.const 1).add ((Marks.cost_poly hr (.const (21+2)) a).add (.const 22))).add (.const 3))

theorem debit_poly (hr : Poly r) (hc : Poly c) (hu : Poly u) (a : ℕ) :
    Poly (fun h => Bridge.debit a (r h) (c h) (u h)) :=
  (((Marks.cost_poly hr (hc.add (.const 2)) a).add hc).add hu).add (.const 34)

theorem close_poly (hr : Poly r) (a : ℕ) :
    Poly (fun h => Bridge.closeRate a (r h)) :=
  ((Poly.const 4).add (debit_poly hr (.const 21) (.const 0) a)).add (.const 3)

end GMP.Queries.Anchor
