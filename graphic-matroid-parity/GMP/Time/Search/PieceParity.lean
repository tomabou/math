import GMP.Time.Search.PieceBase

/-!
# Recovering the two-cut parity from the scalar path endpoints
-/

namespace GMP.Search.Wire.Piece

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing Vectors
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern}  {q : Ink} {x : ℕ}  {m : Canopy.Store} {b : VEB.Index} {c f n : ℕ} {p l : Piece} {v : Mini.Kit} {r : Array2}

private theorem bit_sum (x y : Bool) :
    flag (x = true) + flag (y = true) ≠ 0 ↔ Mini.different (x = true) (y = true) := by
  cases x <;> cases y <;> simp [Mini.different,flag]
  decide

theorem parity (a : Site) (i : ℕ) (p l : Piece) :
    Mini.parity (copy a i p) (copy a i l) ↔ wash a.board l.path p.rank ≠ 0 := by
  unfold wash crossing
  rw [bit_sum,(path_spec ..).1,(path_spec ..).1]
  rfl

private theorem toggled (z : Bool) (w : Bit) :
    ((!z) = true ↔ w ≠ 0) ↔ flag (z = true) + w ≠ 0 := by
  have h : w = 0 ∨ w = 1 := by fin_cases w <;> first | exact .inl rfl | exact .inr rfl
  rcases h with rfl | rfl <;> cases z <;> simp [flag]
  decide

theorem matched (a : Site) (p l : Piece) :
    let c := (Catalog.query (a.film.1,a.film.2,l.row,p.col)).1
    c.1 = true ∧ ((!c.2) = true ↔ wash a.board l.path p.rank ≠ 0) ↔
      a.matched l.path l.row p.rank p.col := by
  simp only [toggled]
  rfl

theorem shared {v w k : ℕ} (u : v = 2^k) :
    (∃ j, v.testBit j = true ∧ w.testBit j = true) ↔ w.testBit k = true := by
  simp [u,Nat.testBit_two_pow]

theorem old_pair (a : Site) (i : ℕ) (p l : Piece) :
    ¬Mini.shares (Mini.Label Mini.inherited) (Mini.Label Mini.inherited)
      (copy a i p) (copy a i l) ↔ fresh (a.tree.birth i) p l := by
  change ¬(∃ j, (age (a.tree.birth i) p).testBit j = true ∧
    (age (a.tree.birth i) l).testBit j = true) ↔ _
  unfold fresh age
  split_ifs <;> simp_all
  exact ⟨0,rfl⟩

end GMP.Search.Wire.Piece

