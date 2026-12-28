import GMP.Time.Search.PieceParity

/-!
# The exact directed edges represented in a local adjacency matrix
-/

namespace GMP.Search.Wire.Piece

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing Vectors
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern}  {q : Ink} {x : ℕ}  {m : Canopy.Store} {b : VEB.Index} {c f n : ℕ} {p l : Piece} {v : Mini.Kit} {r : Array2}

theorem Valid.agree (h : Valid a N p) (w : 0 < a.base) (i : ℕ) (l : Piece) :
    Mini.agrees (copy a i p) (copy a i l) ↔ meets a p l := by
  rw [Mini.agrees,parity]
  by_cases hp : p.src = true
  · by_cases hl : l.src = true
    · simp [Mini.shares,Mini.Label,Mini.handled,copy,sample,hl,meets]
    obtain ⟨u,v⟩ := masks_spec a.film w h.col l.row
    have hs : l.src = false := Bool.eq_false_iff.mpr hl
    have hs' : Mini.pointType (copy a i p) = 2^number a.base p.col := by
      simp only [Mini.pointType,copy,sample,hp,ite_true]
      rfl
    have u' : (Mini.handled (copy a i l)).testBit (number a.base p.col) =
        (Catalog.query (a.film.1,a.film.2,l.row,p.col)).1.1 := by
      simp only [Mini.handled,copy,sample,ite_eq_right hl]
      exact u
    have v' : (Mini.required (copy a i l)).testBit (number a.base p.col) =
        !(Catalog.query (a.film.1,a.film.2,l.row,p.col)).1.2 := by
      simp only [Mini.required,copy,sample,ite_eq_right hl]
      exact v
    simp only [Mini.shares,Mini.Label,shared hs',u',v',matched,meets,hp,hs,true_and]
  simp [Mini.shares,Mini.Label,Mini.pointType,copy,sample,hp,meets]

theorem Valid.edge (h : Valid a N p) (w : 0 < a.base) (i : ℕ) (l : Piece) :
    Mini.edge (copy a i p) (copy a i l) ↔ Piece.edge a i p l :=
  and_congr (h.agree w i l) (old_pair a i p l)

theorem Valid.allowed (h : Valid a N p) (w : 0 < a.base)
    (e : a.base*4 ≤ n) (i : ℕ) : Mini.Allowed n (copy a i p) := by
  have a' : number a.film.1.1 p.col < n :=
    (colIndex.range _ _ w h.col).trans_le e
  have b : (masks a.film p.row).1 < 2^n ∧ (masks a.film p.row).2 < 2^n :=
    ⟨(build_lt ..).trans_le (Nat.pow_le_pow_right (by decide) e),
      (build_lt ..).trans_le (Nat.pow_le_pow_right (by decide) e)⟩
  have d : 1 < 2^n := Nat.one_lt_two_pow (by omega)
  refine ⟨by omega,?_,?_,?_,?_⟩
  · simp only [Mini.pointType,copy,sample]
    split
    · exact Nat.pow_lt_pow_right (by decide) a'
    exact Nat.two_pow_pos _
  · simp only [Mini.handled,copy,sample]
    split
    · exact Nat.two_pow_pos _
    exact b.1
  · simp only [Mini.required,copy,sample]
    split
    · exact Nat.two_pow_pos _
    exact b.2
  simp only [Mini.inherited,copy,sample,age]
  split <;> omega

end GMP.Search.Wire.Piece

