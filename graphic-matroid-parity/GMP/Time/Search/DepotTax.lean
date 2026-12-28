import GMP.Time.Search.LockerFresh

/-!
# Credit in the non-inherited part of a row
-/

namespace GMP.Search.Depot

open GMP.Cluster hiding Shape
open GMP.Cost hiding keep
open GMP.Queries.Digit
open GMP.Search.Geometry hiding Site

open Wire Wire.Piece Wire.Locker
open Atlas
open scoped Classical
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern}  {q : Ink} {x : ℕ}  {m : Canopy.Store} {b : Site} {idx : VEB.Index} {c f n : ℕ} {p l : Piece} {v : Mini.Kit} {r : Vectors.Array2} {L : List Piece} {u : Rows} {o : Parcel.Directory} {T : ℕ}

def excess (T : ℕ) (D : Data) := 6*D.2.size - 5*T

def tax (T : ℕ) (u : Rows) := (u.toList.map (excess T)).sum

variable {D : Data}

private theorem tax_set (T : ℕ) {l : List Data} (h : l[i]? = some D) (E : Data) :
    ((l.set i E).map (excess T)).sum + excess T D =
      (l.map (excess T)).sum + excess T E := by
  induction l generalizing i with
  | nil => simp at h
  | cons r l ih =>
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero,Option.some.injEq] at h
      simp [h]
      omega
    | succ i =>
      rw [List.getElem?_cons_succ] at h
      have := ih h
      simp only [List.set_cons_succ,List.map_cons,List.sum_cons]
      omega

theorem replace_tax (T : ℕ) (h : u[i]? = some D) (E : Data) :
    tax T (u.setIfInBounds i E) + excess T D = tax T u + excess T E := by
  unfold tax
  rw [Array.toList_setIfInBounds]
  exact tax_set T (Array.getElem?_toList.trans h) E

theorem push_tax (T : ℕ) (u : Rows) (D : Data) :
    tax T (u.push D) = tax T u + excess T D := by simp [tax]

theorem tax_bounded (h : u[i]? = some (data a i L)) (T : ℕ) (p : Piece) :
    tax T (u.setIfInBounds i (data a i (L++keep a i [p]))) ≤ tax T u+24 := by
  have c := replace_tax T h (data a i (L++keep a i [p]))
  have e : (labels a i (keep a i [p])).length ≤ 4 := by
    rw [keep_one]
    split
    · simpa [labels] using spots_le a i p
    exact Nat.zero_le _
  simp only [excess,data,List.size_toArray,labels_append,List.length_append] at c ⊢
  omega

theorem tax_release (h : u[i]? = some D) (t : T ≤ D.2.size) :
    tax T (u.setIfInBounds i vacant) + T ≤ tax T u := by
  have c := replace_tax T h vacant
  simp only [vacant,excess,Array.size_empty] at c ⊢
  omega

theorem tax_zero (T : ℕ) (a : Site) (i : ℕ) (L : List Piece)
    (h : a.large i → 6*(labels a i L).length ≤ 5*T) :
    excess T (data a i (keep a i L)) = 0 := by
  by_cases u : a.large i
  · simp only [excess,data,List.size_toArray,large_labels u]
    exact Nat.sub_eq_zero_of_le (h u)
  have l : keep a i L = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    exact fun p k => u (kept.mp k).2.1
  simp [l,excess,data,labels]

end GMP.Search.Depot

