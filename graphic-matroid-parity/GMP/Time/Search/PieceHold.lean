import GMP.Time.Search.PieceTokens

/-!
# Copies and their inherited weight in a refined partition
-/

namespace GMP.Search.Wire.Piece

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing Vectors
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern}  {q : Ink} {x : ℕ}  {m : Canopy.Store} {b : VEB.Index} {c f n : ℕ} {p l : Piece} {v : Mini.Kit} {r : Array2}

open scoped Classical

noncomputable def keep (a : Site) (i : ℕ) (L : List Piece) :=
  L.filter (fun p => decide (stays a i p))

def labels (a : Site) (i : ℕ) (L : List Piece) :=
  L.flatMap (spots a i)

variable {L : List Piece} {e : ℕ} {b' : Site}

theorem kept : p ∈ keep a i L ↔ p ∈ L ∧ stays a i p := by
  simp [keep]

theorem keep_nil (a : Site) (i : ℕ) : keep a i [] = [] := rfl

theorem keep_append (a : Site) (i : ℕ) (L R : List Piece) :
    keep a i (L++R) = keep a i L ++ keep a i R :=
  List.filter_append ..

theorem keep_one (a : Site) (i : ℕ) (p : Piece) :
    keep a i [p] = if stays a i p then [p] else [] := by
  by_cases h : stays a i p <;> simp [h,keep]

theorem labels_append (a : Site) (i : ℕ) (L R : List Piece) :
    labels a i (L++R) = labels a i L ++ labels a i R := List.flatMap_append

theorem labels_mem :
    e ∈ labels a i L → regionAt a.board a.tree i e := by
  intro h
  obtain ⟨p,_,m⟩ := List.mem_flatMap.mp h
  exact take_iff.mp (List.mem_filter.mp m).2

theorem labels_ge (h : ∀ p ∈ L, stays a i p) : L.length ≤ (labels a i L).length := by
  induction L with
  | nil => exact le_rfl
  | cons p l ih =>
    have a' := spots_pos.mpr (h p List.mem_cons_self).2
    have b := ih (fun x t => h x (List.mem_cons_of_mem p t))
    simp only [labels,List.flatMap_cons,List.length_append,List.length_cons] at b ⊢
    omega

theorem large_labels (h : a.large i) (L : List Piece) :
    labels a i (keep a i L) = labels a i L := by
  induction L with
  | nil => rfl
  | cons p l ih =>
    change labels a i (keep a i ([p]++l)) = _
    rw [keep_append,labels_append,ih,keep_one]
    by_cases m : seen a i p
    · rw [ite_eq_left (show stays a i p from ⟨h,m⟩)]
      simp [labels]
    have z : spots a i p = [] := List.eq_nil_of_length_eq_zero
      (Nat.eq_zero_of_not_pos (fun v => m (spots_pos.mp v)))
    rw [ite_eq_right (show ¬stays a i p from fun t => m t.2)]
    simp [labels,z]

theorem label_mass (a : Site) (i : ℕ) (M : List ℕ) :
    (M.filter (take a i)).length =
      Parcel.mass (regionAt a.board a.tree i) (M : Multiset ℕ) := by
  induction M with
  | nil => rfl
  | cons x xs ih =>
    rw [show ((x :: xs) : Multiset ℕ) = x ::ₘ (xs : Multiset ℕ) from rfl,Parcel.mass_cons]
    by_cases h : take a i x = true
    · rw [List.filter_cons_of_pos h,List.length_cons,ih,ite_eq_left (take_iff.mp h),add_comm]
    rw [List.filter_cons_of_neg h,ih,ite_eq_right (mt take_iff.mpr h),zero_add]

theorem inherited_mass (w : a.board = b'.board)
    (h : ∀ e, regionAt b'.board b'.tree j e → regionAt a.board a.tree i e) (L : List Piece) :
    (labels b' j L).length =
      Parcel.mass (regionAt b'.board b'.tree j) (labels a i L : Multiset ℕ) := by
  rw [← label_mass,labels,labels,List.filter_flatMap]
  congr 2
  funext p
  rw [spots,spots,List.filter_filter,w]
  refine List.filter_congr fun x _ => ?_
  rw [Bool.eq_iff_iff,Bool.and_eq_true,take_iff,take_iff]
  exact ⟨fun t => ⟨t,h x t⟩,And.left⟩

end GMP.Search.Wire.Piece

