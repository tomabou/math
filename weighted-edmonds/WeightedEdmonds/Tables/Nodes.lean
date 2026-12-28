import WeightedEdmonds.Algorithm.State
import WeightedEdmonds.Model.Determinant

noncomputable section
namespace Cost.Local
open WSlope WSlope.Global WSlope.LocalEval

variable {K k ι : Type} [Field K] [Field k] [DecidableEq k]
    {H : K → ℕ} [Work H k] {s d n p : ℕ}

open scoped Classical in
def book (H : K → ℕ) [Work H k] (sys : System s d ι k)
    (A : Full p d (Fin n) k) (v : Fin n → k) (r : ℕ) : Val K :=
  .pair (.flag (Live sys A v r))
    (if Live sys A v r then Sparse.pack (enc H) (observe s (stage A v r)) else .nat 0)

theorem book_live (sys : System s d ι k) (A : Full p d (Fin n) k) (v : Fin n → k)
    (r : ℕ) (h : Live sys A v r) :
    book H sys A v r =
      .pair (.nat 1) (Sparse.pack (enc H) (observe s (stage A v r))) := by
  simp only [book,h,Val.flag,if_true]

theorem book_dead (sys : System s d ι k) (A : Full p d (Fin n) k) (v : Fin n → k)
    (r : ℕ) (h : ¬Live sys A v r) :
    book H sys A v r = .pair (.nat 0) (.nat 0) := by
  simp only [book,h,Val.flag,if_false]

theorem book_height (sys : System s d ι k) (A : Full p d (Fin n) k)
    (v : Fin n → k) (r b : ℕ)
    (h : ∀ i a, hgt H (stage A v r i a) ≤ b) :
    (book H sys A v r).height H ≤ max 2 (Sparse.bound n p d b) := by
  by_cases hv : Live sys A v r
  · rw [book_live _ _ _ _ hv,Val.height]
    exact max_le_max (nb_le 1) (Sparse.height_pack _ _
      (fun i a => (height_enc H _).trans (h i a.val)))
  · rw [book_dead _ _ _ _ hv,Val.height]
    exact (show max (nb 0) (nb 0) ≤ 2 from by decide).trans (le_max_left _ _)

end Cost.Local

end

noncomputable section
namespace Cost.Local
open WSlope WSlope.Global WSlope.LocalEval

variable {K k X : Type} [Field K] [Field k] {H : K → ℕ} [Work H k] {L : X → ℕ}

/-- This probe uses the first `L` points of the working field. -/
def probe (H : K → ℕ) [Work H k] (L : ℕ) : Fin L → k := fun i => grid H i.val

theorem probe_inj (k : Type) [Field k] [Work H k] (L : ℕ) :
    Function.Injective (probe H L : Fin L → k) :=
  fun _ _ h => Fin.ext (grid_inj H k h)

end Cost.Local

end

noncomputable section
namespace Cost.Local
open WSlope WSlope.Global WSlope.LocalEval
open WScaling.Polynomial

variable {K k X : Type} [Field K] [Field k] {H : K → ℕ} [Work H k] {m : X → ℕ}
    {M : (x : X) → Square (m x) k}

def matBound (H : K → ℕ) [Work H k] {m : ℕ} (M : Square m k) :=
  Finset.univ.sup (fun i => Finset.univ.sup fun j => hgt H (M i j))

theorem matBound_le {m : ℕ} (M : Square m k) (i j : Fin m) :
    hgt H (M i j) ≤ matBound H M :=
  (Finset.le_sup (f := fun j => hgt H (M i j)) (Finset.mem_univ j)).trans
    (Finset.le_sup (f := fun i => Finset.univ.sup fun j => hgt H (M i j))
      (Finset.mem_univ i))

end Cost.Local

end

noncomputable section
namespace Cost.Local
open WSlope WSlope.Global WScaling.Polynomial WScaling.Interface
open MvPolynomial

variable {K k : Type} [Field K] [Field k] {H : K → ℕ} [Work H k] {d : ℕ}

def nodes (H : K → ℕ) [Work H k] (d : ℕ) : Nodes d k :=
  ⟨probe H _,probe_inj k _⟩

end Cost.Local

end

noncomputable section
namespace Cost.Initial
open WSlope.Global WSlope.Param.Init Cost.Local

variable {K k X : Type} [Field K] [Field k] {H : K → ℕ} [Work H k] {n L : X → ℕ} {t a : ℕ}

def points (H : K → ℕ) (k : Type) [Field k] [Work H k] (L : ℕ) : Finset k :=
  Finset.univ.map ⟨probe H L,probe_inj k L⟩

theorem size (H : K → ℕ) (k : Type) [Field k] [Work H k] (L : ℕ) :
    (points H k L).card = L := by simp [points]

theorem belongs (H : K → ℕ) (k : Type) [Field k] [Work H k] {L : ℕ} (i : Fin L) :
    (grid H i.val : k) ∈ points H k L :=
  Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem indexed {L : ℕ} {u : k} (hu : u ∈ points H k L) :
    ∃ i : Fin L, grid H i.val = u := by
  obtain ⟨i,_,h⟩ := Finset.mem_map.mp hu
  exact ⟨i,h⟩

theorem extend_eq {n : ℕ} (e : Block t (Fin n)) (r : Fin t → k) (i : Fin n) :
    extendBlock e r i = ∑ j, if e j = i then r j else 0 := by
  by_cases h : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := h
    rw [extendBlock_apply,Fintype.sum_eq_single j,if_pos rfl]
    exact fun _ hj => if_neg (e.injective.ne hj)
  · rw [extendBlock_zero _ _ h, Finset.sum_eq_zero]
    exact fun j _ => if_neg fun he => h ⟨j,he⟩

theorem probe_iff {n L : ℕ} (p : (Fin n → k) → Prop) :
    (∃ z : Probe n a (points H k L), p (point z)) ↔
    ∃ i : Fin (a+1), ∃ e : Block i.val (Fin n), ∃ z : Fin i.val → Fin L,
      p (extendBlock e fun j => grid H (z j).val) := by
  constructor
  · rintro ⟨⟨i,e,q⟩,h⟩
    choose z hz using fun j => indexed (q j).property
    refine ⟨i,e,z,?_⟩
    simp_rw [hz]
    exact h
  · rintro ⟨i,e,z,h⟩
    exact ⟨⟨i,e,fun j => ⟨_,belongs H k (z j)⟩⟩,h⟩

end Cost.Initial

end

noncomputable section
namespace Cost.Initial
open WSlope.Global WSlope.Param.Init Cost.Local

variable {K k X : Type} [Field K] [Field k] {H : K → ℕ} [Work H k] {n L : X → ℕ} {a : ℕ}
    {x : (u : X) → Fin (n u) → k}

theorem line_iff {n L : ℕ} (x : Fin n → k) (p : (Fin n → k) → Prop) :
    (∃ z : LineProbe n a (points H k L), p (onLine x z)) ↔
    ∃ i : Fin L, ∃ z : Probe n a (points H k L), p (segment x (point z) (grid H i.val)) := by
  constructor
  · rintro ⟨⟨z,q⟩,h⟩
    obtain ⟨i,hi⟩ := indexed q.property
    exact ⟨i,z,by rw [hi]; exact h⟩
  · rintro ⟨i,z,h⟩
    exact ⟨(z,⟨_,belongs H k i⟩),h⟩

end Cost.Initial

end

noncomputable section
namespace Cost.Initial
open WSlope.Global WSlope.Param.Init Cost.Local

def doneSet (m r : ℕ) := (Finset.univ : Finset (Fin m)).filter fun i => i.val < r

theorem done_zero (m : ℕ) : doneSet m 0 = ∅ := by simp [doneSet]

theorem done_succ {m : ℕ} (i : Fin m) :
    doneSet m (i.val+1) = insert i (doneSet m i.val) := by
  ext j
  simp only [doneSet,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]
  omega

theorem done_all (m : ℕ) : doneSet m m = Finset.univ := by
  ext i
  simp [doneSet]

end Cost.Initial

end

noncomputable section
namespace Cost.Initial
open WSlope.Global WSlope.Param.Init Cost.Local

variable {K k X : Type} [Field K] [Field k] {H : K → ℕ} [Work H k] {n m L : X → ℕ} {s a : ℕ}
    {p : (x : X) → Block s (Fin (n x)) → (Fin (m x) → k) → Prop}

def packed (H : K → ℕ) [Work H k] {m : ℕ} (v : Fin m → k) : Val K :=
  .vec m fun i => enc H (v i)

def partialState (H : K → ℕ) [Work H k] {n m : ℕ}
    (p : Block s (Fin n) → (Fin m → k) → Prop) (L a r : ℕ) (u : Val K) : Prop :=
  ∃ v, feasible (points H k L) a p (doneSet m r) v ∧ (∀ i, hgt H (v i) ≤ L + 2) ∧
    u = packed H v

end Cost.Initial

end
