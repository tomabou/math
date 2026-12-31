import Rank2.Forest.Supplement

/-!
# Column sets for incremental rectangular elimination

The input table has at most t rows. A panel of at most 2t columns
supplies a spanning set of at most t original columns. Taking the union
with the next block and repeating never requires materializing a
wide square matrix.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Thin
open Matrix Elim

variable {I J U K : Type} [Field K] [DecidableEq J] {S T E : Finset J}
    {M : Matrix I J K} {j : J}

abbrev elem (S : Finset J) : S → J := Subtype.val

def cols (M : Matrix I J K) (S : Finset J) := M.submatrix id (elem S)

def Includes (M : Matrix I J K) (S : Finset J) (j : J) :=
  ∃ d : Matrix S Unit K, cols M S * d = M.submatrix id (fun _ => j)

def Covers (M : Matrix I J K) (S T : Finset J) :=
  ∀ j ∈ T, Includes M S j

theorem includes_of_mem (M : Matrix I J K) (hj : j ∈ S) : Includes M S j := by
  let e : S := ⟨j,hj⟩
  refine ⟨(1 : Matrix S S K).submatrix id (fun _ => e),?_⟩
  rw [← Space.cols_mul,Matrix.mul_one]
  rfl

omit [DecidableEq J] in
theorem Covers.mono (h : Covers M S T) (he : E ⊆ T) : Covers M S E :=
  fun _ hj => h _ (he hj)

omit [DecidableEq J] in
theorem Covers.factor (h : Covers M S T) :
    ∃ d : Matrix S T K, cols M S * d = cols M T := by
  have he (i : T) : Includes M S i := h i i.property
  choose d hd using he
  exact ⟨Matrix.of fun i j => d j i (), Matrix.ext fun i j =>
    congrArg (fun A => A i ()) (hd j)⟩
omit [DecidableEq J] in
theorem Covers.uses (h : Covers M S T) (hj : Includes M T j) : Includes M S j := by
  obtain ⟨D,hd⟩ := h.factor
  obtain ⟨x,hx⟩ := hj
  exact ⟨D*x,by rw [← Matrix.mul_assoc,hd,hx]⟩

theorem Covers.next {U₀ : Finset J} (h : Covers M S T) (he : Covers M E (S ∪ U₀))
    : Covers M E (T ∪ U₀) := by
  intro j hj
  rcases Finset.mem_union.mp hj with hs|hs
  · exact (he.mono Finset.subset_union_left).uses (h _ hs)
  · exact he _ (Finset.mem_union_right _ hs)

omit [DecidableEq J] in
theorem Covers.hits [Fintype J] (h : Covers M S Finset.univ) :
    Space.Hits M (elem S) := by
  have he (j : J) : Includes M S j := h j (Finset.mem_univ _)
  choose d hd using he
  exact ⟨Matrix.of fun i j => d j i (), Matrix.ext fun i j =>
    congrArg (fun A => A i ()) (hd j)⟩

def nonzero (flags : J × I → Bool) [Fintype I] [Fintype J] :=
  Finset.univ.filter fun j => ∃ i, flags (j,i) = true

variable [Fintype I] [Fintype J] {P : Matrix J I K} {r : ℕ}
    {f : Fin r ↪ I} {q : Fin r ↪ J} {flags : J × I → Bool}

def Pattern (P : Matrix J I K) (flags : J × I → Bool) :=
  ∀ j i, flags (j,i) = true ↔ P j i ≠ 0
theorem pattern_exact (h : Pinned M P f q) (hf : Pattern P flags) (j : J) :
    j ∈ nonzero flags ↔ j ∈ Set.range q := by
  constructor
  · intro hj
    obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hj).2
    exact by_contradiction fun he => ((hf _ _).mp hi) (h.offRow _ he i)
  · rintro ⟨l,rfl⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    by_contra! hn
    have he : ∀ i, P (q l) i = 0 := fun i => by
      by_contra hh
      have he := (hf _ _).mpr hh
      exact hn i he
    have hh : (P*M) (q l) (q l) = 1 := (congrArg (fun X => X l l) h.onCols).trans
      (one_apply_eq l)
    simp [Matrix.mul_apply,he] at hh

theorem nonzero_image (h : Pinned M P f q) (hf : Pattern P flags) :
    nonzero flags = Finset.univ.image q := by
  ext j
  rw [pattern_exact h hf]
  simp [Set.mem_range]

theorem nonzero_size (h : Pinned M P f q) (hf : Pattern P flags) :
    (nonzero flags).card = r := by
  rw [nonzero_image h hf,Finset.card_image_of_injective _ q.injective,Finset.card_univ,
    Fintype.card_fin]

def embedding (s : Finset J) : Fin s.card ↪ J :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm.toEmbedding.trans
    ⟨elem s,Subtype.val_injective⟩
omit [DecidableEq J] [Fintype J] in
theorem embedding_range (s : Finset J) (j : J) : j ∈ Set.range (embedding s) ↔ j ∈ s := by
  constructor
  · rintro ⟨l,rfl⟩
    exact ((Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm l).property
  · intro h
    let d := Fintype.equivFinOfCardEq (Fintype.card_coe s)
    exact ⟨d ⟨j,h⟩,congrArg Subtype.val (d.symm_apply_apply ⟨j,h⟩)⟩

theorem pin_static (h : Pivot M r P) (hf : Pattern P flags) :
    ∃ u : Fin (nonzero flags).card ↪ I, Pinned M P u (embedding (nonzero flags)) := by
  obtain ⟨f,q,h⟩ := h
  have he := nonzero_size h hf
  generalize hs : nonzero flags = s at he ⊢
  subst r
  refine ⟨f,?_,h.offCol,h.onRows,h.exact⟩
  intro j hj i
  exact h.offRow j (fun e => hj ((embedding_range _ _).mpr
    (by rw [← hs]; exact (pattern_exact h hf j).mpr e))) i

end Rank2.Forest.Thin
