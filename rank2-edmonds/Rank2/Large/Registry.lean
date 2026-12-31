import Rank2.Large.Rows

/-! The immutable table of rows for one batch. A single dictionary
contains these columns and the sparse annihilators of the running
intersection. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Submodule Module Finset Transfer

variable {I J T K : Type} [Field K] [Fintype I] [Fintype J] [Fintype T]
  [DecidableEq I] [DecidableEq J] [DecidableEq T]
  {L : Matrix I T K} {R : Matrix T J K} {S C : Matrix T T K}
  {B W F : Finset T} {Y : Finset I} {Z : Finset J}
  {V V₀ : Submodule K (T → K)}

abbrev AddrSet (T I : Type) := T ⊕ I ⊕ T

def raw (C : Matrix T T K) (L : Matrix I T K) : Matrix T (AddrSet T I) K :=
  Matrix.fromCols Cᵀ (Matrix.fromCols Lᵀ 1)

def active (B W : Finset T) (Y : Finset I) := (B ∪ W).disjSum (Y.disjSum B)

def registry (C : Matrix T T K) (L : Matrix I T K) (B W : Finset T) (Y : Finset I)
    (V₀ : Submodule K (T → K)) :=
  V₀ ⊔ space (raw C L) (active B W Y)

omit [DecidableEq I] [Fintype T] [Fintype I] in
theorem registry_mono {B' W' : Finset T} {Y' : Finset I}
    (hb : B ⊆ B') (hw : W ⊆ W') (hy : Y ⊆ Y') (hv : V₀ ≤ V)
    (C : Matrix T T K) (L : Matrix I T K) :
    registry C L B W Y V₀ ≤ registry C L B' W' Y' V := by
  apply sup_le_sup hv
  apply space_mono
  rintro (x | x | x) hx
  · simpa [active] using union_subset_union hb hw (x := x) (by simpa [active] using hx)
  · simpa [active] using hy (x := x) (by simpa [active] using hx)
  · simpa [active] using hb (x := x) (by simpa [active] using hx)

omit [Fintype T] [Fintype I] [DecidableEq I] in
theorem active_size (B W : Finset T) (Y : Finset I) :
    (active B W Y).card ≤ B.card + W.card + (Y.card + B.card) := by
  rw [active,card_disjSum,card_disjSum]
  exact Nat.add_le_add_right (card_union_le ..) _

omit [Fintype I] [DecidableEq I] [Fintype T] in
theorem raw_rows (C : Matrix T T K) (L : Matrix I T K) (B W : Finset T)
    (Y : Finset I) (V₀ : Submodule K (T → K)) :
    space Cᵀ (B ∪ W) ≤ registry C L B W Y V₀ ∧
    space Lᵀ Y ≤ registry C L B W Y V₀ ∧
    space (1 : Matrix T T K) B ≤ registry C L B W Y V₀ := by
  refine ⟨(space_le ..).mpr ?_,(space_le ..).mpr ?_,(space_le ..).mpr ?_⟩
  · intro i hi
    exact Submodule.mem_sup_right (col_in_space (raw C L)
      (x := Sum.inl i) (by simp [active,hi]))
  · intro i hi
    exact Submodule.mem_sup_right (col_in_space (raw C L)
      (x := Sum.inr (Sum.inl i)) (by simp [active,hi]))
  · intro i hi
    exact Submodule.mem_sup_right (col_in_space (raw C L)
      (x := Sum.inr (Sum.inr i)) (by simp [active,hi]))

omit [Fintype I] [DecidableEq I] in
theorem registry_size {P M : Matrix T T K} {D J : Finset T}
    (hp : Chart P D V₀) (hm : Chart M J (registry C L B W Y V₀)) (h : D ⊆ J) :
    (J \ D).card ≤ B.card + W.card + (Y.card + B.card) := by
  let A := raw C L
  let E := active B W Y
  have hv : registry C L B W Y V₀ ≤ V₀ ⊔ ((pick A E)ᵀ)ᵀ.mulVecLin.range := by
    rw [Matrix.transpose_transpose,← show space A E = (pick A E).mulVecLin.range from space_range _ _]
    exact le_rfl
  apply (selected_width hp hm h hv).trans
  rw [Fintype.card_coe]
  exact active_size _ _ _

def off (A : Matrix T T K) (F : Finset T) :=
  axes K F * A - sectionM A F * axes K F

theorem registry_rows (hw : Supported W S) (hf : F ⊆ B)
    (L : Matrix I T K) (C : Matrix T T K) (R : Matrix T J K)
    (Y : Finset I) (Z : Finset J) (q : Matrix Z Y K)
    (V₀ : Submodule K (T → K)) :
    Rows (off (inner C S L R (raise Y Z q)) F) (registry C L B W Y V₀) := by
  obtain ⟨h₁,h₂,h₃⟩ := raw_rows C L B W Y V₀
  have h := Rows.from_space h₁
  exact Rows.inner_off hw (h.restrict subset_union_right) (Rows.from_space h₂)
    (h.restrict (hf.trans subset_union_left))
    (Rows.unit_iff.mpr ((space_mono _ hf).trans h₃)) _ _ _

theorem registry_span {P M : Matrix T T K} {D J₁ : Finset T}
    (hp : Chart P D V₀) (hm : Chart M J₁ (registry C L B W Y V₀))
    (hw : Supported W S) (hf : F ⊆ B) (R : Matrix T J K) (Z : Finset J)
    (q : Matrix Z Y K) {x : T → K} (hx : x ∈ Pᵀ.mulVecLin.range) :
    let A := off (inner C S L R (raise Y Z q)) F
    ∃ y : (J₁ \ D : Finset T) → K, A *ᵥ (pick Pᵀ (J₁ \ D) *ᵥ y) = A *ᵥ x :=
  hp.compress le_sup_left hm.seen (registry_rows hw hf L C R Y Z q V₀) hx

end Rank2.Large
