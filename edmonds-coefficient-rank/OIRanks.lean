import OICoordinate
import BDMinors
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Prefix ranks detect tensor pivots

A first nonzero position is equivalent to a jump of row-prefix ranks.
Theorem `SameMinors.pivot` recovers these jumps from the zero status
of the minors, using the rank characterization in `BDMinors`.
-/
set_option autoImplicit false
noncomputable section
namespace OI

section Prefix

variable {d h n : ℕ} {F J : Type*} [Field F] [Fintype J]

abbrev Before (p : Slots d h n) := {q : Slots d h n // wordKey q < wordKey p}
abbrev Through (p : Slots d h n) := {q : Slots d h n // wordKey q ≤ wordKey p}

def beforeMatrix (M : Matrix (Slots d h n) J F) (p : Slots d h n) :=
  M.submatrix (Subtype.val : Before p → _) id

def throughMatrix (M : Matrix (Slots d h n) J F) (p : Slots d h n) :=
  M.submatrix (Subtype.val : Through p → _) id

theorem hasPivot_iff_ker (M : Matrix (Slots d h n) J F) (p : Slots d h n) :
    HasPivot (LinearMap.range M.mulVecLin) p ↔
      LinearMap.ker (throughMatrix M p).mulVecLin <
        LinearMap.ker (beforeMatrix M p).mulVecLin := by
  have atB (x : J → F) (q : Before p) :
      (beforeMatrix M p).mulVecLin x q = M.mulVecLin x q.val := rfl
  have atT (x : J → F) (q : Through p) :
      (throughMatrix M p).mulVecLin x q = M.mulVecLin x q.val := rfl
  have inc : LinearMap.ker (throughMatrix M p).mulVecLin ≤
      LinearMap.ker (beforeMatrix M p).mulVecLin := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    funext q
    exact congrFun hx (⟨q.val,q.property.le⟩ : Through p)
  rw [lt_iff_le_not_ge]
  constructor
  · rintro ⟨v,⟨x,rfl⟩,hne,hzero⟩
    refine ⟨inc,fun back => hne ?_⟩
    have xB : x ∈ LinearMap.ker (beforeMatrix M p).mulVecLin := by
      rw [LinearMap.mem_ker]
      exact funext fun q => hzero q.val q.property
    exact congrFun (LinearMap.mem_ker.mp (back xB)) (⟨p,le_rfl⟩ : Through p)
  · rintro ⟨_,bad⟩
    rw [SetLike.le_def] at bad
    push_neg at bad
    obtain ⟨x,hx,hnot⟩ := bad
    rw [LinearMap.mem_ker] at hx hnot
    have zero (q : Slots d h n) (hq : wordKey q < wordKey p) :
        M.mulVecLin x q = 0 := congrFun hx (⟨q,hq⟩ : Before p)
    refine ⟨M.mulVecLin x,⟨x,rfl⟩,?_,zero⟩
    intro hp
    apply hnot
    funext q
    rw [atT]
    rcases q.property.eq_or_lt with e | lt
    · rw [wordKey_injective e]
      exact hp
    · exact zero q.val lt

theorem hasPivot_iff_rank (M : Matrix (Slots d h n) J F) (p : Slots d h n) :
    HasPivot (LinearMap.range M.mulVecLin) p ↔
      (beforeMatrix M p).rank < (throughMatrix M p).rank := by
  rw [hasPivot_iff_ker, Matrix.rank, Matrix.rank]
  have through := (throughMatrix M p).mulVecLin.finrank_range_add_finrank_ker
  have before := (beforeMatrix M p).mulVecLin.finrank_range_add_finrank_ker
  constructor
  · intro h
    have e := Submodule.finrank_lt_finrank_of_lt h
    omega
  · intro h
    have inc : LinearMap.ker (throughMatrix M p).mulVecLin ≤
        LinearMap.ker (beforeMatrix M p).mulVecLin := by
      intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      funext q
      exact congrFun hx (⟨q.val,q.property.le⟩ : Through p)
    apply lt_of_le_of_ne inc
    intro e
    rw [e] at through
    omega

end Prefix
section Minors

variable {F J K : Type*} [Field F] [Fintype J] [Fintype K]

open BoundedRank (minorOfRank minorBound)

/-- Only finitely many zero tests are required. -/
def SameMinors (A B : Matrix J K F) : Prop :=
  ∀ (k : ℕ), k ≤ Fintype.card K → ∀ (u : Fin k → J) (v : Fin k → K),
    (A.submatrix u v).det ≠ 0 ↔ (B.submatrix u v).det ≠ 0

omit [Fintype J] in
theorem SameMinors.rows {A B : Matrix J K F} (h : SameMinors A B)
    {I : Type*} (f : I → J) : SameMinors (A.submatrix f id) (B.submatrix f id) :=
  fun k hk u v => h k hk (f ∘ u) v

theorem SameMinors.rank_eq {A B : Matrix J K F} (h : SameMinors A B) : A.rank = B.rank := by
  obtain ⟨u,v,ne⟩ := minorOfRank A A.rank rfl
  obtain ⟨u',v',ne'⟩ := minorOfRank B B.rank rfl
  exact le_antisymm
    (minorBound B ((h _ A.rank_le_card_width u v).mp ne))
    (minorBound A ((h _ B.rank_le_card_width u' v').mpr ne'))

end Minors

section FullArrays

variable {F K : Type*} [Field F] [Fintype K] {d h n : ℕ}

theorem SameMinors.pivot {A B : Matrix (Slots d h n) K F} (hAB : SameMinors A B)
    (p : Slots d h n) :
    HasPivot (LinearMap.range A.mulVecLin) p ↔ HasPivot (LinearMap.range B.mulVecLin) p := by
  classical
  rw [hasPivot_iff_rank,hasPivot_iff_rank,beforeMatrix,throughMatrix,
      (hAB.rows (Subtype.val : Before p → _)).rank_eq,
      (hAB.rows (Subtype.val : Through p → _)).rank_eq]
  rfl

end FullArrays
end OI
