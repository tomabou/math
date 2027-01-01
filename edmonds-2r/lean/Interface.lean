import ShortPoint
import TinyBounds
import TinyProgress

/-! # Input matrices, grids and rank certificates

The first sheet holds the constant matrix and each remaining sheet holds
a variable coefficient. A separate array holds the grid when one is
supplied. An embedding preserves the rank promise and the validity of a
certificate whose three test values lie in the original field.
-/

set_option autoImplicit false
noncomputable section
open Fintype
namespace SymbolicRank

def gridSize (m : ℕ) := 32 * (m + 2)^3

theorem gridSize_ok (I : Type) [Fintype I] :
    max 42 (Net.gridLimit I + 1) ≤ gridSize (card I) := by
  have step := Tiny.grid_bound (I := I) (N := card I) le_rfl
  unfold gridSize
  ring_nf at step ⊢
  omega

theorem gridSize_bound {m N : ℕ} (hm : m ≤ N) : gridSize m ≤ 256 * (N+1)^3 := by
  unfold gridSize
  apply le_trans (b := 32 * (N+2)^3) (by gcongr)
  ring_nf
  omega

section Certificate
variable {F L : Type} [Field F] [Field L]
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

omit [Fintype J] [Fintype K] in
theorem value_map_eq (f : F →+* L) (A : Matrix J K F) (B : I → Matrix J K F)
    (x : I → F) :
    value (A.map f) (fun i => (B i).map f) (f ∘ x) = (value A B x).map f := by
  ext i j
  simp [value,Matrix.sum_apply,Matrix.map_apply,smul_eq_mul]

/-- The same three labels and minor indices certify the rank downstairs. -/
theorem Certificate.Valid.descend (f : F →+* L) {c : Certificate I J K}
    {A : Matrix J K F} {B : I → Matrix J K F} {g : Fin 3 → F}
    (h : c.Valid (A.map f) (fun i => (B i).map f) (f ∘ g)) : c.Valid A B g := by
  unfold Certificate.Valid at h ⊢
  rw [comm_pencil,Function.comp_assoc,value_map_eq,rank_map] at h
  refine ⟨h.1,h.2.1,?_⟩
  intro z
  apply h.2.2
  have e := congrArg f z
  rw [RingHom.map_det,map_zero] at e
  exact e

end Certificate

namespace Edmonds

abbrev Rect (n p : ℕ) (F : Type) := Matrix (Fin n) (Fin p) F
abbrev Cells (m n p : ℕ) := Option (Fin m) × Fin n × Fin p
abbrev ExtendedCells (m n p : ℕ) := Cells m n p ⊕ Fin (gridSize m)
abbrev Answer (m n p : ℕ) := Certificate (Fin m) (Fin n) (Fin p)

structure Input (m n p : ℕ) (F : Type) where
  A : Rect n p F
  B : Fin m → Rect n p F

abbrev WithGrid (m n p : ℕ) (F : Type) := Input m n p F × (Fin (gridSize m) → F)

variable {m n p : ℕ} {F : Type}

def Input.data (u : Input m n p F) (i : Cells m n p) :=
  match i.1 with
  | none => u.A i.2.1 i.2.2
  | some k => u.B k i.2.1 i.2.2

def fullData (u : WithGrid m n p F) : ExtendedCells m n p → F :=
  Sum.elim u.1.data u.2

def Input.rankTwo [Field F] (u : Input m n p F) := ∀ i, (u.B i).rank ≤ 2

theorem grid_three (m : ℕ) : 3 ≤ gridSize m := by
  unfold gridSize
  ring_nf
  omega

def firstThree (g : Fin (gridSize m) → F) := subgrid g (grid_three m)

def size (m n p : ℕ) := m + n + p
theorem sizes (m n p : ℕ) :
    Fintype.card (Fin m) ≤ size m n p ∧ Fintype.card (Fin n) ≤ size m n p ∧
      Fintype.card (Fin p) ≤ size m n p := by
  simp only [Fintype.card_fin,size]
  omega

variable [Field F]

theorem rank_le {u : Input m n p F} {t : Fin 3 → F} {c : Answer m n p}
    (h : c.Valid u.A u.B t) : c.rank ≤ p := by
  rw [← h.2.1]
  exact (Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin _)

variable {L : Type} [Field L]

def Input.map (u : Input m n p F) (f : F →+* L) : Input m n p L :=
  ⟨u.A.map f,fun i => (u.B i).map f⟩

theorem Input.rankTwo.map {u : Input m n p F} (r : u.rankTwo) (f : F →+* L) :
    (u.map f).rankTwo := by
  intro i
  change ((u.B i).map f).rank ≤ 2
  rw [rank_map]
  exact r i

end Edmonds
end SymbolicRank
