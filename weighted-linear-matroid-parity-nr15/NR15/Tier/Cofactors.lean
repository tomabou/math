import NR15.Tier.Blades
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.Fintype.Option

/-! Canonical choices of the two kinds of ordinary odd cofactor.
The column part is a signed deletion of a complete input pair.
The row part is a linear functional on the physical rows. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Exterior
open NR53.Wedge NR53.Skew Module Finset
variable {F R I : Type} [Field F] [Fintype R] [DecidableEq R]
  (A : I × Bool → R → F) (s : Finset I)

theorem leg_enum (s : Finset I) (k : ↥s × Bool) : k ∈ legs s.attach.toList := by
  rcases k with ⟨i,b⟩
  simp [legs_mem]

omit [DecidableEq R] in
theorem blade_size (nonzero : blade F A s ≠ 0) :
    LinearIndependent F (chosen A s) ∧ 2*s.card ≤ Fintype.card R := by
  rw [blade_chosen] at nonzero
  have a := word_size (chosen A s) (legs_nodup (nodup_toList _)) (leg_enum s) nonzero
  simpa [mul_comm] using a

def row : Dual F (R → F) where
  toFun u := if 2*s.card + 1 = Fintype.card R
    then top F R (gen F u * blade F A s) else 0
  map_add' u v := by split <;> simp_all [add_mul]
  map_smul' c v := by split <;> simp_all

omit [DecidableEq R] in
theorem row_eval (u : R → F) (eq : 2*s.card + 1 = Fintype.card R) :
    row A s u = top F R (gen F u * blade F A s) := by simp [row,eq]

omit [DecidableEq R] in
theorem row_kill {i : I} (hi : i ∈ s) (c : Bool) : row A s (A (i,c)) = 0 := by
  simp [row, blade_kill A hi c]

theorem row_ne (u : R → F) :
    row A s u ≠ 0 ↔ 2*s.card + 1 = Fintype.card R ∧
      LinearIndependent F (chosen A s) ∧ u ∉ Submodule.span F (Set.range (chosen A s)) := by
  by_cases eq : 2*s.card + 1 = Fintype.card R
  · rw [row_eval _ _ _ eq, and_iff_right eq]
    let v := fun i : Option (↥s × Bool) => Option.elim i u (chosen A s)
    have h : gen F u * blade F A s = word F v (headList (legs s.attach.toList)) := by
      rw [headList,word,← word_pull,blade_chosen]
      rfl
    have q : Fintype.card (Option (↥s × Bool)) = Fintype.card R := by
      simpa [mul_comm] using eq
    rw [h, top_detect v (head_nodup (legs_nodup (nodup_toList _)))
      (head_all (leg_enum _)) q, linearIndependent_option]
    rfl
  · simp [row,eq]

variable [DecidableEq I]

def column (k : I × Bool) : F :=
  if k.1 ∈ s then
    if k.2 then -row A (s.erase k.1) (A (k.1,false))
    else row A (s.erase k.1) (A (k.1,true))
  else 0

omit [DecidableEq R] in
theorem outside (i : I) (n : i ∉ s) (b : Bool) : column A s (i,b) = 0 := by simp [column,n]

theorem column_size (k : I × Bool) (nz : column A s k ≠ 0) :
    2*s.card = Fintype.card R + 1 := by
  rcases k with ⟨i,b⟩
  by_cases p : i ∈ s
  · have m : (s.erase i).card + 1 = s.card := card_erase_add_one p
    have u : row A (s.erase i) (A (i,!b)) ≠ 0 := by
      cases b <;> simpa [column,p] using nz
    have w := ((row_ne _ _ _).mp u).1
    omega
  · exact False.elim (nz (outside _ _ i p b))

omit [DecidableEq R] in
theorem row_column (i : I) (n : i ∉ s) :
    column A (insert i s) (i,false) = row A s (A (i,true)) ∧
    column A (insert i s) (i,true) = -row A s (A (i,false)) := by
  simp [column,erase_insert n]

end NR15.Tier.Exterior
