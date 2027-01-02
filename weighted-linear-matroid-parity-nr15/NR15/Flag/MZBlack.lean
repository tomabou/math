import NR15.Flag.MZAccess
import NR15.Flag.Watch
import NR15.Root.MdCycleBook
import NR15.Root.MdTrim
import NR15.Run.Compile
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Macro.Migrate
open NR53 Finset NR53.Wedge.Spin.Deferred.Nested
open NR53.Wedge.Spin.Deferred.Nested.Cut.Lens (saved_at rank_yes rank_no)
open NR53.Branched (rowBits)

variable {n : ℕ} {A B : Mem Bool} {l w : Mem ℕ} {e : Fin n ≃ Fin n}
    {F : Type} [Field F] [DecidableEq F] {ι : Type*} {W : ι → ℝ}
local notation "nr" => Cut.Lens.rank

def concatenate (a b : Ids) (j : ℕ) : ℕ := if j < a.1 then a.2 j else b.2 (j-a.1)

/-- Left-to-right stable partition and inverse array. The two consecutive
scans have length n even when one colour is absent. -/
def black (n : ℕ) (A : Mem Bool) : ℕ × Mem ℕ × Mem ℕ :=
  let a := enumerate A n
  let b := enumerate (fun i => !A i) n
  let t := tab 0 n (concatenate a b)
  (a.1,t,Refine.last t n)

theorem black_count (n : ℕ) (A : Mem Bool) :
    (black n A).1 = (univ.filter (fun i : Fin n => A i.val)).card := Watch.cardinal n A

private theorem add_rank (n : ℕ) (A : Mem Bool) :
    nr A n + nr (fun i => !A i) n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases a : A n = true
    · rw [rank_yes A _ a, rank_no _ _ (by simp [a])]
      omega
    rw [rank_no A _ a,rank_yes _ _ (by simp [a])]
    omega

private def spot (n : ℕ) (A : Mem Bool) (i : Fin n) : Fin n :=
  ⟨if A i.val then nr A i.val else nr A n + nr (fun j => !A j) i.val,by
    have s := add_rank n A
    split
    next a => exact lt_of_lt_of_le (saved_at i.isLt a).1 (by omega)
    next a =>
      have := (saved_at (b:=fun j => !A j) i.isLt (by simp [a])).1
      omega⟩

private theorem label_spot (n : ℕ) (A : Mem Bool) (i : Fin n) :
    (black n A).2.1 (spot n A i).val = i.val := by
  simp only [black,tab_in _ _ (spot n A i).isLt,concatenate]
  change (if (spot n A i).val < nr A n then (enumerate A n).2 (spot n A i).val else
      (enumerate (fun j => !A j) n).2 ((spot n A i).val - nr A n)) = _
  unfold spot
  by_cases a : A i.val = true
  · obtain ⟨u,h⟩ := saved_at i.isLt a
    simp only [if_pos a,if_pos u,h]
  obtain ⟨_,h⟩ := saved_at (b:=fun j => !A j) i.isLt (by simp [a])
  simp only [if_neg a,if_neg (not_lt.mpr (Nat.le_add_right _ _)),Nat.add_sub_cancel_left,h]

def ordered (n : ℕ) (A : Mem Bool) : Fin n ≃ Fin n :=
  (Equiv.ofBijective (spot n A) (Finite.injective_iff_bijective.mp (by
     intro i j h
     exact Fin.ext ((label_spot n A i).symm.trans
       ((congrArg (fun k : Fin n => (black n A).2.1 k.val) h).trans (label_spot n A j)))))).symm

theorem indexed {t : Mem ℕ} (h : ∀ i : Fin n, t i.val = (e i).val) :
    Code e t (Refine.last t n) := by
  refine ⟨h,?_⟩
  intro i
  have a := h (e.symm i)
  rw [Equiv.apply_symm_apply] at a
  obtain ⟨u,v⟩ := Refine.last_mem t (e.symm i).isLt
  rw [a] at u v
  let k : Fin n := ⟨_,u⟩
  have r : e k = i := Fin.ext ((h k).symm.trans v)
  exact congrArg Fin.val ((Equiv.eq_symm_apply _).mpr r)

theorem black_code (n : ℕ) (A : Mem Bool) :
    Code (ordered n A) (black n A).2.1 (black n A).2.2 := by
  apply indexed
  intro i
  have h := label_spot n A (ordered n A i)
  change (black n A).2.1 ((ordered n A).symm (ordered n A i)).val = _ at h
  rwa [Equiv.symm_apply_apply] at h

theorem black_tint (n : ℕ) (A : Mem Bool) :
    (fun i : Fin n => A i.val) ∘ ordered n A = rowBits n (black n A).1 := by
  funext i
  obtain ⟨j,rfl⟩ := (ordered n A).symm.surjective i
  rw [Function.comp_apply,Equiv.apply_symm_apply]
  change A j.val = decide ((spot n A j).val < nr A n)
  by_cases a : A j.val = true
  · simp [spot,a,(saved_at j.isLt a).1]
  simp [spot,a]

private theorem rank_lt {i j : Fin n} (a : A i.val = true) (b : A j.val = true) :
    nr A i.val < nr A j.val ↔ i < j := by
  refine ⟨fun u => ?_, fun u => (saved_at u a).1⟩
  rcases lt_trichotomy i j with h|rfl|h
  · exact h
  · exact (lt_irrefl _ u).elim
  exact ((saved_at h b).1.not_ge u.le).elim

theorem black_order (n : ℕ) (A : Mem Bool) (i j : Fin n) (h : A i.val = A j.val) :
    (ordered n A).symm i < (ordered n A).symm j ↔ i < j := by
  change (spot n A i).val < (spot n A j).val ↔ i < j
  by_cases a : A j.val = true
  · simp only [spot,h,if_pos a]
    exact rank_lt (h.trans a) a
  simp only [spot,h,if_neg a,Nat.add_lt_add_iff_left]
  exact rank_lt (A:=fun k => !A k) (by simp [a,h]) (by simp [a])

end NR15.Flag.Macro.Migrate
