import NR15.Root.HiValues
import NR15.Canopy.Trim

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
local notation "P" => Old.area n f
local notation "U" => Prod.fst f
open NR53.Phys.Bands
variable {φ : Set (Fin n) → ℕ}

open NR53.Wedge.Spin NR53.Wedge.Spin.Fold
variable {xs ys : List (Slip F (Fin n))} {u v : Slip F (Fin n)}

def weigh (φ : Set (Fin n) → ℕ) (i : Fin n) (u : Slip F (Fin n)) :=
  if i ∈ u.domain then u.width.toNat * φ u.domain else 0

theorem read_total (π : Read (orderTag n f) 0 xs) :
    (xs.map (weigh φ i)).sum =
    ∑ k ∈ range xs.length, if i ∈ P k then (f.2.1.2 k).2.2.2.1.toNat * φ (P k) else 0 := by
  induction xs with
  | nil => simp
  | cons u xs ih =>
    rw [Read,Nat.zero_add] at π
    rw [List.map_cons,List.sum_cons,List.length_cons,sum_range_succ,add_comm,ih π.2]
    have e : (f.2.1.2 xs.length).2.2.2.1 = u.width := π.1.time
    rw [e,show P xs.length = u.domain from Set.ext π.1.area]
    rfl

theorem stack_total (π : Reduce.Stack n f xs) :
    (xs.map (weigh φ i)).sum = massAt φ f i := by
  rw [massAt,π.1]
  exact read_total π.2

theorem inserted (xs : List (Slip F (Fin n))) (u : Slip F (Fin n)) :
    ((Fold.insert u xs).map (weigh φ i)).sum ≤ weigh φ i u + (xs.map (weigh φ i)).sum := by
  cases xs with
  | nil => simp [Fold.insert]
  | cons v xs =>
    rw [Fold.insert]
    split
    next h =>
      simp only [List.map_cons,List.sum_cons,← add_assoc,weigh,joined,h.2]
      apply Nat.add_le_add_right
      split
      · rw [← add_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    exact le_rfl

theorem compress (xs : List (Slip F (Fin n))) :
    ((Fold.fold xs).map (weigh φ i)).sum ≤ (xs.map (weigh φ i)).sum := by
  induction xs with
  | nil => exact le_rfl
  | cons u xs ih =>
    rw [Fold.fold,List.map_cons,List.sum_cons]
    exact (inserted _ _).trans (Nat.add_le_add_left ih _)

theorem decline (h : Reduce.Peel.Trace n f g) : massAt φ g i ≤ massAt φ f i := by
  obtain ⟨xs,q,r⟩ := h
  rw [← stack_total q,← stack_total r]
  refine le_trans ?_ (compress _)
  have s : (Fold.broad (Fold.fold xs)).Sublist (Fold.fold xs) := List.filter_sublist
  exact List.Sublist.sum_le_sum (s.map _) (fun _ _ => Nat.zero_le _)

structure Outline (n : ℕ) (f g : Replace.Packet F) : Prop where
  len : f.1 = g.1
  area : ∀ k < f.1, Old.area n g k = Old.area n f k
  time : ∀ k < f.1, (g.2.1.2 k).2.2.2.1 = (f.2.1.2 k).2.2.2.1

theorem Outline.mass (h : Outline n f g) : massAt φ g i = massAt φ f i := by
  rw [massAt,massAt,← h.len]
  refine sum_congr rfl (fun k e => ?_)
  rw [h.area _ (mem_range.mp e),h.time _ (mem_range.mp e)]

theorem Outline.trans {r : Replace.Packet F} (h : Outline n f g) (h₁ : Outline n g r) :
    Outline n f r :=
  ⟨h.len.trans h₁.len,fun _ t => (h₁.area _ (t.trans_eq h.len)).trans (h.area _ t),
    fun _ t => (h₁.time _ (t.trans_eq h.len)).trans (h.time _ t)⟩

end Logbook
end NR15.Root.High
