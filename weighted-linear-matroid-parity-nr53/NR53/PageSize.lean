import NR53.PageLines
import NR53.PackGrid
import NR53.PageParts

/-! Count rows in each ordinary prefix. One heavy group may have its only row in the tail. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F]
open Skew Skew.Hubs Skew.Fan Force Front
variable {x : Board} {U H : Type} {D : Skew.Family F (Fin x.n) U} {R : Hubs D H}
  {S : Set H} {i j : Fin x.n}
open Recovery Recovery.Book
variable {b : Bool}

section
variable {g : Grid F} {v : Mem ℤ} {l : Mem Pointer} {t : ℕ} {u : Bool}

theorem Listed.fit {n : ℕ} {l y : Ids} {P Q : Fin n → Prop}
    (a : Listed l P) (b : Listed y Q) (e : ∀ i, P i → Q i) : l.1 ≤ y.1 := by
  choose f t using fun j => b.onto _ (e _ (a.hit j))
  have h : Function.Injective f := fun i j v =>
    a.inj ((t i).symm.trans ((congrArg b.atId v).trans (t j)))
  simpa using Fintype.card_le_of_injective f h

theorem Board.slice_le (x : Board) (b : Bool) : (x.slice false b).1 ≤ (x.first b).1 :=
  (x.listed_slice false b).fit (x.listed_first b) fun i h =>
    ⟨(Bool.and_eq_true_iff.mp h.1).1,by simp [Board.long,h.2.1],h.2.2⟩

theorem Board.firstRows (x : Board) (i : ℕ) (h : i < (x.strip false).1)
    (v : x.row ((x.strip false).2 i) = true) : i < (x.slice false true).1 := by
  by_contra e
  change i < (x.slice false true).1 + (x.slice false false).1 at h
  let j := i - (x.slice false true).1
  have u : j < (x.slice false false).1 := by unfold j;omega
  have p : (x.strip false).2 i = (x.slice false false).2 j := by
    have t := cat_right (l:=x.slice false true) (t:=x.slice false false) u
    rw [show (x.slice false true).1 + j = i by unfold j;omega] at t
    exact t
  rw [p] at v
  exact Bool.false_ne_true (((x.listed_slice false false).hit ⟨j,u⟩).2.2.symm.trans v)

namespace Ready
variable (h : Ready x R S)
include h

theorem pure_le : x.pure.1 ≤ (x.first false).1 := by
  apply x.listed_pure.fit (x.listed_first false)
  intro i t
  simp only [Board.simple,Bool.and_eq_true,Bool.not_eq_true'] at t
  exact ⟨t.1.1,by simp [Board.long,Board.actual,t.1.2],h.dark t.1.2 _ rfl⟩

theorem hubs_le : x.hubs.1 ≤ (x.first true).1 + 1 := by
  let W := Fin (x.first true).1
  let key : Option W → ℕ := fun o => o.elim x.key (fun j => x.owner ((x.listed_first true).atId j).val)
  have p (i : Fin x.hubs.1) : ∃ j, key j = (x.name i).val := by
    obtain ⟨k,e,r,t⟩ := h.named_row i
    by_cases v : (x.name i).val = x.key
    · exact ⟨none,v.symm⟩
    have m : x.owner k.val = (x.name i).val := (h.owner k).trans (congrArg Fin.val e)
    have w : x.long k.val = false := by simp [Board.long,Board.late,m,v]
    obtain ⟨j,s⟩ := (x.listed_first true).onto k ⟨(h.live _).mpr t,w,r⟩
    exact ⟨some j,(congrArg (fun y : Fin x.n => x.owner y.val) s).trans m⟩
  choose f v using p
  have inj : Function.Injective f := fun i j t =>
    x.listed_hubs.inj (Fin.ext ((v i).symm.trans ((congrArg key t).trans (v j))))
  simpa [W] using Fintype.card_le_of_injective f inj

end Ready

end

/-! The ordinary two-gate procedure uses the actual light prefix length. No dummy row tokens depend on the number of column-only pairs. -/
section
open Recovery.Groups Recovery.Pins
variable {g : Grid F} {v : Mem ℤ} {l : Mem Pointer} {t : ℕ} {u : Bool}
namespace Ready
variable (h : Ready x R S)

include h
theorem sized : Heavy.Size (x.panel g u) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change 0 < 2+_;omega
  · change 0 < 2+_;omega
  · change x.hubs.1 ≤ x.start true + 1
    unfold Board.start
    have := h.hubs_le;omega
  · exact h.pure_le.trans (Nat.le_add_left _ _)
  · exact Nat.add_le_add ((x.slice_le true).trans (Nat.le_add_left _ _))
      ((x.slice_le false).trans (Nat.le_add_left _ _))
  intro i t r
  have m : i < (x.strip false).1 := t
  have a : i < x.shared.1 := (lt_of_lt_of_le m (Nat.le_add_right _ _)).trans_le
    (Nat.le_add_right _ (x.slice true false).1)
  let j : Fin x.shared.1 := ⟨i,a⟩
  have d : x.row ((x.strip false).2 i) = true := by
    rw [← x.lightPart j m]
    change (x.sharedData x.ids j.val).2.1 = true at r
    rw [h.record] at r
    exact r
  exact (x.firstRows i m d).trans_le ((x.slice_le true).trans (Nat.le_add_left _ _))

end Ready
end

end NR53.Packing
