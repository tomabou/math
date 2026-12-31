import NR53.PageBase
import NR53.RecoveryRegion

/-! Relate actual live axes to the row and fringe counts of the recovery region. A single pivot of the heavy child can occur in the light prefix. -/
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
open Recovery.Groups Recovery.Pins
variable {g : Grid F} {v : Mem ℤ} {l : Mem Pointer} {t : ℕ} {u : Bool}
variable {z : Region}
structure Bound (x : Board) (z : Region) : Prop where
  le : x.n ≤ z.N
  head : ∀ i < x.n, x.live i = true → x.owner i = x.key → x.busy i = true
  heavy : ∃ Y : Finset ℕ, Y.card ≤ z.a ∧ ∀ i < x.n,
    x.live i = true → x.row i = true → x.owner i = x.key → i ∈ Y
  other : ∀ b : Bool, ∃ Y : Finset ℕ, Y.card ≤ (if b then z.c else z.d) ∧
    ∀ i < x.n, x.live i = true → x.row i = b → x.owner i ≠ x.key → i ∈ Y

theorem Listed.into {n : ℕ} {p : Ids} {P : Fin n → Prop} {X : Finset ℕ}
    (h : Listed p P) (t : ∀ i, P i → i.val ∈ X) : p.1 ≤ X.card := by
  let e : Fin p.1 → ↥X := fun i => ⟨(h.atId i).val,t _ (h.hit i)⟩
  have f : Function.Injective e := fun _ _ r => h.inj (Fin.ext (congrArg Subtype.val r))
  simpa using Fintype.card_le_of_injective e f

namespace Bound
variable (y : Bound x z)
include y

theorem row : (x.slice true true).1 ≤ z.a := by
  obtain ⟨X,h,k⟩ := y.heavy
  refine ((x.listed_slice true true).into (X:=X) ?_).trans h
  intro i p
  exact k _ i.isLt (Bool.and_eq_true_iff.mp p.1).1 p.2.2
    (of_decide_eq_true (Bool.and_eq_true_iff.mp p.2.1).1)

theorem top (b : Bool) : x.start b ≤ (if b then z.c else z.d) + 3 := by
  obtain ⟨X,h,k⟩ := y.other b
  have f : (x.first b).1 ≤ (insert x.key X).card := by
    apply (x.listed_first b).into
    intro i p
    by_cases e : x.owner i.val = x.key
    · have s := y.head i.val i.isLt p.1 e
      have w := p.2.1
      simp [Board.long,Board.actual,Board.late,Board.isHead,s,e,p.1] at w
      exact mem_insert.mpr (.inl w.symm)
    exact mem_insert.mpr (.inr (k _ i.isLt p.1 p.2.2 e))
  have l := card_insert_le x.key X
  unfold Board.start
  omega

theorem prefix_bound : Recovery.Prefix z.a z.c z.d z.N (x.panel g u) :=
  ⟨y.row,((x.listed_slice true false).le).trans y.le,y.top true,y.top false⟩

end Bound

end NR53.Packing
