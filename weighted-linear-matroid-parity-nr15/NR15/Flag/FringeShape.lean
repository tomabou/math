import NR15.Flag.Fringe

/-! Logical description of a partially installed prefix, read from
right to left by the proof. The implementation writes it at once. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bundle
open NR53 NR15.Run NR15.Root.Flag Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {L : Type} [DecidableEq L] {N i j k n m : ℕ}
    {ι : Type} {T : ι → ℝ}
    {d : Ledger F N L}

namespace Fringe
variable {x : Packet} {u : Bool} {p q : ℤ} {a b k l : ℕ} {r : Mem ℤ}

variable {D : Ledger F N L} {C : ℕ → Fin N → F} {V : ℕ → Finset L}


structure Shape (d D : Ledger F N L) (k n : ℕ) (C : ℕ → Fin N → F)
    (V : ℕ → Finset L) (r : Mem ℤ) (p q : ℤ) : Prop where
  size : D.n = n+d.n
  left : ∀ i : Fin D.n, i.val < n →
    D.column i = C (k+i.val) ∧ D.marks i = V (k+i.val) ∧
    D.tint i = -1 ∧ D.price i = r (k+i.val) - q
  right : ∀ (i : Fin D.n) (j : Fin d.n), i.val = n+j.val →
    D.column i = d.column j ∧ D.marks i = d.marks j ∧
    D.tint i = d.tint j ∧ D.price i = d.price j + p - q

namespace Shape
variable (s : Shape d D k n C V r p q)

theorem empty : Shape d d k 0 C V r p p := by
  refine ⟨(Nat.zero_add _).symm,fun _ h => (Nat.not_lt_zero _ h).elim,?_⟩
  intro i j h
  rw [Nat.zero_add] at h
  rw [Fin.ext h,add_sub_cancel_right]
  exact ⟨rfl,rfl,rfl,rfl⟩

include s
theorem exists_old (i : Fin d.n) : ∃ j : Fin D.n, j.val = n+i.val :=
  ⟨⟨_,(Nat.add_lt_add_left i.isLt _).trans_eq s.size.symm⟩,rfl⟩

theorem old (i : Fin D.n) (h : n ≤ i.val) : ∃ j : Fin d.n, i.val = n+j.val :=
  ⟨⟨i.val-n,by have := s.size; omega⟩,(Nat.add_sub_of_le h).symm⟩

theorem locate (i : Fin D.n) :
    i.val < n ∨ ∃ j : Fin d.n, i.val = n+j.val :=
  (lt_or_ge i.val n).imp_right (s.old i)

theorem tint (i : Fin D.n) (t : D.tint i = 1) :
    ∃ j : Fin d.n, i.val = n+j.val ∧ d.tint j = 1 := by
  rcases s.locate i with h|⟨j,h⟩
  · have u := (s.left i h).2.2.1; omega
  exact ⟨j,h,(s.right i j h).2.2.1.symm.trans t⟩

end Shape
end Fringe
end NR15.Flag.Ordered.Bundle

