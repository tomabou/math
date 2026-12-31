import NR53.FlipInput
import NR53.PivotBalance

/-! The enumerated arrays are bijections. The active dimensions of both rectangular products are controlled by the number of stored rows. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Flip
open Finset Matrix Module Skew Wedge Wedge.Spin Elim
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
  {A C : Matrix (Fin n) (Fin n) F} {side : Fin n → Bool} {X : List (Fin n)}
  {i j : Fin n}

section

def ident {b : Ids} {w : Mem Bool} {P : Fin n → Prop} (h : Lists w n b)
    (t : ∀ i : Fin n, w i.val = true ↔ P i) : Fin b.1 ≃ {i // P i} := by
  let v (i : Fin b.1) : Fin n := ⟨_,(h.valid _ i.isLt).1⟩
  let f (i : Fin b.1) : {i // P i} := ⟨v i,(t _).mp (h.valid _ i.isLt).2⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro i j e
    exact Fin.ext (h.inject _ i.isLt _ j.isLt
      (congrArg (fun i : {i // P i} => i.val.val) e))
  · intro j
    obtain ⟨k,t,u⟩ := h.all _ j.val.isLt ((t _).mpr j.property)
    exact ⟨⟨k,t⟩,Subtype.ext (Fin.ext u)⟩

variable {y : Packet F}
namespace Plan
variable (a : Plan y A side X)

def labels : Fin y.2.1.1 ≃ Chosen X := ident a.chosen a.ok.mask

def places : Fin y.2.2.2.1 ≃ {i // switched side X i = true} :=
  ident a.rows (fun i => by rw [a.bits])

include a
theorem sizes : height y ≤ n ∧ height y ≤ 3*Fintype.card {i // side i = true} := by
  have e := Fintype.card_congr a.labels
  have f := Fintype.card_congr a.places
  rw [Fintype.card_fin] at e f
  have g := Fintype.card_le_of_injective (Subtype.val : Chosen X → Fin n)
    Subtype.val_injective
  have h := Fintype.card_le_of_injective
    (Subtype.val : {i // switched side X i = true} → Fin n) Subtype.val_injective
  rw [Fintype.card_fin] at g h
  have t := switched_size a.ok.src.graded a.ok.src.alt a.ok.legal
  have u := block_size a.ok.src.alt a.ok.src.graded a.ok.legal
  exact ⟨max_le (e.le.trans g) (f.le.trans h),max_le (e.le.trans (u.trans (by omega))) (f.le.trans t)⟩

end Plan

end

/-! The store has constant height through any number of principal pivots. Selected coordinates switch sides in equal numbers. -/
section

theorem conserved (a : Alt A) (b : Graded A side Bool.not) (r : Regular (corner A X)) :
    Fintype.card {i // switched side X i = true} = Fintype.card {i // side i = true} := by
  have e : Alt (corner A X) := by
    have u : physical (matrixForm a) = A := by ext i j;exact matrix_at a i j
    rw [← u]
    exact (matrixForm a).table_alt (axis F ∘ (Subtype.val : Chosen X → Fin n))
  have z := colors e (b.sub (Subtype.val : Chosen X → Fin n)) r
  have l : Fintype.card {i : Chosen X // ¬side i.val = true} =
      Fintype.card {i : Chosen X // side i.val = true} := by
    rw [Fintype.card_subtype_compl,z,two_mul]
    exact Nat.add_sub_cancel _ _
  have t {I : Type} [Fintype I] (p : I → Prop) [DecidablePred p] :
      Fintype.card {i // p i} = ∑ i, if p i then (1:ℕ) else 0 := by
    rw [sum_boole,Fintype.card_subtype,Nat.cast_id]
  rw [t,t] at l ⊢
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ X),
      ← Fintype.sum_subtype_add_sum_subtype (fun i => i ∈ X) (fun i => if side i then 1 else 0)]
  apply congrArg₂ (·+·)
  · erw [Subsingleton.elim (List.Subtype.fintype X)
      (Subtype.fintype (fun i : Fin n => i ∈ X))] at l
    refine Eq.trans ?_ l
    apply sum_congr rfl
    intro i _
    simp [switched,i.property]
  · apply sum_congr rfl
    intro i _
    rw [switched,ite_eq_right i.property]

variable {y : Packet F}
theorem Plan.width (a : Plan y A side X) :
    height y ≤ 2 * Fintype.card {i // side i = true} := by
  have e := Fintype.card_congr a.labels
  have f := Fintype.card_congr a.places
  rw [Fintype.card_fin] at e f
  rw [conserved a.ok.src.alt a.ok.src.graded a.ok.legal] at f
  have t := block_size a.ok.src.alt a.ok.src.graded a.ok.legal
  exact max_le (e.le.trans t) (by omega)

end

end NR53.Flip
