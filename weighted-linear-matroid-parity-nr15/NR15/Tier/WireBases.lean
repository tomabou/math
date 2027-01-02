import NR15.Tier.WireFinish

/-! Preservation of the whole principal support of complete pairs
through elimination, not just the optimal basis. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Wire
open NR53 NR53.Phys NR53.Skew NR53.Wedge Classical Matrix Finset
open NR53.Wedge.Spin
variable {F I J V E : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype E] {h : ℕ} {A B : Matrix I I F} {root : I → I} {u : I → I → F}
  {Z : FieldBook F I E V} {P : I → V} {R S : I → V → F}

theorem vacuum (a : Alt A) (l : List I) (t : l.Nodup) :
    vac ((matrixForm a).C (term F l)) ≠ 0 ↔ NonsingularOn A {i | i ∈ l} := by
  have c := criterion (A:=matrixForm a) (List.nodup_reverse.mpr t)
  rw [rootFlip,LinearEquiv.trans_apply,pairing_apply,inverse,List.reverse_reverse,from_empty t] at c
  have e : physical (matrixForm a) = A := Matrix.ext (matrix_at a)
  have r : Set.range (Subtype.val : Chosen l.reverse → I) = {i | i ∈ l} := by
    ext i
    exact ⟨fun ⟨j,h⟩ => h ▸ List.mem_reverse.mp j.property,
      fun h => ⟨⟨i,List.mem_reverse.mpr h⟩,rfl⟩⟩
  rw [e,corner,range_regular,and_iff_right Subtype.val_injective,r] at c
  exact c

theorem image_regular [Fintype J] [DecidableEq J] (A : Matrix I I F)
    (f : J ↪ I) (Y : Set J) :
    NonsingularOn A (f '' Y) ↔ NonsingularOn (A.submatrix f f) Y := by
  have e : Set.range (Subtype.val : Y → J) = Y := by ext; simp
  have r : Set.range (f ∘ (Subtype.val : Y → J)) = f '' Y := by
    rw [Set.range_comp,e]
  have u := f.injective.comp (Subtype.val_injective (p:=fun i => i ∈ Y))
  have l := range_regular A (f ∘ (Subtype.val : Y → J))
  rw [and_iff_right u,r] at l
  rw [← l]
  have h := range_regular (A.submatrix f f) (Subtype.val : Y → J)
  rw [and_iff_right Subtype.val_injective,e] at h
  exact h

variable (s : Solution Z S) (b : Simple Z) (w : Lifted Z root A u P R) (d : Fin h ≃ E)
include s b w d

theorem Lifted.bases (a : Alt A) (Y : Set I) (m : Board.Saturated root Y) :
    NonsingularOn A Y ↔ NonsingularOn (kernel Z S) Y := by
  let l := Y.toFinset.toList
  have t : l.Nodup := nodup_toList _
  have g : {i | i ∈ l} = Y := by ext; simp [l]
  have e := w.evaluation s b d a l (by rwa [g])
  have q := congrArg vac e
  simp only [vac_push] at q
  have y := vacuum a l t
  have z := vacuum (kernel_alt b.alt S) l t
  rw [g] at y z
  rw [← y,← z,q]

section
variable {n : ℕ} {a : Fin n → Fin n} {A : Matrix (Fin n) (Fin n) F}

omit s b w d in
theorem internal {i : Fin n} (f : J ↪ Fin n) (q : ∀ j, a (f j) = i) :
    (Sector.inside a A).submatrix f f = A.submatrix f f := by
  ext j k
  exact ite_eq_left ((q j).trans (q k).symm)

end
end NR15.Tier.Wire
