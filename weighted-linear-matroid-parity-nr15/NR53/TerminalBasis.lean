import NR53.TerminalEquiv
import NR53.RestartEmbed

/-! Delete the old private pairs in the terminal field book. The locations are inherited for the real legs and both ends of every retained wire. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Terminal
open Matrix Finset Skew Phys Phase
open scoped Classical symmDiff
variable {F V : Type} [Field F] [Fintype V] {r p h b n : ℕ} {A : Mat F r p}
  {D : Mat F (r+h+h) (p+h)} {J K : Selection p} {w : Fin p → ℤ}
  {Z : Table F (p+h) b V} {u : Fin (p+h) × Bool → ℤ}

abbrev Space (p b : ℕ) := Skew.Terminal (Fin p × Bool) (Fin b)

def liftPair (h : ℕ) (i : Fin p × Bool) := (Fin.castAdd h i.1,i.2)

def embed (Z : Table F (p+h) b V) : Space p b → V :=
  fun i => Z.names (Sum.map (liftPair h) id i)

theorem embed_injective (Z : Table F (p+h) b V) : Function.Injective (embed Z) := by
  rintro (⟨i,u⟩|j) (⟨k,v⟩|l) a <;>
    have e := Z.names.injective a <;> simp [Sum.map,liftPair] at e ⊢
  · exact e
  · exact e

def smaller (Z : Table F (p+h) b V) : Table F p b (Space p b) where
  names := Equiv.refl _
  side := Z.side ∘ embed Z
  fee := Z.fee ∘ embed Z
  cuts := ⟨fun e => embed Z ⁻¹' Z.cuts.part e,Z.cuts.len⟩
  mat := Z.mat.submatrix (embed Z) (embed Z)

theorem nesting (q : Z.cuts.Nested) : (smaller Z).cuts.Nested := by
  intro i j
  rcases q i j with a|a|a
  · exact .inl fun _ h => a h
  · exact .inr (.inl fun _ h => a h)
  exact .inr (.inr (Set.disjoint_left.mpr fun _ x y => Set.disjoint_left.mp a x y))

/-! The deleted columns are present in both physical bases. Every auxiliary axis is retained, and the principal submatrix for any exchange of original pairs is unchanged. -/
theorem kept (Z : Table F (p+h) b V) (J K : Selection p) :
    Set.range (fun i : ↥((smaller Z).names.keep (exchanged J K)) => embed Z i.val) =
      Z.names.keep (exchanged (Extra.encode J univ) (Extra.encode K univ)) := by
  ext i
  constructor
  · rintro ⟨⟨j,w⟩,rfl⟩
    cases j with
    | inl j =>
      have y : j ∈ exchanged J K := ((smaller Z).names.keep_first _ _).mp w
      apply (Z.names.keep_first _ (liftPair h j)).mpr
      simpa [liftPair,exchanged] using y
    | inr j => exact Z.names.keep_extra _ j.1 j.2
  · intro w
    obtain ⟨⟨i,a⟩|⟨e,a⟩,rfl⟩ := Z.names.surjective i
    · have y := (Z.names.keep_first _ (i,a)).mp w
      obtain ⟨j|j,rfl⟩ := finSumFinEquiv.surjective i
      · refine ⟨⟨_,((smaller Z).names.keep_first _ (j,a)).mpr ?_⟩,rfl⟩
        change ((j.castAdd h,a) : Fin (p+h) × Bool) ∈ exchanged _ _ at y
        simpa [exchanged] using y
      · change ((Fin.natAdd p j,a) : Fin (p+h) × Bool) ∈ exchanged _ _ at y
        simp [exchanged] at y
    · exact ⟨⟨_,(smaller Z).names.keep_extra _ e a⟩,rfl⟩

theorem retained (Z : Table F (p+h) b V) (J K : Selection p) :
    (smaller Z).keepAt (exchanged J K) ↔
      Z.keepAt (exchanged (Extra.encode J univ) (Extra.encode K univ)) := by
  let g := fun i : ↥((smaller Z).names.keep (exchanged J K)) => i.val
  have u : Function.Injective g := Subtype.val_injective
  have y : Set.range g = (smaller Z).names.keep (exchanged J K) := by ext; simp [g]
  have a := range_regular (smaller Z).mat g
  have c := range_regular Z.mat (embed Z ∘ g)
  rw [and_iff_right u,y] at a
  rw [and_iff_right ((embed_injective Z).comp u)] at c
  unfold FieldBook.keepAt
  rw [← kept]
  exact a.symm.trans c

end NR53.Branched.Terminal
