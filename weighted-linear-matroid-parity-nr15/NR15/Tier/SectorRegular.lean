import NR15.Tier.Sector

/-! A separated principal block can be examined without the
remaining mandatory wires. Their nonsingularity is certified by the
empty real support. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Sector
open NR53 NR53.Phys NR53.Skew Classical Matrix Finset

variable {F I E V J H : Type} [Field F] [Fintype V] [Fintype E] [Fintype H] [Fintype J]
variable {A : Matrix V V F} {l : J ↪ V}

theorem block (a : Alt A) (off : ∀ x y, y ∉ Set.range l → A (l x) y = 0)
    {S : Set J} {R P : Set V} (inside : ∀ i, l i ∈ R ↔ i ∈ S)
    (same : ∀ i, i ∉ Set.range l → (i ∈ R ↔ i ∈ P))
    (base : NonsingularOn A P) :
    NonsingularOn (A.submatrix l l) S ↔ NonsingularOn A R := by
  constructor
  · intro h x sup ker
    have e : x ∘ l = 0 := by
      apply h
      · exact fun i u => sup (l i) (mt (inside i).mp u)
      intro i u
      rw [← ker (l i) ((inside i).mpr u)]
      exact Fintype.sum_of_injective l l.injective _ _
        (fun j k => by simp [off i j k]) (fun _ => rfl)
    have empty (i : J) : x (l i) = 0 := congrFun e i
    apply base x
    · intro i u
      by_cases q : i ∈ Set.range l
      · obtain ⟨i,rfl⟩ := q
        exact empty i
      exact sup i (mt (same i q).mp u)
    intro i u
    by_cases q : i ∈ Set.range l
    · obtain ⟨i,rfl⟩ := q
      apply sum_eq_zero
      intro j _
      by_cases b : j ∈ Set.range l
      · obtain ⟨j,rfl⟩ := b
        exact mul_eq_zero_of_right _ (empty j)
      exact mul_eq_zero_of_left (off i j b) _
    exact ker i ((same i q).mpr u)
  · intro h x sup ker
    have t : embed l x = 0 := by
      apply h
      · intro i y
        by_cases q : i ∈ Set.range l
        · obtain ⟨i,rfl⟩ := q
          rw [embed_at l.injective,sup i (mt (inside i).mpr y)]
        exact embed_out (fun j r => q ⟨j,r.symm⟩) _
      intro i y
      change A i ⬝ᵥ embed l x = _
      rw [dot_embed]
      by_cases q : i ∈ Set.range l
      · obtain ⟨i,rfl⟩ := q
        exact ker i ((inside i).mp y)
      apply sum_eq_zero
      intro j _
      simp [a.entry i (l j),off j i q]
    exact funext fun i => (embed_at l.injective x i).symm.trans (congrFun t (l i))

variable {Z : FieldBook F I E V} {f : J ↪ I} {d : H ↪ E}

def Isolated (Z : FieldBook F I E V) (f : J ↪ I) (d : H ↪ E) : Prop :=
  ∀ x y, y ∉ Set.range (send Z f d) → Z.mat (send Z f d x) y = 0

theorem regular (a : Alt Z.mat) (off : Isolated Z f d)
    (base : Z.keepAt ∅) (S : Set J) :
    (book Z f d).keepAt S ↔ Z.keepAt (f '' S) := by
  apply block a off _ _ base
  · intro i
    obtain ⟨j|⟨h,b⟩,rfl⟩ := (book Z f d).names.surjective i
    · change send Z f d ((book Z f d).names.first j) ∈ _ ↔ (book Z f d).names.first j ∈ _
      rw [first,Names.keep_first,Names.keep_first]
      exact f.injective.mem_set_image
    change send Z f d ((book Z f d).names.extra h b) ∈ _ ↔ (book Z f d).names.extra h b ∈ _
    rw [extra]
    exact iff_of_true (Names.keep_extra _ _ _ _) (Names.keep_extra _ _ _ _)
  · intro i u
    refine ⟨fun q k h => ?_,fun q k h => False.elim (q k h)⟩
    obtain ⟨j,_,rfl⟩ := q k h
    exact False.elim (u ⟨_,(first Z f d j).trans h.symm⟩)

end NR15.Tier.Sector
