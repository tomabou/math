import NR53.Commute

/-! Changing the order of multiplication to place all children
of a new part next to one another. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I H G : Type} [Field F]
  {p s : I → ℤ} {P : H → FamilyOut F I} {S T : Set H} {w b u d : ℤ}
  {x y z t : Ext F (I → F)}

def grouped (P : H → FamilyOut F I) (f : H → G) (k : G) := Join P {i | f i = k}

def Central (P : H → FamilyOut F I) :=
  ∀ {i w b x y}, P i w b x y → ∀ z, z*x = x*z

theorem Join.split (a : Join P S w b x y) (T : Set H) (r : Central P) :
    ∃ w₁ b₁ x₁ y₁ w₂ b₂ x₂ y₂, Join P (S ∩ T) w₁ b₁ x₁ y₁ ∧
      Join P (S \ T) w₂ b₂ x₂ y₂ ∧ w = w₁+w₂ ∧ x = x₁*x₂ := by
  induction a with
  | empty => exact ⟨_,_,_,_,_,_,_,_,.empty _,.empty _,by simp,by simp⟩
  | @take S i w b u d x y z t m q _ ih =>
    obtain ⟨l,a,c,e,k,f,g,j,v,h,rfl,rfl⟩ := ih
    by_cases n : i ∈ T
    · exact ⟨_,_,_,_,_,_,_,_,.take ⟨m,n⟩ q (v.weaken (by grind)),h.weaken (by grind),
        (add_assoc _ _ _).symm,(mul_assoc _ _ _).symm⟩
    · refine ⟨_,_,_,_,_,_,_,_,v.weaken (by grind),.take ⟨m,n⟩ q (h.weaken (by grind)),
        by omega,?_⟩
      rw [← mul_assoc,← mul_assoc,r q c]

theorem Join.from_groups {f : H → G} {L : Set G} (a : Join (grouped P f) L w b x y) :
    Join P (f ⁻¹' L) w b x y := by
  induction a with
  | empty => exact .empty _
  | @take S k w b u d x y z t m q _ ih =>
    apply (Join.attach q ih ?_).weaken
    · intro i v
      simp only [Set.mem_union,Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_sdiff,
        Set.mem_singleton_iff] at *
      grind
    · exact Set.disjoint_left.mpr (fun _ l v => v.2 l)

theorem Join.to_groups (f : H → G) {L : Set G} (a : Join P (f ⁻¹' L) w b x y)
    (r : Central P) (e : L.Finite) :
    ∃ b' y', Join (grouped P f) L w b' x y' := by
  induction L, e using Set.Finite.induction_on generalizing w b x y with
  | empty =>
    rw [Set.preimage_empty] at a
    cases a with
    | empty => exact ⟨_,_,.empty _⟩
    | take m => exact (Set.notMem_empty _ m).elim
  | @insert i S n _ ih =>
    obtain ⟨_,_,_,_,_,_,_,_,q,v,rfl,rfl⟩ := a.split {j | f j = i} r
    have g := v.weaken (T := f ⁻¹' S) (by
      intro j h
      exact (Set.mem_insert_iff.mp h.1).resolve_left h.2)
    obtain ⟨_,_,l⟩ := ih g
    exact ⟨_,_,.take (Set.mem_insert i S) (q.weaken Set.inter_subset_right)
      (l.weaken (by grind))⟩

end NR53.Wedge
