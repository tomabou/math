import NR53.RecoverTags

/-! The total price is attached to the original pair IDs. Two children can contribute to one parent only through disjoint blocks of possible IDs. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge.Recover
open Matrix Finset Module Skew
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {P : FamilyOut F I} {p s : I → ℤ} {j : I} {L : Set I}
  {d : F} {z v : I → F} {w b : ℤ} {x : Ext F (I → F)}
variable {D : Type} [DecidableEq D] {A : Tagged F I D}
    {Q : H → Tagged F I D} {S : Set H} {J : Finset D} {y : Ext F (I → F)}

section

def Priced (A : Tagged F I D) (B : Set D) (t : D → ℤ) : Prop :=
  ∀ {J w b x y}, A J w b x y → ↑J ⊆ B ∧ w = ∑ i ∈ J, t i

variable {B : H → Set D} {t : D → ℤ}

omit [Fintype I] [DecidableEq I] in
theorem Use.priced (q : Use Q S J w b x y)
    (a : ∀ k ∈ S, Priced (Q k) (B k) t)
    (d : S.PairwiseDisjoint B) :
    (∀ i ∈ J, ∃ k ∈ S, i ∈ B k) ∧ w = ∑ i ∈ J, t i := by
  induction q with
  | empty => simp
  | @take S k w b u d₀ x y z o J K m h _ ih =>
    obtain ⟨v,e⟩ := a _ m h
    obtain ⟨g,r⟩ := ih (fun i n => a i n.1) (fun i p j q => d p.1 q.1)
    have l : Disjoint J K := by
      apply disjoint_left.mpr
      intro i l p
      obtain ⟨j,t,u⟩ := g i p
      exact Set.disjoint_left.mp (d t.1 m (fun h => t.2 h)) u (v l)
    rw [sum_union l,e,r]
    refine ⟨?_,rfl⟩
    intro i z
    rcases mem_union.mp z with y|y
    · exact ⟨k,m,v y⟩
    · obtain ⟨j,f,y⟩ := g _ y
      exact ⟨j,f.1,y⟩

omit [Fintype I] [DecidableEq I] in
theorem use_priced {Z : Set D} (a : ∀ k ∈ S, Priced (Q k) (B k) t)
    (d : S.PairwiseDisjoint B) (s : ∀ k ∈ S, B k ⊆ Z) :
    Priced (Use Q S) Z t := by
  intro J w b x y e
  have v := e.priced a d
  refine ⟨?_,v.2⟩
  intro i g
  obtain ⟨k,h,u⟩ := v.1 i g
  exact s k h u

end

/-! An ordinary pair has two different records. The empty support and the chosen pair are distinguished even if a later contraction has a nonzero scalar. -/
section

def ordinary (F : Type) [Field F] (p s : I → ℤ) (j : I) (L : Set I) (r : D) :
    Tagged F I D :=
  fun J w b x y => (J = ∅ ∧ w = 0 ∧ b = 0 ∧ x = 1 ∧ y = 1) ∨
    (J = {r} ∧ ∃ i ∈ L, i ≠ j ∧ w = p i + p j ∧ b = s i + s j ∧
      x = basisElt F i * basisElt F j ∧ y = x)

omit [Fintype I] [DecidableEq D] in
theorem forget_ordinary (r : D) : forget (ordinary F p s j L r) = leaf F p s j L := by
  funext w b x y
  apply propext
  constructor
  · rintro ⟨J,⟨_,v⟩|⟨_,v⟩⟩
    · exact .inl v
    · exact .inr v
  rintro (v|v)
  · exact ⟨∅,.inl ⟨rfl,v⟩⟩
  exact ⟨{r},.inr ⟨rfl,v⟩⟩

omit [Fintype I] [DecidableEq D] in
theorem price_ordinary (r : D) (t : D → ℤ)
    (q : ∀ i ∈ L, i ≠ j → t r = p i + p j) :
    Priced (ordinary F p s j L r) {r} t := by
  rintro _ _ _ _ _ (⟨rfl,rfl,_⟩|⟨rfl,i,h,v,rfl,_⟩)
  · simp
  · simp [q i h v]

end

end NR53.Wedge.Recover
