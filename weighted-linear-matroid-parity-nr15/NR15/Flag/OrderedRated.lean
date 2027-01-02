import NR15.Flag.OrderedTraced

/-! Lexicographic separation is a property of the proof labels.
The priority of a real element need not be present in the numerical
input to the solver. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR15.Tier Finset Submodule Module
open scoped Classical
variable {F J M V I D : Type} [Field F] [DecidableEq D]
  [AddCommGroup M] [Module F M] [AddCommGroup V] [Module F V]
  {v : I → V} {i : I} {x y z : V} {P : Submodule F V}
  {real : Finset D → V → Prop} {label : I → Finset D} {rank : I → ℕ}
  {key : D → ℕ} {B A : Finset D}

def Higher (key : D → ℕ) (A B : Finset D) :=
  ∃ t ∈ B \ A, ∀ s ∈ A \ B, key s < key t

def Rated (F : Type) [Field F] [Module F V]
    (real : Finset D → V → Prop) (v : I → V)
    (label : I → Finset D) (rank : I → ℕ) (key : D → ℕ) :=
  ∀ i B x, real B x → Higher key (label i) B → x ∈ high F v rank i

def Ranked (F : Type) [Field F] [Module F V]
    (real : Finset D → V → Prop) (v : I → V)
    (label : I → Finset D) (rank : I → ℕ) :=
  ∃ key : D → ℕ, Function.Injective key ∧ Rated F real v label rank key

theorem Higher.maximal (g : Higher key A B) :
    ∃ t ∈ B \ A, (∀ s ∈ A \ B, key s < key t) ∧ ∀ s ∈ B \ A, key s ≤ key t := by
  obtain ⟨d,p,u⟩ := g
  obtain ⟨t,q,h⟩ := exists_max_image _ key ⟨d,p⟩
  exact ⟨t,q,fun s a => (u s a).trans_le (h d p),h⟩

theorem Higher.inclusion (h : A ⊂ B) : Higher key A B := by
  obtain ⟨t,g,n⟩ := exists_of_ssubset h
  exact ⟨t,mem_sdiff.mpr ⟨g,n⟩,fun _ e =>
    False.elim ((mem_sdiff.mp e).2 (h.1 (mem_sdiff.mp e).1))⟩

theorem Higher.asymm (g : Higher key A B) (h : Higher key B A) : False := by
  obtain ⟨_,a,u⟩ := g
  obtain ⟨_,b,v⟩ := h
  exact (u _ b).not_ge (v _ a).le

theorem Higher.trichotomy (p : Function.Injective key) (A B : Finset D) :
    Higher key A B ∨ A = B ∨ Higher key B A := by
  by_cases g : (B \ A).Nonempty
  · obtain ⟨d,u,v⟩ := exists_max_image _ key g
    by_cases h : ∀ s ∈ A \ B, key s < key d
    · exact Or.inl ⟨_,u,h⟩
    push Not at h
    obtain ⟨s,a,w⟩ := h
    have y : key d < key s := w.lt_of_ne (fun e => (mem_sdiff.mp u).2
      (p e ▸ (mem_sdiff.mp a).1))
    exact Or.inr (Or.inr ⟨s,a,fun _ b => (v _ b).trans_lt y⟩)
  have h : B ⊆ A := fun _ b => by_contradiction fun n => g ⟨_,mem_sdiff.mpr ⟨b,n⟩⟩
  rcases eq_or_ssubset_of_subset h with a|a
  · exact Or.inr (Or.inl a.symm)
  exact Or.inr (Or.inr (Higher.inclusion a))

end NR15.Flag.Ordered
