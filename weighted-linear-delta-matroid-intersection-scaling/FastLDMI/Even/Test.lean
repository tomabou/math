import FastLDMI.Even.Degree

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Even
open Star
noncomputable section

variable {I V K : Type} [Fintype I] [DecidableEq I] [Field K]
    [Fintype V] [DecidableEq V] {A : Mat I K} {S T U : Finset I}
    {x y h i : I} {d t u : Finset V} {p j : V} {l m n : ℕ}

open MvPolynomial
variable {a b z : MvPolynomial V K} {c : K}

open Sum
variable {D : Mat (Axes I V) K} {R : Finset (Axes I V)} {s : Finset V}


def pool (I : Type) (d : Finset V) : Finset (Axes I V) := axes ∅ d

@[simp] theorem in_pool (p : V) :
    (inr (inl p) ∈ pool I d ↔ p ∈ d) ∧ (inr (inr p) ∈ pool I d ↔ p ∈ d) :=
  by simp [pool]

theorem pool_mono (u : t ⊆ d) : pool I t ⊆ pool I d := by
  rintro (i|i|i) <;> simp [pool] <;> exact @u _

def hit (D : Mat (Axes I V) K) (R : Finset (Axes I V)) (d s : Finset V) (l : ℕ) :=
  ∃ u ⊆ d, d \ s ⊆ u ∧ u.card ≤ l ∧ Reg D (R ∪ pool I u)

theorem hit_empty : hit D R d ∅ l ↔ d.card ≤ l ∧ Reg D (R ∪ pool I d) := by
  rw [hit,sdiff_empty]
  refine ⟨?_,fun b => ⟨_,Subset.rfl,Subset.rfl,b⟩⟩
  rintro ⟨u,h,j,v⟩
  rwa [Subset.antisymm h j] at v

theorem hit_insert (w : p ∈ d) :
    hit D R d (insert p s) l ↔ hit D R d s l ∨ hit D R (d.erase p) s l := by
  constructor
  · rintro ⟨u,k,r,f⟩
    by_cases y : p ∈ u
    · exact .inl ⟨u,k,by grind,f⟩
    exact .inr ⟨u,by grind,by grind,f⟩
  rintro (⟨u,k,r,f⟩|⟨u,k,r,f⟩)
  · exact ⟨u,k,by grind,f⟩
  exact ⟨u,by grind,by grind,f⟩


end
end FastLDMI.Even
