import NR15.Root.Narrow
import NR15.Root.Hyperplane

/-! A component without outgoing response contacts exposes a
rank-one cut, or its hub is isolated. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Path
open NR53 NR53.Skew Matrix Finset
variable {F I H : Type} [Field F] [Fintype I] [DecidableEq I]
  {K : Matrix I I F} {A : H → Finset I} {W : H → (I → F) → Prop}
  {P : H → Finset I → Prop} {G : Finset H}

def Forbid (K : Matrix I I F) (A : H → Finset I) (P : H → Finset I → Prop) (G : Finset H) :=
  ∀ Y ⊆ G, Y.Nonempty → ∀ X : ↥Y → Finset I, (∀ i, (X i ⊆ A i.val) ∧ P i.val (X i) ∧ (X i).Nonempty) →
    ¬ Schur.Nonsingular K (univ.biUnion X)

theorem sink (k : Alt K) (a : ∀ i ∈ G, Opens K (A i) (W i) (P i))
    (s : ∀ i ∈ G, ∀ j ∈ G, i ≠ j → ∀ x y, W i x → W j y → x ⬝ᵥ K *ᵥ y = 0) (n : Forbid K A P G) (g : G.Nonempty) :
    ∃ i ∈ G, ∀ j ∈ G, ¬ edge K A W i j := by
  classical
  by_contra! h
  obtain ⟨Y,d,b,σ,t⟩ := cycle (E:=edge K A W) (X:=G) ⟨g,h⟩
  have q : Separate K (fun i : ↥Y => W i.val) := by
    intro i j p
    exact s _ (d i.property) _ (d j.property) (fun z => p (Subtype.ext z))
  obtain ⟨X,u,p⟩ := close_loop (A:=fun i : ↥Y => A i.val) (σ:=σ) k
    (fun i => a _ (d i.property)) q (by simpa only [edge,Ne,Subtype.ext_iff] using t)
  exact n Y d b X u p

def RankOne (K : Matrix I I F) (L R : Finset I) :=
  ∃ c d : I → F, ∀ i ∈ L, ∀ j ∈ R, K j i = d j * c i

theorem rankone {L R : Finset I} {c : I → F}
    (h : ∀ j ∈ R, ∀ x, hyper L c x → K j ⬝ᵥ x = 0) : RankOne K L R := by
  classical
  have all (j) : ∃ b, j ∈ R → ∀ i ∈ L, K j i = b * c i := by
    by_cases t : j ∈ R
    · by_cases e : ∃ i ∈ L, K j i ≠ 0
      · obtain ⟨b,_,v⟩ := multiple e (h _ t)
        exact ⟨b,fun _ => v⟩
      push Not at e
      exact ⟨0,fun _ i hi => by rw [e _ hi,zero_mul]⟩
    exact ⟨0,fun p => False.elim (t p)⟩
  choose d v using all
  exact ⟨c,d,fun i e j t => v _ t _ e⟩

end NR15.Root.Path
