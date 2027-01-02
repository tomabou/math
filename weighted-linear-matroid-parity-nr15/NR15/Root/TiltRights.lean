import NR15.Root.TiltSignal

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tilt
open NR53 Finset
open NR15.Root.Index (Job)
open NR15.DP NR15.Root.Relay
variable {F : Type} [Field F] {P Q R V E S T : Finset ℕ} {A B C Y : Columns F}
    {a b c d x y z : Col F} {i j h k l : ℕ} {m : ℕ → ℕ}


/-- The old and new higher candidates are unaffected. -/
def Still (V : Finset ℕ) (A B : Columns F) (a b : Col F) (j : ℕ)
    (E Q : Finset ℕ) (x : Col F) :=
  ∀ k ∈ V, j < k → k ∉ E → Twin V A a b j k → Twin V B a b j k →
    read Q x (A k) = 0

def Rights (R V : Finset ℕ) (A B : Columns F) (a b : Col F) (j : ℕ)
    (E S : Finset ℕ) :=
  ∀ Q ⊆ R, ∀ x, Still V A B a b j E Q x →
    read Q x (B j) ≠ 0 → read Q x (A j) ≠ 0 ∧ j ∉ S

theorem owned (g : V ⊆ R) (h : E ⊆ V) (same : ∀ i ∉ E, B i = A i)
    (p : ∀ j ∈ E, Rights R V A B a b j E S) : Owned R V A B a b E S := by
  refine ⟨g,h,same,?_⟩
  intro j d Q t x u
  by_cases z : Still V A B a b j E Q x
  · obtain ⟨n,w⟩ := p _ d _ t x z u
    have r (C : Columns F) : Twin V C a b j j := ⟨fun _ _ => rfl,rfl,rfl⟩
    exact ⟨j,h d,le_rfl,fun m => False.elim (w m),Or.inl rfl,r _,r _,n⟩
  unfold Still at z; push Not at z
  obtain ⟨k,o,l,d,g,s,e⟩ := z
  exact ⟨k,o,l.le,fun _ => l,Or.inr d,g,s,e⟩

theorem quiet_still (q : Quiet V A a b j Q x) :
    Still V A B a b j E Q x := fun _ v m _ h _ => q _ v m h

theorem Still.symm (q : Still V A B a b j E Q x) (same : ∀ i ∉ E, B i = A i) :
    Still V B A a b j E Q x := by
  intro k t l n s p
  rw [same _ n,q _ t l n p s]

end NR15.Root.Tilt
