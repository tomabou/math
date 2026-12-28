import GMP.Locality.Read

/-!
# The support follows each visited iteration
-/

namespace GMP.Execution.Locality.Supported

open Ownership

variable {F X Y : Type} {all : Visible F} {a : Layout F X} {b : Layout F Y}

theorem iterations {p : ℕ × X → Log X} (h : Supported all (.pair .index a) a p) (n i : ℕ) :
    Supported all a a (repeatFrom p n i) := by
  induction n generalizing i with
  | zero => exact fixed fun r => ⟨r,rfl⟩
  | succ n ih =>
    intro x
    obtain ⟨s,sz,one⟩ := h (i,x)
    obtain ⟨u,uz,two⟩ := ih (i+1) (p (i,x)).1
    refine ⟨s ∪ u,(Finset.card_union_le s u).trans ?_,?_⟩
    · simpa [repeatFrom] using Nat.add_le_add sz uz
    intro t inc y r
    have e := one t (fun _ hi => inc (Finset.mem_union_left _ hi)) (i,y) ⟨rfl,r⟩
    have f := two t (fun _ hi => inc (Finset.mem_union_right _ hi)) _ e.1
    exact ⟨f.1,by simp only [repeatFrom,e.2,f.2]⟩

theorem stop {p : ℕ × X → Log (X × Bool)}
    (h : Supported all (.pair .index a) (.pair a .bit) p) (n i : ℕ) :
    Supported all a a (stopFrom p n i) := by
  induction n generalizing i with
  | zero => exact fixed fun r => ⟨r,rfl⟩
  | succ n ih =>
    intro x
    obtain ⟨s,sz,one⟩ := h (i,x)
    cases z : (p (i,x)).1.2 with
    | true =>
      refine ⟨s,?_,?_⟩
      · simpa [stopFrom,z] using sz
      intro t inc y r
      have e := one t inc (i,y) ⟨rfl,r⟩
      have flag : (p (i,x)).1.2 = (p (i,y)).1.2 := e.1.right
      simp only [stopFrom,z,flag.symm.trans z,ite_true]
      exact ⟨e.1.left,by rw [e.2]⟩
    | false =>
      obtain ⟨u,uz,two⟩ := ih (i+1) (p (i,x)).1.1
      refine ⟨s ∪ u,(Finset.card_union_le s u).trans ?_,?_⟩
      · simpa [stopFrom,z] using Nat.add_le_add sz uz
      intro t inc y r
      have e := one t (fun _ hi => inc (Finset.mem_union_left _ hi)) (i,y) ⟨rfl,r⟩
      have f := two t (fun _ hi => inc (Finset.mem_union_right _ hi)) _ e.1.left
      have flag : (p (i,x)).1.2 = (p (i,y)).1.2 := e.1.right
      simp only [stopFrom,z,flag.symm.trans z,Bool.false_eq_true,ite_false]
      exact ⟨f.1,by rw [e.2,f.2]⟩

theorem parameter {p : ℕ → X → Log Y} {v : ReadView F X ℕ}
    (len : ViewAt v a .index) (h : ∀ i, Supported all a b (p i)) :
    Supported all a b (fun x => p (v.run x) x) := by
  intro x
  obtain ⟨s,sz,ok⟩ := h (v.run x) x
  refine ⟨s,sz,?_⟩
  intro t inc y r
  simp only [← Agree.index len r]
  exact ok t inc y r

end GMP.Execution.Locality.Supported
