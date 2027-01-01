import FastLDMI.Blocking.Route.Duplicate

/-! A one-column defect. For an invertible pivot the annihilator of
all the other columns is one-dimensional. A replacement works as
soon as it is detected by one nonzero vector in this annihilator. -/

namespace FastLDMI.Blocking.Route
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}


structure Except (A : I → I → K) (S P : Finset I) (x y : I → K) (i : I)
    (w : I → K) : Prop where
  supp : Supp P w
  miss : ∀ j ∈ P \ S, j ≠ i → w ⬝ᵥ A j = 0
  left : w ⬝ᵥ x = 0
  right : w ⬝ᵥ y = 0

theorem Except.detect (e : Except A S P x y i w)
    (h : Works A S P x y) (n : w ≠ 0) : w ⬝ᵥ A i ≠ 0 := by
  intro f
  apply n
  refine funext (h.2 _ e.supp ?_ e.left e.right)
  intro j m
  by_cases k : j=i
  · rwa [k]
  exact e.miss _ m k

theorem Except.change (e : Except A S P x y i w)
    (g : ∀ j, j ≠ i → A j = B j) : Except B S P x y i w :=
  ⟨e.supp,fun j m n => by rw [←g _ n,e.miss j m n],e.left,e.right⟩

theorem Except.line (h : Works A S P x y)
    (e : Except A S P x y i u) (f : Except A S P x y i v)
    (n : u ≠ 0) : ∃ c : K, v = c • u := by
  let c := (v ⬝ᵥ A i)/(u ⬝ᵥ A i)
  refine ⟨c,h.unique ?_ ?_ ?_ ?_⟩
  · intro k m
    simp [e.supp _ m,f.supp _ m]
  · intro j m
    rw [smul_dotProduct,smul_eq_mul]
    by_cases k : j=i
    · subst j
      exact (div_mul_cancel₀ _ (e.detect h n)).symm
    rw [f.miss j m k,e.miss j m k,mul_zero]
  · simp [smul_dotProduct,e.left,f.left]
  simp [smul_dotProduct,e.right,f.right]

theorem Except.test (h : Works A S P x y) (e : Except A S P x y i u)
    (f : Except A S P x y i v) (n : u ⬝ᵥ z ≠ 0) (m : v ⬝ᵥ z = 0) :
    v = 0 := by
  obtain ⟨c,rfl⟩ := e.line h f (by intro k;simp [k] at n)
  rw [smul_dotProduct,smul_eq_mul] at m
  rw [(mul_eq_zero.mp m).resolve_right n,zero_smul]

theorem except_of_failure (h : Works A S P x y) (k : ¬Works B S P x y)
    (g : ∀ j, j ≠ i → A j = B j) :
    i ∈ P \ S ∧ ∃ u, Except A S P x y i u ∧ u ⬝ᵥ B i = 0 ∧ u ⬝ᵥ A i ≠ 0 := by
  unfold Works at k
  have p := h.1
  push Not at k
  obtain ⟨u,v,f,r,l,j,e⟩ := k p
  have q : Except A S P x y i u :=
    ⟨v, fun j m n => by rw [g j n]; exact f j m,r,l⟩
  have n : u ≠ 0 := fun z => e (congrFun z j)
  have k' : i ∈ P \ S := by
    by_contra b
    have y : ∀ j ∈ P \ S, u ⬝ᵥ A j = 0 := fun j m =>
      q.miss j m (fun r => b (r ▸ m))
    exact e (h.2 u v y r l j)
  exact ⟨k',u,q,f _ k',q.detect h n⟩

end
end FastLDMI.Blocking.Route
