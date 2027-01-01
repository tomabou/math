import FastLDMI.Blocking.Route.Change

/-! A simultaneous triangular replacement of all selected candidates
preserves the optimal support and all surviving row operations. -/

namespace FastLDMI.Blocking.Route
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}


structure Raised (A B : I → I → K) (S L P : Finset I) (x y : I → K) : Prop where
  same : ∀ i, i ∉ P \ S → A i = B i
  test : ∀ i ∈ P \ S, ∀ u, Supp L u →
    (∀ j, Higher A S L x y i j → u ⬝ᵥ A j = 0) →
    (u ⬝ᵥ A i = 0 ↔ u ⬝ᵥ B i = 0)

def install (A B : I → I → K) (U : Finset I) (i : I) :=
  if i ∈ U then B i else A i

theorem Best.install (b : Best A S L P x y)
    (e : Raised A B S L P x y) (U : Finset I) (sub : U ⊆ P \ S) :
    Best (install A B U) S L P x y ∧
    ∀ i ∈ L, ∀ j ∈ L, Same A x y i j → Same (install A B U) x y i j := by
  induction U using Finset.induction_on_max with
  | h0 =>
    rw [show Route.install A B ∅ = A from funext (by intro i; simp [Route.install])]
    exact ⟨b,fun _ _ _ _ p => p⟩
  | step a U h ih =>
    obtain ⟨v,m⟩ := ih ((subset_insert ..).trans sub)
    have na : a ∉ U := fun k => (h _ k).ne rfl
    have p := sub (mem_insert_self a U)
    have edge : Change (Route.install A B U) (Route.install A B (insert a U)) S L x y a := by
      constructor
      · intro j n
        simp [Route.install,n]
      intro w g c
      simp only [Route.install,na,mem_insert_self,if_true,if_false]
      apply e.test a p w g
      intro j r
      have n : j ∉ U := fun z => (h _ z).asymm r.2.1
      have z := c j ⟨r.1,r.2.1,m a (b.1 (mem_sdiff.mp p).1) j
        (mem_sdiff.mp r.1).1 r.2.2⟩
      simpa only [Route.install,n,if_false] using z
    exact ⟨v.change edge,fun i g j k r => edge.same g k (m i g j k r)⟩

theorem Best.raised (b : Best A S L P x y)
    (e : Raised A B S L P x y) : Best B S L P x y := by
  have r : Route.install A B (P \ S) = B := by
    funext i
    unfold Route.install
    split
    · rfl
    · exact e.same _ ‹_›
  exact r ▸ (b.install e _ Subset.rfl).1

variable {E : I → I → K}

theorem Live.support (h : Live A D S L P i)
    (b : Best A S L P x y) (d : Dual A S P x y D) : Supp L (D i) := by
  intro j n
  have k : j ∉ P := fun e => n (b.1 e)
  have y : i ≠ j := fun e => n (e ▸ h.mem)
  rw [d.off i j k,if_neg y]

theorem Live.row (h : Live A D S L P i) (o : Tri A) (b : Best A S L P x y)
    (d : Dual A S P x y D) (e : Raised A B S L P x y)
    (k : Dual B S P x y E) : D i = E i := by
  apply (b.raised e).2.1.unique
  · intro j n
    rw [d.off i j n,k.off i j n]
  · intro j m
    have p := (mem_sdiff.mp m).1
    have n : i ≠ j := fun q => h.unused (q.symm ▸ p)
    rw [k.via i j m,if_neg n]
    exact (e.test j m _ (h.support b d) (fun _ => h.vanish b o d p)).mp
      ((d.via i j m).trans (if_neg n))
  · rw [d.left,k.left]
  rw [d.right,k.right]

theorem Raised.reachable (e : Raised A B S L P x y) (o : Tri A)
    (b : Best A S L P x y) (d : Dual A S P x y D) (k : Dual B S P x y E) :
    Live A D S L P i ↔ Live B E S L P i := by
  constructor
  · intro h
    induction h with
    | source m u v => exact .source m u v
    | @step i j h m u v z ih =>
      exact .step ih m u v (by rwa [←h.row o b d e k,←e.same j (by simp [v])])
  intro h
  induction h with
  | source m u v => exact .source m u v
  | @step i j h m u v z ih =>
    exact .step ih m u v (by rwa [ih.row o b d e k,e.same j (by simp [v])])

end
end FastLDMI.Blocking.Route
