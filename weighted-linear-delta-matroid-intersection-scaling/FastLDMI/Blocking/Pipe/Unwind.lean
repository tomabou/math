import FastLDMI.Blocking.Pipe.Sources

/-! Combining downstream replies. These rules can be applied after
a period ends, once exact certificates for its ordinary requests
are known. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}
variable {T H R E V M N : Finset I} {f g p r c d : I → K}


variable {q₀ q₁ : Reply I K} {plan : Plan I K}

def revise (L U : Finset I) (z : I → K) : Reply I K → Reply I K
  | .loss V => .loss (U ∪ V)
  | .win p => .win (.put U L z p)

def accept (i : I) : Reply I K → Reply I K
  | .loss V => .loss (insert i V)
  | .win q => .win q

def branch (L : Finset I) (i : I) (y : I → K) :
    Reply I K → Reply I K → Reply I K
  | .win p, _ => .win (.add i p)
  | .loss U, s => revise L (insert i U) y s

theorem Correct.revise (h : Guide A S L) (a : Bound A S L U z x)
    (x₀ : Signal L x) (z₀ : Signal L z)
    (g : ∀ i ∈ L \ U, y i = w i)
    (r : Correct A S L x y R q₀) :
    Correct A S L z w (U ∪ R) (revise L U z q₀) := by
  cases q₀ with
  | loss V =>
    obtain ⟨p,d,t,v⟩ := a.join h r.2 x₀
    obtain ⟨n,u⟩ := v
    exact ⟨union_subset_union Subset.rfl r.1,p,d,t,n,fun i k =>
      (g _ (sdiff_subset_sdiff Subset.rfl subset_union_left k)).symm.trans (u _ k)⟩
  | win =>
    obtain ⟨p,d,s,t⟩ := a
    rw [union_comm]
    exact Won.put h d t x₀ s z₀ g r

theorem Correct.accept (h : Guide A S L) (a : i ∈ L \ S)
    (r : Correct A S L (A i) y R q₀) :
    Correct A S L (A i) y R (accept i q₀) := by
  cases q₀ with
  | loss => exact ⟨r.1.trans (subset_insert ..),r.2.row h a⟩
  | win => exact r

theorem Correct.first (h : Guide A S L)
    (t : Tip S L x y i)
    (a : Correct A S L (A i) y R (.win plan)) (m : Arms.Dag.Top R i) :
    Correct A S L x y (insert i R) (.win (.add i plan)) :=
  Won.pick h t a m

theorem Correct.second (h : Guide A S L) (v : i ∈ L \ S) (y₀ : Signal L y)
    (a : Correct A S L (A i) y R (.loss U))
    (b : Correct A S L (A i) x T q₀) :
    Correct A S L x y (insert i (R ∪ T)) (Pipe.revise L (insert i U) y q₀) := by
  have g := a.2.row h v
  apply (b.revise h g.swap (h.field _ v) y₀ (fun _ _ => rfl)).swap.down
  rw [insert_union]
  exact insert_subset_insert i (union_subset_union a.1 Subset.rfl)

end
end FastLDMI.Blocking.Route.Pipe
