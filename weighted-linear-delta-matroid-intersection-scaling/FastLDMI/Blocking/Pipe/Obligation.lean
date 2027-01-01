import FastLDMI.Blocking.Pipe.Named

/-! A locally independent split has a necessary pivot in every legitimate subsequent color. -/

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

variable {φ ψ : I → I}

variable {J : Finset I} {o : Arms.Dag.Order I}

omit [Fintype I]

theorem Bond.forced (h : Guide A S L) (b : Bond A S L U x y)
    (m : i ∈ L \ S) (v : x i ≠ 0)
    (l : Last L (offer x) (offer y) i) (s : Signal L (later x y i)) :
    Bond A S L (insert i U) (A i) (later x y i) ∧
    Bond A S L (insert i U) x y := by
  obtain ⟨W,u,p,d,r,t⟩ := b.proof
  obtain ⟨n,z,q⟩ := split_forced h d r t m v l s
  have e := insert_subset n u
  exact ⟨⟨h.field _ m,s,W,e,_,d,z,q⟩,⟨b.first,b.second,W,e,_,d,r,t⟩⟩

theorem Bond.complete (h : Guide A S L) (a : Bond A S L U (A i) y)
    (b : Bond A S L V (A i) x) (v : i ∈ L \ S) :
    Bond A S L (insert i (U ∪ V)) x y := by
  have d := a.row h v
  have e := b.swap.join h d
  rw [show V ∪ insert i U = insert i (U ∪ V) by ext;simp;tauto] at e
  exact e

theorem Bond.pad_left (h : Guide A S L) (b : Bond A S L U x y)
    (u : Bond A S L V x x) : Bond A S L (U ∪ V) x y := by
  rw [union_comm]
  exact u.join h b

theorem Bond.pad_right (h : Guide A S L) (b : Bond A S L U x y)
    (u : Bond A S L V y y) : Bond A S L (U ∪ V) x y := b.join h u

theorem Bond.collect (h : Guide A S L) (b : Bond A S L U x y)
    (u : Bond A S L V x x) (v : Bond A S L W y y) :
    Bond A S L (V ∪ W ∪ U) x y := by
  rw [union_comm _ U,←union_assoc]
  exact (b.pad_left h u).pad_right h v

end
end FastLDMI.Blocking.Route.Pipe
