import FastLDMI.Blocking.Pipe.TicketsSpent

/-! Normalize the actual loss mask by the palette in force at this query's entrance. This uses no existential choices during replay. -/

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

theorem Bound.normalize (h : Guide A S L) (d : Bound A S L U x y)
    (a : Palette A S L ψ) :
    Bound A S L (cluster (L \ S) ψ U) x y := by
  by_cases n : U.Nonempty
  · obtain ⟨p,v,r,s⟩ := d
    obtain ⟨z,g⟩ := a.union_rank h v
    have b := clustered (φ:=ψ) v.sub
    exact ⟨_,g,v.enlarge h g b n r,v.enlarge h g b n s⟩
  rw [not_nonempty_iff_eq_empty.mp n] at d ⊢
  rw [cluster_empty]
  exact d

theorem Bound.member (d : Bound A S L U x y) (m : i ∈ U) :
    Bound A S L U (A i) y := by
  obtain ⟨p,v,_,s⟩ := d
  exact ⟨_,v,v.one _ m,s⟩

theorem Bound.loop (d : Bound A S L U x y) :
    Bound A S L U x x := by
  obtain ⟨p,v,r,_⟩ := d
  exact ⟨_,v,r,r⟩

theorem Bound.bind (d : Bound A S L U x y) (m : i ∈ U) (n : j ∈ U) :
    Bound A S L U (A i) (A j) := (d.member m).swap.member n |>.swap

theorem Bound.cover (d : Bound A S L U x y) : U ⊆ L \ S := by
  obtain ⟨_,v,_⟩ := d
  exact v.sub

theorem Bound.alter (d : Bound A S L U x y)
    (m : ∀ i ∈ L \ U, x i = z i) : Bound A S L U z y := by
  obtain ⟨p,v,⟨q,r⟩,s⟩ := d
  exact ⟨_,v,⟨q,fun i n => (m i n).symm.trans (r i n)⟩,s⟩

theorem Bound.trim (d : Bound A S L U x y) (e : V ⊆ U) :
    Bound A S L U (erase V x) y :=
  d.alter (fun _ m => (if_neg (fun n => (mem_sdiff.mp m).2 (e n))).symm)

end
end FastLDMI.Blocking.Route.Pipe
