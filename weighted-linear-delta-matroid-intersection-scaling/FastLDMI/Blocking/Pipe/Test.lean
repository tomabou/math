import FastLDMI.Blocking.Pipe.Probe

/-! The only branching test in the speculative pass reads rows of
the suffix itself. Its result also records which operand to eliminate. -/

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


def Split (H : Finset I) (x y : I → K) (i : I) :=
  (y i = 0 ∧ Spike H x y i) ∨ Spike H y x i

omit [Fintype I]

theorem Split.last (a : Split H x y i) : Last H (offer x) (offer y) i := by
  rcases a with ⟨_,b⟩|b
  · exact b.1
  exact ⟨b.1.1,b.1.2.1.symm,fun _ m n => b.1.2.2 _ m n.symm⟩

theorem Split.nonzero (a : Split H x y i) : Signal H x ∧ Signal H y := by
  constructor
  · by_contra u
    rcases a with ⟨_,b⟩|b
    · exact b.distinct (.inr (Along.zero u))
    exact b.distinct (.inl (Along.zero u))
  by_contra u
  rcases a with ⟨_,b⟩|b
  · exact b.distinct (.inl (Along.zero u))
  exact b.distinct (.inr (Along.zero u))

omit [LinearOrder I] in
theorem lower_zero (u : y i = 0) : later x y i = y := by
  simp [later,u]

theorem test [DecidableEq K] (o : Arms.Dag.Order I) (H : Finset I) (x y : I → K) :
    match probe o H x y with
    | none => Flat H x y
    | some i => Split H x y i := by
  unfold probe
  cases e : o.last H (offer x) (offer y) with
  | none =>
    exact Or.inl (Along.zero (fun ⟨j,v,t⟩ => t (((o.none _ _ _).mp e) _ v).2))
  | some i =>
    have l := (o.some _ _ _ _).mp e
    let r := if y i = 0 then y else later y x i
    change match (if (o.last H (offer r) (offer r)).isSome then some i else none) with
      | none => Flat H x y
      | some i => Split H x y i
    cases k : o.last H (offer r) (offer r) with
    | none =>
      have h : ∀ j ∈ H, r j = 0 := (o.quiet _ _).mp k
      by_cases v : y i = 0
      · have g : r = y := if_pos v
        rw [g] at h
        exact Or.inl (Along.zero (fun ⟨j,v,t⟩ => t (h _ v)))
      have g : r = later y x i := if_neg v
      rw [g] at h
      exact Or.inr ⟨x i / y i,fun j m => sub_eq_zero.mp (h j m)⟩
    | some j =>
      have g := (o.high _ _ _).mp k
      have h : Signal H r := ⟨j,g.1,g.2.1⟩
      by_cases v : y i = 0
      · have g : r = y := if_pos v
        rw [g] at h
        exact Or.inl ⟨v,l,l.2.1.resolve_right (fun q => q v),by rwa [lower_zero v]⟩
      have g : r = later y x i := if_neg v
      rw [g] at h
      exact Or.inr ⟨⟨l.1,l.2.1.symm,fun _ m n => l.2.2 _ m n.symm⟩,v,h⟩

theorem test_some [DecidableEq K] (v : probe o H x y = some i) : Split H x y i := by
  have h := test o H x y
  rwa [v] at h

theorem test_none [DecidableEq K] (v : probe o H x y = none) : Flat H x y := by
  have h := test o H x y
  rwa [v] at h

end
end FastLDMI.Blocking.Route.Pipe
