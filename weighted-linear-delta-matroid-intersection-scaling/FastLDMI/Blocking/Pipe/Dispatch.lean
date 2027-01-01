import FastLDMI.Blocking.Pipe.Panel

/-! Existence and termination of the suffix schedule. -/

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

namespace Lane
variable {b₀ b₁ b₂ : Lane I K}
omit [Fintype I]

variable [DecidableEq K] {t₀ t₁ t₂ : Tree I}

theorem ask (o : Arms.Dag.Order I) (g : Scheme T H φ B) (x y : I → K) :
    ∃ t U, Ask o T H φ B x y t U := by
  cases e : probe o H x y with
  | none => exact ⟨_,_,.done e⟩
  | some k =>
    have m := (test_some e).last.1
    obtain ⟨t,U,a⟩ := search o g (Valid.start (x:=x) (y:=y) g m)
    obtain ⟨s,V,b⟩ := search o g (a.follow g m)
    exact ⟨_,_,.fork e a b⟩

theorem panel (o : Arms.Dag.Order I) (g : Scheme T H φ B)
    (qs : List (Query I K)) :
    ∃ ts ψ, Panel o T H B φ qs ts ψ := by
  induction qs generalizing φ with
  | nil => exact ⟨_,_,.nil⟩
  | cons q qs ih =>
    rcases q with ⟨x,y⟩
    obtain ⟨t,U,a⟩ := ask o g x y
    obtain ⟨ts,ψ,p⟩ := ih (g.merge (a.full g))
    exact ⟨_,_,.cons a p⟩

theorem Panel.result {qs : List (Query I K)} {ts : List (Tree I)}
    (g : Scheme T H φ B) (p : Panel o T H B φ qs ts ψ) :
    Scheme T H ψ B := by
  induction p with
  | nil => exact g
  | cons a _ ih => exact ih (g.merge (a.full g))

end Lane
end
end FastLDMI.Blocking.Route.Pipe
