import FastLDMI.Blocking.Pipe.Screened

/-! First and second branches compose through the same paid prefix as the charging proof. -/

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

variable {X : Type} {a₁ a₂ a₃ a₄ : X}
namespace Memo

variable {b₀ b₁ b₂ : Memo X I K}

variable {ord : I → X} {plan : Plan I K} {ans : Option (Plan I K)}

variable [LinearOrder X] {d : Arms.Dag.Order X} {e : X} {Z : Finset X}
    {tag : Option X}

variable {Y : Type} {okay : Y → Prop} {step : Deck.Child X Y I K}
    {y₀ y₁ : Y} {μ ν : List X} {c₀ c₁ c₂ : ℕ}

variable {c : Machine I X} {s₀ s₁ s₂ s₃ : Tape X I K Y}
    {q₀ q₁ : Reply I K} {tr : Lane.Tree I}

variable {p₀ p₁ p₂ : Notice X I K Y}

variable [DecidableEq K] {j₀ j₁ j₂ : Job I X K} {t₀ t₁ t₂ : Lane.Tree I}
variable {q : Argument I X K}

variable {j : Packet I X K} {z₀ z₁ : X → X}
    {sl : Lane I K} {tree : Lane.Tree I}

open Spool
namespace Conveyor
omit [Fintype I]

variable {sz sz₁ sz₂ : List (Chit I X K)} {hit : Bool}

theorem Screened.early (g : Screened t₁ sz₁ true U) (h : k ∈ R) (f : U ⊆ R) :
    Screened (.fork k t₁ t₂) (.fork k :: sz₁) true R := by
  refine ⟨?_,?_,by simp⟩
  · rw [word,List.cons_append,List.cons_prefix_cons]
    exact ⟨rfl,g.prior.trans (List.prefix_append ..)⟩
  rw [heads_fork,List.toFinset_cons]
  exact insert_subset h (g.paid.trans f)

theorem Screened.both (g : Screened t₁ sz₁ false U) (m : Screened t₂ sz₂ hit V)
    (h : k ∈ R) (f : U ⊆ R) (q : V ⊆ R) :
    Screened (.fork k t₁ t₂) (.fork k :: (sz₁ ++ sz₂)) hit R := by
  refine ⟨?_,?_,?_⟩
  · rw [word,List.cons_append,List.cons_prefix_cons,g.whole rfl,List.prefix_append_right_inj]
    exact ⟨rfl,m.prior⟩
  · rw [heads_fork,List.toFinset_cons,heads_append,List.toFinset_append]
    exact insert_subset h (union_subset (g.paid.trans f) (m.paid.trans q))
  intro d
  rw [word,List.cons_append,g.whole rfl,m.whole d]

theorem Screened.leaf :
    Screened (X:=X) (K:=K) .leaf [.leaf] hit R := by
  exact ⟨List.prefix_refl _,empty_subset _,fun _ => rfl⟩

def Offered (A : I → I → K) (T : Finset I) (c : Machine I X) (φ : I → I)
    (z : X → X) (j : Packet I X K) (sz : List (Chit I X K)) (hit : Bool)
    (ψ : I → I) (v : X → X) :=
  ∃ a, Fragment (inspect A T c) (.idle φ z) [j] sz hit (.idle ψ v) a ∧
    a.columns = demands (toll φ) sz ∧ a.full = 0 ∧ a.ticks ≤ 1+3*sz.length

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
