import FastLDMI.Blocking.Pipe.RootFirst

/-! Both root outcomes inherit the row ceiling of the supplied columns. -/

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
omit [Fintype I]

theorem root_ceiling (g : Scheme (L \ S) H φ A) (m : Split H x y k)
    (f : Roof L H (Lane.residue x y k) (A (φ k)) R) :
    Roof L H x y (insert k R) := by
  have b := f.2 _ m.last.1 (Lane.residue_prior m)
    (Prior.column g.upper (g.roots _ (g.later m.last.1)).2.2)
  refine ⟨insert_subset (mem_sdiff.mp (g.later m.last.1)).1 f.1,?_⟩
  intro i _ u v j n
  have l := u.top v m
  rcases mem_insert.mp n with rfl|t
  · exact l
  exact (b _ t).trans l

theorem root_later (g : Scheme (L \ S) H φ A) (m : Split H x y k)
    (f : Roof L H (Lane.residue x y k) (A (φ k)) R) (n : k ∈ U)
    (v : Roof L H (Lane.pivoting x y k) (A (pin U k)) V) :
    Roof L H x y (insert k (R ∪ V)) := by
  have u := root_ceiling g m f
  rw [←insert_union]
  refine ⟨union_subset u.1 v.1,?_⟩
  intro i t a b j e
  have r := a.top b m
  have s : Prior H (Lane.pivoting x y k) i := by
    unfold Lane.pivoting
    split
    · exact a
    exact b
  have l := Prior.column (H:=H) g.upper ((pin_le n).trans r.le)
  exact (mem_union.mp e).elim (u.2 _ t a b j) (v.2 _ t s l j)

end Memo
end
end FastLDMI.Blocking.Route.Pipe
