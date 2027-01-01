import FastLDMI.Blocking.Pipe.LocalCharge

/-! A preassigned incoming label is activated lazily, the first time its nonzero value arrives. -/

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

variable {F G E B₀ : Finset X} {m : Y → ℕ} {n₀ n₁ : ℕ}

variable {courier : Courier step} {base : I → I} {δ : Deck I X}
omit [Fintype I]

def Tape.admit (s : Tape X I K Y) (a : X) (x : I → K) :=
  if a ∈ s.book.used then s else { s with book := s.book.add a x }

def Licensed (c : Machine I X) (T : Finset I) (F : Finset X) (a : X) :=
  a ∈ F ∨ ∀ i ∈ T, c.ord i ≠ a

structure Consistent (L : Finset I) (s : Tape X I K Y) (a : X) (x : I → K) : Prop where
  live : Signal L x
  same : a ∈ s.book.used → s.book.val a = x
  separate : a ∉ s.spare

theorem Tape.admit_same :
    (s₀.admit a₁ x).child = s₀.child ∧ (s₀.admit a₁ x).listed = s₀.listed ∧
    (s₀.admit a₁ x).spare = s₀.spare := by
  unfold admit
  split <;> exact ⟨rfl,rfl,rfl⟩

theorem Ready.admit (u : Ready A S L c okay s₀) (v : Consistent L s₀ a₁ x) :
    Ready A S L c okay (s₀.admit a₁ x) ∧ Stage s₀ (s₀.admit a₁ x) 0 ∧
    Names (s₀.admit a₁ x).book a₁ x := by
  unfold Tape.admit
  split
  · next m => exact ⟨u,.refl,m,v.same m⟩
  next f =>
    have p := Persists.add (x:=x) u.valid f
    refine ⟨⟨u.guide,u.diag,u.valid.add f v.live,u.tracks.mono p u.diag,
      u.known.mono p,u.shared,?_,u.disjoint,u.good⟩,⟨p,Subset.rfl,le_rfl⟩,new_name⟩
    intro b t k
    rcases mem_insert.mp k with e|r
    · exact v.separate (e ▸ t)
    exact u.free _ t r

theorem Licensed.protect (h : Licensed c T F a₁) (n : i ∈ T)
    (z : c.ord i ∈ insert a₁ F) : c.ord i ∈ F := by
  rcases mem_insert.mp z with e|m
  · exact e.symm ▸ (h.resolve_right (fun y => y _ n e))
  exact m

theorem Licensed.extend (h : Licensed c T F a₁) (t : F ⊆ G) :
    Licensed c T G a₁ := h.imp_left (fun m => t m)

theorem Access.extend (h : Access c T F) (n : Licensed c T F a₁) :
    Access c T (insert a₁ F) := ⟨h.order,fun _ t e => h.roots _ t (n.protect t e)⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
