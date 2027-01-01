import FastLDMI.Blocking.Pipe.Machine

/-! A pending slot can be activated either as a transient transformed column or as a persistent earlier proxy. -/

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
omit [Fintype I]

theorem Stage.refl : Stage s₀ s₀ 0 := ⟨.refl _,Subset.rfl,le_rfl⟩

theorem Stage.inc (z : Stage s₀ s₁ c₀) (k : c₀ ≤ c₁) : Stage s₀ s₁ c₁ :=
  ⟨z.progress,z.listed,z.space.trans (Nat.add_le_add_left k _)⟩

theorem Stage.names (u : Stage s₀ s₁ c₀) (m : Names s₀.book a₁ x) :
    Names s₁.book a₁ x := u.progress.names m

theorem room (v : 0 < s₀.spare.length) : ∃ a m, s₀.spare = a :: m := by
  cases e : s₀.spare with
  | nil => simp [e] at v
  | cons => exact ⟨_,_,rfl⟩

def Tape.write (s : Tape X I K Y) (a : X) (m : List X) (x : I → K)
    (flag : Bool) : Tape X I K Y :=
  {s with
    book := s.book.add a x
    spare := m
    listed := if flag then insert a s.listed else s.listed}

variable {flag : Bool}

theorem Ready.write (u : Ready A S L c okay s₀) (e : s₀.spare = a₁ :: μ)
    (v : Signal L x) (b : flag = true → Blank c.H x) :
    Ready A S L c okay (s₀.write a₁ μ x flag) ∧
    Stage s₀ (s₀.write a₁ μ x flag) 1 := by
  have p : Persists s₀.book (s₀.book.add a₁ x) := .add u.valid (u.spare e)
  have k : s₀.listed ⊆ (s₀.write a₁ μ x flag).listed := by
    simp only [Tape.write]
    split
    · exact subset_insert _ _
    exact Subset.rfl
  have z : a₁ ∉ μ ∧ μ.Nodup := List.nodup_cons.mp (e ▸ u.disjoint)
  refine ⟨⟨u.guide,u.diag,u.valid.add (u.spare e) v,u.tracks.mono p u.diag,
    ?_,fun i m => k (u.shared i m),?_,z.2,u.good⟩,p,k,?_⟩
  · have t := u.known.mono p
    cases flag with
    | false => exact t
    | true =>
      intro i m
      rcases mem_insert.mp m with rfl|l
      · exact ⟨mem_insert_self _ _,by simpa [Tape.write,add] using b rfl⟩
      exact t _ l
  · intro i m n
    rcases mem_insert.mp n with rfl|l
    · exact z.1 m
    exact u.free _ (by rw [e];exact List.mem_cons_of_mem _ m) l
  simp [e,Tape.write]

end Memo
end
end FastLDMI.Blocking.Route.Pipe
