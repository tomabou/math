import FastLDMI.Blocking.Pipe.Enlarge

/-! Only first activations receive a ticket. Previously used names are never credited a second time. -/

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

theorem available_add :
    (c.available s₀ (insert a₁ F)).card + F.card ≤
      (c.available s₀ F).card + (insert a₁ F).card := by
  by_cases q : a₁ ∈ F
  · rw [insert_eq_of_mem q]
  rw [card_insert_of_notMem q]
  have v := Machine.available_insert (e:=a₁) (c:=c) (s₀:=s₀) (F:=F)
  omega

theorem groups_add :
    b₀.groups (insert a₁ F) + F.card ≤ b₀.groups F + (insert a₁ F).card := by
  by_cases q : a₁ ∈ F
  · rw [insert_eq_of_mem q]
  rw [card_insert_of_notMem q]
  have v := groups_insert (a₁:=a₁) (b₀:=b₀) (F:=F)
  omega

structure Deposit (c : Machine I X) (m : Y → ℕ)
    (s : Tape X I K Y) (F : Finset X) (t : Tape X I K Y) (G : Finset X) : Prop where
  enlarges : F ⊆ G
  used : G ⊆ t.book.used
  credit : c.credit m t G + F.card ≤ c.credit m s F + G.card
  fuel : c.fuel t G + 2 * F.card ≤ c.fuel s F + 2 * G.card

theorem Deposit.chain (v : Deposit c m s₀ F s₁ G) (p : Deposit c m s₁ G s₂ E) :
    Deposit c m s₀ F s₂ E := by
  obtain ⟨u,b,f,x⟩ := v
  obtain ⟨a,d,g,y⟩ := p
  exact ⟨u.trans a,d,by omega,by omega⟩

theorem deposit (u : Ready A S L c okay s₀) (v : Consistent L s₀ a₁ x)
    (f : F ⊆ s₀.book.used) :
    Deposit c m s₀ F (s₀.admit a₁ x) (insert a₁ F) := by
  obtain ⟨w,t,h⟩ := u.admit v
  have a := card_le_card (t.available u f)
  have b := t.progress.groups_le f
  have d := available_add (s₀:=s₀.admit a₁ x) (a₁:=a₁) (c:=c) (F:=F)
  have g := groups_add (b₀:=(s₀.admit a₁ x).book) (a₁:=a₁) (F:=F)
  have y := Tape.admit_same (s₀:=s₀) (a₁:=a₁) (x:=x)
  refine ⟨subset_insert ..,insert_subset_iff.mpr ⟨h.1,f.trans t.progress.sub⟩,?_,?_⟩
  · rw [Machine.credit,Machine.credit,Tape.demand,Tape.demand,y.1,y.2.1]
    omega
  rw [Machine.fuel,Machine.fuel]
  omega

end Memo
end
end FastLDMI.Blocking.Route.Pipe
