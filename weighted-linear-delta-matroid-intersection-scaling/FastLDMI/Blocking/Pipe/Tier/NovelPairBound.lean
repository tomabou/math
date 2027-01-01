import FastLDMI.Blocking.Pipe.Tier.NovelReader

/-! A newly listed name has no net pair cost when its first nonzero transmission is against an earlier listed representative. -/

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

variable {j : Packet I X K} {z₀ z₁ z₂ : X → X}

variable {b : Receiver X I K Y} {a a' : Arrival X I K Y}

variable {qs rs : List (Packet I X K)} {b₁ b₂ : Receiver X I K Y}
    {a₀ a₁ a₂ : Arrival X I K Y}

variable {ys zs : List (Arrival X I K Y)}

variable {ms ns : List (Mail X I K)} {idx : Y → ℕ} {win : Bool} {y₂ : Y}
    {letter : Mail X I K}

variable {sink : Sink X Y I K} {s t t' : Journal X Y I K}

variable {p : Ports X} {budget : ℕ} {a₁ a₂ : X}


namespace Novel
variable {O P₀ Z₀ : Finset X} {w₀ w₁ : ℕ}

variable {r : Reader I X}

namespace Reader

theorem fund (u : Z ⊆ G) :
    r.amount G ms + Z.card ≤ r.amount Z ms + G.card := by
  have p : G.image r.name \ r.seen ms ⊆
      (Z.image r.name \ r.seen ms) ∪ ((G \ Z).image r.name) := by
    intro i t
    obtain ⟨v,e⟩ := mem_sdiff.mp t
    obtain ⟨j,m,rfl⟩ := mem_image.mp v
    by_cases h : j ∈ Z
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_image_of_mem _ h,e⟩)
    exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨m,h⟩))
  have b := (card_le_card p).trans ((card_union_le ..).trans
    (Nat.add_le_add le_rfl card_image_le))
  have w := card_sdiff_add_card_eq_card u
  unfold amount;omega

theorem propagate (u : Z ⊆ G) (p : ∀ j ∈ ns, j.anchor ∈ G) :
    r.amount G (ms ++ ns) + Z.card ≤ r.amount Z ms + G.card :=
  (Nat.add_le_add_right (r.cheap p) Z.card).trans (fund u)

theorem matched (p : letter.tag = some a₁) (m : a₁ ∈ Z)
    (g : Signal r.L letter.x) :
    r.amount (insert letter.anchor Z) (ms ++ [letter]) ≤ r.amount Z ms := by
  let j := letter.pack r.wire r.next (r.L \ r.S)
  have v : j.a ∈ Z.image r.name := by
    simp only [j,Mail.pack,Mail.left,p]
    exact mem_image_of_mem _ m
  have w := paired_left (F:=r.seen ms) v
  have x : r.pack [letter] = [j] := by
    rw [pack,readMail_cons,if_neg (show spot r.next.row r.L letter.x ≠ none from
      by
      intro e;obtain ⟨i,n,k⟩ := g;exact k (spot_none.mp e _ n))]
    rfl
  rw [amount_append,x,amount,pairs,pairs,Nat.add_zero,labels_cons,labels_nil,image_insert,Nat.add_assoc]
  exact Nat.add_le_add_left w _

end Reader

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

