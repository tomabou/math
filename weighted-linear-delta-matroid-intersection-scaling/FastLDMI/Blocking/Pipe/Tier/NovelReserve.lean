import FastLDMI.Blocking.Pipe.Tier.NovelFresh

/-! Reserve one future pair credit for each private prefix name still missing from the reported log. -/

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

omit [Fintype I]
theorem remove_right (n : j.b ∈ G) :
    first F j + (G \ j.names F).card ≤ (G \ F).card := by
  have s := sdiff_subset_sdiff (Subset.rfl (s:=G)) (Packet.enlarges (j:=j) (F:=F))
  by_cases a : j.b ∈ F
  · rw [first_right a,zero_add]
    exact card_le_card s
  have e : j.b ∉ G \ j.names F := fun t => (mem_sdiff.mp t).2 Packet.right
  have y := card_le_card (insert_subset (mem_sdiff.mpr ⟨n,a⟩) s)
  rw [card_insert_of_notMem e] at y
  exact (Nat.add_le_add (first_le (F:=F) (j:=j)) le_rfl).trans
    (by rw [Nat.add_comm];exact y)

theorem remove_many (g : ∀ j ∈ qs, j.b ∈ G) :
    pairs F qs + (G \ labels F qs).card ≤ (G \ F).card := by
  induction qs generalizing F with
  | nil => rw [pairs,zero_add,labels_nil]
  | cons j qs ih =>
    rw [pairs,labels_cons,Nat.add_assoc]
    exact (Nat.add_le_add_left (ih (fun _ t => g _ (.tail _ t))) _).trans
      (remove_right (g j (.head _)))

theorem paired_left (n : j.a ∈ G) :
    first F j + (insert j.b G \ j.names F).card ≤ (G \ F).card := by
  have k : insert j.b G \ j.names F ⊆ G \ insert j.a F := by
    intro i t
    obtain ⟨p,q⟩ := mem_sdiff.mp t
    exact mem_sdiff.mpr ⟨(mem_insert.mp p).resolve_left (fun e => q (e.symm ▸ Packet.right)),
      fun e => q (mem_insert_of_mem e)⟩
  refine (Nat.add_le_add le_rfl (card_le_card k)).trans ?_
  by_cases x : j.a ∈ F
  · rw [first_left x,insert_eq_of_mem x,zero_add]
  have e : j.a ∉ G \ insert j.a F := fun t => (mem_sdiff.mp t).2 (mem_insert_self ..)
  have y := card_le_card (insert_subset (mem_sdiff.mpr ⟨n,x⟩)
    (sdiff_subset_sdiff (Subset.rfl (s:=G)) (subset_insert j.a F)))
  rw [card_insert_of_notMem e] at y
  exact (Nat.add_le_add (first_le (F:=F) (j:=j)) le_rfl).trans
    (by rw [Nat.add_comm];exact y)

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

