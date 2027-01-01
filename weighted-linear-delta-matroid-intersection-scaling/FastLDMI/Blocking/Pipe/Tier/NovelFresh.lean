import FastLDMI.Blocking.Pipe.Tier.NovelMerge

/-! Count pairs whose two names are both new. Ordinary labels are considered present initially. -/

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

def first (F : Finset X) (j : Packet I X K) : ℕ :=
  if j.a ∉ F ∧ j.b ∉ F then 1 else 0

def pairs (F : Finset X) : List (Packet I X K) → ℕ
  | [] => 0
  | j :: qs => first F j + pairs (j.names F) qs

theorem first_le : first F j ≤ 1 := by unfold first;split <;> omega

theorem first_left (n : j.a ∈ F) : first F j = 0 := by simp [first,n]

theorem first_right (n : j.b ∈ F) : first F j = 0 := by simp [first,n]

theorem pairs_le : pairs F qs ≤ qs.length := by
  induction qs generalizing F with
  | nil => exact le_rfl
  | cons j qs ih =>
    rw [pairs,List.length_cons,Nat.add_comm]
    exact Nat.add_le_add ih first_le

theorem pairs_add :
    pairs F (qs ++ rs) = pairs F qs + pairs (labels F qs) rs := by
  induction qs generalizing F with
  | nil => simp [pairs,labels_nil]
  | cons j qs ih => rw [List.cons_append,pairs,pairs,ih,labels_cons,Nat.add_assoc]

theorem labels_add :
    labels F (qs ++ rs) = labels (labels F qs) rs := by simp only [labels,List.foldl_append]

theorem increase (v : Admissible c S L F s₀ j) :
    (j.names F).card ≤ F.card + 1 + first (F ∪ ((L \ S).image c.ord)) j := by
  by_cases a : j.a ∈ F
  · rw [Packet.names,insert_eq_of_mem a]
    exact (card_insert_le ..).trans (Nat.le_add_right ..)
  by_cases b : j.b ∈ F
  · rw [Packet.names,insert_eq_of_mem (mem_insert_of_mem b)]
    exact (card_insert_le ..).trans (Nat.le_add_right ..)
  have n {e} (l : Licensed c (L \ S) F e) (t : e ∉ F) :
      e ∉ F ∪ ((L \ S).image c.ord) := by
    intro h
    obtain ⟨i,b,rfl⟩ := mem_image.mp ((mem_union.mp h).resolve_left t)
    exact (l.resolve_left t) _ b rfl
  rw [Packet.names,first,if_pos ⟨n v.licenseA a,n v.licenseB b⟩]
  exact (card_insert_le ..).trans (Nat.add_le_add_right (card_insert_le ..) 1)

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

