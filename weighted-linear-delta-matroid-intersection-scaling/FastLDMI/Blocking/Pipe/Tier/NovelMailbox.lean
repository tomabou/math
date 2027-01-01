import FastLDMI.Blocking.Pipe.Tier.NovelPairBound
import FastLDMI.Blocking.Pipe.Tier.NovelReleased

/-! A walk appends only letters bearing its own anchor. A nonzero tagged first comparison repays the anchor's initial credit. -/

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
variable {b₀ b₁ b₂ : Memo X I K}



theorem suffix (p : Deck.Walk δ L (logged sink) b₀ s tag x b₁ t ans R tr) :
    ∃ ns, t.log = s.log ++ ns ∧ ∀ j ∈ ns, j.anchor = δ.anchor := by
  induction p with
  | done z p => exact ⟨[_],p.1,fun _ n => by rw [List.mem_singleton.mp n]⟩
  | win _ _ ih => exact ih
  | loss _ _ _ ih jh =>
    obtain ⟨xs,q,x⟩ := ih
    obtain ⟨ys,b,y⟩ := jh
    refine ⟨_,b.trans ((congrArg (· ++ _) q).trans (List.append_assoc ..)),?_⟩
    intro j t
    exact (List.mem_append.mp t).elim (x _) (y _)

theorem tagged (p : Deck.Walk δ L (logged sink) b₀ s (some a₁) x b₁ t ans R tr)
    (k : Blank δ.H x) (q : Signal L x)
    (m : a₁ ∈ Z) (n : r.L = L \ δ.H) :
    r.amount (insert δ.anchor Z) t.log ≤ r.amount Z s.log := by
  cases p with
  | done z p =>
    rw [p.1]
    apply Reader.matched rfl m
    obtain ⟨i,t,w⟩ := q
    have g : i ∉ δ.H := fun v => w (k _ v)
    rw [n]
    exact ⟨_,mem_sdiff.mpr ⟨t,g⟩,by simp [erase,g,w]⟩
  | win z | loss z => exact ((Deck.scan_some z).2.1 (k _ (Deck.scan_some z).1)).elim

theorem against (p : Deck.Walk δ L (logged sink) b₀ s tag x b₁ t ans R tr)
    (m : δ.anchor ∈ Z) :
    r.amount Z t.log ≤ r.amount Z s.log := by
  obtain ⟨ns,k,y⟩ := suffix p
  rw [k]
  exact r.cheap (fun j h => (y _ h).symm ▸ m)

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

